/-
Slice terms which commute with a group of automorphisms and detect one-forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Detects
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Static

/-!
# Groups of symmetries with enough invariant perturbations

A group of automorphisms acts freely on the classes of critical connections of a closed
three-orbifold, modulo gauge transformations.  If there are finitely many classes then the group is
finite, modulo gauge transformations, and there are enough slice terms which commute with it.

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.IsDetected N G`: there are enough slice terms which commute
  with the group `G`.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.IsSymmetryGroup.isDetected`: groups of symmetries.
-/

open scoped Manifold Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- Countably many slice terms which commute with the automorphisms in `G` detect the one-forms at
each irreducible connection which only gauge transformations in `G` keep. -/
def SliceDatum.IsDetected (N : SliceDatum J) (G : Subgroup (N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) : Prop :=
  ∃ 𝓣 : Set (SliceTerm N.bundle), 𝓣.Countable ∧
    (∀ S ∈ 𝓣, ∀ u ∈ G, ∀ c, ∀ h : N.bundle.IsTurn N.bundle u c, h.Keeps S.toFun) ∧
      ∀ a, N.bundle.IsConnection a →
        (∀ ψ, N.bundle.IsTest ψ → N.bundle.covForm a ψ = 0 → ψ = 0) →
        (∀ u ∈ G, ∀ c, ∀ h : N.bundle.IsTurn N.bundle u c,
          N.bundle.IsGaugeEquivalent (h.carry a) a → h.IsInner) → SliceTerm.DetectsAt 𝓣 a

/-- **Groups of symmetries** of closed three-orbifolds with finitely many classes of critical
connections, and their subgroups. -/
theorem SliceDatum.IsSymmetryGroup.isDetected {N : SliceDatum (𝓡 3)} [ConnectedSpace N.Slice]
    [Finite N.CriticalClass] [Nonempty N.CriticalClass]
    (hX : IsSlight (𝓡 3) (OrbifoldSpace.regular : Set (OrbifoldSpace.Cover (𝓡 3) N.Slice))ᶜ)
    {G G' : Subgroup (N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} (hG : N.IsSymmetryGroup G) (hG' : G' ≤ G) :
    N.IsDetected G' := by
  obtain ⟨B, -⟩ := Quotient.exists_rep (Classical.arbitrary N.CriticalClass)
  choose c hc using fun u : G' => N.bundle.exists_isTurn (hG.le_automorphisms (hG' u.2))
  have hs (u : G') := hG.isFreeSymmetry (hc u) (hG' u.2)
  let f (u : G') : N.CriticalClass := ⟦⟨(hc u).carry B.1, (hs u).isCritical_carry.2 B.2⟩⟧
  -- automorphisms which carry `B` to the same class
  have hf (u w : G') (h : f u = f w) : ∃ v ∈ N.bundle.gaugeGroup,
      ∀ x q, u.1 x q = v x * w.1 x q * (v x)⁻¹ := by
    have h1 := (hc (u * w⁻¹)).isGaugeEquivalent_carry_carry (hc w) (hc u) (one_mem _)
      (fun x q => by simp) B.2.1
    obtain ⟨v, hv, h2⟩ := (hs (u * w⁻¹)).isInner B.2
      ((hc w).isGaugeEquivalent_carry.1 (h1.symm.trans (Quotient.exact h)))
    have h0 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hv
    refine ⟨v, hv, fun x q => ?_⟩
    have h3 := h2 x (v x * w.1 x q * (v x)⁻¹)
    rw [LinearIsometryEquiv.symm_apply_eq] at h3
    simpa [mul_assoc, h0 x] using h3.symm
  let w (k : range f) : G' := rangeSplitting f k
  have hw (u : G') : ∃ v ∈ N.bundle.gaugeGroup,
      ∀ x q, u.1 x q = v x * (w ⟨f u, mem_range_self u⟩).1 x q * (v x)⁻¹ :=
    hf _ _ (apply_rangeSplitting f ⟨f u, mem_range_self u⟩).symm
  obtain ⟨𝓣, h𝓣, hk, hd⟩ := exists_keeps_detectsAt hX (fun k => hc (w k)) fun g h =>
    (hw (w g * w h)).imp fun v hv => ⟨hv.1, .inr ⟨_, hv.2⟩⟩
  refine ⟨𝓣, h𝓣, fun S hS u hu c' h => ?_, fun a ha h0 h1 => hd a ha h0 fun k =>
    h1 _ (w k).2 _ (hc (w k))⟩
  obtain ⟨v, hv, hvu⟩ := hw ⟨u, hu⟩
  exact h.keeps_of_conj (hc _) hv hvu (fun A hA => S.toFun_gaugeTransform hA hv) ((hk S hS).2 _)

end FurtherProofs.Orbifold
