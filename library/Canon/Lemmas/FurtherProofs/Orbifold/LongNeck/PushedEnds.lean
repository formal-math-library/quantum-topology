/-
The ends of an orbifold which is identified with another one.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.FreeEnds

/-!
# Pushed ends

An identification of two orbifolds, defined everywhere and onto, carries the ends of one of them to
ends of the other.

## Main result

* `FurtherProofs.Orbifold.IsEndSystem.push`: the ends make up the other orbifold far out.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X (n + 1)} {E₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L]
  {T₁ : MetricFrame I₁ L (n + 1)} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {j : OpenPartialHomeomorph L X}

/-- **Pushed ends** make up the other orbifold far out. -/
theorem IsEndSystem.push {κ : Type*} {τ : L → ℝ} {Φ : κ → T₁.End J} (h : IsEndSystem τ Φ)
    (hj : T₁.IsIdentification T j) (hs : j.source = univ) (ht : j.target = univ) :
    IsEndSystem (τ ∘ j.symm) fun k => (Φ k).push hj (hs ▸ subset_univ _) where
  contMDiff := isSmoothFunction_iff.2 fun x => by
    rw [← j.right_inv (x := x) (ht ▸ mem_univ x)]
    refine (hj.isSmoothFunctionAt_comp_iff (hs ▸ mem_univ _)).1
      ((h.contMDiff.isSmoothFunctionAt _).congr_of_eventuallyEq (.of_forall fun y => ?_))
    exact congrArg τ (j.left_inv (hs ▸ mem_univ y))
  isCompact_le R := by
    have h1 : {x | (τ ∘ j.symm) x ≤ R} = j '' {x | τ x ≤ R} := by
      ext x
      refine ⟨fun hx => ⟨j.symm x, hx, j.right_inv (ht ▸ mem_univ x)⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩
      exact (congrArg τ (j.left_inv (hs ▸ mem_univ y))).trans_le hy
    rw [h1]
    exact (h.isCompact_le R).image_of_continuousOn (j.continuousOn.mono fun x _ => hs ▸ mem_univ x)
  apply_map k p hp := (congrArg τ (j.left_inv hp.2)).trans (h.apply_map k p hp.1)
  iUnion_target := by
    have h1 (k : κ) : ((Φ k).map.trans j).target = j.symm ⁻¹' (Φ k).map.target := by
      rw [OpenPartialHomeomorph.trans_target, ht, univ_inter]
    exact (iUnion_congr h1).trans (preimage_iUnion.symm.trans
      (congrArg (j.symm ⁻¹' ·) h.iUnion_target))
  disjoint k l hkl := disjoint_left.2 fun x hx hx' =>
    disjoint_left.1 (h.disjoint hkl) hx.2 hx'.2

end FurtherProofs.Orbifold
