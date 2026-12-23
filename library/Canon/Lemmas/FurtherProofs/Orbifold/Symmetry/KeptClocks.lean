/-
Clocks which automorphisms keep.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideClocks
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Detects
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.MovedLimits

/-!
# Clocks which automorphisms keep

In a uniform group of automorphisms of the bundle over a slice, finitely many elements keep the
classes of critical connections, up to gauge transformations.  The mean of a clock over these
elements is a clock which all of them keep.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.IsStabilizer.exists_isClock`
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

open OrbifoldSpace QuaternionBundle.Trivialization

variable {N : SliceDatum (𝓡 3)} {G Z : Subgroup (N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

/-- Automorphisms which keep a class keep the connections near it. -/
private theorem Carries.isNear {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c A : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {h : N.bundle.IsTurn N.bundle u c}
    {x : N.CriticalClass} (hx : Carries h x x) {δ : ℝ} (hA : N.IsNear δ A x) :
    N.IsNear δ (h.carry A) x := by
  obtain ⟨B, hB, v, hv, h1⟩ := hA
  obtain ⟨B', hB', h2⟩ := hx.exists_eq hB
  obtain ⟨w, hw, h3⟩ := h.isGaugeEquivalent_carry.2 ⟨v, hv, rfl⟩
  refine ⟨B', hB', w, hw, fun y => ?_⟩
  rw [h3, ← h2, h.norm_carry_sub]
  exact h1 y

/-- **Clocks which are kept** by all automorphisms that keep the classes. -/
theorem IsStabilizer.exists_isClock [ConnectedSpace N.Slice] (hZ : N.IsStabilizer G Z)
    (hG : N.IsUniformGroup G) (hX : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N.Slice))ᶜ)
    (hN : N.term.IsRegular) (s : N.CriticalClass) :
    ∃ S : SliceTerm N.bundle, N.IsClock S s ∧ S.IsKeptBy Z := by
  obtain ⟨U, o, e, hU, hV⟩ := exists_trivialization hX fun _ : Unit => N.bundle
  obtain ⟨V⟩ := hV ()
  obtain ⟨D, δ, hδ, hD⟩ := exists_eval_isNear hN (V.isWide hU) s
  -- finitely many automorphisms
  obtain ⟨Q, hQ, hQG⟩ := hG.exists_finite
  have : Finite {v // v ∈ Q ∧ v ∈ Z} := (hQ.subset fun v hv => hv.1).to_subtype
  choose c h using fun g : {v // v ∈ Q ∧ v ∈ Z} =>
    N.bundle.exists_isTurn (hG.le_automorphisms (hZ.le g.2.2))
  have hQZ {w} (hw : w ∈ Z) :
      ∃ g : {v // v ∈ Q ∧ v ∈ Z}, w * g.1⁻¹ ∈ N.bundle.innerAutomorphisms := by
    obtain ⟨c, h⟩ := N.bundle.exists_isTurn (hG.le_automorphisms (hZ.le hw))
    obtain ⟨v, hv, h1⟩ := hQG w (hZ.le hw) c h _ s.out.2 (hZ.isGaugeEquivalent_carry h hw s.out.2)
    refine ⟨⟨v, hv, ?_⟩, h1⟩
    have h2 := mul_mem (inv_mem (hZ.innerAutomorphisms_le h1)) hw
    rwa [mul_inv_rev, inv_inv, inv_mul_cancel_right] at h2
  obtain ⟨S, n, hn, -, hSh, hSD⟩ := V.exists_sum_carry h (fun g g' => by
    obtain ⟨k, v, hv, h1⟩ := hQZ (mul_mem g.2.2 g'.2.2)
    refine ⟨v, hv, .inr ⟨k, fun x q => Eq.trans ?_ (h1 x (k.1 x q))⟩⟩
    exact congrArg (fun p => g.1 x (g'.1 x p)) ((k.1 x).symm_apply_apply q).symm) D
  have h1 (g) {A} {t : N.CriticalClass} (ht : N.IsNear δ A t) : N.IsNear δ ((h g).carry A) t :=
    (carries_self_of_isGaugeEquivalent (fun _ => hZ.isGaugeEquivalent_carry (h g) g.2.2) t).isNear
      ht
  refine ⟨(n : ℝ)⁻¹ • S, ⟨δ, hδ, fun A hA => ⟨fun h2 => ?_, fun t ht h2 => ?_⟩⟩,
    fun w hw c' h' A hA => ?_⟩
  · rw [SliceTerm.smul_function, (hSD A hA).2 0 ((hD A hA).1 h2) fun g =>
      (hD _ ((h g).isConnection_carry.2 hA)).1 (h1 g h2), mul_zero, mul_zero]
  · rw [SliceTerm.smul_function, (hSD A hA).2 1 ((hD A hA).2 t ht h2) fun g =>
      (hD _ ((h g).isConnection_carry.2 hA)).2 t ht (h1 g h2), mul_one,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn)]
  · obtain ⟨g, hg⟩ := hQZ hw
    obtain ⟨v, hv, h2⟩ := h'.isGaugeEquivalent_of_mul_inv_mem (h g) hg hA
    rw [SliceTerm.smul_function, SliceTerm.smul_function, ← hSh g A hA, ← h2,
      S.function_gaugeTransform (h'.isConnection_carry.2 hA) hv]

end FurtherProofs.Orbifold.SliceDatum
