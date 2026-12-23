/-
Clauses of the strict Nahm pole condition that hold by themselves.
-/
import Canon.Lemmas.Analysis.OneParameterLift
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Pole
import Canon.Lemmas.FurtherTheorems.NahmPole.QuasiregularModel
import Canon.FurtherTheorems.NahmPole.QuasiregularTriple

/-!
# The strict Nahm pole condition of a quasiregular triple

The strict Nahm pole boundary condition has a clause on spin `1/2` and one on the centraliser of the
triple.  In the Lie algebra of a compact group both are empty when no element but zero commutes with
the triple.

## Main results

* `FurtherNotions.NahmPole.eq_zero_of_spinHalf`: spin `1/2` does not occur.
* `FurtherNotions.NahmPole.apply_eq_zero`: a functional that kills the brackets with the triple kills
  the Lie algebra.
* `FurtherNotions.NahmPole.isQuasiregularTriple_of_isPrincipalTriple`: principal triples in a compact
  simple group are quasiregular.
* `FurtherNotions.NahmPole.mem_lieAlgebra_of_hasDerivAt`: the velocity at `1` of a curve in a closed
  group is in its Lie algebra.
-/

open Filter FurtherTheorems.NahmPole
open scoped Topology RealInnerProductSpace

noncomputable section

namespace FurtherNotions.NahmPole

section Curve

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {G : Submonoid 𝔸}

/-- The velocity at `1` of a curve in a closed group is in its Lie algebra. -/
theorem mem_lieAlgebra_of_hasDerivAt (hG : IsClosed (G : Set 𝔸)) {γ : ℝ → 𝔸} {X : 𝔸}
    (hγ : HasDerivAt γ X 0) (h0 : γ 0 = 1) (hmem : ∀ᶠ s in 𝓝 0, γ s ∈ G) :
    X ∈ Gauge.lieAlgebra G := by
  intro r
  have hr : Tendsto (fun n : ℕ => r * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul r
  have hd : HasDerivAt (fun s : ℝ => γ (r * s)) (r • X) 0 := by
    have h := hγ.scomp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul r) (by simp)
    simpa [Function.comp_def] using h
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) • (γ (r * (n : ℝ)⁻¹) - 1)) atTop (𝓝 (r • X)) := by
    have h := hd.tendsto_slope_zero.comp JonesRep.tendsto_inv_nat_nhdsNE_zero
    simpa [Function.comp_def, h0] using h
  refine hG.mem_of_tendsto (NormedSpace.tendsto_pow_exp tendsto_id hlim) ?_
  filter_upwards [hr.eventually hmem] with n hn using pow_mem hn n

end Curve

/-- A vector `p` with `2 ⟪p, p⟫ ≤ ⟪p, q⟫` for `q = 3/4 p` is zero. -/
theorem eq_zero_of_two_mul_inner_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p q : V} (h : 2 * ⟪p, p⟫ ≤ ⟪p, q⟫) (hq : q = (3 / 4 : ℝ) • p) : p = 0 := by
  rw [hq, real_inner_smul_right] at h
  exact inner_self_eq_zero.1 (le_antisymm (by linarith) real_inner_self_nonneg)

section Matrix

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ}

/-- Spin `1/2` does not occur in the Lie algebra under a quasiregular triple. -/
theorem eq_zero_of_spinHalf (hG : IsCompactUnitaryGroup G) (ht : IsQuasiregularTriple G t)
    {X : Matrix n n ℂ} (hX : X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (h : ∑ a, (t a * (t a * X - X * t a) - (t a * X - X * t a) * t a) = -(3 / 4 : ℝ) • X) :
    X = 0 := by
  let _ := Gauge.frobeniusInner n
  obtain ⟨-, -, cl, -, hcl, -, -, hcas⟩ :=
    exists_poleModel hG.isClosed hG.mem_unitaryGroup ht.1 ht.2.1 ht.2.2
  simp only [Submodule.subtype_apply] at hcl
  have h1 : NahmPole.casimir cl ⟨X, hX⟩ = (3 / 4 : ℝ) • ⟨X, hX⟩ := Subtype.ext <| by
    simp only [NahmPole.casimir, Submodule.coe_neg, AddSubmonoidClass.coe_finsetSum, hcl, h,
      Submodule.coe_smul, neg_smul, neg_neg]
  exact congrArg Subtype.val (eq_zero_of_two_mul_inner_le (hcas ⟨X, hX⟩) h1)

/-- A functional that kills the brackets with a quasiregular triple kills the Lie algebra. -/
theorem apply_eq_zero (hG : IsCompactUnitaryGroup G) (ht : IsQuasiregularTriple G t)
    (ℓ : Matrix n n ℂ →L[ℝ] ℝ)
    (hℓ : ∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), ℓ (t a * X - X * t a) = 0)
    {Y : Matrix n n ℂ} (hY : Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) : ℓ Y = 0 := by
  let _ := Gauge.frobeniusInner n
  obtain ⟨-, -, cl, -, hcl, -, -, hcas⟩ :=
    exists_poleModel hG.isClosed hG.mem_unitaryGroup ht.1 ht.2.1 ht.2.2
  simp only [Submodule.subtype_apply] at hcl
  have hinj : Function.Injective (NahmPole.casimirMap cl) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h := hcas p
    rw [← NahmPole.casimirMap_apply, hp, inner_zero_right] at h
    exact inner_self_eq_zero.1 (le_antisymm (by linarith) real_inner_self_nonneg)
  obtain ⟨p, hp⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨Y, hY⟩
  have h1 : Y = -∑ a, (t a * (cl a p : Matrix n n ℂ) - (cl a p : Matrix n n ℂ) * t a) := by
    refine (congrArg Subtype.val (hp.symm.trans (NahmPole.casimirMap_apply p))).trans ?_
    simp only [NahmPole.casimir, Submodule.coe_neg, AddSubmonoidClass.coe_finsetSum, hcl]
  rw [h1, map_neg, map_sum, Finset.sum_eq_zero fun a _ => hℓ a _ (cl a p).2, neg_zero]

/-- A principal triple in a compact simple group is quasiregular. -/
theorem isQuasiregularTriple_of_isPrincipalTriple (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) : IsQuasiregularTriple G t := by
  let _ := Gauge.frobeniusInner n
  refine ⟨ht.1, ht.2.1, fun X hX hc => ?_⟩
  obtain ⟨-, -, cl, -, hcl, -, -, hcas⟩ := KapustinWitten.exists_poleModel hG ht
  simp only [Submodule.subtype_apply] at hcl
  let p : Submodule.span ℝ (Gauge.lieAlgebra G) := ⟨X, Submodule.subset_span hX⟩
  have h0 : ∀ a, cl a p = 0 := fun a => Subtype.ext ((hcl a p).trans (sub_eq_zero.2 (hc a)))
  have h1 := hcas p
  rw [show NahmPole.casimir cl p = 0 by simp [NahmPole.casimir, h0], inner_zero_right] at h1
  exact congrArg Subtype.val
    (inner_self_eq_zero.1 (le_antisymm (by linarith) real_inner_self_nonneg) : p = 0)

end Matrix

end FurtherNotions.NahmPole

end
