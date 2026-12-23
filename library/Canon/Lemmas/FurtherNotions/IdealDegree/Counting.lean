/-
The signed count of the translates of a point in a simplex.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.InvariantIntegral
import Canon.Lemmas.Hyperbolic.SiteCells.GroupRep
import Canon.Lemmas.FurtherNotions.IdealDegree.Sectors

/-!
# Signed counts of the translates of a point

For the group of an oriented hyperbolic manifold, the number of the translates of a point that lie
in a simplex, with the orientation of the simplex as sign, is an invariant of the vertices. For
almost every point it is finite, and its alternating sum over the faces of a simplex of one
dimension more vanishes.

## Main definitions and results

* `FurtherNotions.IdealDegree.signedCount`
* `FurtherNotions.IdealDegree.signedCount_congr`: the signed count is invariant.
* `FurtherNotions.IdealDegree.ae_sum_signedCount_eq_zero`: it is a cocycle almost everywhere.
* `FurtherNotions.IdealDegree.countGerm`: the signed count up to null sets.
-/

noncomputable section

open Finset Module Hyperbolic Hyperbolic.SiteCells MeasureTheory
open scoped MatrixGroups Pointwise

namespace FurtherNotions.IdealDegree

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- The number of the translates of a point that lie in the sector of four matrices, with the sign
of their determinant. -/
def signedCount (x : Fin 4 → Space) (p : UpperHalfSpace) : ℤ :=
  SignType.sign (spaceFrame.det x) * {γ : S.Γ | γ • p ∈ sector x}.ncard

/-- A set of finite volume contains finitely many translates of almost every point. -/
theorem ae_finite_setOf_smul_mem {T : Set UpperHalfSpace} (hT : volume T < ⊤) :
    ∀ᵐ p : UpperHalfSpace, {γ : S.Γ | γ • p ∈ T}.Finite := by
  obtain ⟨F, hFm, -, hF, -⟩ := S.exists_fundamentalDomain MeasurableSet.univ
    fun p => ⟨1, S.Γ.one_mem, trivial⟩
  have := FiniteTypeFoundations.countable_group S
  have := FiniteTypeFoundations.measurableConstSMul_group S
  have := FiniteTypeFoundations.smulInvariantMeasure_group S
  have h : ∀ᵐ p : UpperHalfSpace, {γ : S.Γ | p ∈ γ • T ∩ F}.Finite :=
    ae_finite_setOfPred_mem (by rw [← hF.measure_eq_tsum]; exact hT.ne)
  refine hF.measure_zero_of_invariant {p | ¬ {γ : S.Γ | γ • p ∈ T}.Finite} (fun δ => ?_) ?_
  · ext p
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    refine not_congr ⟨fun h => ?_, fun h => ?_⟩
    · refine (h.image fun γ => γ * δ⁻¹).subset fun γ hγ => ⟨γ * δ, ?_, by group⟩
      show (γ * δ) • δ⁻¹ • p ∈ T
      rwa [smul_smul, mul_inv_cancel_right]
    · refine (h.image fun γ => γ * δ).subset fun γ hγ => ⟨γ * δ⁻¹, ?_, by group⟩
      show (γ * δ⁻¹) • p ∈ T
      rwa [mul_smul]
  · refine measure_mono_null (fun p hp => ?_) h
    show ¬ {γ : S.Γ | p ∈ γ • T ∩ F}.Finite
    refine fun hfin => hp.1 ((hfin.image fun γ => γ⁻¹).subset fun γ hγ =>
      ⟨γ⁻¹, ⟨?_, hp.2⟩, inv_inv γ⟩)
    rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]
    exact hγ

variable {S} (hΓ : S.IsOriented)

/-- A moved point lies in the sector of the moved and scaled matrices. -/
theorem smul_mem_sector_iff (γ : S.Γ) {x x' : Fin 4 → Space} {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (h : ∀ i, S.linearAction hΓ γ (x i) = κ i • x' i) (p : UpperHalfSpace) :
    γ • p ∈ sector x' ↔ p ∈ sector x := by
  have hp : ofPoint (γ • p) = S.linearAction hΓ γ (ofPoint p) :=
    (S.linearAction_ofPoint hΓ γ p).symm
  have hinj : Function.Injective (S.linearAction hΓ γ) := fun a b e => by
    have := congrArg (S.linearAction hΓ γ⁻¹) e
    rwa [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] at this
  constructor <;> rintro ⟨c, hc, e⟩
  · refine ⟨fun i => c i / κ i, fun i => div_nonneg (hc i) (hκ i).le, hinj ?_⟩
    rw [← hp, e, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, h, smul_smul, div_mul_cancel₀ _ (hκ i).ne']
  · refine ⟨fun i => c i * κ i, fun i => mul_nonneg (hc i) (hκ i).le, ?_⟩
    rw [hp, e, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, h, smul_smul]

/-- The signed count does not change when the matrices are moved by the group and scaled. -/
theorem signedCount_congr (γ : S.Γ) {x x' : Fin 4 → Space} {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (h : ∀ i, S.linearAction hΓ γ (x i) = κ i • x' i) : signedCount S x' = signedCount S x := by
  funext p
  have hdet : (∏ i, κ i) * spaceFrame.det x' =
      LinearMap.det (S.linearAction hΓ γ) * spaceFrame.det x := by
    rw [← Basis.det_comp, ← smul_eq_mul, ← AlternatingMap.map_smul_univ]
    exact congrArg _ (funext fun i => (h i).symm)
  have hpos : 0 < LinearMap.det (S.linearAction hΓ γ) := det_congruence_pos _
  have hsign : SignType.sign (spaceFrame.det x') = SignType.sign (spaceFrame.det x) := by
    have := congrArg SignType.sign hdet
    rwa [sign_mul, sign_mul, sign_pos (prod_pos fun i _ => hκ i), sign_pos hpos, one_mul,
      one_mul] at this
  have himage : {δ : S.Γ | δ • p ∈ sector x'} = (γ * ·) '' {δ : S.Γ | δ • p ∈ sector x} := by
    ext δ
    refine ⟨fun hδ => ⟨γ⁻¹ * δ, ?_, mul_inv_cancel_left γ δ⟩, ?_⟩
    · show (γ⁻¹ * δ) • p ∈ sector x
      rw [← smul_mem_sector_iff hΓ γ hκ h, smul_smul, mul_inv_cancel_left]
      exact hδ
    · rintro ⟨δ, hδ, rfl⟩
      show (γ * δ) • p ∈ sector x'
      rw [mul_smul, smul_mem_sector_iff hΓ γ hκ h]
      exact hδ
  rw [signedCount, signedCount, hsign, himage,
    Set.ncard_image_of_injective _ (mul_right_injective γ)]

/-- The sum of the diagonal entries. -/
def diagonalSum : Space →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ ℝ (ℝ × ℂ) + LinearMap.fst ℝ ℝ ℂ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℂ)

/-- It is positive on the positive semidefinite matrices other than zero. -/
theorem diagonalSum_pos {x : Space} (hx : x ∈ causal) (h0 : x ≠ 0) : 0 < diagonalSum x := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine (add_nonneg h1 h2).lt_of_ne fun e => h0 ?_
  have h1' : x.1 = 0 := by linarith [(e : 0 = x.1 + x.2.1)]
  have h2' : x.2.1 = 0 := by linarith [(e : 0 = x.1 + x.2.1)]
  rw [quad, h1', zero_mul, zero_sub, neg_nonneg] at h3
  exact Prod.ext h1' (Prod.ext h2'
    (Complex.normSq_eq_zero.1 (h3.antisymm (Complex.normSq_nonneg _))))

variable (S) in
/-- **The signed count is a cocycle almost everywhere.** -/
theorem ae_sum_signedCount_eq_zero {x : Fin 5 → Space} (hx : ∀ i, x i ∈ causal ∧ x i ≠ 0) :
    ∀ᵐ p : UpperHalfSpace, ∑ i : Fin 5, (-1) ^ (i : ℕ) * signedCount S (x ∘ i.succAbove) p = 0 := by
  have := FiniteTypeFoundations.countable_group S
  have hfin : ∀ᵐ p : UpperHalfSpace, ∀ i : Fin 5,
      {γ : S.Γ | γ • p ∈ sector (x ∘ i.succAbove)}.Finite :=
    ae_all_iff.2 fun i => ae_finite_setOf_smul_mem S (volume_sector_lt_top fun j => (hx _).1)
  have hgen : ∀ᵐ p : UpperHalfSpace, ∀ (γ : S.Γ) (i j : Fin 5), i ≠ j →
      ofPoint (γ • p) ∉ Submodule.span ℝ (x '' {k | k ≠ i ∧ k ≠ j}) := by
    refine ae_all_iff.2 fun γ => ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun p h => (h hij).elim
    have hW : Submodule.span ℝ (x '' {k | k ≠ i ∧ k ≠ j}) ≠ ⊤ := fun h => by
      have h1 := finrank_span_finset_le_card (R := ℝ)
        ((univ.filter fun k : Fin 5 => k ≠ i ∧ k ≠ j).image x)
      rw [coe_image, coe_filter_univ, Set.finrank, h, finrank_top, finrank_eq_card_basis spaceFrame,
        Fintype.card_fin] at h1
      have h2 : ∀ i j : Fin 5, i ≠ j → (univ.filter fun k : Fin 5 => k ≠ i ∧ k ≠ j).card = 3 := by
        decide
      exact absurd (h1.trans (card_image_le.trans (h2 i j hij).le)) (by norm_num)
    have h0 := (Hyperbolic.UpperHalfSpace.measurePreserving_isometryEquiv
      γ.1).quasiMeasurePreserving.preimage_null (volume_preimage_ofPoint_eq_zero hW)
    exact (measure_eq_zero_iff_ae_notMem.1 h0).mono fun p hp _ h => hp h
  filter_upwards [hfin, hgen] with p hp hp'
  classical
  let T : Finset S.Γ := univ.biUnion fun i => (hp i).toFinset
  have hcard : ∀ i : Fin 5, ({γ : S.Γ | γ • p ∈ sector (x ∘ i.succAbove)}.ncard : ℤ) =
      ∑ γ ∈ T, (coneSpan (x ∘ i.succAbove)).indicator (fun _ => 1) (ofPoint (γ • p)) := fun i => by
    have h : {γ : S.Γ | γ • p ∈ sector (x ∘ i.succAbove)} =
        (T.filter fun γ => ofPoint (γ • p) ∈ coneSpan (x ∘ i.succAbove) : Finset S.Γ) := by
      ext γ
      rw [coe_filter]
      exact ⟨fun h => ⟨mem_biUnion.2 ⟨i, mem_univ i, (hp i).mem_toFinset.2 h⟩, h⟩, fun h => h.2⟩
    rw [h, Set.ncard_coe_finset, card_filter]
    push_cast
    exact sum_congr rfl fun γ _ => by simp [Set.indicator_apply]
  have key : ∀ γ ∈ T, ∑ i : Fin 5, (-1) ^ (i : ℕ) *
      (SignType.sign (spaceFrame.det (x ∘ i.succAbove)) : ℤ) *
        (coneSpan (x ∘ i.succAbove)).indicator (fun _ => 1) (ofPoint (γ • p)) = 0 := fun γ _ =>
    sum_sign_det_coneSpan spaceFrame (fun i => diagonalSum_pos (hx i).1 (hx i).2) (hp' γ)
  rw [← sum_eq_zero key, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [signedCount, hcard, ← mul_assoc, mul_sum]

variable (S) in
/-- The signed count up to null sets. -/
def countGerm (x : Fin 4 → Space) : Filter.Germ (ae (volume : Measure UpperHalfSpace)) ℤ :=
  (signedCount S x : Filter.Germ _ _)

/-- Combinations of signed counts up to null sets. -/
theorem sum_smul_countGerm {ι : Type*} [Fintype ι] (ε : ι → ℤ) (x : ι → Fin 4 → Space) :
    ∑ t, ε t • countGerm S (x t) =
      ((fun p => ∑ t, ε t * signedCount S (x t) p : UpperHalfSpace → ℤ) : Filter.Germ _ _) := by
  let Q := Filter.Germ.coeAddHom (M := ℤ) (ae (volume : Measure UpperHalfSpace))
  show ∑ t, ε t • Q (signedCount S (x t)) = Q _
  simp only [← map_zsmul, ← map_sum]
  refine congrArg Q (funext fun p => ?_)
  rw [Finset.sum_apply]
  rfl

/-- Up to null sets the signed count is a cocycle. -/
theorem sum_countGerm_eq_zero {x : Fin 5 → Space} (hx : ∀ i, x i ∈ causal ∧ x i ≠ 0) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • countGerm S (x ∘ i.succAbove) = 0 := by
  rw [sum_smul_countGerm]
  exact Filter.Germ.coe_eq.2 (ae_sum_signedCount_eq_zero S hx)

end FurtherNotions.IdealDegree

end
