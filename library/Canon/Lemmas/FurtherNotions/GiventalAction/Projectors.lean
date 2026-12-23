/-
Translations of semisimple theories of degree zero by series with linear terms.
-/
import Canon.Lemmas.FurtherTheory.GiventalAction.LinearTranslation
import Canon.Lemmas.FurtherNotions.GiventalAction.ProjectorTheory

/-!
# Linear translations scale the projectors

On the Deligne–Mumford spaces let a theory have the orthogonal projectors `P_i`, and let
`ζ = ∑ ζ_i P_i`.  The translate of its part in degree zero by `-ζz` is the theory in degree zero
with the same pairing and the projectors `(1 + ζ_i) P_i`; if some `ζ_i` is `-1` there is none.

Route: the integrals of products of `ψ` along forgetting points make the sum a binomial series.

## Main results

* `FurtherNotions.GiventalAction.exists_isTranslation_functionals_iff`: when there is a translate.
* `FurtherNotions.GiventalAction.exists_isTranslation_projectors`: the translate.
* `FurtherNotions.GiventalAction.exists_isTranslation_degreeZero_iff`: when there is a translate.
-/

open Finset ModuliIntersectionData StableMappingClass StableMappingClass.Moduli
open StableMappingClass.Recon FurtherTheory.Translation

noncomputable section

namespace FurtherNotions.GiventalAction

section

variable {M : ModuliIntersectionData.{1}} {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι]

/-- The terms of the translation by `tz` of a sum of products of functionals. -/
theorem isPushforward_translationTerm_functionals (hM : M.IsDeligneMumford) (φ : ι → V →ₗ[ℂ] ℂ)
    (a : ι → ℕ → ℂ) (t : V) {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V) (m : ℕ) :
    IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n)
      (M.translationTerm (fun k => if k = 1 then t else 0)
        (fun g _ v => (∑ i, a i g * ∏ j, φ i (v j)) • 1) g n m v)
      ((∑ i, φ i t ^ m * (∏ j ∈ range m, (2 * (g : ℂ) - 2 + n + j)) * a i g *
        ∏ j, φ i (v j)) • 1) := by
  have e : M.translationTerm (fun k => if k = 1 then t else 0)
      (fun g n v => (∑ i, a i g * ∏ j, φ i (v j)) • 1) g n m v =
      ∑ i, M.translationTerm (fun k => if k = 1 then φ i t else 0)
        (fun g n v => (a i g * ∏ j, v j) • 1) g n m fun j => φ i (v j) := by
    simp only [translationTerm, Finset.sum_smul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    have h1 : ∏ j, φ i (Fin.append v (fun j => if (k j : ℕ) = 1 then t else 0) j) =
        ∏ j, Fin.append (fun j => φ i (v j)) (fun j => if (k j : ℕ) = 1 then φ i t else 0) j :=
      Finset.prod_congr rfl fun j _ => by
        induction j using Fin.addCases with
        | left j => simp
        | right j => simp [apply_ite (φ i)]
    rw [h1]
  rw [e, Finset.sum_smul]
  exact IsPushforward.sum fun i _ =>
    isPushforward_translationTerm_line hM (φ i t) (fun g _ => a i g) h (fun j => φ i (v j)) m

/-- The factor of the `m`-th term, divided by `m!`. -/
theorem prod_range_eq_choose {g n : ℕ} (h : 2 < 2 * g + n) (m : ℕ) :
    ∏ j ∈ range m, (2 * (g : ℂ) - 2 + n + j) =
      m.factorial * ((2 * g + n - 3) + m).choose (2 * g + n - 3) := by
  obtain ⟨d, hd⟩ : ∃ d, 2 * g + n = d + 3 := ⟨2 * g + n - 3, by omega⟩
  have hc : (2 * (g : ℂ) - 2 + n) = d + 1 := by
    have := congrArg (Nat.cast : ℕ → ℂ) hd
    push_cast at this
    linear_combination this
  rw [hc, hd, Nat.add_sub_cancel, Nat.choose_symm_add, ← Nat.cast_mul,
    ← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
  push_cast
  rfl

/-- Sums of products of functionals are multilinear and natural in the points. -/
theorem functionals_mem_naturalFamilies (φ : ι → V →ₗ[ℂ] ℂ) (a : ι → ℕ → ℂ) :
    (fun g _ v => (∑ i, a i g * ∏ j, φ i (v j)) • 1) ∈ M.naturalFamilies V := fun g n _ =>
  ⟨⟨(∑ i, a i g • (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap fun _ => φ i).smulRight 1,
    fun v => by simp⟩, fun σ v => by
      simp only [map_smul, map_one, Function.comp_apply]
      exact congrArg (· • _) (Finset.sum_congr rfl fun i _ => congrArg _
        (Equiv.prod_comp σ fun j => φ i (v j)).symm)⟩

/-- **The translate by `tz`** of a sum of products of functionals. -/
theorem isTranslation_functionals (hM : M.IsDeligneMumford) (φ : ι → V →ₗ[ℂ] ℂ) (a : ι → ℕ → ℂ)
    (t : V) (ht : ∀ i, φ i t ≠ 1) : M.IsTranslation (fun k => if k = 1 then t else 0)
      (fun g _ v => (∑ i, a i g * ∏ j, φ i (v j)) • 1)
      (fun g n v => (∑ i, a i g * ((1 - φ i t) ^ (2 * g + n - 2))⁻¹ * ∏ j, φ i (v j)) • 1) := by
  refine isTranslation_iff_isRationalSum.2 ⟨hM, by simp, functionals_mem_naturalFamilies φ a,
    fun g n h v => ⟨_, isPushforward_translationTerm_functionals hM φ a t h v, ?_⟩⟩
  have h1 := isRationalSum_finsetSum univ fun i _ => isRationalSum_choose (2 * g + n - 3) (ht i)
    ((a i g * ∏ j, φ i (v j)) • (1 : ComplexCohomology (M.space g n)))
  convert h1 using 1
  · funext m
    have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
    simp only [smul_smul, ← Finset.sum_smul, prod_range_eq_choose h, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  · simp only [smul_smul, ← Finset.sum_smul, show 2 * g + n - 3 + 1 = 2 * g + n - 2 by omega]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- **There is a translate by `tz`** of a sum of products of independent functionals exactly when
none of them has the value `1` at `t`. -/
theorem exists_isTranslation_functionals_iff [DecidableEq ι] (hM : M.IsDeligneMumford)
    {φ : ι → V →ₗ[ℂ] ℂ} {e : ι → V} (he : ∀ i j, φ i (e j) = if i = j then 1 else 0)
    {a : ι → ℕ → ℂ} (ha : ∀ i, a i 0 ≠ 0) (t : V) :
    (∃ Θ', M.IsTranslation (fun k => if k = 1 then t else 0)
      (fun g _ v => (∑ i, a i g * ∏ j, φ i (v j)) • 1) Θ') ↔ ∀ i, φ i t ≠ 1 := by
  refine ⟨fun ⟨Θ', h⟩ i hi => ha i ?_, fun ht => ⟨_, isTranslation_functionals hM φ a t ht⟩⟩
  obtain ⟨β, hβ, hv⟩ := (isTranslation_iff_isRationalSum.1 h).2.2.2 0 3 (by norm_num) fun _ => e i
  have e1 : (fun m => (m.factorial : ℂ)⁻¹ • β m) = fun _ => a i 0 • 1 := funext fun m => by
    rw [IsPushforward.unique (fun _ => eq_zero_of_integral_mul hM (by norm_num)) (hβ m)
      (isPushforward_translationTerm_functionals hM φ a t (by norm_num) _ m),
      prod_range_eq_choose (by norm_num), Finset.sum_eq_single i]
    · have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
      simp [hi, he, smul_smul, hm]
    · intro j _ hj
      simp [he, hj]
    · simp
  rw [e1] at hv
  have h0 := congrArg (M.integral 0 3) hv.eq_zero_of_const
  rwa [map_smul, (integralFacts_of_isDeligneMumford hM).integral_one, map_zero, smul_eq_mul,
    mul_one] at h0

end

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (F : UnitalCohFT M V) {r : ℕ} (P : Module.Basis (Fin r) ℂ V)
  (hP : ∀ i j, F.mul (P i) (P j) = if i = j then P i else 0)

include hP

/-- The projectors are orthogonal. -/
theorem pairing_projector_eq_zero [PathConnectedSpace (M.space 0 3)] (i j : Fin r) (h : i ≠ j) :
    F.pairing (P i) (P j) = 0 := by
  rw [← F.pairing_mul_unit, hP, if_neg h, map_zero, LinearMap.zero_apply]

/-- The coordinates given by the projectors of the algebra of a theory. -/
def frameOfProjectors [PathConnectedSpace (M.space 0 3)] : Frame F where
  rank := r
  coord := P.equivFun
  theta i := F.pairing (P i) (P i)
  theta_ne_zero := apply_self_ne_zero P F.pairing_nondegenerate (pairing_projector_eq_zero F P hP)
  pairing_eq u w := by
    conv_lhs => rw [← P.sum_repr u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      apply_of_orthogonal P (pairing_projector_eq_zero F P hP) _ w, P.equivFun_apply, P.coord_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  threePoint_eq u w x := by
    have e : F.threePoint = ∑ i, F.pairing (P i) (P i) •
        (MultilinearMap.mkPiAlgebra ℂ (Fin 3) ℂ).compLinearMap fun _ => P.coord i := by
      refine Module.Basis.ext_multilinear (fun _ => P) fun c => ?_
      have h1 := F.pairing_mul_eq (P (c 0)) (P (c 1)) (P (c 2))
      rw [hP] at h1
      rw [show (fun i => P (c i)) = ![P (c 0), P (c 1), P (c 2)] from
        funext fun i => by fin_cases i <;> rfl, ← h1]
      simp only [_root_.sum_apply, smul_apply,
        MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_three,
        Matrix.cons_val, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul]
      rw [Finset.sum_eq_single (c 0) (fun i _ hi => by simp [hi.symm]) (by simp)]
      split_ifs with h
      · rw [apply_of_orthogonal P (pairing_projector_eq_zero F P hP), h]
        simp
      · simp [Finsupp.single_apply, Ne.symm h]
    simp [e, Fin.prod_univ_three, mul_assoc]
  coord_unit i := by
    have h0 := pairing_projector_eq_zero F P hP
    have h := F.pairing_mul_unit (P i) (P i)
    rw [hP, if_pos rfl, apply_of_orthogonal P h0] at h
    exact (mul_right_eq_self₀.1 h).resolve_right (apply_self_ne_zero P F.pairing_nondegenerate h0 i)

/-- The projectors have length different from zero. -/
theorem pairing_projector_self_ne_zero (i : Fin r) : F.pairing (P i) (P i) ≠ 0 :=
  have := (intersectionFacts_of_isDeligneMumford F.isDeligneMumford).pathConnectedSpace_zero_three
  (frameOfProjectors F P hP).theta_ne_zero i

/-- The classes of degree zero in the coordinates given by the projectors. -/
theorem degreeZero_omega_projectors {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V) :
    F.degreeZero.omega g n v =
      (∑ i, F.pairing (P i) (P i) ^ (1 - (g : ℤ)) * ∏ j, P.coord i (v j)) • 1 := by
  have H := intersectionFacts_of_isDeligneMumford F.isDeligneMumford
  have := H.pathConnectedSpace_zero_three
  exact H.hasTQFTValues (frameOfProjectors F P hP) g n h v

/-- **A linear translation scales the projectors.** -/
theorem isTranslation_projectors (F' : UnitalCohFT M V) (hF : F'.pairing = F.pairing)
    {ζ : Fin r → ℂ} (hζ : ∀ i, 1 + ζ i ≠ 0) (hP' : ∀ i j,
      F'.mul ((1 + ζ i) • P i) ((1 + ζ j) • P j) = if i = j then (1 + ζ i) • P i else 0) :
    M.IsTranslation (-fun k => if k = 1 then ∑ i, ζ i • P i else 0)
      (fun g n => ⇑(F.degreeZero.omega g n)) fun g n => ⇑(F'.degreeZero.omega g n) := by
  have ht : ∀ i, P.coord i (-∑ i, ζ i • P i) = -ζ i := fun i => by simp [Finsupp.single_apply]
  have h1 := isTranslation_functionals F.isDeligneMumford P.coord
    (fun i g => F.pairing (P i) (P i) ^ (1 - (g : ℤ))) (-∑ i, ζ i • P i) fun i h => hζ i (by
      rw [ht] at h
      linear_combination -h)
  let P' := P.isUnitSMul fun i => isUnit_iff_ne_zero.2 (hζ i)
  have hP'' : ∀ i, P' i = (1 + ζ i) • P i := P.isUnitSMul_apply _
  have e : (-fun k : ℕ => if k = 1 then ∑ i, ζ i • P i else 0) =
      fun k => if k = 1 then -∑ i, ζ i • P i else 0 := funext fun k => by
    rw [Pi.neg_apply]
    split_ifs <;> simp
  rw [e]
  refine isTranslation_congr (fun g n h => funext fun v =>
    (degreeZero_omega_projectors F P hP h v).symm) (fun g n h => funext fun v => ?_) h1
  rw [degreeZero_omega_projectors F' P' (fun i j => by simp only [hP'', hP']) h]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr : ∀ u, P'.coord i u = (1 + ζ i)⁻¹ * P.coord i u := fun u => by
    rw [eq_inv_mul_iff_mul_eq₀ (hζ i)]
    conv_rhs => rw [← P'.sum_repr u]
    simp [hP'', Finsupp.single_apply, mul_comm]
  have hw : ((1 + ζ i) * (1 + ζ i)) ^ (1 - (g : ℤ)) * (1 + ζ i)⁻¹ ^ n =
      ((1 + ζ i) ^ (2 * g + n - 2))⁻¹ := by
    rw [← sq, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, inv_zpow, ← zpow_neg,
      ← zpow_neg, ← zpow_add₀ (hζ i), Nat.cast_sub (by omega)]
    congr 1
    push_cast
    ring
  simp only [hF, hP'', map_smul, LinearMap.smul_apply, smul_eq_mul, ht, sub_neg_eq_add, hr,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hw,
    ← mul_assoc, mul_zpow]
  ring

/-- **A linear translation scales the projectors**: there is a theory with the scaled ones. -/
theorem exists_isTranslation_projectors {ζ : Fin r → ℂ} (hζ : ∀ i, 1 + ζ i ≠ 0) :
    ∃ F' : UnitalCohFT M V, F'.pairing = F.pairing ∧ (∀ i j,
      F'.mul ((1 + ζ i) • P i) ((1 + ζ j) • P j) = if i = j then (1 + ζ i) • P i else 0) ∧
      M.IsTranslation (-fun k => if k = 1 then ∑ i, ζ i • P i else 0)
        (fun g n => ⇑(F.degreeZero.omega g n)) fun g n => ⇑(F'.degreeZero.omega g n) := by
  have hM := F.isDeligneMumford
  have := (intersectionFacts_of_isDeligneMumford hM).pathConnectedSpace_zero_three
  let P' := P.isUnitSMul fun i => isUnit_iff_ne_zero.2 (hζ i)
  have hP'' : ∀ i, P' i = (1 + ζ i) • P i := P.isUnitSMul_apply _
  have h0 : ∀ i j, i ≠ j → F.pairing (P' i) (P' j) = 0 := fun i j h => by
    simp [hP'', pairing_projector_eq_zero F P hP i j h]
  let F' := projectorTheory hM F.pairing_isSymm F.pairing_nondegenerate P' h0
  have hmul : ∀ i j, F'.mul ((1 + ζ i) • P i) ((1 + ζ j) • P j) =
      if i = j then (1 + ζ i) • P i else 0 := fun i j => by
    rw [← hP'', ← hP'']
    exact projectorTheory_mul hM F.pairing_isSymm F.pairing_nondegenerate P' h0 i j
  exact ⟨F', rfl, hmul, isTranslation_projectors F P hP F' rfl hζ hmul⟩

/-- **There is a translate** exactly when no projector is scaled to zero. -/
theorem exists_isTranslation_degreeZero_iff {a : ℕ → V} (ha : a 0 = 0) :
    (∃ Θ', M.IsTranslation (-a) (fun g n => ⇑(F.degreeZero.omega g n)) Θ') ↔
      ∀ i, 1 + P.coord i (a 1) ≠ 0 := by
  let S : ℕ → V := fun k => if k = 1 then -a 1 else 0
  have e : -a = S + (-a - S) := (add_sub_cancel _ _).symm
  have hT : ∀ k < 2, (-a - S) k = 0 := fun k hk => by interval_cases k <;> simp [S, ha]
  have hω : ∀ g n, 2 < 2 * g + n → ⇑(F.degreeZero.omega g n) = fun v =>
      (∑ i, F.pairing (P i) (P i) ^ (1 - (g : ℤ)) * ∏ j, P.coord i (v j)) • 1 := fun g n h =>
    funext fun v => degreeZero_omega_projectors F P hP h v
  rw [e, exists_isTranslation_add_iff hT]
  have hiff := exists_isTranslation_functionals_iff F.isDeligneMumford (φ := P.coord) (e := P)
    (fun i j => by simp [Finsupp.single_apply, eq_comm])
    (a := fun i g => F.pairing (P i) (P i) ^ (1 - (g : ℤ)))
    (fun i => by simpa using pairing_projector_self_ne_zero F P hP i) (-a 1)
  refine (exists_congr fun Θ' => ⟨?_, ?_⟩).trans (hiff.trans (forall_congr' fun i => ?_))
  · exact isTranslation_congr hω fun _ _ _ => rfl
  · exact isTranslation_congr (fun g n h => (hω g n h).symm) fun _ _ _ => rfl
  · rw [map_neg, Ne, Ne, neg_eq_iff_add_eq_zero, add_comm]

end FurtherNotions.GiventalAction
