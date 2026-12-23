/-
Stabilisers of points at infinity that are not parabolic fixed points.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.CuspBalls
import Canon.Lemmas.Hyperbolic.FiniteOrder
import Canon.Lemmas.Kleinian.GeometricallyFinite.BoundedParabolic
import Canon.Lemmas.Kleinian.Gluing.LoxodromicAxis
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Stabilisers of points at infinity

The group of an oriented hyperbolic manifold acts on the points at infinity. The stabiliser of a
point that is not a parabolic fixed point is cyclic: two elements of it commute, their commutator
being otherwise parabolic, and an element other than the identity is loxodromic.

## Main results

* `Hyperbolic.CompleteStructure.infinityAction`: the action on the points at infinity.
* `Hyperbolic.CompleteStructure.isCyclic_stabilizer`.
-/

noncomputable section

open Matrix Hyperbolic.UpperHalfSpace
open scoped MatrixGroups OnePoint

namespace Hyperbolic.CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The action of the group on the points at infinity. -/
@[reducible]
def infinityAction (hΓ : S.IsOriented) : MulAction S.Γ (OnePoint ℂ) where
  smul γ p := moebiusAtInfinity ((lift hΓ).toFun γ) p
  one_smul p := (SiteCells.moebiusAtInfinity_eq_of_moebius_eq (A' := 1)
    (by rw [moebius_lift, map_one]; rfl) p).trans (moebiusAtInfinity_one _)
  mul_smul γ δ p := (SiteCells.moebiusAtInfinity_eq_of_moebius_eq
    (A' := (lift hΓ).toFun γ * (lift hΓ).toFun δ)
    (by rw [map_mul, moebius_lift, moebius_lift, moebius_lift]; rfl) p).trans
      (moebiusAtInfinity_mul _ _ _)

/-- Two elements that fix a point at infinity that is not a parabolic fixed point commute. -/
theorem mul_comm_of_fixed {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {x : OnePoint ℂ}
    (hx : ¬ IsParabolicFixedPoint Γ x) {A B : SL(2, ℂ)} (hA : moebius A ∈ Γ) (hB : moebius B ∈ Γ)
    (hAx : moebiusAtInfinity A x = x) (hBx : moebiusAtInfinity B x = x) :
    A * B = B * A := by
  obtain ⟨G, hG⟩ := exists_moebiusAtInfinity_infty_eq x
  have hlow : ∀ D : SL(2, ℂ), moebiusAtInfinity D x = x → (G⁻¹ * D * G) 1 0 = 0 := fun D h => by
    rw [← Kleinian.moebiusAtInfinity_infty_iff, moebiusAtInfinity_mul, moebiusAtInfinity_mul, hG, h,
      ← hG, moebiusAtInfinity_inv_apply]
  have hinv : moebiusAtInfinity (B * A)⁻¹ x = x := by
    conv_lhs => rw [← hBx, ← hAx, ← moebiusAtInfinity_mul B A]
    exact moebiusAtInfinity_inv_apply _ _
  have hCx : moebiusAtInfinity (A * B * (B * A)⁻¹) x = x := by
    rw [moebiusAtInfinity_mul, hinv, moebiusAtInfinity_mul, hBx, hAx]
  set M := G⁻¹ * A * G with hM
  set N := G⁻¹ * B * G with hN
  have hM0 : M 1 0 = 0 := hlow A hAx
  have hN0 : N 1 0 = 0 := hlow B hBx
  have hD : G⁻¹ * (A * B * (B * A)⁻¹) * G = M * N * (N * M)⁻¹ := by
    rw [hM, hN]
    group
  have hD0 := hlow _ hCx
  rw [hD] at hD0
  have hno : ¬ ((M * N * (N * M)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic := by
    rw [← hD, Kleinian.isParabolic_conj_iff']
    intro h
    refine hx ⟨_, ?_, h, hCx⟩
    simp only [map_mul, map_inv]
    exact Γ.mul_mem (Γ.mul_mem hA hB) (Γ.inv_mem (Γ.mul_mem hB hA))
  rw [isParabolic_iff_of_upperTriangular hD0] at hno
  have hdM := M.2
  have hdN := N.2
  rw [Matrix.det_fin_two] at hdM hdN
  have h3 : ∀ i j, ((M * N * (N * M)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) i j =
      (M.val * N.val * (N.val * M.val).adjugate) i j := fun _ _ => rfl
  rw [h3, h3, h3] at hno
  simp only [adjugate_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one, hM0, hN0, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at hno hdM hdN
  have hMN : M.val 0 0 * N.val 0 1 + M.val 0 1 * N.val 1 1 =
      N.val 0 0 * M.val 0 1 + N.val 0 1 * M.val 1 1 := by
    have h4 := not_not.1 fun h => hno ⟨by ring, h⟩
    have h5 : M.val 0 0 * N.val 0 0 ≠ 0 :=
      mul_ne_zero (fun h => by simp [h] at hdM) fun h => by simp [h] at hdN
    refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : M.val 0 0 * N.val 0 0 * _ = 0)).resolve_left h5)
    linear_combination h4
  have hcomm : M * N = N * M := by
    refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
    show (M.val * N.val) i j = (N.val * M.val) i j
    fin_cases i <;> fin_cases j <;>
      simp [mul_apply, Fin.sum_univ_two, hM0, hN0, hMN, mul_comm]
  have hG' : ∀ D : SL(2, ℂ), D = G * (G⁻¹ * D * G) * G⁻¹ := fun D => by group
  rw [hG' (A * B), hG' (B * A), show G⁻¹ * (A * B) * G = M * N by rw [hM, hN]; group, hcomm,
    show G⁻¹ * (B * A) * G = N * M by rw [hM, hN]; group]

/-- An element that fixes a point at infinity that is not a parabolic fixed point is loxodromic or
the identity. -/
theorem isLoxodromic_of_fixed {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hfree : ∀ γ ∈ Γ, ∀ p : UpperHalfSpace, γ p = p → γ = 1) {x : OnePoint ℂ}
    (hx : ¬ IsParabolicFixedPoint Γ x) {A : SL(2, ℂ)} (hA : moebius A ∈ Γ)
    (hAx : moebiusAtInfinity A x = x) (hA1 : moebius A ≠ 1) :
    Kleinian.Gluing.IsLoxodromic (moebius A) := by
  refine ⟨A, rfl, fun h => ?_⟩
  obtain ⟨him, hre⟩ := (Kleinian.Gluing.sq_mem_iff _).1 h
  rcases hre.lt_or_eq with hlt | heq
  · rw [Matrix.trace_fin_two] at him hlt
    obtain ⟨p, hp⟩ := (exists_smul_eq_self_iff A).2 (Or.inr (Or.inr ⟨him, hlt⟩))
    exact hA1 (hfree _ hA p hp)
  · refine hx ⟨A, hA, ⟨?_, ?_⟩, hAx⟩
    · rintro ⟨c, hc⟩
      have hdet := A.2
      rw [← hc, scalar_apply, det_diagonal, Fin.prod_univ_two] at hdet
      refine hA1 ((moebius_eq_one_iff A).2 ((mul_self_eq_one_iff.1 hdet).imp (fun h1 => ?_)
        fun h1 => ?_)) <;> refine Subtype.ext (hc.symm.trans ?_)
      · rw [h1, map_one]
        rfl
      · rw [h1, map_neg, map_one]
        rfl
    · have htr : A.val.trace ^ 2 = 4 := by
        have h1 : A.val.trace = (A.val.trace.re : ℂ) := Complex.ext rfl him
        rw [h1, ← Complex.ofReal_pow, ← sq_abs, heq]
        norm_num
      rw [Matrix.discr_fin_two, A.2, htr]
      norm_num

/-- **The stabiliser of a point at infinity that is not a parabolic fixed point is cyclic.** -/
theorem isCyclic_stabilizer (hΓ : S.IsOriented) {x : OnePoint ℂ}
    (hx : ¬ IsParabolicFixedPoint S.Γ x) :
    letI := infinityAction hΓ
    IsCyclic (MulAction.stabilizer S.Γ x) := by
  let _ := infinityAction hΓ
  by_cases hex : ∀ γ ∈ MulAction.stabilizer S.Γ x, γ = 1
  · rw [(Subgroup.eq_bot_iff_forall _).2 hex]
    infer_instance
  push Not at hex
  obtain ⟨γ, hγ, hγ1⟩ := hex
  have hlox := isLoxodromic_of_fixed S.free hx (moebius_lift_mem hΓ γ) hγ (by
    rw [moebius_lift]
    exact fun h => hγ1 (Subtype.ext h))
  obtain ⟨s, hs, -, -, hgen⟩ := hlox.exists_generator_commute
    ((discreteTopology_comap_moebius_iff hΓ).2 S.properlyDiscontinuous)
    (fun g hg => ⟨hΓ hg, eq_one_of_isOfFinOrder_of_forall_fixed_eq_one hΓ S.free hg⟩)
    (moebius_lift_mem hΓ γ)
  refine Subgroup.isCyclic_of_le (H' := Subgroup.zpowers (⟨s, hs⟩ : S.Γ)) fun δ hδ => ?_
  obtain ⟨n, hn⟩ := hgen δ δ.2 (by
    rw [← moebius_lift hΓ δ]
    show _ * _ = _ * _
    rw [← map_mul, ← map_mul, mul_comm_of_fixed hx (moebius_lift_mem hΓ δ) (moebius_lift_mem hΓ γ)
      hδ hγ])
  exact ⟨n, Subtype.ext hn.symm⟩

end Hyperbolic.CompleteStructure
