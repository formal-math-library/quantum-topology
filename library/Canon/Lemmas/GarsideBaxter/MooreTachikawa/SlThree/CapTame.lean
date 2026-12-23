/-
The cap for `SL₃` is tame.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Tame
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CapMoment
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Scaling
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Tameness of the cap

A tangent vector that kills the moment map kills the parameters, which are polynomials in it, so
it is an infinitesimal translation by some `Y` that commutes with the value of the moment map.
The curve `c (1 + s Y)`, `c ^ 3 det (1 + s Y) = 1`, has this tangent and lies inside the fibre.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.IsCapCoordinates.isTame`: the cap is tame.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup Matrix
open SlThree (Lie mat mat_injective mat_lie)
open HopfAlgebra.SpecialLinearFunctions (entry generic)

namespace GarsideBaxter.MooreTachikawa.SlThree

variable {Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 3}
  {ε : Z.carrier ≃ₐ[ℂ] CapFunctions}

/-- The entries of the group and the parameters generate the functions on the cap. -/
theorem adjoin_capGenerators : Algebra.adjoin ℂ
    ((Set.range fun p : Fin 3 × Fin 3 ↦ groupMatrix ε p.1 p.2) ∪
      Set.range fun m ↦ ε.symm (MvPolynomial.X m)) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun z ↦ ?_
  rw [← ε.symm_apply_apply z]
  induction ε z using MvPolynomial.induction_on with
  | C f =>
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective f
    refine Algebra.adjoin_mono Set.subset_union_left ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨q, DFunLike.congr_fun (MvPolynomial.algHom_ext
      (f := MvPolynomial.aeval fun p : Fin 3 × Fin 3 ↦ groupMatrix ε p.1 p.2)
      (g := (baseMap ε).comp (SpecialLinearFunctions.mk ℂ 3))
      fun p ↦ (MvPolynomial.aeval_X _ p).trans rfl) q⟩
  | add u v hu hv => rw [map_add]; exact add_mem hu hv
  | mul_X u m hu =>
    rw [map_mul]
    exact mul_mem hu (Algebra.subset_adjoin (.inr ⟨m, rfl⟩))

variable (hZ : IsCapCoordinates Z ε) {K : Type} [Field K] [Algebra ℂ K]
include hZ

/-- A tangent vector that fixes the parameters is an infinitesimal translation. -/
theorem IsCapCoordinates.exists_sum_comoment {φ : Z.carrier →ₐ[ℂ] K} {δ : Z.carrier →ₗ[ℂ] K}
    (hδ : IsTangentAt φ δ) (hp : ∀ m, δ (ε.symm (MvPolynomial.X m)) = 0) :
    ∃ c : Fin 3 → Fin 3 → K, δ = ∑ a, ∑ b, c a b •
      (φ.toLinearMap ∘ₗ Z.poisson.bracket ((Z.action ()).comoment (dualVector a b))) := by
  let P : Matrix (Fin 3) (Fin 3) K := φ.mapMatrix (groupMatrix ε)
  let Y : Matrix (Fin 3) (Fin 3) K := (groupMatrix ε).map δ * P.adjugate
  have hone : δ 1 = 0 := hδ.map_one_eq_zero
  have htr : Y.trace = 0 := by
    have h := congrArg δ (det_groupMatrix ε)
    rw [hone, Matrix.det_fin_three] at h
    simp only [map_add, map_sub, hδ _ _, map_mul] at h
    simp [Y, P, Matrix.adjugate_fin_three, Matrix.trace_fin_three, Matrix.mul_apply,
      Fin.sum_univ_three]
    linear_combination h
  have hY : Y * P = (groupMatrix ε).map δ := by
    rw [Matrix.mul_assoc, Matrix.adjugate_mul, ← AlgHom.map_det, det_groupMatrix, map_one,
      one_smul, Matrix.mul_one]
  refine ⟨fun a b ↦ -Y b a, hδ.eq_of_adjoin (fun x y ↦ ?_)
    (adjoin_capGenerators (ε := ε)) ?_⟩
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, Z.poisson.leibniz, map_add, map_mul, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨m, rfl⟩)
  · refine (congrFun (congrFun hY i) j).symm.trans ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, hZ.bracket_dualVector, map_neg, map_sub, apply_ite φ, map_zero,
      smul_eq_mul, neg_mul_neg, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_smul]
    rw [← Finset.sum_mul, show ∑ a, Y a a = 0 from htr, zero_mul, sub_zero, Matrix.mul_apply]
    rfl
  · simp [hp, hZ.bracket_comoment_param]

/-- **The cap is tame.** -/
theorem IsCapCoordinates.isTame : IsTame Z := by
  intro χ v hv hcom f hf
  let a := Z.action ()
  let Φ : Matrix (Fin 3) (Fin 3) ℂ := χ.mapMatrix (capMomentMatrix Z)
  have hvΦ : ∀ i j, v (capMomentMatrix Z i j) = 0 := fun i j ↦ hcom () _
  have hsq : v (capMomentMatrix Z * capMomentMatrix Z).trace = 0 := by
    simp [Matrix.trace, Matrix.mul_apply, hv _ _, hvΦ]
  have hcube : v (capMomentMatrix Z * capMomentMatrix Z * capMomentMatrix Z).trace = 0 := by
    simp [Matrix.trace, Matrix.mul_apply, Finset.sum_mul, hv _ _, hvΦ]
  rw [hZ.trace_sq, map_smul, smul_eq_zero] at hsq
  rw [hZ.trace_cube, map_smul, smul_eq_zero] at hcube
  obtain ⟨c, hc⟩ := hZ.exists_sum_comoment (K := ℂ) hv fun m ↦ by
    fin_cases m
    · exact hsq.resolve_left (by norm_num)
    · exact hcube.resolve_left (by norm_num)
  let ξ : Lie := ∑ a, ∑ b, c a b • dualVector a b
  have hvξ : ∀ z, v z = χ (Z.poisson.bracket (a.comoment ξ) z) := fun z ↦ by
    rw [hc]
    simp [ξ, a]
  have hval : ∀ ζ, χ (a.comoment ζ) = (Φ * mat ζ).trace := fun ζ ↦ by
    conv_lhs => rw [eq_sum_dualVector ζ]
    simp only [map_sum, map_smul]
    simp [Φ, a, capMomentMatrix, Matrix.trace, Matrix.mul_apply, mul_comm]
  let Y := mat ξ
  have hcomm : Φ * Y = Y * Φ := by
    refine sub_eq_zero.1 (Matrix.ext fun i j ↦ ?_)
    have h := (hvξ _).symm.trans (hcom () (dualVector i j))
    rw [← a.comoment_lie, hval, mat_lie, Matrix.mul_sub, Matrix.trace_sub,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle Φ (mat _) (mat ξ),
      ← Matrix.trace_sub, ← Matrix.sub_mul, trace_mul_dualVector, Matrix.trace_sub,
      Matrix.trace_mul_comm, sub_self, mul_zero, sub_zero] at h
    exact h
  -- the function on the group through which the orbit map factors
  let q : Z.carrier → (specialLinear 3).functions := fun z ↦
    TensorProduct.lid ℂ _ (χ.toLinearMap.rTensor _ (a.coaction.coact z))
  have hq : ∀ (θ : (specialLinear 3).functions →ₗ[ℂ] ℂ) z,
      θ (q z) = χ (a.coaction.formAction θ z) := fun θ z ↦ by
    simp only [q, RightComodule.formAction_apply]
    induction a.coaction.coact z using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' => simp only [map_add, hw, hw']
    | tmul x y => simp [mul_comm]
  rw [hvξ, a.bracket_comoment, ← hq]
  let ξ' : PointDerivation ℂ (SpecialLinearFunctions ℂ 3) := ξ
  obtain ⟨Q, hQ⟩ : ∃ Q, SpecialLinearFunctions.mk ℂ 3 Q = q f :=
    Ideal.Quotient.mkₐ_surjective ℂ _ (q f)
  rw [← hQ]
  let x : Fin 3 × Fin 3 → ℂ := fun u ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ) u.1 u.2
  let y : Fin 3 × Fin 3 → ℂ := fun u ↦ Y u.1 u.2
  let d : Polynomial ℂ := (1 + (Polynomial.X : Polynomial ℂ) • Y.map Polynomial.C).det
  have hd : ∀ s, d.eval s = (1 + s • Y).det := fun s ↦ by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
    by_cases hij : i = j <;> simp [hij] <;> ring
  let line : MvPolynomial (Fin 3 × Fin 3) ℂ →ₐ[ℂ] Polynomial ℂ := MvPolynomial.aeval fun u ↦
    Polynomial.C (x u) + Polynomial.C (y u) * Polynomial.X
  let L : MvPolynomial (Fin 3 × Fin 3) ℂ →ₗ[ℂ] ℂ :=
    (Polynomial.aeval (0 : ℂ)).toLinearMap ∘ₗ Polynomial.derivative ∘ₗ line.toLinearMap
  let L' : MvPolynomial (Fin 3 × Fin 3) ℂ →ₗ[ℂ] ℂ :=
    PointDerivation.toForm ℂ (SpecialLinearFunctions ℂ 3) ξ' ∘ₗ
      (SpecialLinearFunctions.mk ℂ 3).toLinearMap
  have hx : MvPolynomial.aeval x = (SpecialLinearFunctions.counitAlg ℂ 3).comp
      (SpecialLinearFunctions.mk ℂ 3) := MvPolynomial.algHom_ext fun u ↦ by
    rw [MvPolynomial.aeval_X]
    exact (SpecialLinearFunctions.counitAlg_entry ℂ 3 u.1 u.2).symm
  have hline : ∀ p, (line p).eval 0 = MvPolynomial.aeval x p := fun p ↦
    (DFunLike.congr_fun (MvPolynomial.comp_aeval (R := ℂ) _ (Polynomial.aeval (0 : ℂ))) p).trans
      (by simp)
  have hL : L' = L := by
    refine IsTangentAt.eq_of_adjoin (φ := MvPolynomial.aeval x) (fun p p' ↦ ?_) (fun p p' ↦ ?_)
      MvPolynomial.adjoin_range_X ?_
    · simp only [L', hx, LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
        map_mul, PointDerivation.toForm_mul]
      rfl
    · simp [L, hline, Polynomial.derivative_mul]
      ring
    · rintro _ ⟨u, rfl⟩
      refine Eq.trans (rfl : _ = Y u.1 u.2) ?_
      simp [L, line, y]
  refine (DFunLike.congr_fun hL Q).trans ?_
  change Polynomial.aeval (0 : ℂ) (line Q).derivative = 0
  rw [Polynomial.coe_aeval_eq_eval]
  refine derivative_eval_line_eq_zero (d := d) (by simp [hd]) ?_ fun t s hts ↦ ?_
  · rw [Matrix.derivative_det_one_add_X_smul]
    exact SpecialLinearFunctions.trace_tangentMatrix ξ'
  let N : Matrix (Fin 3) (Fin 3) ℂ := t • (1 + s • Y)
  have hN : N.det = 1 := by rw [Matrix.det_smul, Fintype.card_fin, ← hd, hts]
  let g : (specialLinear 3).Point := SpecialLinearFunctions.lift N hN
  have hg : AlgHom.mapMatrix (g : SpecialLinearFunctions ℂ 3 →ₐ[ℂ] ℂ) (generic ℂ 3) = N :=
    Matrix.ext fun i j ↦ SpecialLinearFunctions.lift_entry N hN i j
  have hev : MvPolynomial.eval (t • (x + s • y)) Q = g (SpecialLinearFunctions.mk ℂ 3 Q) := by
    refine DFunLike.congr_fun (MvPolynomial.algHom_ext (f := MvPolynomial.aeval (t • (x + s • y)))
      (g := g.comp (SpecialLinearFunctions.mk ℂ 3)) fun u ↦ ?_) Q
    rw [MvPolynomial.aeval_X]
    refine Eq.trans ?_ (SpecialLinearFunctions.lift_entry N hN u.1 u.2).symm
    simp [N, x, y, mul_add]
  rw [hev, hQ]
  refine (hq g.toLinearMap f).trans ?_
  refine (congrArg χ (a.act_apply (g : (specialLinear 3).Point) f)).symm.trans ?_
  refine hf (χ.comp (a.act g)) fun _ ζ ↦ ?_
  have hNΦ : Φ * N = N * Φ := by
    simp [N, Matrix.mul_add, Matrix.add_mul, hcomm]
  rw [AlgHom.comp_apply, a.act_comoment_adjoint, hval, hval,
    show mat (PointDerivation.adjoint g ζ) = _ from
      (SpecialLinearFunctions.tangentMatrix_adjoint_point g ζ).trans
        (congrArg (fun M ↦ M * mat ζ * M.adjugate) hg),
    ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [← Matrix.mul_assoc Φ N, hNΦ, Matrix.mul_assoc N, ← Matrix.mul_assoc N.adjugate,
    Matrix.adjugate_mul, hN, one_smul, Matrix.one_mul]

end GarsideBaxter.MooreTachikawa.SlThree
