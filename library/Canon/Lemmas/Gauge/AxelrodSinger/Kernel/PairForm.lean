/-
The two-form on pairs of points of an operator between coefficients of forms.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.FrameConnection
import Canon.Manifold.SolidAngle
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-!
# The two-form of an operator on coefficients

An operator `A` from the coefficients of forms at one point to those at another is, read in
oriented orthonormal coordinates `(a, b)` on the two tangent spaces, a two-form on their product:
on `(a, b)`, `(a', b')` the top coefficient of
`b ∧ b' ∧ A 1 + b ∧ A a' - b' ∧ A a + A (a ∧ a')`.  The two-form of Clifford multiplication by
`w` is the volume of `w` and the differences of the coordinates, and composing with the
derivation of a skew map turns the second coordinates by it.

## Main definitions

* `FormCoeff.vecWedge a`: the product with the covector of the vector `a`.
* `FormCoeff.pairForm A`: the two-form.

## Main results

* `FormCoeff.pairForm_vecClifford`: the two-form of Clifford multiplication.
* `FormCoeff.pairForm_derivation_comp`: composing with a derivation.

This file contains lemmas and auxiliary definitions only.
-/

open Module
open scoped RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace FormCoeff

/-- The product with the covector of a vector. -/
def vecWedge : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Coeff 3 →L[ℝ] Coeff 3) :=
  ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (wedge i)

/-- Clifford multiplication by a vector. -/
def vecClifford : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Coeff 3 →L[ℝ] Coeff 3) :=
  ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (clifford i)

/-- The form one of degree zero. -/
def oneCoeff : Coeff 3 := EuclideanSpace.single ∅ 1

/-- The top coefficient. -/
def topCoeff : Coeff 3 →L[ℝ] ℝ := EuclideanSpace.proj Finset.univ

theorem vecWedge_apply (a : EuclideanSpace ℝ (Fin 3)) (u : Coeff 3) :
    vecWedge a u = ∑ i, a i • wedge i u := by
  simp [vecWedge]

theorem vecClifford_apply (a : EuclideanSpace ℝ (Fin 3)) (u : Coeff 3) :
    vecClifford a u = ∑ i, a i • clifford i u := by
  simp [vecClifford]

/-- Half of the antisymmetrisation gives the two-form of an operator. -/
def pairHalf (A : Coeff 3 →L[ℝ] Coeff 3) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u u' =>
    (1 / 2 : ℝ) * topCoeff (vecWedge u.2 (vecWedge u'.2 (A oneCoeff))) +
      topCoeff (vecWedge u.2 (A (vecWedge u'.1 oneCoeff))) +
      (1 / 2 : ℝ) * topCoeff (A (vecWedge u.1 (vecWedge u'.1 oneCoeff))))
    (fun u v w => by simp only [Prod.fst_add, Prod.snd_add, map_add,
      _root_.add_apply]; ring)
    (fun c u w => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul,
      _root_.smul_apply, smul_eq_mul]; ring)
    (fun u v w => by simp only [Prod.fst_add, Prod.snd_add, map_add,
      _root_.add_apply]; ring)
    (fun c u w => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul,
      _root_.smul_apply, smul_eq_mul]; ring)

/-- The two-form of an operator, as a linear map. -/
def pairFormLin : (Coeff 3 →L[ℝ] Coeff 3) →ₗ[ℝ]
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ where
  toFun A := ContinuousAlternatingMap.alternatizeUncurryFin
    (LinearMap.toContinuousLinearMap
      ((ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) :
          (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ≃ₗᵢ[ℝ]
            (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 1]→L[ℝ]
              ℝ).toLinearEquiv.toLinearMap ∘ₗ
        (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
          (E := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (F' := ℝ)).toLinearMap ∘ₗ
        pairHalf A))
  map_add' A A' := by
    ext v
    simp [pairHalf, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
    ring
  map_smul' c A := by
    ext v
    simp [pairHalf, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
    ring

/-- **The two-form of an operator.** -/
def pairForm : (Coeff 3 →L[ℝ] Coeff 3) →L[ℝ]
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap pairFormLin

/-- Two wedges anticommute. -/
theorem vecWedge_vecWedge (a b : EuclideanSpace ℝ (Fin 3)) (u : Coeff 3) :
    vecWedge a (vecWedge b u) = -vecWedge b (vecWedge a u) := by
  simp only [vecWedge_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [eq_neg_of_add_eq_zero_left (wedge_wedge_add j i u), smul_neg, neg_neg, mul_comm]

/-- The two-form on two pairs of vectors. -/
theorem pairForm_apply (A : Coeff 3 →L[ℝ] Coeff 3)
    (u u' : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    pairForm A ![u, u'] = topCoeff (vecWedge u.2 (vecWedge u'.2 (A oneCoeff))) +
      topCoeff (vecWedge u.2 (A (vecWedge u'.1 oneCoeff))) -
      topCoeff (vecWedge u'.2 (A (vecWedge u.1 oneCoeff))) +
      topCoeff (A (vecWedge u.1 (vecWedge u'.1 oneCoeff))) := by
  show ContinuousAlternatingMap.alternatizeUncurryFin _ ![u, u'] = _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have hr : Fin.removeNth 1 ![u, u'] 0 = u := rfl
  simp [pairHalf, hr, vecWedge_vecWedge u'.2 u.2, vecWedge_vecWedge u'.1 u.1, map_neg]
  ring

/-- The derivation of a skew map past the wedge of a vector. -/
theorem derivation_vecWedge {O : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hO : ∀ i j, O (EuclideanSpace.single i 1) j = -O (EuclideanSpace.single j 1) i)
    (a : EuclideanSpace ℝ (Fin 3)) (u : Coeff 3) :
    derivation O (vecWedge a u) = vecWedge a (derivation O u) - vecWedge (O a) u := by
  have h : ∀ k, O a k = -∑ i, a i * O (stdBasis 3 k) i := fun k => by
    conv_lhs => rw [← (stdBasis 3).sum_repr a]
    simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hO i k]
  simp only [vecWedge_apply, map_sum, map_smul, derivation_wedge, smul_add, Finset.smul_sum,
    Finset.sum_add_distrib, h, neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add, Finset.sum_smul,
    smul_smul]
  congr 1
  exact Finset.sum_comm

/-- The derivation of a skew map has no top coefficient. -/
theorem topCoeff_derivation {O : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hO : ∀ i j, O (EuclideanSpace.single i 1) j = -O (EuclideanSpace.single j 1) i)
    (u : Coeff 3) : topCoeff (derivation O u) = 0 := by
  have hd : ∀ k, O (stdBasis 3 k) k = 0 := fun k => by
    have := hO k k
    simp only [EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis]
    linarith
  have hz : ∀ k l, k ≠ l → wedge k (contraction l u) (Finset.univ : Finset (Fin 3)) = 0 := by
    intro k l hkl
    rw [wedge_apply, if_pos (Finset.mem_univ _), contraction_apply,
      if_pos (Finset.mem_erase.2 ⟨Ne.symm hkl, Finset.mem_univ _⟩), mul_zero]
  simp only [derivation_apply, map_sum, map_smul]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
  rcases eq_or_ne k l with rfl | hkl
  · rw [hd, zero_smul]
  · rw [show topCoeff (wedge k (contraction l u)) = 0 from hz k l hkl, smul_zero]

/-- **Composing with the derivation of a skew map turns the second coordinates.** -/
theorem pairForm_derivation_comp {O : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hO : ∀ i j, O (EuclideanSpace.single i 1) j = -O (EuclideanSpace.single j 1) i)
    (A : Coeff 3 →L[ℝ] Coeff 3) (u u' : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    pairForm ((derivation O).comp A) ![u, u'] =
      topCoeff (vecWedge (O u.2) (vecWedge u'.2 (A oneCoeff))) +
        topCoeff (vecWedge u.2 (vecWedge (O u'.2) (A oneCoeff))) +
        topCoeff (vecWedge (O u.2) (A (vecWedge u'.1 oneCoeff))) -
        topCoeff (vecWedge (O u'.2) (A (vecWedge u.1 oneCoeff))) := by
  have hswap : ∀ a X, vecWedge a (derivation O X) =
      derivation O (vecWedge a X) + vecWedge (O a) X := fun a X => by
    rw [derivation_vecWedge hO, sub_add_cancel]
  simp only [pairForm_apply, ContinuousLinearMap.comp_apply, hswap, map_add,
    topCoeff_derivation hO]
  ring

/-- The volume form in coordinates. -/
theorem spaceVolume_eq_coord (a b c : EuclideanSpace ℝ (Fin 3)) :
    Manifold.spaceVolume ![a, b, c] = a 0 * (b 1 * c 2 - b 2 * c 1) -
      a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0) := by
  have h : Manifold.spaceVolume ![a, b, c] =
      Matrix.det (Matrix.of fun i j => (![a, b, c] j) i) := by
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) := ⟨finrank_euclideanSpace_fin⟩
    show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm ![a, b, c] = _
    rw [Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 3) ℝ) rfl, Basis.det_apply]
    congr 1
  rw [h, Matrix.det_fin_three]
  simp
  ring

/-- The top coefficient of three covectors is their determinant. -/
theorem topCoeff_vecWedge_three (a b c : EuclideanSpace ℝ (Fin 3)) :
    topCoeff (vecWedge a (vecWedge b (vecWedge c oneCoeff))) =
      Manifold.spaceVolume ![a, b, c] := by
  rw [spaceVolume_eq_coord]
  simp [topCoeff, vecWedge_apply, Fin.sum_univ_three, wedge_apply, oneCoeff, posSign_eq,
    Finset.filter_erase]
  simp (decide := true) [show ({x : Fin 3 | x = 0} : Finset (Fin 3)).card = 1 by decide,
    show ({x : Fin 3 | x < 2} : Finset (Fin 3)).card = 2 by decide]
  ring

/-- **The two-form of Clifford multiplication by `w`.** -/
theorem pairForm_vecClifford (w : EuclideanSpace ℝ (Fin 3))
    (u u' : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    pairForm (vecClifford w) ![u, u'] =
      Manifold.spaceVolume ![w, u.2 - u.1, u'.2 - u'.1] := by
  have hc : ∀ l, contraction l oneCoeff = 0 := fun l => by
    ext S
    simp [oneCoeff, contraction_apply]
  have hcw : ∀ (l i : Fin 3), contraction l (wedge i oneCoeff) =
      if l = i then oneCoeff else 0 := fun l i => by
    have := wedge_contraction_add i l oneCoeff
    simp only [hc, map_zero, zero_add, eq_comm (a := i)] at this
    exact this
  have hcl : ∀ X, vecClifford w X = vecWedge w X - ∑ l, w l • contraction l X := fun X => by
    simp [vecClifford_apply, vecWedge_apply, clifford, smul_sub, Finset.sum_sub_distrib]
  have h1 : vecClifford w oneCoeff = vecWedge w oneCoeff := by simp [hcl, hc]
  have h2 : ∀ a, vecClifford w (vecWedge a oneCoeff) =
      vecWedge w (vecWedge a oneCoeff) - (∑ l, w l * a l) • oneCoeff := fun a => by
    rw [hcl]
    congr 1
    simp only [vecWedge_apply, map_sum, map_smul, hcw, smul_ite, smul_zero, Finset.smul_sum,
      Finset.sum_smul, smul_smul]
    exact Finset.sum_congr rfl fun l _ => by
      simp [Finset.sum_ite_eq]
  have htop : ∀ a b : EuclideanSpace ℝ (Fin 3), topCoeff (vecWedge a (vecWedge b oneCoeff)) = 0 ∧
      topCoeff (vecWedge a oneCoeff) = 0 := fun a b => by
    simp [topCoeff, vecWedge_apply, Fin.sum_univ_three, wedge_apply, oneCoeff, Finset.ext_iff,
      Fin.forall_fin_succ]
  have hlin : ∀ a X, topCoeff (vecClifford w (vecWedge a X)) =
      topCoeff (vecWedge w (vecWedge a X)) := fun a X => by
    rw [hcl, map_sub, sub_eq_self]
    simp [map_sum, topCoeff, contraction_apply]
  rw [pairForm_apply, h1, h2, h2, hlin, map_sub, map_sub, map_sub, map_sub, map_smul, map_smul,
    map_smul, map_smul, (htop u.2 u'.2).2, (htop u'.2 u.2).2, topCoeff_vecWedge_three,
    topCoeff_vecWedge_three, topCoeff_vecWedge_three, topCoeff_vecWedge_three]
  simp only [spaceVolume_eq_coord, smul_eq_mul, PiLp.sub_apply]
  ring

end FormCoeff

end
