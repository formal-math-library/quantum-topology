/-
The trinion of SL₂: the tensor cube of the symplectic plane.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SlTwoLie
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearAdjoint
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.AdjugateTangent
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Symplectic
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.LegForm
import Canon.Lemmas.InvariantTheory.Comodule.Infinitesimal
import Canon.Lemmas.Poisson.PolynomialBracket

/-!
# The trinion of `SL₂`

The space `ℂ² ⊗ ℂ² ⊗ ℂ²` with the form `ω ⊗ ω ⊗ ω` is a Hamiltonian variety of `SL₂³`: each
copy acts on its leg and its comoment map is `ξ ↦ ω(ξ x, x) / 2`.

## Main definitions

* `GarsideBaxter.MooreTachikawa.pants`: the trinion.

## Main results

* `GarsideBaxter.MooreTachikawa.pants_symm`: it is symmetric in its legs.
* `GarsideBaxter.MooreTachikawa.pantsPerm_mul`: the permutations of the legs act on it.
-/

noncomputable section

open TensorProduct HopfAlgebra MvPolynomial Coalgebra
open HamiltonianAlgebra (isomorphic_iff)
open scoped Matrix

namespace GarsideBaxter.MooreTachikawa

/-- An algebra map that respects a bracket on the variables respects it everywhere. -/
theorem map_bracket_of_X {ι B : Type} [CommRing B] [Algebra ℂ B]
    {P : PoissonAlgebra ℂ (MvPolynomial ι ℂ)} {Q : PoissonAlgebra ℂ B}
    (f : MvPolynomial ι ℂ →ₐ[ℂ] B)
    (h : ∀ u w, f (P.bracket (X u) (X w)) = Q.bracket (f (X u)) (f (X w)))
    (p q : MvPolynomial ι ℂ) : f (P.bracket p q) = Q.bracket (f p) (f q) := by
  have hC : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (R : PoissonAlgebra ℂ A) (a : A) (c : ℂ),
      R.bracket a (algebraMap ℂ A c) = 0 := fun R a c ↦ by
    rw [Algebra.algebraMap_eq_smul_one, map_smul,
      show R.bracket a 1 = 0 by simpa using R.leibniz a 1 1, smul_zero]
  have hX : ∀ u q, f (P.bracket (X u) q) = Q.bracket (f (X u)) (f q) := fun u q ↦ by
    induction q using MvPolynomial.induction_on with
    | C c => rw [← MvPolynomial.algebraMap_eq, hC, f.commutes, hC, map_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p w hp => simp only [P.leibniz, map_add, map_mul, Q.leibniz, hp, h]
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, P.bracket_skew_and_leibniz.1 q, hC, f.commutes,
      Q.bracket_skew_and_leibniz.1 (f q), hC, neg_zero, map_zero, neg_zero]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X p u hp =>
    simp only [P.bracket_skew_and_leibniz.2, Q.bracket_skew_and_leibniz.2, map_add, map_mul, hp, hX]

/-- A derivation passes through the pairing. -/
theorem derivation_legPairing {S : Type} [CommRing S] [Algebra ℂ S] (D : S →ₗ[ℂ] S)
    (hD : ∀ a b, D (a * b) = D a * b + a * D b) (A B : (Fin 3 → Fin 2) → S) :
    D (legPairing A B) =
      legPairing (fun u ↦ D (A u)) B + legPairing A fun u ↦ D (B u) := by
  simp [legPairing, map_sum, map_smul, hD, smul_add, Finset.sum_add_distrib]

/-- The constant family of the values of the form at `v`. -/
theorem legPairing_legForm_left {S : Type} [CommRing S] [Algebra ℂ S]
    (B : (Fin 3 → Fin 2) → S) (v : Fin 3 → Fin 2) :
    legPairing (fun u ↦ legForm u v • (1 : S)) B = -((1 / 2 : ℂ) • B v) := by
  rw [legPairing, ← smul_neg, Finset.sum_comm]
  refine congrArg _ ?_
  simp only [smul_mul_assoc, one_mul, smul_smul, ← Finset.sum_smul, sum_legForm_mul_legForm,
    ite_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_smul, one_smul, zero_smul]

/-- The constant family of the values of the form at `v` in the second place. -/
theorem legPairing_legForm_right {S : Type} [CommRing S] [Algebra ℂ S]
    (A : (Fin 3 → Fin 2) → S) (v : Fin 3 → Fin 2) :
    legPairing A (fun u ↦ legForm u v • (1 : S)) = (1 / 2 : ℂ) • A v := by
  have h : ∀ u, ∑ w, legForm w u * legForm w v = if u = v then 1 else 0 := fun u ↦ by
    rw [Finset.sum_congr rfl fun w _ ↦ congrArg (· * legForm w v) (legForm_swap u w)]
    simp only [neg_mul, Finset.sum_neg_distrib, sum_legForm_mul_legForm]
    split_ifs <;> simp
  simp only [legPairing, mul_smul_comm, mul_one, smul_smul, ← Finset.sum_smul, h, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The adjugate of a matrix of trace zero. -/
theorem adjugate_mat (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ 2)) :
    (SpecialLinearFunctions.tangentMatrix ξ).adjugate =
      -SpecialLinearFunctions.tangentMatrix ξ := by
  have h : SpecialLinearFunctions.tangentMatrix ξ 1 1 =
      -SpecialLinearFunctions.tangentMatrix ξ 0 0 := by
    have h := SpecialLinearFunctions.trace_tangentMatrix ξ
    rw [Matrix.trace_fin_two] at h
    linear_combination h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, h]

/-- The bracket of the trinion on the variables is the form. -/
theorem exists_pantsBracket :
    ∃ P : PoissonAlgebra ℂ (MvPolynomial (Fin 3 → Fin 2) ℂ),
      ∀ u w, P.bracket (X u) (X w) = C (legForm u w) := by
  obtain ⟨P, -, hP⟩ := PoissonAlgebra.exists_bracket_X_X
    (fun u w : Fin 3 → Fin 2 ↦ (C (legForm u w) : MvPolynomial (Fin 3 → Fin 2) ℂ))
    (fun u ↦ by rw [legForm_self, map_zero])
    (fun u w ↦ by rw [legForm_swap w u, map_neg])
    (fun u v w ↦ by
      rw [PoissonAlgebra.polyBracket_C_right, PoissonAlgebra.polyBracket_C_left,
        PoissonAlgebra.polyBracket_C_right, add_zero])
  exact ⟨P, hP⟩

/-- The Poisson algebra of `ℂ² ⊗ ℂ² ⊗ ℂ²`. -/
def pantsPoisson : PoissonAlgebra ℂ (MvPolynomial (Fin 3 → Fin 2) ℂ) :=
  exists_pantsBracket.choose

/-- The bracket of two variables. -/
theorem pantsPoisson_X (u w : Fin 3 → Fin 2) :
    pantsPoisson.bracket (X u) (X w) = C (legForm u w) :=
  exists_pantsBracket.choose_spec u w

/-- The coaction of the inverse on one leg. -/
def legCoact (r : Fin 3) : MvPolynomial (Fin 3 → Fin 2) ℂ →ₐ[ℂ]
    MvPolynomial (Fin 3 → Fin 2) ℂ ⊗[ℂ] SpecialLinearFunctions ℂ 2 :=
  aeval fun u ↦ ∑ k, X (Function.update u r k) ⊗ₜ
    (SpecialLinearFunctions.generic ℂ 2).adjugate (u r) k

/-- The coaction at a variable. -/
theorem legCoact_X (r : Fin 3) (u : Fin 3 → Fin 2) :
    legCoact r (X u) = ∑ k, X (Function.update u r k) ⊗ₜ
      (SpecialLinearFunctions.generic ℂ 2).adjugate (u r) k :=
  aeval_X _ u

/-- The comodule structure of one leg. -/
def legComodule (r : Fin 3) :
    RightComodule ℂ (SpecialLinearFunctions ℂ 2)
      (MvPolynomial (Fin 3 → Fin 2) ℂ) :=
  RightComodule.ofAlgHom (legCoact r)
    (by
      have h : ((Algebra.TensorProduct.assoc ℂ ℂ ℂ _ _ _).toAlgHom.comp
          (Algebra.TensorProduct.map (legCoact r) (AlgHom.id ℂ _))).comp (legCoact r) =
          (Algebra.TensorProduct.map (AlgHom.id ℂ _)
            (Bialgebra.comulAlgHom ℂ _)).comp (legCoact r) := by
        refine MvPolynomial.algHom_ext fun u ↦ ?_
        simp only [AlgHom.comp_apply, legCoact_X, map_sum, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, Bialgebra.comulAlgHom_apply, sum_tmul, tmul_sum,
          AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.assoc_tmul, Function.update_self,
          Function.update_idem, comul_adjugate_generic]
        exact Finset.sum_comm
      exact LinearMap.ext fun a ↦ DFunLike.congr_fun h a)
    (by
      have h : ((Algebra.TensorProduct.rid ℂ ℂ _).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id ℂ _) (Bialgebra.counitAlgHom ℂ _))).comp
            (legCoact r) = AlgHom.id ℂ _ := by
        refine MvPolynomial.algHom_ext fun u ↦ ?_
        have hk : ∀ k, u r = k → Function.update u r k = u := fun k hk ↦ by
          rw [← hk, Function.update_eq_self]
        rcases (Fin.forall_fin_two (p := fun a ↦ a = 0 ∨ a = 1)).mpr ⟨.inl rfl, .inr rfl⟩ (u r)
          with hu | hu <;>
          simp [legCoact_X, counit_adjugate_generic, hu, hk _ hu]
      exact LinearMap.ext fun a ↦ DFunLike.congr_fun h a)

/-- The comodule of one leg is a comodule algebra. -/
theorem isAlgebraCoaction_legComodule (r : Fin 3) : (legComodule r).IsAlgebraCoaction :=
  RightComodule.isAlgebraCoaction_ofAlgHom _ _

/-- A linear form on the group acting on a variable. -/
theorem legComodule_formAction_X (r : Fin 3)
    (φ : SpecialLinearFunctions ℂ 2 →ₗ[ℂ] ℂ) (u : Fin 3 → Fin 2) :
    (legComodule r).formAction φ (X u) =
      legMap r ((SpecialLinearFunctions.generic ℂ 2).adjugate.map φ) X u := by
  rw [RightComodule.formAction_apply, show (legComodule r).coact (X u) = _ from legCoact_X r u]
  simp [legMap]

/-- A point as an algebra endomorphism. -/
def legAct (r : Fin 3) (g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ) :
    MvPolynomial (Fin 3 → Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 3 → Fin 2) ℂ :=
  aeval (legMap r (g.mapMatrix (SpecialLinearFunctions.generic ℂ 2)).adjugate X)

/-- A point at a variable. -/
theorem legAct_X (r : Fin 3) (g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ)
    (u : Fin 3 → Fin 2) : legAct r g (X u) =
      legMap r (g.mapMatrix (SpecialLinearFunctions.generic ℂ 2)).adjugate X u :=
  aeval_X _ u

/-- The contraction of the coaction with a point. -/
theorem legComodule_formAction_point (r : Fin 3)
    (g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ) (a : MvPolynomial (Fin 3 → Fin 2) ℂ) :
    (legComodule r).formAction g.toLinearMap a = legAct r g a := by
  have h : ((Algebra.TensorProduct.rid ℂ ℂ _).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℂ _) g)).comp (legCoact r) = legAct r g := by
    refine MvPolynomial.algHom_ext fun u ↦ ?_
    rw [legAct_X, ← AlgHom.map_adjugate]
    simp [legCoact_X, legMap]
  refine Eq.trans ?_ (DFunLike.congr_fun h a)
  rw [RightComodule.formAction_apply]
  show TensorProduct.rid ℂ _ (g.toLinearMap.lTensor _ (legCoact r a)) =
    Algebra.TensorProduct.rid ℂ ℂ _ (Algebra.TensorProduct.map (AlgHom.id ℂ _) g (legCoact r a))
  induction legCoact r a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp

/-- The moment map of one leg. -/
def legComoment (r : Fin 3) :
    PointDerivation ℂ (SpecialLinearFunctions ℂ 2) →ₗ[ℂ] MvPolynomial (Fin 3 → Fin 2) ℂ where
  toFun ξ := legPairing X (legMap r (SpecialLinearFunctions.tangentMatrix ξ) X)
  map_add' ξ η := by rw [map_add, legMap_add, legPairing_add_right]
  map_smul' c ξ := by rw [map_smul, legMap_smul, legPairing_smul_right, RingHom.id_apply]

/-- The moment map of a tangent vector. -/
theorem legComoment_apply (r : Fin 3) (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ 2)) :
    legComoment r ξ = legPairing X (legMap r (SpecialLinearFunctions.tangentMatrix ξ) X) :=
  rfl

/-- The moment map generates the action on a variable. -/
theorem bracket_legComoment_X (r : Fin 3) (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ 2))
    (v : Fin 3 → Fin 2) : pantsPoisson.bracket (legComoment r ξ) (X v) =
      -legMap r (SpecialLinearFunctions.tangentMatrix ξ) X v := by
  have hX : (fun u ↦ pantsPoisson.bracket.flip (X v) (X u)) =
      fun u ↦ legForm u v • (1 : MvPolynomial (Fin 3 → Fin 2) ℂ) := funext fun u ↦ by
    rw [LinearMap.flip_apply, pantsPoisson_X, MvPolynomial.smul_eq_C_mul, mul_one]
  rw [← LinearMap.flip_apply (f := pantsPoisson.bracket), legComoment_apply,
    derivation_legPairing _ (fun a b ↦ by
      simp only [LinearMap.flip_apply, pantsPoisson.bracket_skew_and_leibniz.2]; ring)]
  simp only [map_legMap, hX, legPairing_legForm_left]
  have h : SpecialLinearFunctions.tangentMatrix ξ =
      (-SpecialLinearFunctions.tangentMatrix ξ).adjugate := by
    rw [← adjugate_mat, Matrix.adjugate_adjugate _ (by simp)]
    simp
  conv_lhs => arg 2; rw [h, ← legPairing_legMap, legPairing_legForm_right]
  have hn : legMap r (-SpecialLinearFunctions.tangentMatrix ξ)
      (X : _ → MvPolynomial (Fin 3 → Fin 2) ℂ) v =
      -legMap r (SpecialLinearFunctions.tangentMatrix ξ) X v := by simp [legMap]
  rw [hn]
  module

/-- The action of a point respects the bracket. -/
theorem legAct_bracket (r : Fin 3) (g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ)
    (a b : MvPolynomial (Fin 3 → Fin 2) ℂ) :
    legAct r g (pantsPoisson.bracket a b) = pantsPoisson.bracket (legAct r g a) (legAct r g b) := by
  refine map_bracket_of_X _ (fun u w ↦ ?_) a b
  rw [legAct_X, legAct_X, pantsPoisson_X]
  simp only [legMap, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, pantsPoisson_X]
  simp only [MvPolynomial.smul_eq_C_mul, Finset.mul_sum, ← map_mul, ← map_sum]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  refine congrArg _ ?_
  rw [Finset.sum_comm, ← sum_legForm_legMap r
    (N := (g.mapMatrix (SpecialLinearFunctions.generic ℂ 2)).adjugate)
    (by rw [Matrix.det_adjugate, det_mapMatrix_generic, one_pow]) u w]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- The action of a point on a moment map of the same leg. -/
theorem legAct_legComoment (r : Fin 3) (g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ)
    (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ 2)) :
    legAct r g (legComoment r ξ) = legComoment r (PointDerivation.adjoint g ξ) := by
  rw [legComoment_apply, map_legPairing]
  simp only [map_legMap, legAct_X]
  rw [legMap_legMap, legPairing_legMap, legMap_legMap, Matrix.adjugate_adjugate _ (by simp),
    legComoment_apply, SpecialLinearFunctions.tangentMatrix_adjoint_point]
  simp [Matrix.mul_assoc]

/-- The action of a point on a moment map of another leg. -/
theorem legAct_legComoment_of_ne {r s : Fin 3} (hrs : r ≠ s)
    (g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ) (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ 2)) :
    legAct r g (legComoment s ξ) = legComoment s ξ := by
  rw [legComoment_apply, map_legPairing]
  simp only [map_legMap, legAct_X]
  rw [legMap_comm s _ _ _ hrs.symm, legPairing_legMap, legMap_legMap, Matrix.adjugate_mul,
    Matrix.det_adjugate, det_mapMatrix_generic, one_pow, one_smul, legMap_one]

/-- The moment map generates the infinitesimal action. -/
theorem bracket_legComoment (r : Fin 3) (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ 2))
    (a : MvPolynomial (Fin 3 → Fin 2) ℂ) :
    pantsPoisson.bracket (legComoment r ξ) a =
      (legComodule r).infinitesimal (PointDerivation.toForm ℂ _ ξ) a := by
  have hξ : RightComodule.IsPointDerivation (PointDerivation.toForm ℂ _ ξ) :=
    PointDerivation.toForm_mul ξ
  induction a using MvPolynomial.induction_on with
  | C c =>
    rw [show (C c : MvPolynomial (Fin 3 → Fin 2) ℂ) = c • 1 by
        rw [MvPolynomial.smul_eq_C_mul, mul_one], map_smul, map_smul,
      show pantsPoisson.bracket (legComoment r ξ) 1 = 0 by
        simpa using pantsPoisson.leibniz (legComoment r ξ) 1 1,
      RightComodule.infinitesimal_of_mem_invariants _ hξ]
    exact RightComodule.mem_invariants.mpr (isAlgebraCoaction_legComodule r).coact_one
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p u hp =>
    rw [pantsPoisson.leibniz, (isAlgebraCoaction_legComodule r).infinitesimal_mul hξ, hp,
      bracket_legComoment_X]
    refine congrArg (_ + p * ·) ?_
    refine Eq.trans ?_ (legComodule_formAction_X r _ u).symm
    simp [legMap, toForm_adjugate_generic]

/-- The moment map of a leg respects brackets. -/
theorem legComoment_lie (r : Fin 3) (ξ η : PointDerivation ℂ (SpecialLinearFunctions ℂ 2)) :
    legComoment r ⁅ξ, η⁆ = pantsPoisson.bracket (legComoment r ξ) (legComoment r η) := by
  have hX : ∀ v, pantsPoisson.bracket (legComoment r ξ) (X v) =
      legMap r (SpecialLinearFunctions.tangentMatrix ξ).adjugate X v := fun v ↦ by
    rw [bracket_legComoment_X, adjugate_mat]
    simp [legMap]
  rw [legComoment_apply r η, derivation_legPairing _ fun a b ↦ pantsPoisson.leibniz _ a b]
  simp only [map_legMap, hX]
  rw [legPairing_legMap, legMap_legMap, legMap_legMap, Matrix.adjugate_adjugate _ (by simp),
    ← legPairing_add_right, ← legMap_add, adjugate_mat, legComoment_apply,
    SpecialLinearFunctions.tangentMatrix_lie]
  simp [sub_eq_add_neg]

/-- The Hamiltonian action of one leg. -/
def legAction (r : Fin 3) :
    HamiltonianAction pantsPoisson (ComplexAlgebraicGroup.specialLinear 2) where
  coaction := legComodule r
  coact_one := (isAlgebraCoaction_legComodule r).coact_one
  coact_mul := (isAlgebraCoaction_legComodule r).coact_mul
  act_bracket g a b :=
    (legComodule_formAction_point r g _).trans ((legAct_bracket r g a b).trans
      (congrArg₂ (fun x y ↦ pantsPoisson.bracket x y) (legComodule_formAction_point r g a).symm
        (legComodule_formAction_point r g b).symm))
  comoment := legComoment r
  comoment_lie := legComoment_lie r
  comoment_adjoint g ξ :=
    (legComodule_formAction_point r g _).trans (legAct_legComoment r g ξ)
  bracket_comoment ξ a := bracket_legComoment r ξ a

/-- The points of a leg act by the matrices. -/
theorem legAction_act (r : Fin 3) (g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ) :
    (legAction r).act g = legAct r g :=
  AlgHom.ext fun a ↦ ((legAction r).act_apply g a).trans (legComodule_formAction_point r g a)

/-- Points of different legs commute. -/
theorem legAct_comm {r s : Fin 3} (hrs : r ≠ s) (g h : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ)
    (x : MvPolynomial (Fin 3 → Fin 2) ℂ) :
    legAct r g (legAct s h x) = legAct s h (legAct r g x) := by
  refine DFunLike.congr_fun (f := (legAct r g).comp (legAct s h))
    (g := (legAct s h).comp (legAct r g)) (MvPolynomial.algHom_ext fun u ↦ ?_) x
  simp only [AlgHom.comp_apply, legAct_X, map_legMap]
  exact congrFun (legMap_comm s _ _ _ hrs.symm) u

/-- **The trinion of `SL₂`**: `ℂ² ⊗ ℂ² ⊗ ℂ²` with the form `ω ⊗ ω ⊗ ω`. -/
def pants : HamiltonianAlgebra fun _ : Fin 3 ↦ ComplexAlgebraicGroup.specialLinear 2 where
  carrier := MvPolynomial (Fin 3 → Fin 2) ℂ
  poisson := pantsPoisson
  action := legAction
  act_comm r s hrs g h x :=
    (DFunLike.congr_fun (legAction_act r g) _).trans
      ((congrArg (legAct r g) (DFunLike.congr_fun (legAction_act s h) x)).trans
        ((legAct_comm hrs g h x).trans
          ((congrArg (legAct s h) (DFunLike.congr_fun (legAction_act r g) x)).symm.trans
            (DFunLike.congr_fun (legAction_act s h) _).symm)))
  act_comoment r _ hrs g ξ :=
    (DFunLike.congr_fun (legAction_act r g) _).trans (legAct_legComoment_of_ne hrs g ξ)

/-- The bracket of two variables of the trinion. -/
theorem pants_bracket_X (u w : Fin 3 → Fin 2) :
    pants.poisson.bracket (X u : MvPolynomial (Fin 3 → Fin 2) ℂ) (X w) =
      (C (legForm u w) : MvPolynomial (Fin 3 → Fin 2) ℂ) :=
  pantsPoisson_X u w

/-- A point at a variable of the trinion. -/
theorem pants_act_X (r : Fin 3) (g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ)
    (u : Fin 3 → Fin 2) :
    (pants.action r).act g (X u : MvPolynomial (Fin 3 → Fin 2) ℂ) =
      legMap r (g.mapMatrix (SpecialLinearFunctions.generic ℂ 2)).adjugate
        (X : _ → MvPolynomial (Fin 3 → Fin 2) ℂ) u :=
  (DFunLike.congr_fun (legAction_act r g) _).trans (legAct_X r g u)

/-- The moment map of the trinion. -/
theorem pants_comoment (r : Fin 3) (ξ : SlTwo.Lie) :
    (pants.action r).comoment ξ =
      legPairing (X : _ → MvPolynomial (Fin 3 → Fin 2) ℂ) (legMap r (SlTwo.mat ξ) X) :=
  rfl

/-- A sum over the tensors of basis vectors leg by leg. -/
theorem sum_legs {α M : Type*} [Fintype α] [AddCommMonoid M] (f : (Fin 3 → α) → M) :
    ∑ u, f u = ∑ i, ∑ j, ∑ a, f ![i, j, a] := by
  simp only [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv ⟨fun p : α × α × α ↦ ![p.1, p.2.1, p.2.2],
    fun u ↦ (u 0, u 1, u 2), fun p ↦ rfl, fun u ↦ ?_⟩ _ f fun p ↦ rfl).symm
  funext i
  fin_cases i <;> rfl

/-- The functions on the trinion are of finite type. -/
theorem finiteType_pants : Algebra.FiniteType ℂ pants.carrier :=
  inferInstanceAs (Algebra.FiniteType ℂ (MvPolynomial (Fin 3 → Fin 2) ℂ))

/-- The functions on the trinion are reduced. -/
theorem isReduced_pants : IsReduced pants.carrier :=
  inferInstanceAs (IsReduced (MvPolynomial (Fin 3 → Fin 2) ℂ))

/-- Relabelling the legs carries the action of a leg to that of the relabelled leg. -/
theorem rename_legAct (σ : Equiv.Perm (Fin 3)) (r : Fin 3)
    (g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ) (a : MvPolynomial (Fin 3 → Fin 2) ℂ) :
    rename (fun u ↦ u ∘ σ.symm) (legAct r g a) =
      legAct (σ r) g (rename (fun u ↦ u ∘ σ.symm) a) := by
  refine DFunLike.congr_fun (f := (rename fun u ↦ u ∘ σ.symm).comp (legAct r g))
    (g := (legAct (σ r) g).comp (rename fun u ↦ u ∘ σ.symm))
    (MvPolynomial.algHom_ext fun u ↦ ?_) a
  simp only [AlgHom.comp_apply, legAct_X, map_legMap, rename_X, legMap_comp,
    Equiv.symm_apply_apply]

/-- The automorphism of the functions on the trinion by a permutation of the legs. -/
abbrev pantsPerm (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial (Fin 3 → Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 3 → Fin 2) ℂ :=
  renameEquiv ℂ (σ.arrowCongr (Equiv.refl (Fin 2)))

/-- Permutations of the legs act on the functions on the trinion by composition. -/
theorem pantsPerm_mul (σ τ : Equiv.Perm (Fin 3)) :
    pantsPerm (σ * τ) = pantsPerm σ * pantsPerm τ := by
  refine AlgEquiv.ext fun p ↦ ?_
  change rename _ p = rename _ (rename _ p)
  rw [rename_rename]
  rfl

/-- A permutation of the legs respects the bracket and exchanges actions and comoment maps. -/
theorem pantsPerm_intertwines (σ : Equiv.Perm (Fin 3)) :
    (∀ a b, pantsPerm σ (pants.poisson.bracket a b) =
      pants.poisson.bracket (pantsPerm σ a) (pantsPerm σ b)) ∧
    (∀ r g a, pantsPerm σ ((pants.action r).act g a) =
      (pants.action (σ r)).act g (pantsPerm σ a)) ∧
    ∀ r ξ, pantsPerm σ ((pants.action r).comoment ξ) = (pants.action (σ r)).comoment ξ := by
  let e : MvPolynomial (Fin 3 → Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 3 → Fin 2) ℂ := pantsPerm σ
  have he : ∀ u, e (X u) = X (u ∘ σ.symm) := fun u ↦ rename_X _ u
  refine ⟨map_bracket_of_X e.toAlgHom fun u w ↦ ?_, fun r g a ↦ ?_, fun r ξ ↦ ?_⟩
  · show e (pantsPoisson.bracket (X u) (X w)) = pantsPoisson.bracket (e (X u)) (e (X w))
    rw [he, he, pantsPoisson_X, pantsPoisson_X, legForm_comp, ← MvPolynomial.algebraMap_eq,
      AlgEquiv.commutes]
  · exact (congrArg e (DFunLike.congr_fun (legAction_act r g) a)).trans
      ((rename_legAct σ r g a).trans (DFunLike.congr_fun (legAction_act (σ r) g) (e a)).symm)
  · show e (legPairing X (legMap r (SpecialLinearFunctions.tangentMatrix ξ) X)) =
      legPairing X (legMap (σ r) (SpecialLinearFunctions.tangentMatrix ξ) X)
    rw [map_legPairing]
    simp only [map_legMap, he]
    rw [← legPairing_comp X (legMap (σ r) (SpecialLinearFunctions.tangentMatrix ξ) X) σ.symm]
    congr 1
    funext u
    rw [legMap_comp, Equiv.symm_apply_apply]

/-- **The trinion is symmetric in its legs.** -/
theorem pants_symm (σ : Equiv.Perm (Fin 3)) : pants.Isomorphic (pants.reindex σ) :=
  let h := pantsPerm_intertwines σ
  isomorphic_iff.2 ⟨pantsPerm σ, h.1, h.2.1, h.2.2⟩

/-- The trinion is holonomic. -/
theorem isHolonomic_pants : IsHolonomic pants.poisson := by
  let h : (Fin 3 → Fin 2) → MvPolynomial (Fin 3 → Fin 2) ℂ := fun u ↦
    ∑ v, (-legForm u v) • X v
  refine isHolonomic_of_bracket_eq (P := pants.poisson) (h := h)
    (x := (X : (Fin 3 → Fin 2) → MvPolynomial (Fin 3 → Fin 2) ℂ)) MvPolynomial.adjoin_range_X
    fun u w ↦ ?_
  show pantsPoisson.bracket (h u) (X w) = _
  simp only [h, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, pantsPoisson_X]
  simp only [MvPolynomial.smul_eq_C_mul, ← map_mul, ← map_sum, neg_mul, Finset.sum_neg_distrib,
    sum_legForm_mul_legForm]
  split_ifs <;> simp <;> rfl

end GarsideBaxter.MooreTachikawa
