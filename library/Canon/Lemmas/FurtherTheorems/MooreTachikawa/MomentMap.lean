/-
Moment maps of the weight of the symplectic form.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Evaluation
import Canon.Lemmas.Hopf.CartierReduced
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Casimir
import Canon.FurtherTheorems.MooreTachikawa.Basic

/-!
# Moment maps and scalings

A Hamiltonian action that commutes with a scaling has exactly one moment map of the weight of the
symplectic form: the part of weight two of any moment map.  It is fixed by every group that commutes
with the action and with the scaling.

## Main definitions

* `FurtherTheorems.MooreTachikawa.Scaling.weightTwo`: the part of weight two of a function.
* `FurtherTheorems.MooreTachikawa.Scaling.normalize`: the action with the moment map of weight two.

## Main results

* `FurtherTheorems.MooreTachikawa.map_comoment_eq`: moment maps of weight two are unique.
* `FurtherTheorems.MooreTachikawa.act_comoment_eq`: a commuting group fixes them.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup
open GarsideBaxter.MooreTachikawa (IsHolonomic)
open LaurentPolynomial (T)

namespace FurtherTheorems.MooreTachikawa

/-- The coefficient of `T²` of a Laurent polynomial. -/
def coeffTwo : LaurentPolynomial ℂ →ₗ[ℂ] ℂ :=
  Finsupp.lapply 2 ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

theorem coeffTwo_T (n : ℤ) : coeffTwo (T n) = if n = 2 then 1 else 0 :=
  Finsupp.single_apply

/-- Contracting a coaction twice is contracting it with the convolution product. -/
theorem formAction_formAction {C M : Type*} [AddCommGroup C] [Module ℂ C] [Coalgebra ℂ C]
    [AddCommGroup M] [Module ℂ M] (Q : RightComodule ℂ C M) (φ ψ : C →ₗ[ℂ] ℂ) (m : M) :
    Q.formAction φ (Q.formAction ψ m) =
      Q.formAction (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map φ ψ ∘ₗ Coalgebra.comul) m := by
  let c : M ⊗[ℂ] (C ⊗[ℂ] C) →ₗ[ℂ] M := (TensorProduct.rid ℂ M).toLinearMap ∘ₗ
    (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map φ ψ).lTensor M
  have h₁ : ∀ (z : M ⊗[ℂ] C) (x : C), c (TensorProduct.assoc ℂ M C C (z ⊗ₜ x)) =
      ψ x • TensorProduct.rid ℂ M (φ.lTensor M z) := fun z x ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [add_tmul, map_add, smul_add, hu, hv]
    | tmul u v => simp [c, smul_smul, mul_comm]
  have h₂ : ∀ z : M ⊗[ℂ] C, Q.formAction φ (TensorProduct.rid ℂ M (ψ.lTensor M z)) =
      c (TensorProduct.assoc ℂ M C C (Q.coact.rTensor C z)) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v =>
      rw [LinearMap.rTensor_tmul, h₁, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
      rfl
  refine (h₂ (Q.coact m)).trans ((congrArg c (LinearMap.congr_fun Q.coassoc m)).trans ?_)
  show TensorProduct.rid ℂ M ((LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map φ ψ).lTensor M
    (Coalgebra.comul.lTensor M (Q.coact m))) = _
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  rfl

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  {P : PoissonAlgebra ℂ A} {Q : PoissonAlgebra ℂ B} {G H : ComplexAlgebraicGroup}

/-- A linear map that commutes with the points of a group commutes with its infinitesimal action. -/
theorem formAction_comm {a : HamiltonianAction P G} {b : HamiltonianAction Q G} {L : A →ₗ[ℂ] B}
    (hL : ∀ g x, L (a.act g x) = b.act g (L x)) (φ : G.functions →ₗ[ℂ] ℂ) (x : A) :
    L (a.coaction.formAction φ x) = b.coaction.formAction φ (L x) := by
  have hco : b.coaction.coact (L x) = L.rTensor _ (a.coaction.coact x) :=
    tensor_ext_of_points fun g ↦ by
      rw [RightComodule.rid_lTensor_rTensor]
      exact (b.act_apply g _).symm.trans ((hL g x).symm.trans (congrArg L (a.act_apply g x)))
  exact ((congrArg (fun z ↦ TensorProduct.rid ℂ B (φ.lTensor B z)) hco).trans
    (RightComodule.rid_lTensor_rTensor _ φ _)).symm

namespace Scaling

variable (s : Scaling P)

/-- The part of weight two of a function. -/
def weightTwo : A →ₗ[ℂ] A :=
  s.coaction.formAction coeffTwo

/-- A linear map that commutes with the scaling respects the parts of weight two. -/
theorem weightTwo_comm {L : A →ₗ[ℂ] A} (hL : ∀ t x, s.act t (L x) = L (s.act t x)) (x : A) :
    s.weightTwo (L x) = L (s.weightTwo x) := by
  have h : s.coaction.coact (L x) = L.rTensor _ (s.coaction.coact x) :=
    tensor_ext_of_points fun t ↦ by
      rw [RightComodule.rid_lTensor_rTensor]
      exact (s.act_apply t _).symm.trans ((hL t x).trans (congrArg L (s.act_apply t x)))
  exact (congrArg (fun z ↦ TensorProduct.rid ℂ A (coeffTwo.lTensor A z)) h).trans
    (RightComodule.rid_lTensor_rTensor L coeffTwo _)

/-- The part of weight two has weight two. -/
theorem act_weightTwo (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (x : A) :
    s.act t (s.weightTwo x) = t (T 2) • s.weightTwo x := by
  have h : LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map t.toLinearMap coeffTwo ∘ₗ Coalgebra.comul =
      t (T 2) • coeffTwo := by
    refine AddMonoidAlgebra.lhom_ext' fun n ↦ LinearMap.ext_ring ?_
    show LinearMap.mul' ℂ ℂ (TensorProduct.map t.toLinearMap coeffTwo (Coalgebra.comul (T n))) =
      t (T 2) * coeffTwo (T n)
    rw [LaurentPolynomial.comul_T]
    by_cases hn : n = 2 <;> simp [coeffTwo_T, hn]
  rw [act_apply]
  refine (formAction_formAction s.coaction t.toLinearMap coeffTwo x).trans ?_
  rw [h]
  simp [weightTwo, RightComodule.formAction_apply]

variable {s} {a : HamiltonianAction P G}

/-- The scaling commutes with the Hamiltonian vector fields of the moment map. -/
theorem act_bracket_comoment (h : ∀ t g x, s.act t (a.act g x) = a.act g (s.act t x))
    (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (ξ : G.LieAlg) (x : A) :
    s.act t (P.bracket (a.comoment ξ) x) = P.bracket (a.comoment ξ) (s.act t x) := by
  rw [a.bracket_comoment, a.bracket_comoment]
  exact formAction_comm (L := (s.act t).toLinearMap) (h t) _ x

/-- The moment map and its part of weight two generate the same vector fields. -/
theorem bracket_weightTwo (h : ∀ t g x, s.act t (a.act g x) = a.act g (s.act t x)) (ξ : G.LieAlg)
    (x : A) : P.bracket (s.weightTwo (a.comoment ξ)) x = P.bracket (a.comoment ξ) x := by
  let L : A →ₗ[ℂ] A := P.bracket.flip x
  have hL : ∀ t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ,
      L (s.act t (a.comoment ξ)) = t (T 2) • L (a.comoment ξ) := fun t ↦ by
    obtain ⟨y, rfl⟩ := s.surjective_act t x
    show P.bracket (s.act t (a.comoment ξ)) (s.act t y) =
      t (T 2) • P.bracket (a.comoment ξ) (s.act t y)
    rw [← s.act_bracket, act_bracket_comoment h]
  have hco : L.rTensor _ (s.coaction.coact (a.comoment ξ)) = L (a.comoment ξ) ⊗ₜ T 2 :=
    tensor_ext_of_points fun t ↦ by
      rw [RightComodule.rid_lTensor_rTensor]
      exact (congrArg L (s.act_apply t _).symm).trans ((hL t).trans (by simp))
  exact (RightComodule.rid_lTensor_rTensor L coeffTwo _).symm.trans
    ((congrArg (fun z ↦ TensorProduct.rid ℂ A (coeffTwo.lTensor A z)) hco).trans
      (by simp [coeffTwo_T, L]))

/-- The action with the part of weight two of its moment map. -/
def normalize (s : Scaling P) (a : HamiltonianAction P G)
    (h : ∀ t g x, s.act t (a.act g x) = a.act g (s.act t x)) : HamiltonianAction P G where
  coaction := a.coaction
  coact_one := a.coact_one
  coact_mul := a.coact_mul
  act_bracket := a.act_bracket
  comoment := s.weightTwo ∘ₗ a.comoment
  comoment_lie ξ η := by
    show s.weightTwo (a.comoment ⁅ξ, η⁆) =
      P.bracket (s.weightTwo (a.comoment ξ)) (s.weightTwo (a.comoment η))
    rw [bracket_weightTwo h, a.comoment_lie]
    exact s.weightTwo_comm (L := P.bracket (a.comoment ξ))
      (fun t x ↦ act_bracket_comoment h t ξ x) _
  comoment_adjoint g ξ := by
    show a.coaction.formAction g.toLinearMap (s.weightTwo (a.comoment ξ)) =
      s.weightTwo (a.comoment (PointDerivation.adjoint g ξ))
    rw [← a.comoment_adjoint]
    exact (s.weightTwo_comm (L := a.coaction.formAction g.toLinearMap)
      (fun t x ↦ formAction_comm (L := (s.act t).toLinearMap) (h t) _ x) _).symm
  bracket_comoment ξ x := (bracket_weightTwo h ξ x).trans (a.bracket_comoment ξ x)

end Scaling

variable {s : Scaling P}

/-- On a holonomic variety a function of weight two that commutes with all functions is zero. -/
theorem eq_zero_of_bracket [IsReduced A] (hP : IsHolonomic P) {f : A}
    (hf : ∀ x, P.bracket f x = 0) (hs : ∀ t, s.act t f = t (T 2) • f) : f = 0 := by
  have hD := derivation_eq_zero_of_bracket_eq_zero hP (fun x ↦ by
    rw [P.bracket_swap, hf, neg_zero]) s.euler
  rw [s.euler_apply hs] at hD
  exact (smul_eq_zero.mp hD).resolve_left (by norm_num)

/-- Moment maps of weight two are determined by the action: an isomorphism that respects the brackets,
the actions and the scalings respects them. -/
theorem map_comoment_eq [IsReduced B] (hQ : IsHolonomic Q)
    {s' : Scaling Q} {a : HamiltonianAction P G} {b : HamiltonianAction Q G} {e : A ≃ₐ[ℂ] B}
    (he : ∀ x y, e (P.bracket x y) = Q.bracket (e x) (e y))
    (hact : ∀ g x, e (a.act g x) = b.act g (e x)) (hs : ∀ t x, e (s.act t x) = s'.act t (e x))
    (ha : ∀ t ξ, s.act t (a.comoment ξ) = t (T 2) • a.comoment ξ)
    (hb : ∀ t ξ, s'.act t (b.comoment ξ) = t (T 2) • b.comoment ξ) (ξ : G.LieAlg) :
    e (a.comoment ξ) = b.comoment ξ := by
  refine sub_eq_zero.mp (eq_zero_of_bracket (s := s') hQ (fun y ↦ ?_) fun t ↦ ?_)
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [map_sub, LinearMap.sub_apply, ← he, a.bracket_comoment, b.bracket_comoment, sub_eq_zero]
    exact formAction_comm (L := e.toLinearMap) hact _ x
  · rw [map_sub, ← hs, ha, hb, map_smul, smul_sub]

/-- A moment map of weight two is fixed by every group that commutes with the action and with the
scaling. -/
theorem act_comoment_eq [IsReduced A] (hP : IsHolonomic P)
    {a : HamiltonianAction P G} {b : HamiltonianAction P H}
    (hab : ∀ g h x, a.act g (b.act h x) = b.act h (a.act g x))
    (ha : ∀ t g x, s.act t (a.act g x) = a.act g (s.act t x))
    (hb : ∀ t η, s.act t (b.comoment η) = t (T 2) • b.comoment η) (g : G.Point) (η : H.LieAlg) :
    a.act g (b.comoment η) = b.comoment η := by
  refine sub_eq_zero.mp (eq_zero_of_bracket (s := s) hP (fun x ↦ ?_) fun t ↦ ?_)
  · have h : ∀ y, P.bracket (a.act g (b.comoment η)) (a.act g y) =
        P.bracket (b.comoment η) (a.act g y) := fun y ↦ by
      rw [← a.act_bracket_apply, b.bracket_comoment, b.bracket_comoment]
      exact formAction_comm (L := (a.act g).toLinearMap) (hab g) _ y
    rw [map_sub, LinearMap.sub_apply, ← a.act_act_pointInv g x, h, sub_self]
  · rw [map_sub, ha, hb, map_smul, smul_sub]

end FurtherTheorems.MooreTachikawa
