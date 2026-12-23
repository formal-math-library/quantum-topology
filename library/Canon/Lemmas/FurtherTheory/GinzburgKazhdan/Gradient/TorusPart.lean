/-
The gradients of invariant functions at the translates of a torus by a principal nilpotent element.
-/
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.LieAction
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gradient.Invariant

/-!
# Gradients of invariants along a translate of a torus

Let `(h, e, f)` be a principal `sl₂`-triple for a torus `T` with a root decomposition.  At `e + x`,
`x` in `Lie T`, the gradient of an invariant function for the Killing form has no components of
negative degree, and its component in `Lie T` is the gradient at `x` of the restriction to `Lie T`.
So a linear form on a representation that is killed by the elements of positive degree and has a
weight for `T` is an eigenvector of all these gradients.

## Main results

* `FurtherTheory.KostantSection.IsPrincipalFrame.gradient_mem_lowerPart`: the degrees.
* `FurtherTheory.KostantSection.IsPrincipalFrame.apply_lieAction_gradient`: the eigenvalues.
-/

noncomputable section

open HopfAlgebra LieAlgebra Module RootPairing WithConv

universe u

namespace FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

section Graded

variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  (d : L)

omit [FiniteDimensional k L] in
/-- Homogeneous elements with degrees of sum not zero are orthogonal for the Killing form. -/
theorem killingForm_eq_zero_of_mem_weightPiece {m n : ℤ} (hmn : m + n ≠ 0) {x y : L}
    (hx : x ∈ weightPiece (k := k) d m) (hy : y ∈ weightPiece (k := k) d n) :
    killingForm k L x y = 0 := by
  have h := LieModule.traceForm_apply_lie_apply k L L x d y
  rw [(mem_weightPiece d).1 hy, ← lie_skew, (mem_weightPiece d).1 hx, map_neg, map_smul, map_smul,
    LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h
  have h' : ((m + n : ℤ) : k) * killingForm k L x y = 0 := by
    push_cast
    linear_combination -h
  exact (mul_eq_zero.1 h').resolve_left (Int.cast_ne_zero.2 hmn)

variable (htop : ⨆ n, weightPiece (k := k) d n = ⊤)

omit [FiniteDimensional k L] in
/-- A homogeneous element pairs with one component only. -/
theorem killingForm_component {n : ℤ} {a : L} (ha : a ∈ weightPiece (k := k) d n) (z : L) :
    killingForm k L a (component d htop (-n) z) = killingForm k L a z := by
  refine weightPart_induction d (k := k) (S := Set.univ)
    (p := fun z ↦ killingForm k L a (component d htop (-n) z) = killingForm k L a z)
    (fun m _ z hz ↦ ?_) (by simp) (fun z z' h h' ↦ by simp only [map_add, h, h'])
    (weightPart_univ d htop ▸ Submodule.mem_top)
  rcases eq_or_ne m (-n) with rfl | h
  · rw [component_of_mem d htop hz]
  · rw [component_of_mem_of_ne d htop h hz, map_zero,
      killingForm_eq_zero_of_mem_weightPiece d (by omega) ha hz]

include htop in
/-- An element orthogonal to the elements of negative degree has no components of positive
degree. -/
theorem mem_lowerPart_zero_of_killingForm_eq_zero [IsKilling k L] {x : L}
    (hx : ∀ u ∈ lowerPart (k := k) d (-1), killingForm k L x u = 0) :
    x ∈ lowerPart (k := k) d 0 := by
  have hpair : ∀ (n : ℤ) (z : L), killingForm k L (component d htop n x) z =
      killingForm k L x (component d htop (-n) z) := fun n z ↦ by
    rw [← killingForm_component d htop (component_mem d htop n x), LieModule.traceForm_comm k L L x,
      LieModule.traceForm_comm k L L (component d htop n x)]
    have h := killingForm_component d htop (component_mem d htop (-n) z) x
    rwa [neg_neg] at h
  obtain ⟨s, -, hs⟩ := exists_finset_sum_component d htop
  rw [← hs x]
  refine sum_mem fun n _ ↦ ?_
  rcases le_or_gt n 0 with hn | hn
  · exact weightPiece_le_lowerPart d hn (component_mem d htop n x)
  · rw [show component d htop n x = 0 from (IsKilling.killingForm_nondegenerate k L).1 _ fun z ↦ by
      rw [hpair]
      exact hx _ (weightPiece_le_lowerPart d (by omega) (component_mem d htop _ z))]
    exact zero_mem _

end Graded

namespace IsPrincipalFrame

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [IsKilling k (PointDerivation k H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {ι Y : Type*} [AddCommGroup Y] [Finite ι] {R : RootDatum ι X Y} [R.IsReduced]
  {F : RootDecomposition φ R} {b : R.Base} {y : PointDerivation k (AddMonoidAlgebra k X)}
  {e f : PointDerivation k H} (hF : IsPrincipalFrame F b y e)
  (t : IsSl2Triple (PointDerivation.map φ y) e f) {P : PointDerivation k H → k}
  (hP : P ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions)
  (x : PointDerivation k (AddMonoidAlgebra k X))

include hF t hP

/-- The gradient of an invariant function at `e + x` pairs with the torus as the differential of
the restriction to the torus. -/
theorem killingForm_gradient_map (z : PointDerivation k (AddMonoidAlgebra k X)) :
    killingForm k _ (gradient P (e + PointDerivation.map φ x)) (PointDerivation.map φ z) =
      differential (fun x ↦ P (PointDerivation.map φ x)) x z := by
  have h : IsDifferential (fun x ↦ P (PointDerivation.map φ x)) fun x ↦
      differential P (e + PointDerivation.map φ x) ∘ₗ (PointDerivation.map φ).toLinearMap :=
    fun x z ↦ by
      obtain ⟨p, hp, hp1⟩ := isDifferential_differential hP.1 (e + PointDerivation.map φ x)
        (PointDerivation.map φ z)
      refine ⟨p, fun c ↦ ?_, hp1⟩
      rw [hp, add_assoc, ← map_smul, ← map_add,
        hF.apply_e_add_map t hasExponentials_adjointRepresentation hP]
  rw [killingForm_gradient, differential_eq h]
  rfl

/-- The gradient of an invariant function at `e + x` has no components of negative degree. -/
theorem gradient_mem_lowerPart : gradient P (e + PointDerivation.map φ x) ∈
    lowerPart (k := k) (halfNeutral k (-PointDerivation.map φ y)) 0 := by
  refine mem_lowerPart_zero_of_killingForm_eq_zero _
    (iSup_weightPiece_halfNeutral_neg hF.iSup_weightPiece_eq_top) fun u hu ↦ ?_
  obtain ⟨p, hp, hp1⟩ := isDifferential_differential hP.1 (e + PointDerivation.map φ x) u
  have h : p = Polynomial.C (P (PointDerivation.map φ x)) := Polynomial.funext fun c ↦ by
    rw [hp, add_right_comm, Polynomial.eval_C]
    exact hF.apply_add_map hasExponentials_adjointRepresentation hP (add_mem
      (weightPiece_le_lowerPart _ le_rfl (f_mem_weightPiece t.symm))
      (Submodule.smul_mem _ c hu)) x
  rw [killingForm_gradient, ← hp1, h, Polynomial.coeff_C_of_ne_zero one_ne_zero]

/-- **The eigenvalues of the gradients of invariant functions.**  A linear form on a representation
that vanishes on the images of the elements of positive degree and has the weight `m` for the torus
is an eigenvector of the gradient of `P` at `e + x`.  The eigenvalue is the derivative at `x` of the
restriction of `P` to the torus along the vector that represents `m`. -/
theorem apply_lieAction_gradient {V : FDComod k H} {ψ : V →ₗ[k] k}
    (hψ : ∀ u ∈ lowerPart (k := k) (halfNeutral k (-PointDerivation.map φ y)) (-1), ∀ v,
      ψ (V.lieAction u v) = 0) {m : Dual k (PointDerivation k (AddMonoidAlgebra k X))}
    (hm : ∀ z v, ψ (V.lieAction (PointDerivation.map φ z) v) = m z * ψ v)
    {w : PointDerivation k (AddMonoidAlgebra k X)}
    (hw : ∀ z, killingForm k _ (PointDerivation.map φ w) (PointDerivation.map φ z) = m z) (v : V) :
    ψ (V.lieAction (gradient P (e + PointDerivation.map φ x)) v) =
      differential (fun x ↦ P (PointDerivation.map φ x)) x w * ψ v := by
  have htop := iSup_weightPiece_halfNeutral_neg (k := k) hF.iSup_weightPiece_eq_top
  have h1 := component_mem _ htop 0 (gradient P (e + PointDerivation.map φ x))
  have h2 := sub_component_mem _ htop (hF.gradient_mem_lowerPart t hP x)
  rw [weightPiece_halfNeutral_neg, neg_zero, hF.weightPiece_zero] at h1
  obtain ⟨z, hz⟩ := h1
  rw [← hz, zero_sub] at h2
  have h3 := hψ _ h2 v
  rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at h3
  rw [h3]
  change ψ (V.lieAction (PointDerivation.map φ z) v) = _
  have hw0 : PointDerivation.map φ w ∈
      weightPiece (k := k) (halfNeutral k (-PointDerivation.map φ y)) 0 := by
    rw [weightPiece_halfNeutral_neg, neg_zero]
    exact map_mem_weightPiece_zero w
  have h4 := killingForm_component _ htop hw0 (gradient P (e + PointDerivation.map φ x))
  rw [neg_zero, ← hz] at h4
  rw [hm, ← hw, ← hF.killingForm_gradient_map t hP, LieModule.traceForm_comm k _ _ (gradient _ _)]
  exact congrArg (· * ψ v) h4

end IsPrincipalFrame

end FurtherTheory.KostantSection
