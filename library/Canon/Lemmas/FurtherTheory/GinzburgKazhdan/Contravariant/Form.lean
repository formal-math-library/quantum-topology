/-
The contravariant form of an irreducible representation for an involution of the group.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Contravariant.Weights
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gluing.Coefficients
import Canon.Lemmas.LinearAlgebra.CharpolyDual

/-!
# Contravariant forms

Let `θ` be an involution of a connected reductive group that agrees with `-1` on the values of the
invariant functions on the Lie algebra.  The dual of an irreducible representation `V`, read through
`θ`, has the same characteristic polynomials as `V`, so it is isomorphic to `V`.  The isomorphism is
a nondegenerate form on `V` for which the adjoint of `ξ` is `-θ ξ`.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_contravariantForm`: the form.
-/

noncomputable section

open CategoryTheory HopfAlgebra GarsideBaxter.MooreTachikawa RootPairing

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherTheory.GinzburgKazhdan

/-- The values of the characteristic polynomial of a linear family of endomorphisms are polynomial
functions. -/
theorem eval_charpoly_mem_polynomialFunctions {k V U : Type*} [Field k] [AddCommGroup V]
    [Module k V] [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    (π : V →ₗ[k] Module.End k U) (a : k) :
    (fun x ↦ (π x).charpoly.eval a) ∈ Module.polynomialFunctions k V := by
  let b := Module.finBasis k U
  let A : Matrix (Fin (Module.finrank k U)) (Fin (Module.finrank k U)) (V → k) := fun i j x ↦
    LinearMap.toMatrix b b (algebraMap k _ a - π x) i j
  have hA (i j) : A i j ∈ Module.polynomialFunctions k V := by
    have h : A i j = algebraMap k (V → k) (b.repr (a • b j) i) -
        (b.coord i ∘ₗ LinearMap.applyₗ (b j) ∘ₗ π : V →ₗ[k] k) := by
      ext x
      simp [A, LinearMap.toMatrix_apply]
    rw [h]
    exact sub_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have h : (fun x ↦ (π x).charpoly.eval a) = A.det := funext fun x ↦ by
    rw [LinearMap.eval_charpoly, ← LinearMap.det_toMatrix b]
    exact ((Pi.evalRingHom (fun _ : V ↦ k) x).map_det A).symm
  rw [h, Matrix.det_apply']
  exact sum_mem fun σ _ ↦ mul_mem (intCast_mem _ _) (prod_mem fun i _ ↦ hA _ _)

variable {G : ComplexAlgebraicGroup} {θ : GroupInvolution G}

/-- An involution that agrees with `-1` on invariant functions does so on the characteristic
polynomials of a representation. -/
theorem charpoly_lieAction_lie
    (hθ : ∀ F ∈ (lieAdjointRepresentation ℂ G.functions).polynomialInvariantFunctions,
      ∀ x, F (θ.lie x) = F (-x)) (V : FDComod ℂ G.functions) (ξ : G.LieAlg) :
    (V.lieAction (θ.lie ξ)).charpoly = (V.lieAction (-ξ)).charpoly :=
  Polynomial.funext fun a ↦ hθ (fun x ↦ (V.lieAction x).charpoly.eval a)
    ⟨eval_charpoly_mem_polynomialFunctions V.lieAction.toLinearMap a, fun g x ↦
      congrArg (Polynomial.eval a) (charpoly_action_adjointRepresentation g x V)⟩ ξ

/-- The dual of a representation, read through an involution. -/
theorem exists_dual_lie (θ : GroupInvolution G) (V : FDComod ℂ G.functions) :
    ∃ (D : FDComod ℂ G.functions) (e : D ≃ₗ[ℂ] Module.Dual ℂ V), ∀ ξ x v,
      e (D.lieAction ξ x) v = -e x (V.lieAction (θ.lie ξ) v) := by
  obtain ⟨D, e, he⟩ := exists_dual (FDComod.restrict (θ.hom : G.functions →ₗc[ℂ] G.functions) V)
  refine ⟨D, e, fun ξ x v ↦ (he (PointDerivation.toForm ℂ G.functions ξ) x v).trans
    ((congrArg (e x) ?_).trans (map_neg (e x) _))⟩
  have h : PointDerivation.toForm ℂ G.functions ξ ∘ₗ antipode ℂ =
      (-1 : ℂ) • PointDerivation.toForm ℂ G.functions ξ := LinearMap.ext fun a ↦
    (PointDerivation.toForm_antipode ξ a).trans (neg_one_smul ℂ _).symm
  rw [h, FDComod.act_smul]
  exact (neg_one_smul ℂ _).trans (congrArg (fun y ↦ -TensorProduct.rid ℂ V y)
    (LinearMap.lTensor_comp_apply V _ _ _).symm)

/-- **The contravariant form.**  An irreducible representation has a nondegenerate form for which
the adjoint of an element of the Lie algebra is its image under `-θ`. -/
theorem exists_contravariantForm [ConnectedSpace (PrimeSpectrum G.functions)]
    {X : Type*} [AddCommGroup X] [Module.Free ℤ X] {ι Y : Type*} [AddCommGroup Y] [Fintype ι]
    {P : RootDatum ι X Y} [P.IsReduced] {φ : G.functions →ₐc[ℂ] AddMonoidAlgebra ℂ X} {b : P.Base}
    (F : TriangularFrame φ b)
    (hθ : ∀ F ∈ (lieAdjointRepresentation ℂ G.functions).polynomialInvariantFunctions,
      ∀ x, F (θ.lie x) = F (-x)) (V : FDComod ℂ G.functions) [Simple V] :
    ∃ c : V ≃ₗ[ℂ] Module.Dual ℂ V, ∀ ξ u v,
      c (V.lieAction ξ u) v = -c u (V.lieAction (θ.lie ξ) v) := by
  obtain ⟨D, e, he⟩ := exists_dual_lie θ V
  have hchar (ξ : G.LieAlg) : (V.lieAction ξ).charpoly = (D.lieAction ξ).charpoly := by
    have h : D.lieAction ξ = e.symm.conj (V.lieAction (θ.lie (-ξ))).dualMap := by
      refine LinearMap.ext fun x ↦ e.injective (LinearMap.ext fun v ↦ ?_)
      rw [he]
      simp [LinearEquiv.conj_apply]
    rw [h, LinearEquiv.charpoly_conj, LinearMap.charpoly_dualMap, charpoly_lieAction_lie hθ,
      neg_neg]
  obtain ⟨g, hg⟩ := F.exists_equiv_of_charpoly_eq (M := V) (N := D) fun l ↦ hchar _
  exact ⟨g.trans e, fun ξ u v ↦ by
    rw [LinearEquiv.trans_apply, hg, he, LinearEquiv.trans_apply]⟩

end FurtherTheory.GinzburgKazhdan
