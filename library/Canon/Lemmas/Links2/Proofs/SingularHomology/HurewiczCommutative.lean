import Canon.Lemmas.SingularHomology.HurewiczCircle
import Canon.Published2.Homology.HurewiczIso

/-!
# The first homology group of a space with commutative fundamental group

For a path-connected space whose fundamental group is isomorphic to a commutative group `G`,
`Hurewicz.homologyOneLinearEquivOfMulEquiv` identifies the first homology group with `G`.  It is the
inverse of the official Hurewicz isomorphism, followed by the isomorphism of the fundamental group
with `G`.

## Main result

* `Published2.Links.Hurewicz.homologyOneLinearEquivOfMulEquiv_eq`
-/

open AlgebraicTopology CategoryTheory Simplicial

universe v u

noncomputable section

namespace Published2.Links.Hurewicz

variable {X : Type u} [TopologicalSpace X]

/-- The chain of a simplex is natural in the coefficients. -/
theorem ιChainComplex_map_f {C : Type*} [Category C] [Limits.HasCoproducts.{u} C] [Preadditive C]
    (K : SSet.{u}) {A B : C} (θ : A ⟶ B) {n : ℕ} (s : K _⦋n⦌) :
    K.ιChainComplex (R := A) s ≫ (((SSet.chainComplexFunctor C).map θ).app K).f n =
      θ ≫ K.ιChainComplex s :=
  Limits.Sigma.ι_map (fun _ : K _⦋n⦌ => θ) s

/-- The homology class of a loop is natural in the coefficients: a map of coefficients that carries
one generator to the other carries one class of the loop to the other. -/
theorem map_loopClass {R : Type v} [CommRing R] {A B : ModuleCat.{max u v} R} (φ : A ≃ₗ[R] R)
    (ψ : B ≃ₗ[R] R) (θ : A ⟶ B) (hθ : θ (φ.symm 1) = ψ.symm 1) (x : X)
    (p : Additive (FundamentalGroup X x)) :
    (((singularHomologyFunctor (ModuleCat.{max u v} R) 1).map θ).app (TopCat.of X)).hom
      (Hurewicz.loopClass φ x p) = Hurewicz.loopClass ψ x p := by
  induction p using Additive.rec with | ofMul p =>
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  apply (ModuleCat.mono_iff_injective ((Hurewicz.chains X B).homologyι 1)).1 inferInstance
  refine Eq.trans ?_ (Hurewicz.homologyι_loopClass_mk ψ γ).symm
  let K := TopCat.toSSet.obj (TopCat.of X)
  let g := ((SSet.chainComplexFunctor (ModuleCat.{max u v} R)).map θ).app K
  refine (ConcreteCategory.congr_hom (HomologicalComplex.homologyι_naturality g 1)
    (Hurewicz.loopClass φ x (Additive.ofMul (FundamentalGroup.fromPath (.mk γ))))).trans ?_
  refine (congrArg (HomologicalComplex.opcyclesMap g 1).hom
    (Hurewicz.homologyι_loopClass_mk φ γ)).trans ?_
  refine (ConcreteCategory.congr_hom (HomologicalComplex.p_opcyclesMap g 1) _).trans ?_
  exact congrArg ((Hurewicz.chains X B).pOpcycles 1).hom
    ((ConcreteCategory.congr_hom (ιChainComplex_map_f K θ _) _).trans (congrArg _ hθ))

/-- The map on first homology from coefficients in a group `B` isomorphic to `ℤ` to the coefficients
of the official Hurewicz isomorphism. -/
def toUlift {B : ModuleCat.{u} ℤ} (ψ : B ≃ₗ[ℤ] ℤ) (X : Type u) [TopologicalSpace X] :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj B).obj (TopCat.of X) →ₗ[ℤ]
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
        (TopCat.of X) :=
  (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).map
    (ModuleCat.ofHom (ψ.trans ULift.moduleEquiv.symm).toLinearMap)).app (TopCat.of X)).hom

/-- **The first homology group of a space with commutative fundamental group.**  For every
path-connected space `X`, every isomorphism `e` of its fundamental group with a commutative group,
and all coefficients isomorphic to `ℤ`, the identification of `H₁(X)` with that group is the inverse
of the official Hurewicz isomorphism followed by `e`. -/
theorem homologyOneLinearEquivOfMulEquiv_eq [PathConnectedSpace X] {B : ModuleCat.{u} ℤ}
    (ψ : B ≃ₗ[ℤ] ℤ) {x : X} {G : Type*} [CommGroup G] (e : FundamentalGroup X x ≃* G)
    (c : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj B).obj (TopCat.of X)) :
    Hurewicz.homologyOneLinearEquivOfMulEquiv ψ e c =
      Additive.ofMul (Abelianization.lift e.toMonoidHom
        ((Homology.hurewiczIso x).symm (Multiplicative.ofAdd (toUlift ψ X c)))) := by
  obtain ⟨p, rfl⟩ := Hurewicz.loopClass_surjective ψ x c
  have h1 : toUlift ψ X (Hurewicz.loopClass ψ x p) =
      (Homology.hurewiczIso x (Abelianization.of p.toMul)).toAdd :=
    (map_loopClass ψ ULift.moduleEquiv _ (by simp) x p).trans
      (Homology.toAdd_hurewiczMap x p.toMul).symm
  rw [h1, ofAdd_toAdd, MulEquiv.symm_apply_apply, Abelianization.lift_apply_of]
  refine (congrArg (MulEquiv.toAdditive (e.abelianizationCongr.trans
    Abelianization.equivOfComm.symm)) ((Hurewicz.hurewiczAddEquiv ψ x).symm_apply_eq.2
      (Hurewicz.hurewiczAddEquiv_apply ψ x p.toMul).symm)).trans ?_
  exact congrArg Additive.ofMul (Abelianization.equivOfComm.symm_apply_apply (e p.toMul))

end Published2.Links.Hurewicz
