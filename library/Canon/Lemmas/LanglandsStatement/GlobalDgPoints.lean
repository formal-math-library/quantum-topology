import Canon.LanglandsStatement.GlobalAutomorphicPoints
import Canon.Lemmas.InfinityCat.PullbackCoproductClasses

/-!
# Dg points of the automorphic spaces from chains

A chain of an operation over the reduced quotient of a dg algebra is a dg point of the automorphic
spaces, and an endomorphism of a chain with roots over the identity of its operation and its algebra
is a loop, constant on the operation and on the dg algebra.

## Main results

* `LanglandsStatement.exists_globalVertex`
* `LanglandsStatement.exists_globalLoop`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory

noncomputable section

namespace LanglandsStatement

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

/-- A functor takes an arrow to its image. -/
theorem nerveMap_mk₁ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) {a a' : C}
    (g : a ⟶ a') :
    ((nerveMap F).app (op ⦋1⦌) (ComposableArrows.mk₁ g) : ComposableArrows D 1) =
      ComposableArrows.mk₁ (F.map g) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A degenerate chain of operations and animated algebras gives an identity. -/
theorem reducedHeckeChains_degenerate (x : HeckeOperation.{u}) (a : (animatedAlgebras k) _⦋0⦌)
    {B : CommAlgCat.{u} k}
    (hB : B = ((animatedAlgebras.reducedPiZero k).app _ a : ComposableArrows _ 0).left) :
    (reducedHeckeChains (k := k)).app (op ⦋1⦌)
        ((nerve HeckeOperation.{u} ⊗ animatedAlgebras k).σ 0 (ComposableArrows.mk₀ x, a)) =
      ComposableArrows.mk₁ (𝟙 ((x, B) : HeckeOperationWithAlgebra k)) := by
  refine (SSet.σ_naturality_apply (reducedHeckeChains (k := k)) (0 : Fin 1) _).trans ?_
  have h : (reducedHeckeChains (k := k)).app (op ⦋0⦌) (ComposableArrows.mk₀ x, a) =
      ComposableArrows.mk₀ ((x, B) : HeckeOperationWithAlgebra k) :=
    ComposableArrows.ext₀ (Prod.ext rfl hB.symm)
  exact (congrArg ((nerve _).σ 0) h).trans (nerve.σ₀_mk₀_eq _)

/-- A chain of an operation over the reduced quotient of a dg algebra is a dg point. -/
theorem exists_globalDgPoint {n : ℕ} {z : (nerve HeckeOperation.{u} ⊗ animatedAlgebras k) _⦋n⦌}
    {c : (nerve (HeckeChain χ hχ)) _⦋n⦌} {R : (DGAlgebra k) _⦋n⦌}
    (h : (reducedHeckeChains (k := k)).app _ z = (nerveMap (HeckeChain.toBase χ hχ)).app _ c)
    (hR : z.2 = (toAnimated k).app _ R) :
    ∃ e : (dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)) _⦋n⦌,
      (globalAutomorphicPoints.toChains χ hχ).app _
          ((pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ e) = c ∧
      (globalAutomorphicPoints χ hχ).hom.app _
          ((pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ e) = z ∧
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ e = R := by
  obtain ⟨v, hz, hc⟩ := exists_pullback_app _ _ h
  obtain ⟨e, he, hR'⟩ := exists_pullback_app (r₁ := globalAutomorphicPoints.toAlgebras χ hχ)
    (r₂ := toAnimated k) v R ((congrArg Prod.snd hz).trans hR)
  exact ⟨e, (congrArg _ he).trans hc, (congrArg _ he).trans hz, hR'⟩

/-- **Every chain over the reduced quotient of a dg algebra is a dg point.** -/
theorem exists_globalVertex (R : (DGAlgebra k) _⦋0⦌) (c : HeckeChain χ hχ)
    (hc : ((HeckeChain.toBase χ hχ).obj c).2 = ((animatedAlgebras.reducedPiZero k).app _
      ((toAnimated k).app _ R) : ComposableArrows _ 0).left) :
    ∃ e : (dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)) _⦋0⦌,
      (globalAutomorphicPoints.toChains χ hχ).app _
          ((pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ e) =
        ComposableArrows.mk₀ c ∧
      (globalAutomorphicPoints χ hχ).hom.app _
          ((pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ e) =
        (ComposableArrows.mk₀ ((HeckeChain.toBase χ hχ).obj c).1, (toAnimated k).app _ R) ∧
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ e = R :=
  exists_globalDgPoint (ComposableArrows.ext₀ (Prod.ext rfl hc.symm)) rfl

omit [Algebra.FiniteType k H] in
/-- An endomorphism over the identity of a chain is over that of its operation and algebra. -/
theorem toBase_map_eq_id {A : RootedGlobalChain.{u, u + 1} L} {f : A ⟶ A}
    (hf : (RootedGlobalChain.toChain L).map f = 𝟙 A.chain) :
    (RootedGlobalChain.toBase L).map f = 𝟙 _ :=
  let F : GlobalChain.{u, u + 1} X (hopfGroup k H) ⥤ HeckeOperationWithAlgebra k :=
    (GlobalChain.toOperation ⋙ ModuleOperation.toOperation).prod' GlobalChain.toAlgebra
  (congrArg F.map hf).trans (F.map_id _)

/-- A degenerate edge is that of its start. -/
theorem eq_σ_δ_of_eq_σ {Y : SSet.{u + 1}} {y : Y _⦋1⦌} {v : Y _⦋0⦌} (h : y = Y.σ 0 v) :
    y = Y.σ 0 (Y.δ 1 y) :=
  h.trans (congrArg (Y.σ 0) ((SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) v).symm.trans
    (congrArg (Y.δ 1) h.symm)))

/-- **An endomorphism of a chain with roots is a loop of dg points** over every dg algebra whose
reduced quotient is the algebra of the chain. -/
theorem exists_globalLoop (R : (DGAlgebra k) _⦋0⦌) {A : RootedGlobalChain.{u, u + 1} L}
    (hA : A.chain.algebra = ((animatedAlgebras.reducedPiZero k).app _
      ((toAnimated k).app _ R) : ComposableArrows _ 0).left)
    (f : A ⟶ A) (hf : (RootedGlobalChain.toBase L).map f = 𝟙 _) :
    ∃ e : (dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)) _⦋1⦌,
      (globalAutomorphicPoints.toChains χ hχ).app _
          ((pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ e) =
        ComposableArrows.mk₁ ((Collage.inclLeft (P := partMaps χ hχ)).map f) ∧
      (globalAutomorphicPoints χ hχ).hom.app _
          ((pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ e) =
        (nerve HeckeOperation.{u} ⊗ animatedAlgebras k).σ 0
          (ComposableArrows.mk₀ ((RootedGlobalChain.toBase L).obj A).1, (toAnimated k).app _ R) ∧
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ e =
        (DGAlgebra k).σ 0 R := by
  refine exists_globalDgPoint ?_ (SSet.σ_naturality_apply (toAnimated k) (0 : Fin 1) R).symm
  exact (reducedHeckeChains_degenerate _ _ hA).trans ((nerveMap_mk₁ (HeckeChain.toBase χ hχ)
    ((Collage.inclLeft (P := partMaps χ hχ)).map f)).trans (congrArg ComposableArrows.mk₁
      ((show (HeckeChain.toBase χ hχ).map ((Collage.inclLeft (P := partMaps χ hχ)).map f) =
        (RootedGlobalChain.toBase L).map f from rfl).trans hf))).symm

end LanglandsStatement

end
