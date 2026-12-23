import Canon.Lemmas.LanglandsTheory.UnitAssociative.SpaceEdges

/-!
# Edges of the local Hecke spaces are morphisms of chains

Over an edge of the operations and the animated algebras the edges of the local Hecke spaces are the
morphisms of chains with roots over its image among the operations and the reduced algebras.

## Main results

* `LanglandsTheory.exists_edge_iff`: the edges between two points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement

namespace LanglandsTheory

/-- An arrow lies over another one when its image as an edge is that one. -/
theorem isHomLift_iff_nerveMap {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (p : C ⥤ D)
    {a b : C} (f : a ⟶ b) {S T : D} (g : S ⟶ T) :
    p.IsHomLift g f ↔
      (nerveMap p).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = ComposableArrows.mk₁ g := by
  constructor
  · intro h
    have h₀ := IsHomLift.domain_eq p g f
    have h₁ := IsHomLift.codomain_eq p g f
    have h₂ := IsHomLift.fac' p g f
    exact ComposableArrows.ext₁ h₀ h₁ h₂
  · intro h
    exact IsHomLift.of_fac' p _ _ (congrArg (fun c : ComposableArrows D 1 => c.left) h)
      (congrArg (fun c : ComposableArrows D 1 => c.right) h)
      (Functor.congr_hom h (homOfLE (Fin.zero_le (1 : Fin 2))))

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- **Edges are morphisms of chains**: over an edge `z` of the operations and the algebras two
points are joined by an edge exactly when their chains have a morphism over the image of `z`. -/
theorem exists_edge_iff {v w : (automorphicPoints k H X).left _⦋0⦌}
    {z : (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k) _⦋1⦌}
    (hv : (automorphicPoints k H X).hom.app _ v =
      (nerve FactorisationOperation ⊗ animatedAlgebras k).δ 1 z)
    (hw : (automorphicPoints k H X).hom.app _ w =
      (nerve FactorisationOperation ⊗ animatedAlgebras k).δ 0 z)
    {S T : OperationWithAlgebra k} {f : S ⟶ T}
    (hz : (reducedChains (k := k)).app _ z = ComposableArrows.mk₁ f) :
    (∃ e : (automorphicPoints k H X).left _⦋1⦌, (automorphicPoints k H X).left.δ 1 e = v ∧
      (automorphicPoints k H X).left.δ 0 e = w ∧ (automorphicPoints k H X).hom.app _ e = z) ↔
      ∃ m : ((automorphicPoints.toChains k H X).app _ v : ComposableArrows _ 0).left ⟶
          ((automorphicPoints.toChains k H X).app _ w : ComposableArrows _ 0).left,
        (RootedChainPoint.toBase k H X).IsHomLift f m := by
  constructor
  · rintro ⟨e, hv', hw', he⟩
    have hc := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := reducedChains (k := k)) (g := nerveMap (RootedChainPoint.toBase k H X))) (op ⦋1⦌)) e
    obtain ⟨A, B, m, hm⟩ := ComposableArrows.mk₁_surjective
      ((automorphicPoints.toChains k H X).app _ e)
    obtain rfl : ((automorphicPoints.toChains k H X).app _ v : ComposableArrows _ 0).left = A :=
      congrArg (fun c : ComposableArrows _ 0 => c.left)
        ((congrArg ((automorphicPoints.toChains k H X).app _) hv'.symm).trans
          ((SSet.δ_naturality_apply _ 1 e).trans (congrArg ((nerve _).δ 1) hm)))
    obtain rfl : ((automorphicPoints.toChains k H X).app _ w : ComposableArrows _ 0).left = B :=
      congrArg (fun c : ComposableArrows _ 0 => c.left)
        ((congrArg ((automorphicPoints.toChains k H X).app _) hw'.symm).trans
          ((SSet.δ_naturality_apply _ 0 e).trans (congrArg ((nerve _).δ 0) hm)))
    refine ⟨m, (isHomLift_iff_nerveMap _ m f).2 (Eq.trans ?_
      (hc.symm.trans ((congrArg ((reducedChains (k := k)).app _) he).trans hz)))⟩
    exact congrArg ((nerveMap (RootedChainPoint.toBase k H X)).app _) hm.symm
  · rintro ⟨m, hm⟩
    obtain ⟨e, he, hc⟩ := exists_pullbackSimplex (reducedChains (k := k))
      (nerveMap (RootedChainPoint.toBase k H X)) z (ComposableArrows.mk₁ m)
      (hz.trans ((isHomLift_iff_nerveMap _ m _).1 hm).symm)
    refine ⟨e, eq_of_pullback_projections ?_ ?_, eq_of_pullback_projections ?_ ?_, he⟩
    · exact (SSet.δ_naturality_apply _ 1 e).trans ((congrArg _ he).trans hv.symm)
    · exact (SSet.δ_naturality_apply _ 1 e).trans
        ((congrArg _ hc).trans (ComposableArrows.ext₀ rfl))
    · exact (SSet.δ_naturality_apply _ 0 e).trans ((congrArg _ he).trans hw.symm)
    · exact (SSet.δ_naturality_apply _ 0 e).trans
        ((congrArg _ hc).trans (ComposableArrows.ext₀ rfl))

/-- A morphism of chains with roots lies over a map of operations and one of algebras when its
morphism of chains lies over both. -/
theorem isHomLift_toBase_iff {A B : RootedChainPoint.{u, u + 1} k H X} (m : A ⟶ B)
    {ρ ρ' : FactorisationOperation.{u + 1}} {R R' : CommAlgCat.{u} k} {f : ρ ⟶ ρ'} {g : R ⟶ R'} :
    (RootedChainPoint.toBase k H X).IsHomLift
        ((f, g) : ((ρ, R) : OperationWithAlgebra k) ⟶ (ρ', R')) m ↔
      ChainPoint.toOperation.IsHomLift f (RootedChainPoint.Hom.chain m) ∧
        ChainPoint.toAlgebra.IsHomLift g (RootedChainPoint.Hom.chain m) := by
  constructor
  · intro h
    have h₀ := IsHomLift.domain_eq (RootedChainPoint.toBase k H X)
      ((f, g) : ((ρ, R) : OperationWithAlgebra k) ⟶ (ρ', R')) m
    have h₁ := IsHomLift.codomain_eq (RootedChainPoint.toBase k H X)
      ((f, g) : ((ρ, R) : OperationWithAlgebra k) ⟶ (ρ', R')) m
    obtain rfl : A.chain.operation = ρ := congrArg Prod.fst h₀
    obtain rfl : A.chain.algebra = R := congrArg Prod.snd h₀
    obtain rfl : B.chain.operation = ρ' := congrArg Prod.fst h₁
    obtain rfl : B.chain.algebra = R' := congrArg Prod.snd h₁
    have e := @IsHomLift.eq_of_isHomLift _ _ _ _ (RootedChainPoint.toBase k H X) A B (f, g) m h
    obtain rfl : f = ChainPoint.toOperation.map (RootedChainPoint.Hom.chain m) :=
      congrArg Prod.fst e
    obtain rfl : g = ChainPoint.toAlgebra.map (RootedChainPoint.Hom.chain m) := congrArg Prod.snd e
    exact ⟨IsHomLift.map _ _, IsHomLift.map _ _⟩
  · rintro ⟨h, h'⟩
    obtain rfl := IsHomLift.domain_eq ChainPoint.toOperation f (RootedChainPoint.Hom.chain m)
    obtain rfl := IsHomLift.domain_eq ChainPoint.toAlgebra g (RootedChainPoint.Hom.chain m)
    obtain rfl := IsHomLift.codomain_eq ChainPoint.toOperation f (RootedChainPoint.Hom.chain m)
    obtain rfl := IsHomLift.codomain_eq ChainPoint.toAlgebra g (RootedChainPoint.Hom.chain m)
    obtain rfl := IsHomLift.eq_of_isHomLift ChainPoint.toOperation f (RootedChainPoint.Hom.chain m)
    obtain rfl := IsHomLift.eq_of_isHomLift ChainPoint.toAlgebra g (RootedChainPoint.Hom.chain m)
    exact IsHomLift.map (RootedChainPoint.toBase k H X) m

end LanglandsTheory

end
