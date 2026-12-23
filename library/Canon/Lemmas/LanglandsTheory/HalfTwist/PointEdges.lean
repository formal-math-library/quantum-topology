import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily
import Canon.Lemmas.DerivedGeometry.AlgebraLocus
import Canon.Lemmas.LanglandsStatement.TrivialGroupGrassmannian

/-!
# Edges of the local Hecke spaces with roots over maps of algebras

A morphism of chains with roots over an edge of animated algebras is an edge of the local Hecke
spaces.  For the trivial group every point over one colour of Hecke kind has an edge along every
edge of animated algebras, and some of them lie over maps of algebras that are not injective.

## Main results

* `LanglandsTheory.exists_rootedEdge`: the edge of a morphism of chains with roots.
* `LanglandsTheory.exists_trivialChainEdge`: base change of chains along a map of algebras.
* `LanglandsTheory.exists_trivialPointEdge`: base change along every edge of animated algebras.
* `LanglandsTheory.exists_pointEdge_not_injective`: one over a map that is not injective.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry DerivedGeometry InfinityCat LanglandsStatement
  LanglandsStatement.FactorisationOperation
open scoped Polynomial

noncomputable section

namespace LanglandsTheory

/-- A morphism of chains with roots over the reduced components of an edge of animated algebras
gives an edge of the local Hecke spaces over it. -/
theorem exists_rootedEdge {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {A B : RootedChainPoint.{u, u + 1} k H X} (f : A ⟶ B)
    (o : (nerve FactorisationOperation.{u + 1}) _⦋1⦌) (a : (animatedAlgebras k) _⦋1⦌)
    (h : (reducedChains (k := k)).app (op ⦋1⦌) (o, a) =
      (nerveMap (RootedChainPoint.toBase k H X)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :
    ∃ e : (automorphicPoints k H X).left _⦋1⦌,
      (automorphicPoints.toChains k H X).app _ e = ComposableArrows.mk₁ f ∧
        (automorphicPoints.toAlgebras k H X).app _ e = a := by
  let z : (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k) _⦋1⦌ := (o, a)
  let c : (nerve (RootedChainPoint.{u, u + 1} k H X)) _⦋1⦌ := ComposableArrows.mk₁ f
  have e : SSet.yonedaEquiv.symm z ≫ reducedChains (k := k) =
      SSet.yonedaEquiv.symm c ≫ nerveMap (RootedChainPoint.toBase k H X) :=
    (SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg _ h).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
  exact ⟨SSet.yonedaEquiv (pullback.lift _ _ e),
    (congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ e)).trans (Equiv.apply_symm_apply _ c),
    congrArg Prod.snd ((congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ e)).trans
      (Equiv.apply_symm_apply _ z))⟩

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- A constant edge of operations with an edge of algebras, as one edge of pairs. -/
theorem mk₁_id_prod {C D : Type*} [Category C] [Category D] {o : C} (c : ComposableArrows D 1)
    (f : ((o, c.obj 0) : C × D) ⟶ (o, c.obj 1)) (h₁ : f.1 = 𝟙 o) (h₂ : f.2 = c.map' 0 1) :
    ((ComposableArrows.mk₁ (𝟙 o)).prod' c : ComposableArrows (C × D) 1) =
      ComposableArrows.mk₁ f :=
  ComposableArrows.ext₁ rfl rfl (by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact Prod.ext h₁.symm h₂.symm)

/-- **Base change of the chains of the trivial group** over a colour of Hecke kind along a map of
algebras. -/
theorem exists_trivialChainEdge (n : ℕ) (c : ComposableArrows (CommAlgCat.{u} k) 1)
    (x : Fin (n + 1) → (testScheme (c.obj 0) ⟶ X)) :
    ∃ (y : Fin (n + 1) → (testScheme (c.obj 1) ⟶ X))
      (f : TrivialGroupChain.rooted (identity (FactorisationColour.whole n true)) x
          (fun _ _ h => absurd trivial h) ⟶
        TrivialGroupChain.rooted (identity (FactorisationColour.whole n true)) y
          (fun _ _ h => absurd trivial h)),
      f.chain.map = c.map' 0 1 ∧
      ((ComposableArrows.mk₁
          (𝟙 (identity.{u + 1} (FactorisationColour.whole n true)))).prod' c :
        ComposableArrows (OperationWithAlgebra k) 1) =
          ComposableArrows.mk₁ ((RootedChainPoint.toBase k k X).map f) := by
  have : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k k)) (L : Set (Label A.operation))
      (m : ChainNode A.operation), Subsingleton (A.SectionsOn L m) :=
    TrivialGroupChain.subsingleton_sectionsOn
  have : Subsingleton (HopfAlgebra.PointDerivation k k) := ⟨fun D E => by
    first
      | exact @Derivation.ext _ _ _ _ _ _ _ _ _ D E fun x =>
          (@Derivation.map_algebraMap _ _ _ _ _ _ _ _ _ D x).trans
            (@Derivation.map_algebraMap _ _ _ _ _ _ _ _ _ E x).symm
      | (obtain ⟨f, hf⟩ := D
         obtain ⟨g, hg⟩ := E
         have h₁ : f 1 = 0 := by simpa using hf 1 1
         have h₂ : g 1 = 0 := by simpa using hg 1 1
         obtain rfl : f = g :=
           congrArg WithConv.toConv (LinearMap.ext_ring (h₁.trans h₂.symm))
         rfl)⟩
  let g : c.obj 0 ⟶ c.obj 1 := c.map' 0 1
  obtain ⟨φ, hφ, -⟩ := TrivialGroupChain.exists_hom
    (TrivialGroupChain.isTrivialised_grassmannianPoint x)
    (TrivialGroupChain.isTrivialised_grassmannianPoint fun i => testHom g ≫ x i)
    (TrivialGroupChain.isGenerator_grassmannianPoint x)
    (TrivialGroupChain.isGenerator_grassmannianPoint fun i => testHom g ≫ x i) g
    fun i => congrArg (fun j => testHom g ≫ x j) (labelMap_id i).symm
  exact ⟨_, φ.hom, hφ, mk₁_id_prod c ((RootedChainPoint.toBase k k X).map φ.hom)
    φ.operation_eq hφ⟩

/-- **Base change of the points of the trivial group** over a colour of Hecke kind along every
edge of animated algebras. -/
theorem exists_trivialPointEdge (n : ℕ) (a : (animatedAlgebras k) _⦋1⦌)
    (x : Fin (n + 1) → (testScheme (((animatedAlgebras.reducedPiZero k).app _ a :
      ComposableArrows (CommAlgCat.{u} k) 1).obj 0) ⟶ X)) :
    ∃ (y : Fin (n + 1) → (testScheme (((animatedAlgebras.reducedPiZero k).app _ a :
        ComposableArrows (CommAlgCat.{u} k) 1).obj 1) ⟶ X))
      (f : TrivialGroupChain.rooted (identity (FactorisationColour.whole n true)) x
          (fun _ _ h => absurd trivial h) ⟶
        TrivialGroupChain.rooted (identity (FactorisationColour.whole n true)) y
          (fun _ _ h => absurd trivial h))
      (e : (automorphicPoints k k X).left _⦋1⦌),
      f.chain.map = ((animatedAlgebras.reducedPiZero k).app _ a :
          ComposableArrows (CommAlgCat.{u} k) 1).map' 0 1 ∧
        (automorphicPoints.toChains k k X).app _ e = ComposableArrows.mk₁ f ∧
        (automorphicPoints.toAlgebras k k X).app _ e = a := by
  obtain ⟨y, f, hf, hc⟩ := exists_trivialChainEdge n
    ((animatedAlgebras.reducedPiZero k).app _ a : ComposableArrows (CommAlgCat.{u} k) 1) x
  obtain ⟨e, he, hea⟩ := exists_rootedEdge f
    (ComposableArrows.mk₁ (𝟙 (identity.{u + 1} (FactorisationColour.whole n true)))) a
    (hc.trans (nerveMap_app_mk₁ (RootedChainPoint.toBase k k X) f).symm)
  exact ⟨y, f, e, hf, he, hea⟩

/-- **An edge of the local Hecke space over a map of algebras that is not injective**: the fibre
at the origin of the constant point over the line. -/
theorem exists_pointEdge_not_injective (n : ℕ) (x₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ e : (automorphicPoints k k X).left _⦋1⦌,
      ¬ Function.Injective
        ((automorphicPoints.toChains k k X).app _ e : ComposableArrows _ 1).hom.chain.map.hom := by
  let g : CommAlgCat.of k k[X] ⟶ CommAlgCat.of k k :=
    CommAlgCat.ofHom (Polynomial.aeval (0 : k))
  let a : (animatedAlgebras k) _⦋1⦌ :=
    (animatedAlgebras.ofAlgebraFunctor k).app _ (ComposableArrows.mk₁ g)
  let c : ComposableArrows (CommAlgCat.{u} k) 1 := (animatedAlgebras.reducedPiZero k).app _ a
  obtain ⟨y, f, e, hf, he, -⟩ := exists_trivialPointEdge n a fun _ => toUnit _ ≫ x₀
  refine ⟨e, ?_⟩
  have hc : c = (ComposableArrows.mk₁ g ⋙ discretePiZero k) ⋙ CommAlgCat.nilradicalReduction k :=
    congrArg (fun φ : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶ nerve (CommAlgCat.{u} k) =>
      (φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g) : ComposableArrows (CommAlgCat.{u} k) 1) ⋙
        CommAlgCat.nilradicalReduction k) (ofAlgebraFunctor_piZero_eq k)
  have hne : ¬ Function.Injective (c.map' 0 1).hom := by
    rw [hc]
    intro hi
    let i := discretePiZeroIso k
    let r := (i.app (CommAlgCat.of k k[X])).inv.hom Polynomial.X
    have h0 : ((CommAlgCat.nilradicalReduction k).map ((discretePiZero k).map g)).hom
        (Ideal.Quotient.mk _ r) = 0 := by
      refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
      have := congrArg (fun φ => φ.hom Polynomial.X) (i.inv.naturality g)
      change ((discretePiZero k).map g).hom r ∈ _
      rw [show ((discretePiZero k).map g).hom r = (i.app _).inv.hom (g.hom Polynomial.X) from
        this.symm, show g.hom Polynomial.X = 0 from Polynomial.aeval_X _, map_zero]
      exact zero_mem _
    obtain ⟨m, hm⟩ := mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1
      (hi (h0.trans (map_zero _).symm)))
    have h := (map_pow (i.app (CommAlgCat.of k k[X])).hom.hom r m).symm.trans
      ((congrArg _ hm).trans (map_zero _))
    rw [show (i.app (CommAlgCat.of k k[X])).hom.hom r = Polynomial.X from
      congrArg (fun φ => φ.hom Polynomial.X) (i.app (CommAlgCat.of k k[X])).inv_hom_id] at h
    exact pow_ne_zero m (Polynomial.X_ne_zero (R := k)) h
  intro hi
  have hi' : Function.Injective f.chain.map.hom := Eq.mp
    (congrArg (fun v : ComposableArrows (RootedChainPoint.{u, u + 1} k k X) 1 =>
      Function.Injective v.hom.chain.map.hom) he) hi
  exact hne (hf ▸ hi')

end LanglandsTheory
