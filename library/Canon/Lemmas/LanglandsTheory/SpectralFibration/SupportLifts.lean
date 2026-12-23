import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart
import Canon.Lemmas.LanglandsSpectral.HK.Family.IncidenceLifts
import Canon.Lemmas.LanglandsTheory.SpectralFibration.SupportRelabelling

/-!
# Maps into the supports of Hecke operations

The supports over the tuples of Hecke operations are the full part of all pairs of a tuple and a
point on the vertices where the point counts. So a map into them is a map to the tuples and a map
to the points, over the same algebras, that counts at each vertex.

## Main results

* `LanglandsTheory.SpectralFibration.exists_support_lift`, `support_hom_ext`.
-/

universe u

open LanglandsSpectral
open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement ClassicalLanglands

noncomputable section

namespace LanglandsTheory.SpectralFibration

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {M : SSet.{u + 1}}

variable (X) in
/-- The chains of pairs of the supports. -/
abbrev supportPairs : (heckeSupport X).left ⟶ nerve (heckePairFunctor X).Elements :=
  pullback.snd _ _ ≫ nerveMap (heckeSupportProperty X).ι

variable (X) in
/-- The points of the supports. -/
abbrev supportPoints : (heckeSupport X).left ⟶
    nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements :=
  supportPairs X ≫ nerveMap (pairPointFunctor X)

variable (X) in
/-- The chains of tuples of the tuples. -/
abbrev tupleChains : (heckeTuples X).left ⟶ nerve (heckeTupleFunctor X).Elements :=
  pullback.snd _ _

variable (X) in
/-- The supports have the chains of tuples of their pairs. -/
theorem supportPairs_tuple :
    supportPairs X ≫ nerveMap (NatTrans.mapElements (heckePairTuple X)) =
      (heckeSupport X).hom ≫ tupleChains X :=
  ((pullback.lift_snd _ _ _).trans (Category.assoc _ _ _).symm).symm

variable (X) in
/-- The chain of a tuple lies over its operations and algebras. -/
theorem tupleChains_π :
    tupleChains X ≫ nerveMap (CategoryOfElements.π (heckeTupleFunctor X)) =
      (heckeTuples X).hom ≫ reducedHeckeChains :=
  pullback.condition.symm

variable (X) in
/-- The chain of pairs of a support lies over its operations and algebras. -/
theorem supportPairs_π :
    supportPairs X ≫ nerveMap (CategoryOfElements.π (heckePairFunctor X)) =
      (heckeSupport X).hom ≫ (heckeTuples X).hom ≫ reducedHeckeChains := by
  have h : (heckeSupport X).hom ≫ (heckeTuples X).hom = pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  refine Eq.trans ?_ ((congrArg (· ≫ reducedHeckeChains) h).symm.trans (Category.assoc _ _ _))
  exact ((pullback.condition (f := reducedHeckeChains (k := k)) (g := nerveMap
    ((heckeSupportProperty X).ι ⋙ CategoryOfElements.π (heckePairFunctor X)))).trans
      rfl).symm

/-- Maps into the supports with the same tuples and points are equal. -/
theorem support_hom_ext {f g : M ⟶ (heckeSupport X).left}
    (h : f ≫ (heckeSupport X).hom = g ≫ (heckeSupport X).hom)
    (h' : f ≫ supportPoints X = g ≫ supportPoints X) : f = g := by
  have hfst : (heckeSupport X).hom ≫ (heckeTuples X).hom = pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  have hι : f ≫ supportPairs X = g ≫ supportPairs X := by
    refine (isDiscreteLeftFibration_nerveMap_π _).hom_ext ?_ fun v => ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (supportPairs_π X)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
          ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (supportPairs_π X)).symm.trans
            (Category.assoc _ _ _).symm)))))
    · refine ComposableArrows.ext₀ (pair_ext ?_ ?_)
      · have e := congrArg (fun c : M ⟶ (heckeTuples X).left =>
          ((c ≫ tupleChains X).app _ v : ComposableArrows _ 0).obj 0) h
        simp only [Category.assoc, ← supportPairs_tuple] at e
        exact e
      · exact congrArg (fun c : M ⟶ nerve _ => (c.app _ v : ComposableArrows _ 0).obj 0) h'
  refine pullback.hom_ext ?_ (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _
    fun m => ?_))
  · exact (congrArg (f ≫ ·) hfst).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) hfst))))
  · have e := ConcreteCategory.congr_hom (NatTrans.congr_app hι d) m
    change ((f ≫ pullback.snd _ _).app d m : ComposableArrows _ _) ⋙ _ =
      ((g ≫ pullback.snd _ _).app d m : ComposableArrows _ _) ⋙ _ at e
    change ((f ≫ pullback.snd _ _).app d m : ComposableArrows _ _) =
      ((g ≫ pullback.snd _ _).app d m : ComposableArrows _ _)
    generalize ((f ≫ pullback.snd _ _).app d m : ComposableArrows _ _) = c at e ⊢
    generalize ((g ≫ pullback.snd _ _).app d m : ComposableArrows _ _) = c' at e ⊢
    have h₁ : ∀ (c : ComposableArrows (heckeSupportProperty X).FullSubcategory d.unop.len),
        c = (heckeSupportProperty X).lift
          (c ⋙ (heckeSupportProperty X).ι) fun i => (c.obj i).2 := fun _ => rfl
    refine (h₁ c).trans (Eq.trans ?_ (h₁ c').symm)
    congr 1

/-- A map to chains of tuples and a map to chains of points over the same algebras that counts
at each vertex is a map to the chains of pairs that count. -/
theorem exists_supported_chains (T : M ⟶ nerve (heckeTupleFunctor X).Elements)
    (z : M ⟶ nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements)
    (hz : z ≫ nerveMap (CategoryOfElements.π _) = T ≫ nerveMap (CategoryOfElements.π _) ≫
      nerveMap (CategoryTheory.Prod.snd _ _))
    (h : ∀ m : M _⦋0⦌, ∃ e : (heckePairFunctor X).Elements, heckeSupportProperty X e ∧
      (NatTrans.mapElements (heckePairTuple X)).obj e = nerveEquiv (T.app _ m) ∧
      (pairPointFunctor X).obj e = nerveEquiv (z.app _ m)) :
    ∃ c : M ⟶ nerve (heckeSupportProperty X).FullSubcategory,
      c ≫ nerveMap ((heckeSupportProperty X).ι ⋙
        NatTrans.mapElements (heckePairTuple X)) = T ∧
      c ≫ nerveMap ((heckeSupportProperty X).ι ⋙ pairPointFunctor X) = z := by
  choose e he het hez using h
  have hp := isDiscreteLeftFibration_nerveMap_π.{u, u + 1} (heckePairFunctor X)
  let e' : M _⦋0⦌ → (nerve.{u, u + 1} (heckePairFunctor X).Elements) _⦋0⦌ :=
    fun m => nerveEquiv.symm (e m)
  have he' : ∀ m, (nerveMap (CategoryOfElements.π (heckePairFunctor X))).app _ (e' m) =
      (T ≫ nerveMap (CategoryOfElements.π _)).app _ m := fun m =>
    ComposableArrows.ext₀ (congrArg Sigma.fst (het m))
  let μ : ∀ {n : SimplexCategory}, M.obj (op n) →
      (nerve.{u, u + 1} (heckePairFunctor X).Elements).obj (op n) :=
    fun {_} m => hp.liftSimplex (T ≫ nerveMap (CategoryOfElements.π _)) e' he' m
  have hT : ∀ {n : SimplexCategory} (m : M.obj (op n)),
      (nerveMap (NatTrans.mapElements (heckePairTuple X))).app _ (μ m) = T.app _ m := by
    intro n m
    have hl := hp.app_liftSimplex (T ≫ nerveMap (CategoryOfElements.π _)) e' he' m
    have h₀ := hp.start_liftSimplex (T ≫ nerveMap (CategoryOfElements.π _)) e' he' m
    change vertexOf (μ m) 0 = _ at h₀
    refine (isDiscreteLeftFibration_nerveMap_π _).simplex_ext ?_ ?_
    · exact hl
    · rw [vertexOf_app, h₀, vertexOf_app]
      exact ComposableArrows.ext₀ (het _)
  have hZ : ∀ {n : SimplexCategory} (m : M.obj (op n)),
      (nerveMap (pairPointFunctor X)).app _ (μ m) = z.app _ m := by
    intro n m
    have hl := hp.app_liftSimplex (T ≫ nerveMap (CategoryOfElements.π _)) e' he' m
    have h₀ := hp.start_liftSimplex (T ≫ nerveMap (CategoryOfElements.π _)) e' he' m
    change vertexOf (μ m) 0 = _ at h₀
    refine elements_chain_ext ?_ ?_
    · exact (congrArg ((nerveMap (CategoryTheory.Prod.snd HeckeOperation.{u}
        (CommAlgCat.{u} k))).app (op n)) hl).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hz _) m).symm
    · have h₀' := congrArg (fun x : (nerve.{u, u + 1} (heckePairFunctor X).Elements) _⦋0⦌ =>
        (pairPointFunctor X).obj (nerveEquiv x)) h₀
      refine h₀'.trans ((hez _).trans ?_)
      rw [← vertexOf_app]
      rfl
  have hE : ∀ f : M _⦋1⦌, vertexOf (μ f) 1 = e' (vertexOf f 1) := fun f => by
    refine ComposableArrows.ext₀ (pair_ext ?_ ?_)
    · exact (congrArg nerveEquiv (((vertexOf_app _ (μ f) 1).symm.trans
        (congrArg (fun c => vertexOf c (1 : Fin 2)) (hT f))).trans
        (vertexOf_app T f 1))).trans (het _).symm
    · exact (congrArg nerveEquiv (((vertexOf_app _ (μ f) 1).symm.trans
        (congrArg (fun c => vertexOf c (1 : Fin 2)) (hZ f))).trans
        (vertexOf_app z f 1))).trans (hez _).symm
  have hmem : ∀ {n : SimplexCategory} (m : M.obj (op n)) (i : Fin (n.len + 1)),
      heckeSupportProperty X ((μ m : ComposableArrows _ _).obj i) := by
    intro n m i
    have e₁ := congrArg nerveEquiv (hp.vertex_liftSimplex _ e' he' hE m i)
    rw [vertexOf_nerve, Equiv.apply_symm_apply] at e₁
    exact e₁.symm ▸ he _
  refine ⟨{
      app := fun d => ↾fun m => (heckeSupportProperty X).lift (μ (n := d.unop) m) (hmem m)
      naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun m => ?_ },
    NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun m => hT m),
    NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun m => hZ m)⟩
  have e₁ := ConcreteCategory.congr_hom ((hp.liftMap _ e' he' hE).naturality θ) m
  change μ (M.map θ m) = (nerve _).map θ (μ m) at e₁
  change (heckeSupportProperty X).lift (μ (n := d'.unop) (M.map θ m)) _ =
    (heckeSupportProperty X).lift ((nerve _).map θ (μ (n := d.unop) m)) _
  congr 1

/-- A map to the tuples and a map to the points over the same algebras that counts at
each vertex is a map into the supports. -/
theorem exists_support_lift (t : M ⟶ (heckeTuples X).left)
    (z : M ⟶ nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements)
    (hz : z ≫ nerveMap (CategoryOfElements.π _) = t ≫ tupleChains X ≫
      nerveMap (CategoryOfElements.π _) ≫ nerveMap (CategoryTheory.Prod.snd _ _))
    (h : ∀ m : M _⦋0⦌, ∃ e : (heckePairFunctor X).Elements, heckeSupportProperty X e ∧
      (NatTrans.mapElements (heckePairTuple X)).obj e =
        nerveEquiv ((t ≫ tupleChains X).app _ m) ∧
      (pairPointFunctor X).obj e = nerveEquiv (z.app _ m)) :
    ∃ ν : M ⟶ (heckeSupport X).left,
      ν ≫ (heckeSupport X).hom = t ∧ ν ≫ supportPoints X = z := by
  obtain ⟨c, hcT, hcz⟩ := exists_supported_chains (t ≫ tupleChains X) z
    (hz.trans (Category.assoc _ _ _).symm) h
  let ν : M ⟶ (heckeSupport X).left := pullback.lift (t ≫ (heckeTuples X).hom) c
    ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (tupleChains_π X).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hcT.symm).trans
        ((Category.assoc _ _ _).trans rfl)))))
  refine ⟨ν, pullback.hom_ext ?_ ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (ν ≫ ·) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_fst _ _ _))
  · exact (Category.assoc _ _ _).trans ((congrArg (ν ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
        hcT)))
  · refine Eq.trans ?_ hcz
    exact (congrArg (ν ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ nerveMap _ ≫ _) (pullback.lift_snd _ _ _)))

end LanglandsTheory.SpectralFibration
