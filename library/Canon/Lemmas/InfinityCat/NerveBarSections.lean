import Canon.Lemmas.AlgebraicTopology.LoopObject
import Canon.Lemmas.Algebra.Homology.ResolutionMaps
import Canon.Lemmas.DerivedGeometry.AnimatedDG.SphereFilling
import Canon.Lemmas.InfinityCat.NerveBarResolution
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# The sections of a simplicial diagram of modules over chains

For a simplicial diagram of modules `G` on a small category `I`, the simplicial group of maps out
of the free modules on chains over objects times simplices.  These are the sections over the nerve
of `I` of the relative nerve of `G`.

## Main definitions

* `InfinityCat.RelativeNerve.sectionsGroup`
* `InfinityCat.RelativeNerve.sectionAt`
-/

universe v u

open CategoryTheory Limits SSet Simplicial Opposite AlgebraicTopology MonoidalCategory
  InfinityCat.Monadicity

noncomputable section

namespace InfinityCat.RelativeNerve

variable (k : Type v) [Ring k] (I : Type u) [SmallCategory I]

/-- The chains over objects times simplices. -/
def timesSimplex : SimplexCategory ⥤ SimplicialObject (I ⥤ Type u) :=
  stdSimplex.{u} ⋙ tensoringRight SSet.{u} ⋙
    (Functor.whiskeringLeft I SSet.{u} SSet.{u}).obj (overSimplices (𝟙 (nerve I))) ⋙
      flipFunctor _ _ _

/-- The free modules on chains over objects times simplices. -/
def barTimes : SimplexCategory ⥤ SimplicialObject (I ⥤ ModuleCat.{max u v} k) :=
  timesSimplex I ⋙ (SimplicialObject.whiskering _ _).obj
    ((Functor.whiskeringRight I _ _).obj (freeModule.{v, u} k))

variable {k I}

/-- The generator given by a chain over `i` and an operator. -/
def gen {n j : SimplexCategory} {i : I} (x : OverSimplex (𝟙 (nerve I)) i n) (s : n ⟶ j) :
    (((barTimes k I).obj j).obj (op n)).obj i :=
  Finsupp.single (x, stdSimplex.objEquiv.symm s) 1

variable {G G' : SimplicialObject (I ⥤ ModuleCat.{max u v} k)}

/-- Maps out of chains times a simplex agree if they agree on generators. -/
theorem barTimes_hom_ext {j : SimplexCategory} {f g : (barTimes k I).obj j ⟶ G}
    (h : ∀ n i (x : OverSimplex (𝟙 (nerve I)) i n) (s : n ⟶ j),
      (f.app (op n)).app i (gen x s) = (g.app (op n)).app i (gen x s)) : f = g := by
  refine NatTrans.ext (funext fun n => NatTrans.ext (funext fun i => ?_))
  refine freeModule_hom_ext k fun p => ?_
  exact h n.unop i p.1 (stdSimplex.objEquiv p.2)

/-- Restricting a generator along an operator of simplices. -/
theorem barTimes_obj_map_gen {n n' j : SimplexCategory} (θ : n' ⟶ n) {i : I}
    (x : OverSimplex (𝟙 (nerve I)) i n) (s : n ⟶ j) :
    (((barTimes k I).obj j).map θ.op).app i (gen x s) = gen (x.restrict θ) (θ ≫ s) :=
  Finsupp.mapDomain_single

/-- Pushing a generator along a morphism of `I`. -/
theorem barTimes_obj_obj_map_gen {n j : SimplexCategory} {i i' : I} (g : i ⟶ i')
    (x : OverSimplex (𝟙 (nerve I)) i n) (s : n ⟶ j) :
    (((barTimes k I).obj j).obj (op n)).map g (gen x s) = gen ⟨x.simplex, x.hom ≫ g⟩ s :=
  Finsupp.mapDomain_single

/-- Changing the simplex of a generator. -/
theorem barTimes_map_gen {n j j' : SimplexCategory} (φ : j ⟶ j') {i : I}
    (x : OverSimplex (𝟙 (nerve I)) i n) (s : n ⟶ j) :
    (((barTimes k I).map φ).app (op n)).app i (gen x s) = gen x (s ≫ φ) :=
  Finsupp.mapDomain_single

/-- A linear combination at a generator. -/
theorem linearCombination_gen {n j : SimplexCategory} {i : I} {M : Type (max u v)} [AddCommMonoid M]
    [Module k M] (f : OverSimplex (𝟙 (nerve I)) i n × (stdSimplex.{u}.obj j).obj (op n) → M)
    (x : OverSimplex (𝟙 (nerve I)) i n) (s : n ⟶ j) :
    Finsupp.linearCombination k f (gen (k := k) x s) = f (x, stdSimplex.objEquiv.symm s) :=
  (Finsupp.linearCombination_single k 1 _).trans (one_smul k _)

/-- The map out of chains times a simplex with given values on generators. -/
def descBarTimes {j : SimplexCategory}
    (f : ∀ n i, OverSimplex (𝟙 (nerve I)) i n → (n ⟶ j) → (G.obj (op n)).obj i)
    (hI : ∀ n ⦃i i' : I⦄ (g : i ⟶ i') x s,
      (G.obj (op n)).map g (f n i x s) = f n i' ⟨x.simplex, x.hom ≫ g⟩ s)
    (hΔ : ∀ ⦃n n'⦄ (θ : n' ⟶ n) i (x : OverSimplex (𝟙 (nerve I)) i n) s,
      (G.map θ.op).app i (f n i x s) = f n' i (x.restrict θ) (θ ≫ s)) :
    (barTimes k I).obj j ⟶ G where
  app n :=
    { app := fun i => ModuleCat.ofHom (Finsupp.linearCombination k
        fun p : OverSimplex (𝟙 (nerve I)) i n.unop × (Δ[j.len] : SSet.{u}).obj n =>
          f n.unop i p.1 (stdSimplex.objEquiv p.2))
      naturality := fun i i' g => freeModule_hom_ext k fun p => by
        obtain ⟨x, s⟩ := p
        obtain ⟨s, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
        change Finsupp.linearCombination k _ ((((barTimes k I).obj j).obj n).map g (gen x s)) =
          (G.obj n).map g (Finsupp.linearCombination k _ (gen x s))
        refine (congrArg _ (barTimes_obj_obj_map_gen g x s)).trans ?_
        exact (linearCombination_gen _ _ _).trans
          ((hI n.unop g x s).symm.trans (congrArg _ (linearCombination_gen
            (fun p => f n.unop i p.1 (stdSimplex.objEquiv p.2)) x s).symm)) }
  naturality n n' θ := by
    refine NatTrans.ext (funext fun i => freeModule_hom_ext k fun p => ?_)
    obtain ⟨x, s⟩ := p
    obtain ⟨s, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
    change Finsupp.linearCombination k _ ((((barTimes k I).obj j).map θ).app i (gen x s)) =
      (G.map θ).app i (Finsupp.linearCombination k _ (gen x s))
    refine (congrArg _ (barTimes_obj_map_gen θ.unop x s)).trans ?_
    exact (linearCombination_gen _ _ _).trans
      ((hΔ θ.unop i x s).symm.trans (congrArg _ (linearCombination_gen
            (fun p => f n.unop i p.1 (stdSimplex.objEquiv p.2)) x s).symm))

/-- The described map on a generator. -/
@[simp]
theorem descBarTimes_gen {j : SimplexCategory}
    (f : ∀ n i, OverSimplex (𝟙 (nerve I)) i n → (n ⟶ j) → (G.obj (op n)).obj i) (hI hΔ)
    {n : SimplexCategory} {i : I} (x : OverSimplex (𝟙 (nerve I)) i n) (s : n ⟶ j) :
    ((descBarTimes f hI hΔ).app (op n)).app i (gen x s) = f n i x s :=
  (Finsupp.linearCombination_single k 1 _).trans (one_smul k _)

variable (G)

/-- The group of sections over a simplex: maps out of chains over objects times the simplex. -/
def sectionsOn (n : SimplexCategoryᵒᵖ) : AddCommGrpCat.{max u v} :=
  ((barTimes k I).op ⋙ preadditiveYoneda.obj G).obj n

/-- The simplicial group of sections: maps out of chains over objects times simplices. -/
def sectionsGroup : SimplicialObject AddCommGrpCat.{max u v} where
  obj := sectionsOn G
  map := ((barTimes k I).op ⋙ preadditiveYoneda.obj G).map
  map_id := ((barTimes k I).op ⋙ preadditiveYoneda.obj G).map_id
  map_comp := ((barTimes k I).op ⋙ preadditiveYoneda.obj G).map_comp

variable {G}

/-- The value of a section at a generator. -/
def value {j : SimplexCategory} (z : (sectionsGroup G).obj (op j)) {n : SimplexCategory} {i : I}
    (x : OverSimplex (𝟙 (nerve I)) i n) (s : n ⟶ j) : (G.obj (op n)).obj i :=
  (((show (barTimes k I).obj j ⟶ G from z)).app (op n)).app i (gen x s)

/-- Sections are equal if their values are. -/
theorem section_ext {j : SimplexCategory} {z w : (sectionsGroup G).obj (op j)}
    (h : ∀ n i (x : OverSimplex (𝟙 (nerve I)) i n) (s : n ⟶ j), value z x s = value w x s) :
    z = w :=
  barTimes_hom_ext h

/-- The values of a restricted section. -/
@[simp]
theorem value_map {j j' : SimplexCategory} (φ : j' ⟶ j) (z : (sectionsGroup G).obj (op j))
    {n : SimplexCategory} {i : I} (x : OverSimplex (𝟙 (nerve I)) i n) (s : n ⟶ j') :
    value ((sectionsGroup G).map φ.op z) x s = value z x (s ≫ φ) :=
  congrArg ((((show (barTimes k I).obj j ⟶ G from z)).app (op n)).app i) (barTimes_map_gen φ x s)

/-- The values of a section are natural in the simplex. -/
theorem map_value {j n n' : SimplexCategory} (z : (sectionsGroup G).obj (op j)) (θ : n' ⟶ n)
    {i : I} (x : OverSimplex (𝟙 (nerve I)) i n) (s : n ⟶ j) :
    (G.map θ.op).app i (value z x s) = value z (x.restrict θ) (θ ≫ s) := by
  have h := congr($((show (barTimes k I).obj j ⟶ G from z).naturality θ.op))
  have h' := congr(($h).app i (gen x s))
  exact h'.symm.trans (congrArg _ (barTimes_obj_map_gen θ x s))

/-- The values of a section are natural in the object. -/
theorem obj_map_value {j n : SimplexCategory} (z : (sectionsGroup G).obj (op j)) {i i' : I}
    (g : i ⟶ i') (x : OverSimplex (𝟙 (nerve I)) i n) (s : n ⟶ j) :
    (G.obj (op n)).map g (value z x s) = value z ⟨x.simplex, x.hom ≫ g⟩ s := by
  have h := congr($(((show (barTimes k I).obj j ⟶ G from z).app (op n)).naturality g) (gen x s))
  exact h.symm.trans (congrArg _ (barTimes_obj_obj_map_gen g x s))

variable (i₀ : I)

/-- The vertex `i₀` over itself, in any dimension. -/
def pointSimplex (n : SimplexCategory) : OverSimplex (𝟙 (nerve I)) i₀ n :=
  (vertexOver i₀).restrict (SimplexCategory.const n ⦋0⦌ 0)

/-- Restricting the point gives the point. -/
@[simp]
theorem pointSimplex_restrict {n n' : SimplexCategory} (θ : n' ⟶ n) :
    (pointSimplex i₀ n).restrict θ = pointSimplex i₀ n' := by
  rw [pointSimplex, OverSimplex.restrict_restrict]
  exact congrArg _ (SimplexCategory.Hom.ext _ _ rfl)

variable (G) in
/-- The values at an object, as a simplicial group. -/
abbrev valuesAt : SimplicialObject AddCommGrpCat.{max u v} :=
  (G ⋙ (evaluation I _).obj i₀) ⋙ forget₂ (ModuleCat.{max u v} k) AddCommGrpCat.{max u v}

variable (G) in
/-- Evaluation of sections at a point. -/
def sectionAt : sectionsGroup G ⟶ valuesAt G i₀ where
  app j := AddCommGrpCat.ofHom
    { toFun := fun z => value (j := j.unop) z (pointSimplex i₀ j.unop) (𝟙 _)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  naturality j j' φ := by
    ext z
    change value ((sectionsGroup G).map φ z) (pointSimplex i₀ j'.unop) (𝟙 j'.unop) =
      (G.map φ).app i₀ (value (j := j.unop) z (pointSimplex i₀ j.unop) (𝟙 _))
    refine (value_map φ.unop z _ _).trans ?_
    refine Eq.trans ?_ (map_value (j := j.unop) z φ.unop _ _).symm
    rw [pointSimplex_restrict, Category.id_comp, Category.comp_id]

end InfinityCat.RelativeNerve
