import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Monoidal categories from chains

A diagram of categories over the opposite simplex category, with the level of points trivial and
the levels of chains of length at most four spanned by their spines, makes the category of chains
of length one monoidal: the product of two objects is the long edge of a chain of two, the factor
that comes last in the chain written first.

## Main definitions and results

* `HigherFusion.ChainDiagram`: the diagrams, with `Underlying` and its monoidal structure.
* `HigherFusion.ChainDiagram.compIso`: the comparison at a triangle of a chain.
* `HigherFusion.ChainDiagram.assocIso_eq`, `leftIso_eq`, `rightIso_eq`: the coherences at chains.
-/

open CategoryTheory Opposite MonoidalCategory Simplicial

universe v u

namespace HigherFusion

/-- A diagram of categories over the opposite simplex category whose level of points is trivial
and whose levels of chains of two, three and four edges are spanned by their spines, as far as
this is needed for a monoidal structure. -/
structure ChainDiagram where
  /-- The diagram. -/
  diagram : SimplexCategoryᵒᵖ ⥤ Cat.{v, u}
  /-- There is a point. -/
  nonempty_zero : Nonempty (diagram.obj (op ⦋0⦌))
  /-- Points are related by exactly one morphism. -/
  unique_zero : ∀ W W' : diagram.obj (op ⦋0⦌), Nonempty (Unique (W ⟶ W'))
  /-- Chains of two are pairs of edges. -/
  segal_two : ((diagram.map (SimplexCategory.δ (0 : Fin 3)).op).toFunctor.prod'
    (diagram.map (SimplexCategory.δ (2 : Fin 3)).op).toFunctor).IsEquivalence
  /-- Chains of three are spanned by triples of edges. -/
  essSurj_three : ((diagram.map (SimplexCategory.δ (0 : Fin 3) ≫
      SimplexCategory.δ (0 : Fin 4)).op).toFunctor.prod'
    ((diagram.map (SimplexCategory.δ (2 : Fin 3) ≫
        SimplexCategory.δ (0 : Fin 4)).op).toFunctor.prod'
      (diagram.map (SimplexCategory.δ (2 : Fin 3) ≫
        SimplexCategory.δ (3 : Fin 4)).op).toFunctor)).EssSurj
  /-- Maps of triples of edges lift to maps of chains of three. -/
  full_three : ((diagram.map (SimplexCategory.δ (0 : Fin 3) ≫
      SimplexCategory.δ (0 : Fin 4)).op).toFunctor.prod'
    ((diagram.map (SimplexCategory.δ (2 : Fin 3) ≫
        SimplexCategory.δ (0 : Fin 4)).op).toFunctor.prod'
      (diagram.map (SimplexCategory.δ (2 : Fin 3) ≫
        SimplexCategory.δ (3 : Fin 4)).op).toFunctor)).Full
  /-- Four edges are the spine of a chain of four. -/
  exists_four : ∀ w x y z : diagram.obj (op ⦋1⦌), ∃ W : diagram.obj (op ⦋4⦌),
    Nonempty ((diagram.map ((SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)) ≫
        SimplexCategory.δ (0 : Fin 5)).op).toFunctor.obj W ≅ w) ∧
    Nonempty ((diagram.map ((SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)) ≫
        SimplexCategory.δ (0 : Fin 5)).op).toFunctor.obj W ≅ x) ∧
    Nonempty ((diagram.map ((SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)) ≫
        SimplexCategory.δ (4 : Fin 5)).op).toFunctor.obj W ≅ y) ∧
    Nonempty ((diagram.map ((SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)) ≫
        SimplexCategory.δ (4 : Fin 5)).op).toFunctor.obj W ≅ z)

namespace ChainDiagram

variable (P : ChainDiagram.{v, u})

/-- The category of chains of a given length. -/
abbrev Level (m : SimplexCategory) : Type u := P.diagram.obj (op m)

/-- The category of chains of length one. -/
abbrev Underlying : Type u := P.diagram.obj (op ⦋1⦌)

/-- The functor of a map of simplices. -/
abbrev levelFunctor {m k : SimplexCategory} (h : k ⟶ m) : P.Level m ⥤ P.Level k :=
  (P.diagram.map h.op).toFunctor

/-- The functor that reads an edge. -/
def pr {m : SimplexCategory} (a : ⦋1⦌ ⟶ m) : P.Level m ⥤ P.Underlying :=
  (P.diagram.map a.op).toFunctor

variable {P} {m k : SimplexCategory}

/-- A triangle is determined by its three vertices. -/
theorem triangle_ext {f g : ⦋2⦌ ⟶ m} (h₀ : f.toOrderHom (0 : Fin 3) = g.toOrderHom (0 : Fin 3))
    (h₁ : f.toOrderHom (1 : Fin 3) = g.toOrderHom (1 : Fin 3))
    (h₂ : f.toOrderHom (2 : Fin 3) = g.toOrderHom (2 : Fin 3)) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j : Fin 3 =>
    match j with
    | 0 => h₀
    | 1 => h₁
    | 2 => h₂))

/-- An edge is determined by its two ends. -/
theorem edge_ext {f g : ⦋1⦌ ⟶ m} (h₀ : f.toOrderHom (0 : Fin 2) = g.toOrderHom (0 : Fin 2))
    (h₁ : f.toOrderHom (1 : Fin 2) = g.toOrderHom (1 : Fin 2)) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j : Fin 2 =>
    match j with
    | 0 => h₀
    | 1 => h₁))

/-- Composable maps of simplices give equal functors. -/
theorem levelFunctor_comp_pr (h : k ⟶ m) (a : ⦋1⦌ ⟶ k) {a' : ⦋1⦌ ⟶ m} (e : a ≫ h = a') :
    P.levelFunctor h ⋙ P.pr a = P.pr a' := by
  subst e
  exact (congrArg Cat.Hom.toFunctor (P.diagram.map_comp h.op a.op)).symm

/-- An edge of an image is the image edge. -/
def cmp (h : k ⟶ m) (a : ⦋1⦌ ⟶ k) {a' : ⦋1⦌ ⟶ m} (e : a ≫ h = a') :
    P.levelFunctor h ⋙ P.pr a ≅ P.pr a' :=
  eqToIso (levelFunctor_comp_pr h a e)

/-- The comparison of an edge of an image is an identity of objects. -/
theorem cmp_hom_app (h : k ⟶ m) (a : ⦋1⦌ ⟶ k) {a' : ⦋1⦌ ⟶ m} (e : a ≫ h = a') (W : P.Level m) :
    (cmp (P := P) h a e).hom.app W =
      eqToHom (Functor.congr_obj (levelFunctor_comp_pr h a e) W) :=
  eqToHom_app (levelFunctor_comp_pr h a e) W

section Pairs

/-- The two edges of a chain of two, the last one first. -/
abbrev spine₂ : P.Level ⦋2⦌ ⥤ P.Underlying × P.Underlying :=
  (P.pr (SimplexCategory.δ (0 : Fin 3))).prod' (P.pr (SimplexCategory.δ (2 : Fin 3)))

instance : (spine₂ (P := P)).IsEquivalence := P.segal_two

/-- A chain with two prescribed edges. -/
noncomputable def lift₂ (x y : P.Underlying) : P.Level ⦋2⦌ := spine₂.objPreimage (x, y)

/-- Its last edge. -/
noncomputable def fstIso (x y : P.Underlying) :
    (P.pr (SimplexCategory.δ (0 : Fin 3))).obj (lift₂ x y) ≅ x :=
  (CategoryTheory.Prod.fst P.Underlying P.Underlying).mapIso (spine₂.objObjPreimageIso (x, y))

/-- Its first edge. -/
noncomputable def sndIso (x y : P.Underlying) :
    (P.pr (SimplexCategory.δ (2 : Fin 3))).obj (lift₂ x y) ≅ y :=
  (CategoryTheory.Prod.snd P.Underlying P.Underlying).mapIso (spine₂.objObjPreimageIso (x, y))

/-- The map of chains of two with prescribed edges. -/
noncomputable def liftHom₂ {W W' : P.Level ⦋2⦌}
    (u : (P.pr (SimplexCategory.δ (0 : Fin 3))).obj W ⟶
      (P.pr (SimplexCategory.δ (0 : Fin 3))).obj W')
    (v : (P.pr (SimplexCategory.δ (2 : Fin 3))).obj W ⟶
      (P.pr (SimplexCategory.δ (2 : Fin 3))).obj W') : W ⟶ W' :=
  spine₂.preimage (Prod.mkHom u v)

@[simp] theorem pr_liftHom₂_fst {W W' : P.Level ⦋2⦌}
    (u : (P.pr (SimplexCategory.δ (0 : Fin 3))).obj W ⟶
      (P.pr (SimplexCategory.δ (0 : Fin 3))).obj W')
    (v : (P.pr (SimplexCategory.δ (2 : Fin 3))).obj W ⟶
      (P.pr (SimplexCategory.δ (2 : Fin 3))).obj W') :
    (P.pr (SimplexCategory.δ (0 : Fin 3))).map (liftHom₂ u v) = u :=
  congrArg Prod.fst (spine₂.map_preimage (Prod.mkHom u v))

@[simp] theorem pr_liftHom₂_snd {W W' : P.Level ⦋2⦌}
    (u : (P.pr (SimplexCategory.δ (0 : Fin 3))).obj W ⟶
      (P.pr (SimplexCategory.δ (0 : Fin 3))).obj W')
    (v : (P.pr (SimplexCategory.δ (2 : Fin 3))).obj W ⟶
      (P.pr (SimplexCategory.δ (2 : Fin 3))).obj W') :
    (P.pr (SimplexCategory.δ (2 : Fin 3))).map (liftHom₂ u v) = v :=
  congrArg Prod.snd (spine₂.map_preimage (Prod.mkHom u v))

/-- A map of chains of two is determined by its edges. -/
theorem level_two_ext {W W' : P.Level ⦋2⦌} {f g : W ⟶ W'}
    (h₀ : (P.pr (SimplexCategory.δ (0 : Fin 3))).map f =
      (P.pr (SimplexCategory.δ (0 : Fin 3))).map g)
    (h₁ : (P.pr (SimplexCategory.δ (2 : Fin 3))).map f =
      (P.pr (SimplexCategory.δ (2 : Fin 3))).map g) : f = g :=
  spine₂.map_injective (Prod.ext h₀ h₁)

/-- The map of chosen chains given by two morphisms. -/
noncomputable def pairMap {x x' y y' : P.Underlying} (f : x ⟶ x') (g : y ⟶ y') :
    lift₂ x y ⟶ lift₂ x' y' :=
  liftHom₂ ((fstIso x y).hom ≫ f ≫ (fstIso x' y').inv)
    ((sndIso x y).hom ≫ g ≫ (sndIso x' y').inv)

/-- The product: the long edge of a chain of two, whose last edge is the first factor. -/
noncomputable def tensor (x y : P.Underlying) : P.Underlying :=
  (P.pr (SimplexCategory.δ (1 : Fin 3))).obj (lift₂ x y)

/-- The product of two morphisms. -/
noncomputable def tensorMap {x x' y y' : P.Underlying} (f : x ⟶ x') (g : y ⟶ y') :
    tensor x y ⟶ tensor x' y' :=
  (P.pr (SimplexCategory.δ (1 : Fin 3))).map (pairMap f g)

/-- The product respects composition. -/
theorem tensorMap_comp {x x' x'' y y' y'' : P.Underlying} (f : x ⟶ x') (g : y ⟶ y')
    (f' : x' ⟶ x'') (g' : y' ⟶ y'') :
    tensorMap f g ≫ tensorMap f' g' = tensorMap (f ≫ f') (g ≫ g') :=
  ((P.pr (SimplexCategory.δ (1 : Fin 3))).map_comp _ _).symm.trans
    (congrArg _ (level_two_ext (by simp [pairMap]) (by simp [pairMap])))

/-- The product respects identities. -/
theorem tensorMap_id (x y : P.Underlying) : tensorMap (𝟙 x) (𝟙 y) = 𝟙 (tensor x y) :=
  (congrArg _ (level_two_ext (by simp [pairMap]) (by simp [pairMap]))).trans
    ((P.pr (SimplexCategory.δ (1 : Fin 3))).map_id _)

/-- The product of two isomorphisms. -/
@[simps]
noncomputable def tensorIso' {x x' y y' : P.Underlying} (f : x ≅ x') (g : y ≅ y') :
    tensor x y ≅ tensor x' y' where
  hom := tensorMap f.hom g.hom
  inv := tensorMap f.inv g.inv
  hom_inv_id := by rw [tensorMap_comp, f.hom_inv_id, g.hom_inv_id, tensorMap_id]
  inv_hom_id := by rw [tensorMap_comp, f.inv_hom_id, g.inv_hom_id, tensorMap_id]

end Pairs

section Triangles

variable (φ : ⦋2⦌ ⟶ m) {p q r : ⦋1⦌ ⟶ m}

/-- The chosen chain on two edges of a triangle is the triangle. -/
noncomputable def triangleIso (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p)
    (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q) (W : P.Level m) :
    lift₂ ((P.pr p).obj W) ((P.pr q).obj W) ≅ (P.levelFunctor φ).obj W where
  hom := liftHom₂ ((fstIso _ _).hom ≫ (cmp φ _ hp).inv.app W)
    ((sndIso _ _).hom ≫ (cmp φ _ hq).inv.app W)
  inv := liftHom₂ ((cmp φ _ hp).hom.app W ≫ (fstIso _ _).inv)
    ((cmp φ _ hq).hom.app W ≫ (sndIso _ _).inv)
  hom_inv_id := level_two_ext (by simp [cmp, eqToHom_app]) (by simp [cmp, eqToHom_app])
  inv_hom_id := level_two_ext (by simp [cmp, eqToHom_app]) (by simp [cmp, eqToHom_app])

/-- The product of the two short edges of a triangle is its long edge. -/
noncomputable def compIso (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p)
    (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q) (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r)
    (W : P.Level m) : tensor ((P.pr p).obj W) ((P.pr q).obj W) ≅ (P.pr r).obj W :=
  (P.pr (SimplexCategory.δ (1 : Fin 3))).mapIso (triangleIso φ hp hq W) ≪≫ (cmp φ _ hr).app W

variable (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p)
  (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q) (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r)

/-- The comparisons at a triangle are natural. -/
theorem compIso_naturality {W W' : P.Level m} (f : W ⟶ W') :
    tensorMap ((P.pr p).map f) ((P.pr q).map f) ≫ (compIso φ hp hq hr W').hom =
      (compIso φ hp hq hr W).hom ≫ (P.pr r).map f := by
  have h : pairMap ((P.pr p).map f) ((P.pr q).map f) ≫ (triangleIso φ hp hq W').hom =
      (triangleIso φ hp hq W).hom ≫ (P.levelFunctor φ).map f := by
    refine level_two_ext ?_ ?_
    · have hn := (cmp (P := P) φ _ hp).inv.naturality f
      simp only [pairMap, triangleIso, Functor.map_comp, pr_liftHom₂_fst, Category.assoc,
        Iso.inv_hom_id_assoc]
      exact congrArg (_ ≫ ·) hn
    · have hn := (cmp (P := P) φ _ hq).inv.naturality f
      simp only [pairMap, triangleIso, Functor.map_comp, pr_liftHom₂_snd, Category.assoc,
        Iso.inv_hom_id_assoc]
      exact congrArg (_ ≫ ·) hn
  calc _ = (P.pr (SimplexCategory.δ (1 : Fin 3))).map
          (pairMap ((P.pr p).map f) ((P.pr q).map f) ≫ (triangleIso φ hp hq W').hom) ≫
            (cmp φ _ hr).hom.app W' :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Functor.map_comp _ _ _).symm)
    _ = (P.pr (SimplexCategory.δ (1 : Fin 3))).map (triangleIso φ hp hq W).hom ≫
          (P.levelFunctor φ ⋙ P.pr (SimplexCategory.δ (1 : Fin 3))).map f ≫
            (cmp φ _ hr).hom.app W' := by
        rw [h, Functor.map_comp, Category.assoc, Functor.comp_map]
    _ = _ := (congrArg (_ ≫ ·) ((cmp φ _ hr).hom.naturality f)).trans
        (Category.assoc _ _ _).symm

/-- The comparisons at triangles commute with maps of chains. -/
theorem compIso_levelFunctor (h : m ⟶ k) {p' q' r' : ⦋1⦌ ⟶ k} (φ' : ⦋2⦌ ⟶ k) (hφ : φ ≫ h = φ')
    (hp' : SimplexCategory.δ (0 : Fin 3) ≫ φ' = p') (hq' : SimplexCategory.δ (2 : Fin 3) ≫ φ' = q')
    (hr' : SimplexCategory.δ (1 : Fin 3) ≫ φ' = r') (ep : p ≫ h = p') (eq : q ≫ h = q')
    (er : r ≫ h = r') (W : P.Level k) :
    tensorMap ((cmp h p ep).hom.app W) ((cmp h q eq).hom.app W) ≫
        (compIso φ' hp' hq' hr' W).hom =
      (compIso φ hp hq hr ((P.levelFunctor h).obj W)).hom ≫ (cmp h r er).hom.app W := by
  subst hφ hp hq hr hp' hq' hr'
  have hF : (P.levelFunctor (φ ≫ h)).obj W =
      (P.levelFunctor φ).obj ((P.levelFunctor h).obj W) :=
    Functor.congr_obj (congrArg Cat.Hom.toFunctor (P.diagram.map_comp h.op φ.op)) W
  have key : pairMap ((cmp h _ ep).hom.app W) ((cmp h _ eq).hom.app W) ≫
      (triangleIso (φ ≫ h) rfl rfl W).hom =
      (triangleIso φ rfl rfl ((P.levelFunctor h).obj W)).hom ≫ eqToHom hF.symm := by
    refine level_two_ext ?_ ?_ <;>
      simp [pairMap, triangleIso, cmp, eqToHom_app, eqToHom_map]
  calc _ = (P.pr (SimplexCategory.δ (1 : Fin 3))).map
          (pairMap ((cmp h _ ep).hom.app W) ((cmp h _ eq).hom.app W) ≫
            (triangleIso (φ ≫ h) rfl rfl W).hom) ≫ (cmp (φ ≫ h) _ rfl).hom.app W :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Functor.map_comp _ _ _).symm)
    _ = (P.pr (SimplexCategory.δ (1 : Fin 3))).map
          (triangleIso φ rfl rfl ((P.levelFunctor h).obj W)).hom ≫
          ((cmp φ _ rfl).hom.app ((P.levelFunctor h).obj W) ≫ (cmp h _ er).hom.app W) := by
        rw [key, Functor.map_comp, Category.assoc]
        simp [cmp, eqToHom_app, eqToHom_map]
    _ = _ := (Category.assoc _ _ _).symm

end Triangles

section Unit

/-- A chosen point. -/
noncomputable def zeroObj (P : ChainDiagram.{v, u}) : P.Level ⦋0⦌ := P.nonempty_zero.some

/-- The morphism between two points. -/
noncomputable def zeroHom (W W' : P.Level ⦋0⦌) : W ⟶ W' := (P.unique_zero W W').some.default

/-- There is one morphism between two points. -/
theorem zero_hom_ext {W W' : P.Level ⦋0⦌} (f g : W ⟶ W') : f = g :=
  ((P.unique_zero W W').some.uniq f).trans ((P.unique_zero W W').some.uniq g).symm

/-- Any two points are isomorphic. -/
noncomputable def zeroIso (W W' : P.Level ⦋0⦌) : W ≅ W' where
  hom := zeroHom W W'
  inv := zeroHom W' W
  hom_inv_id := zero_hom_ext _ _
  inv_hom_id := zero_hom_ext _ _

/-- The unit: the degenerate edge at a point. -/
noncomputable def unitObj (P : ChainDiagram.{v, u}) : P.Underlying :=
  (P.pr (SimplexCategory.σ (0 : Fin 1))).obj P.zeroObj

variable (i : ⦋0⦌ ⟶ m) {c : ⦋1⦌ ⟶ m} (hc : SimplexCategory.σ (0 : Fin 1) ≫ i = c)

/-- The unit is the degenerate edge at every vertex. -/
noncomputable def baseIso (W : P.Level m) : P.unitObj ≅ (P.pr c).obj W :=
  (P.pr (SimplexCategory.σ (0 : Fin 1))).mapIso (zeroIso _ _) ≪≫ (cmp i _ hc).app W

/-- The comparisons of the unit with degenerate edges are natural. -/
theorem baseIso_naturality {W W' : P.Level m} (f : W ⟶ W') :
    (baseIso i hc W).hom ≫ (P.pr c).map f = (baseIso i hc W').hom :=
  calc _ = (P.pr (SimplexCategory.σ (0 : Fin 1))).map (zeroIso P.zeroObj _).hom ≫
          (P.levelFunctor i ⋙ P.pr (SimplexCategory.σ (0 : Fin 1))).map f ≫
            (cmp i _ hc).hom.app W' :=
        (Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) ((cmp i _ hc).hom.naturality f).symm)
    _ = _ := by
        rw [Functor.comp_map, ← Category.assoc, ← Functor.map_comp]
        exact congrArg (fun f => (P.pr (SimplexCategory.σ (0 : Fin 1))).map f ≫ _)
          (zero_hom_ext _ _)

/-- The comparisons of the unit commute with maps of chains. -/
theorem baseIso_levelFunctor (h : m ⟶ k) {c' : ⦋1⦌ ⟶ k} (i' : ⦋0⦌ ⟶ k)
    (hc' : SimplexCategory.σ (0 : Fin 1) ≫ i' = c') (hi : i ≫ h = i') (e : c ≫ h = c')
    (W : P.Level k) :
    (baseIso i hc ((P.levelFunctor h).obj W)).hom ≫ (cmp h c e).hom.app W =
      (baseIso i' hc' W).hom := by
  subst hi hc hc'
  have hF : (P.levelFunctor i).obj ((P.levelFunctor h).obj W) =
      (P.levelFunctor (i ≫ h)).obj W :=
    (Functor.congr_obj (congrArg Cat.Hom.toFunctor (P.diagram.map_comp h.op i.op)) W).symm
  have key : (zeroIso P.zeroObj ((P.levelFunctor i).obj ((P.levelFunctor h).obj W))).hom ≫
      eqToHom hF = (zeroIso P.zeroObj _).hom := zero_hom_ext _ _
  refine (Category.assoc _ _ _).trans (Eq.trans ?_
    (congrArg (fun f => (P.pr (SimplexCategory.σ (0 : Fin 1))).map f ≫ _) key))
  rw [Functor.map_comp, Category.assoc]
  simp [cmp, eqToHom_app, eqToHom_map]
  rfl

end Unit

section Associator

/-- The last of the three edges of a chain of three. -/
abbrev e₀ : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)

/-- The middle edge. -/
abbrev e₁ : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)

/-- The first edge. -/
abbrev e₂ : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)

/-- The composite of the last two edges. -/
abbrev e₀₁ : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)

/-- The composite of the first two edges. -/
abbrev e₁₂ : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)

/-- The composite of all three edges. -/
abbrev e₀₁₂ : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4)

/-- The edges of a chain of three agree across its faces. -/
theorem edges_three :
    SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4) = e₂ ∧
    SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4) = e₀₁ ∧
    SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) = e₁ ∧
    SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4) = e₀ ∧
    SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4) = e₁₂ ∧
    SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4) = e₀₁₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> rfl

/-- The three edges of a chain of three, the last one first. -/
abbrev spine₃ : P.Level ⦋3⦌ ⥤ P.Underlying × P.Underlying × P.Underlying :=
  (P.pr e₀).prod' ((P.pr e₁).prod' (P.pr e₂))

instance : (spine₃ (P := P)).EssSurj := P.essSurj_three

instance : (spine₃ (P := P)).Full := P.full_three

/-- The comparison of the two bracketings at a chain of three. -/
noncomputable def assocAt (W : P.Level ⦋3⦌) :
    tensor (tensor ((P.pr e₀).obj W) ((P.pr e₁).obj W)) ((P.pr e₂).obj W) ≅
      tensor ((P.pr e₀).obj W) (tensor ((P.pr e₁).obj W) ((P.pr e₂).obj W)) :=
  tensorIso' (compIso (SimplexCategory.δ (0 : Fin 4)) rfl rfl rfl W) (Iso.refl _) ≪≫
    compIso (SimplexCategory.δ (2 : Fin 4)) edges_three.2.1 edges_three.1 rfl W ≪≫
    (tensorIso' (Iso.refl _) (compIso (SimplexCategory.δ (3 : Fin 4)) edges_three.2.2.1 rfl rfl W)
      ≪≫ compIso (SimplexCategory.δ (1 : Fin 4)) edges_three.2.2.2.1 edges_three.2.2.2.2.1
        edges_three.2.2.2.2.2 W).symm

/-- The defining equation of the comparison at a chain of three. -/
theorem assocAt_spec (W : P.Level ⦋3⦌) :
    (assocAt W).hom ≫ tensorMap (𝟙 _)
        (compIso (SimplexCategory.δ (3 : Fin 4)) edges_three.2.2.1 rfl rfl W).hom ≫
      (compIso (SimplexCategory.δ (1 : Fin 4)) edges_three.2.2.2.1 edges_three.2.2.2.2.1
        edges_three.2.2.2.2.2 W).hom =
    tensorMap (compIso (SimplexCategory.δ (0 : Fin 4)) rfl rfl rfl W).hom (𝟙 _) ≫
      (compIso (SimplexCategory.δ (2 : Fin 4)) edges_three.2.1 edges_three.1 rfl W).hom := by
  simp only [assocAt, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, tensorIso'_hom, tensorIso'_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [← Category.assoc (tensorMap (𝟙 _) (compIso _ _ _ _ W).inv), tensorMap_comp, Iso.inv_hom_id,
    Category.comp_id, tensorMap_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

/-- The comparisons at chains of three are natural. -/
theorem assocAt_naturality {W W' : P.Level ⦋3⦌} (f : W ⟶ W') :
    tensorMap (tensorMap ((P.pr e₀).map f) ((P.pr e₁).map f)) ((P.pr e₂).map f) ≫
        (assocAt W').hom =
      (assocAt W).hom ≫
        tensorMap ((P.pr e₀).map f) (tensorMap ((P.pr e₁).map f) ((P.pr e₂).map f)) := by
  have h₁ := compIso_naturality (P := P) (SimplexCategory.δ (0 : Fin 4)) rfl rfl rfl f
  have h₂ := compIso_naturality (P := P) (SimplexCategory.δ (3 : Fin 4)) edges_three.2.2.1 rfl
    rfl f
  have h₃ := compIso_naturality (P := P) (SimplexCategory.δ (2 : Fin 4)) edges_three.2.1
    edges_three.1 rfl f
  have h₄ := compIso_naturality (P := P) (SimplexCategory.δ (1 : Fin 4)) edges_three.2.2.2.1
    edges_three.2.2.2.2.1 edges_three.2.2.2.2.2 f
  rw [← cancel_mono (tensorIso' (Iso.refl _) (compIso (SimplexCategory.δ (3 : Fin 4))
    edges_three.2.2.1 rfl rfl W') ≪≫ compIso (SimplexCategory.δ (1 : Fin 4)) edges_three.2.2.2.1
      edges_three.2.2.2.2.1 edges_three.2.2.2.2.2 W').hom]
  simp only [Iso.trans_hom, tensorIso'_hom, Iso.refl_hom, Category.assoc]
  rw [assocAt_spec, ← Category.assoc, tensorMap_comp, h₁, Category.comp_id]
  rw [← Category.assoc (tensorMap ((P.pr e₀).map f) _), tensorMap_comp, h₂, Category.comp_id]
  conv_rhs => rw [← Category.id_comp ((P.pr e₀).map f), ← tensorMap_comp, Category.assoc, h₄,
    ← Category.assoc (tensorMap _ _), ← Category.assoc, assocAt_spec, Category.assoc, ← h₃,
    ← Category.assoc, tensorMap_comp, Category.id_comp]

/-- A chain with three prescribed edges. -/
noncomputable def lift₃ (x y z : P.Underlying) : P.Level ⦋3⦌ := spine₃.objPreimage (x, y, z)

/-- Its three edges. -/
noncomputable def lift₃Iso (x y z : P.Underlying) :
    spine₃.obj (lift₃ x y z) ≅ (x, y, z) := spine₃.objObjPreimageIso (x, y, z)

/-- The last edge. -/
noncomputable def lift₃Iso₀ (x y z : P.Underlying) :
    (P.pr e₀).obj (lift₃ x y z) ≅ x where
  hom := (lift₃Iso x y z).hom.1
  inv := (lift₃Iso x y z).inv.1
  hom_inv_id := congrArg (fun t => t.1) (lift₃Iso x y z).hom_inv_id
  inv_hom_id := congrArg (fun t => t.1) (lift₃Iso x y z).inv_hom_id

/-- The middle edge. -/
noncomputable def lift₃Iso₁ (x y z : P.Underlying) :
    (P.pr e₁).obj (lift₃ x y z) ≅ y where
  hom := (lift₃Iso x y z).hom.2.1
  inv := (lift₃Iso x y z).inv.2.1
  hom_inv_id := congrArg (fun t => t.2.1) (lift₃Iso x y z).hom_inv_id
  inv_hom_id := congrArg (fun t => t.2.1) (lift₃Iso x y z).inv_hom_id

/-- The first edge. -/
noncomputable def lift₃Iso₂ (x y z : P.Underlying) :
    (P.pr e₂).obj (lift₃ x y z) ≅ z where
  hom := (lift₃Iso x y z).hom.2.2
  inv := (lift₃Iso x y z).inv.2.2
  hom_inv_id := congrArg (fun t => t.2.2) (lift₃Iso x y z).hom_inv_id
  inv_hom_id := congrArg (fun t => t.2.2) (lift₃Iso x y z).inv_hom_id

/-- The associator. -/
noncomputable def assocIso (x y z : P.Underlying) :
    tensor (tensor x y) z ≅ tensor x (tensor y z) :=
  tensorIso' (tensorIso' (lift₃Iso₀ x y z).symm (lift₃Iso₁ x y z).symm)
      (lift₃Iso₂ x y z).symm ≪≫
    assocAt (lift₃ x y z) ≪≫
      tensorIso' (lift₃Iso₀ x y z) (tensorIso' (lift₃Iso₁ x y z) (lift₃Iso₂ x y z))

/-- The associator is the comparison at any chain with the same edges. -/
theorem assocIso_eq_assocAt {x y z : P.Underlying} (W : P.Level ⦋3⦌) (A : (P.pr e₀).obj W ≅ x)
    (B : (P.pr e₁).obj W ≅ y) (C : (P.pr e₂).obj W ≅ z) :
    tensorMap (tensorMap A.hom B.hom) C.hom ≫ (assocIso x y z).hom =
      (assocAt W).hom ≫ tensorMap A.hom (tensorMap B.hom C.hom) := by
  obtain ⟨f, hf⟩ := (spine₃ (P := P)).map_surjective
    (X := W) (Y := lift₃ x y z) (Prod.mkHom A.hom (Prod.mkHom B.hom C.hom) ≫ (lift₃Iso x y z).inv)
  have h₀ : (P.pr e₀).map f = A.hom ≫ (lift₃Iso₀ x y z).inv := congrArg Prod.fst hf
  have h₁ : (P.pr e₁).map f = B.hom ≫ (lift₃Iso₁ x y z).inv :=
    congrArg (fun t => t.2.1) hf
  have h₂ : (P.pr e₂).map f = C.hom ≫ (lift₃Iso₂ x y z).inv :=
    congrArg (fun t => t.2.2) hf
  have hn := assocAt_naturality f
  rw [h₀, h₁, h₂] at hn
  simp only [assocIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom]
  rw [← Category.assoc, tensorMap_comp, tensorMap_comp, ← Category.assoc, hn, Category.assoc,
    tensorMap_comp, tensorMap_comp]
  simp

/-- The associator is natural. -/
theorem assocIso_naturality {x x' y y' z z' : P.Underlying} (f : x ⟶ x') (g : y ⟶ y')
    (h : z ⟶ z') :
    tensorMap (tensorMap f g) h ≫ (assocIso x' y' z').hom =
      (assocIso x y z).hom ≫ tensorMap f (tensorMap g h) := by
  let L := lift₃Iso x y z
  let L' := lift₃Iso x' y' z'
  obtain ⟨φ, hφ⟩ := (spine₃ (P := P)).map_surjective
    (X := lift₃ x y z) (Y := lift₃ x' y' z')
    (L.hom ≫ Prod.mkHom f (Prod.mkHom g h) ≫ L'.inv)
  have h₀ : (P.pr e₀).map φ = (lift₃Iso₀ x y z).hom ≫ f ≫ (lift₃Iso₀ x' y' z').inv :=
      congrArg Prod.fst hφ
  have h₁ : (P.pr e₁).map φ = (lift₃Iso₁ x y z).hom ≫ g ≫
      (lift₃Iso₁ x' y' z').inv := congrArg (fun t => t.2.1) hφ
  have h₂ : (P.pr e₂).map φ = (lift₃Iso₂ x y z).hom ≫ h ≫
      (lift₃Iso₂ x' y' z').inv := congrArg (fun t => t.2.2) hφ
  have hn := assocAt_naturality φ
  rw [h₀, h₁, h₂] at hn
  simp only [assocIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom, Category.assoc]
  calc _ = tensorMap (tensorMap (lift₃Iso₀ x y z).inv (lift₃Iso₁ x y z).inv)
          (lift₃Iso₂ x y z).inv ≫
        (tensorMap (tensorMap ((lift₃Iso₀ x y z).hom ≫ f ≫ (lift₃Iso₀ x' y' z').inv)
              ((lift₃Iso₁ x y z).hom ≫ g ≫ (lift₃Iso₁ x' y' z').inv))
            ((lift₃Iso₂ x y z).hom ≫ h ≫ (lift₃Iso₂ x' y' z').inv) ≫
              (assocAt (lift₃ x' y' z')).hom) ≫
          tensorMap (lift₃Iso₀ x' y' z').hom
            (tensorMap (lift₃Iso₁ x' y' z').hom (lift₃Iso₂ x' y' z').hom) := by
        simp only [← Category.assoc, tensorMap_comp]
        simp
    _ = _ := by
        rw [hn]
        simp only [Category.assoc, tensorMap_comp]
        simp

/-- The associator at a chain of three. -/
theorem assocIso_eq (ψ : ⦋3⦌ ⟶ m) {a b c ab bc abc : ⦋1⦌ ⟶ m} (ha : e₀ ≫ ψ = a)
    (hb : e₁ ≫ ψ = b) (hc : e₂ ≫ ψ = c) (hab : e₀₁ ≫ ψ = ab) (hbc : e₁₂ ≫ ψ = bc)
    (habc : e₀₁₂ ≫ ψ = abc) {φ₁ φ₂ φ₃ φ₄ : ⦋2⦌ ⟶ m}
    (h₁ : SimplexCategory.δ (0 : Fin 4) ≫ ψ = φ₁) (h₂ : SimplexCategory.δ (3 : Fin 4) ≫ ψ = φ₂)
    (h₃ : SimplexCategory.δ (2 : Fin 4) ≫ ψ = φ₃) (h₄ : SimplexCategory.δ (1 : Fin 4) ≫ ψ = φ₄)
    (p₁ : SimplexCategory.δ (0 : Fin 3) ≫ φ₁ = a) (q₁ : SimplexCategory.δ (2 : Fin 3) ≫ φ₁ = b)
    (r₁ : SimplexCategory.δ (1 : Fin 3) ≫ φ₁ = ab)
    (p₂ : SimplexCategory.δ (0 : Fin 3) ≫ φ₂ = b) (q₂ : SimplexCategory.δ (2 : Fin 3) ≫ φ₂ = c)
    (r₂ : SimplexCategory.δ (1 : Fin 3) ≫ φ₂ = bc)
    (p₃ : SimplexCategory.δ (0 : Fin 3) ≫ φ₃ = ab) (q₃ : SimplexCategory.δ (2 : Fin 3) ≫ φ₃ = c)
    (r₃ : SimplexCategory.δ (1 : Fin 3) ≫ φ₃ = abc)
    (p₄ : SimplexCategory.δ (0 : Fin 3) ≫ φ₄ = a) (q₄ : SimplexCategory.δ (2 : Fin 3) ≫ φ₄ = bc)
    (r₄ : SimplexCategory.δ (1 : Fin 3) ≫ φ₄ = abc) (W : P.Level m) :
    (assocIso ((P.pr a).obj W) ((P.pr b).obj W) ((P.pr c).obj W)).hom ≫
        tensorMap (𝟙 _) (compIso φ₂ p₂ q₂ r₂ W).hom ≫ (compIso φ₄ p₄ q₄ r₄ W).hom =
      tensorMap (compIso φ₁ p₁ q₁ r₁ W).hom (𝟙 _) ≫ (compIso φ₃ p₃ q₃ r₃ W).hom := by
  let V := (P.levelFunctor ψ).obj W
  let A := (cmp (P := P) ψ _ ha).app W
  let B := (cmp (P := P) ψ _ hb).app W
  let C := (cmp (P := P) ψ _ hc).app W
  have base := assocAt_spec V
  have s₁ := compIso_levelFunctor (P := P) (SimplexCategory.δ (0 : Fin 4)) rfl rfl rfl ψ φ₁ h₁
    p₁ q₁ r₁ ha hb hab W
  have s₂ := compIso_levelFunctor (P := P) (SimplexCategory.δ (3 : Fin 4)) edges_three.2.2.1 rfl
    rfl ψ φ₂ h₂ p₂ q₂ r₂ hb hc hbc W
  have s₃ := compIso_levelFunctor (P := P) (SimplexCategory.δ (2 : Fin 4)) edges_three.2.1
    edges_three.1 rfl ψ φ₃ h₃ p₃ q₃ r₃ hab hc habc W
  have s₄ := compIso_levelFunctor (P := P) (SimplexCategory.δ (1 : Fin 4)) edges_three.2.2.2.1
    edges_three.2.2.2.2.1 edges_three.2.2.2.2.2 ψ φ₄ h₄ p₄ q₄ r₄ ha hbc habc W
  rw [← cancel_epi (tensorIso' (tensorIso' A B) C).hom, tensorIso'_hom, tensorIso'_hom,
    ← Category.assoc, assocIso_eq_assocAt V A B C, Category.assoc,
    ← Category.assoc (tensorMap A.hom _), tensorMap_comp, ← Category.assoc (tensorMap _ C.hom),
    tensorMap_comp]
  simp only [Category.comp_id, A, B, C, Iso.app_hom, s₁, s₂]
  conv_lhs =>
    rw [← Category.id_comp ((cmp (P := P) ψ _ ha).hom.app W), ← tensorMap_comp, Category.assoc,
      s₄]
  conv_rhs =>
    rw [← Category.id_comp ((cmp (P := P) ψ _ hc).hom.app W), ← tensorMap_comp, Category.assoc,
      s₃]
  simp only [← Category.assoc]
  exact congrArg (· ≫ _) ((Category.assoc _ _ _).trans base)

end Associator

section Unitors

/-- The identity edge reads the chain itself. -/
def idIso (P : ChainDiagram.{v, u}) : P.pr (𝟙 ⦋1⦌) ≅ 𝟭 P.Underlying :=
  eqToIso (congrArg Cat.Hom.toFunctor (P.diagram.map_id (op ⦋1⦌)))

/-- The edge of an image chain of length one, read twice. -/
theorem idIso_hom_app (a : ⦋1⦌ ⟶ m) (W : P.Level m) :
    (P.idIso.hom.app ((P.pr a).obj W)) =
      (cmp (P := P) a (𝟙 ⦋1⦌) (Category.id_comp a)).hom.app W := by
  simp only [idIso, cmp, eqToIso.hom]
  erw [eqToHom_app, eqToHom_app] <;> first
    | rfl
    | exact congrArg Cat.Hom.toFunctor (P.diagram.map_id (op ⦋1⦌))

variable (φ : ⦋2⦌ ⟶ m) (i : ⦋0⦌ ⟶ m) {a : ⦋1⦌ ⟶ m}

/-- The left unit comparison at a triangle whose last edge is degenerate. -/
noncomputable def leftAt (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = SimplexCategory.σ
    (0 : Fin 1) ≫ i)
    (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = a) (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = a)
    (W : P.Level m) : tensor P.unitObj ((P.pr a).obj W) ≅ (P.pr a).obj W :=
  tensorIso' (baseIso i rfl W) (Iso.refl _) ≪≫ compIso φ hp hq hr W

/-- The right unit comparison at a triangle whose first edge is degenerate. -/
noncomputable def rightAt (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = a)
    (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = SimplexCategory.σ (0 : Fin 1) ≫ i)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = a)
    (W : P.Level m) : tensor ((P.pr a).obj W) P.unitObj ≅ (P.pr a).obj W :=
  tensorIso' (Iso.refl _) (baseIso i rfl W) ≪≫ compIso φ hp hq hr W

/-- The left unit comparisons are natural. -/
theorem leftAt_naturality
    (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = SimplexCategory.σ (0 : Fin 1) ≫ i)
    (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = a) (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = a)
    {W W' : P.Level m} (f : W ⟶ W') :
    tensorMap (𝟙 _) ((P.pr a).map f) ≫ (leftAt φ i hp hq hr W').hom =
      (leftAt φ i hp hq hr W).hom ≫ (P.pr a).map f := by
  simp only [leftAt, Iso.trans_hom, tensorIso'_hom, Iso.refl_hom, Category.assoc]
  rw [← compIso_naturality, ← Category.assoc, tensorMap_comp, ← Category.assoc, tensorMap_comp,
    baseIso_naturality, Category.id_comp, Category.id_comp, Category.comp_id]

/-- The right unit comparisons are natural. -/
theorem rightAt_naturality (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = a)
    (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = SimplexCategory.σ (0 : Fin 1) ≫ i)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = a)
    {W W' : P.Level m} (f : W ⟶ W') :
    tensorMap ((P.pr a).map f) (𝟙 _) ≫ (rightAt φ i hp hq hr W').hom =
      (rightAt φ i hp hq hr W).hom ≫ (P.pr a).map f := by
  simp only [rightAt, Iso.trans_hom, tensorIso'_hom, Iso.refl_hom, Category.assoc]
  rw [← compIso_naturality, ← Category.assoc, tensorMap_comp, ← Category.assoc, tensorMap_comp,
    baseIso_naturality, Category.id_comp, Category.id_comp, Category.comp_id]

/-- The edges of the degenerate triangles on an edge. -/
theorem edges_degenerate :
    SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) ∧
    SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ ∧
    SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ ∧
    SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ ∧
    SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) ∧
    SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> rfl

/-- The left unitor. -/
noncomputable def leftIso (x : P.Underlying) : tensor P.unitObj x ≅ x :=
  tensorIso' (Iso.refl _) (P.idIso.app x).symm ≪≫
    leftAt (SimplexCategory.σ (1 : Fin 2)) (SimplexCategory.δ (0 : Fin 2)) edges_degenerate.1
      edges_degenerate.2.1 edges_degenerate.2.2.1 x ≪≫ P.idIso.app x

/-- The right unitor. -/
noncomputable def rightIso (x : P.Underlying) : tensor x P.unitObj ≅ x :=
  tensorIso' (P.idIso.app x).symm (Iso.refl _) ≪≫
    rightAt (SimplexCategory.σ (0 : Fin 2)) (SimplexCategory.δ (1 : Fin 2))
      edges_degenerate.2.2.2.1 edges_degenerate.2.2.2.2.1 edges_degenerate.2.2.2.2.2 x ≪≫
        P.idIso.app x

/-- The left unitor is natural. -/
theorem leftIso_naturality {x y : P.Underlying} (f : x ⟶ y) :
    tensorMap (𝟙 _) f ≫ (leftIso y).hom = (leftIso x).hom ≫ f := by
  have h := leftAt_naturality (P := P) (SimplexCategory.σ (1 : Fin 2))
    (SimplexCategory.δ (0 : Fin 2)) edges_degenerate.1 edges_degenerate.2.1
    edges_degenerate.2.2.1 f
  have hi := P.idIso.inv.naturality f
  have hj := P.idIso.hom.naturality f
  simp only [Functor.id_map] at hi hj
  simp only [leftIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom, Iso.refl_hom, Iso.app_hom,
    Iso.app_inv, Category.assoc]
  rw [← Category.assoc, tensorMap_comp, hi, ← tensorMap_comp, Category.assoc, ← Category.assoc
    (tensorMap (𝟙 _) ((P.pr (𝟙 ⦋1⦌)).map f)), h, Category.assoc, hj]

/-- The right unitor is natural. -/
theorem rightIso_naturality {x y : P.Underlying} (f : x ⟶ y) :
    tensorMap f (𝟙 _) ≫ (rightIso y).hom = (rightIso x).hom ≫ f := by
  have h := rightAt_naturality (P := P) (SimplexCategory.σ (0 : Fin 2))
    (SimplexCategory.δ (1 : Fin 2)) edges_degenerate.2.2.2.1 edges_degenerate.2.2.2.2.1
    edges_degenerate.2.2.2.2.2 f
  have hi := P.idIso.inv.naturality f
  have hj := P.idIso.hom.naturality f
  simp only [Functor.id_map] at hi hj
  simp only [rightIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom, Iso.refl_hom, Iso.app_hom,
    Iso.app_inv, Category.assoc]
  rw [← Category.assoc, tensorMap_comp, hi, ← tensorMap_comp, Category.assoc, ← Category.assoc
    (tensorMap ((P.pr (𝟙 ⦋1⦌)).map f) _), h, Category.assoc, hj]

/-- The left unitor at an edge is the comparison at any triangle that degenerates it. -/
theorem leftIso_eq (a : ⦋1⦌ ⟶ m) (hφ : SimplexCategory.σ (1 : Fin 2) ≫ a = φ)
    (hi : SimplexCategory.δ (0 : Fin 2) ≫ a = i)
    (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = SimplexCategory.σ (0 : Fin 1) ≫ i)
    (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = a) (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = a)
    (W : P.Level m) :
    (leftIso ((P.pr a).obj W)).hom = (leftAt φ i hp hq hr W).hom := by
  have hs := compIso_levelFunctor (P := P) (SimplexCategory.σ (1 : Fin 2)) edges_degenerate.1
    edges_degenerate.2.1 edges_degenerate.2.2.1 a φ hφ hp hq hr
    ((Category.assoc _ _ _).trans (congrArg _ hi)) (Category.id_comp a) (Category.id_comp a) W
  have hb := baseIso_levelFunctor (P := P) (SimplexCategory.δ (0 : Fin 2)) rfl a i rfl hi
    ((Category.assoc _ _ _).trans (congrArg _ hi)) W
  simp only [leftIso, leftAt, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom, Iso.refl_hom,
    Iso.app_hom, Iso.app_inv, Category.assoc]
  rw [idIso_hom_app a W]
  erw [← hs]
  erw [← Category.assoc (tensorMap _ _) (tensorMap _ _), tensorMap_comp,
    ← Category.assoc (tensorMap _ _) (tensorMap _ _), tensorMap_comp]
  congr 2
  · simp only [Category.id_comp, Category.comp_id]
    exact hb
  · rw [← idIso_hom_app a W]
    simp

/-- The right unitor at an edge is the comparison at any triangle that degenerates it. -/
theorem rightIso_eq (a : ⦋1⦌ ⟶ m) (hφ : SimplexCategory.σ (0 : Fin 2) ≫ a = φ)
    (hi : SimplexCategory.δ (1 : Fin 2) ≫ a = i)
    (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = a)
    (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = SimplexCategory.σ (0 : Fin 1) ≫ i)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = a) (W : P.Level m) :
    (rightIso ((P.pr a).obj W)).hom = (rightAt φ i hp hq hr W).hom := by
  have hs := compIso_levelFunctor (P := P) (SimplexCategory.σ (0 : Fin 2))
    edges_degenerate.2.2.2.1 edges_degenerate.2.2.2.2.1 edges_degenerate.2.2.2.2.2 a φ hφ hp hq hr
    (Category.id_comp a) ((Category.assoc _ _ _).trans (congrArg _ hi)) (Category.id_comp a) W
  have hb := baseIso_levelFunctor (P := P) (SimplexCategory.δ (1 : Fin 2)) rfl a i rfl hi
    ((Category.assoc _ _ _).trans (congrArg _ hi)) W
  simp only [rightIso, rightAt, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom, Iso.refl_hom,
    Iso.app_hom, Iso.app_inv, Category.assoc]
  rw [idIso_hom_app a W]
  erw [← hs]
  erw [← Category.assoc (tensorMap _ _) (tensorMap _ _), tensorMap_comp,
    ← Category.assoc (tensorMap _ _) (tensorMap _ _), tensorMap_comp]
  congr 2
  · rw [← idIso_hom_app a W]
    simp
  · simp only [Category.id_comp, Category.comp_id]
    exact hb

end Unitors

section Coherence

/-- The triangle identity at a chain of two. -/
theorem triangle_pr (W : P.Level ⦋2⦌) :
    (assocIso ((P.pr (SimplexCategory.δ (0 : Fin 3))).obj W) P.unitObj
          ((P.pr (SimplexCategory.δ (2 : Fin 3))).obj W)).hom ≫
        tensorMap (𝟙 _) (leftIso ((P.pr (SimplexCategory.δ (2 : Fin 3))).obj W)).hom =
      tensorMap (rightIso ((P.pr (SimplexCategory.δ (0 : Fin 3))).obj W)).hom (𝟙 _) := by
  let a : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ (0 : Fin 3)
  let b : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ (2 : Fin 3)
  let i : ⦋0⦌ ⟶ ⦋2⦌ := SimplexCategory.δ (1 : Fin 2) ≫ a
  have hi : SimplexCategory.δ (0 : Fin 2) ≫ b = i := by ext j; fin_cases j; rfl
  have h := assocIso_eq (P := P) (SimplexCategory.σ (1 : Fin 3)) (a := a)
    (b := SimplexCategory.σ (0 : Fin 1) ≫ i) (c := b) (ab := a) (bc := b)
    (abc := SimplexCategory.δ (1 : Fin 3))
    (φ₁ := SimplexCategory.σ (0 : Fin 2) ≫ a) (φ₂ := SimplexCategory.σ (1 : Fin 2) ≫ b)
    (φ₃ := 𝟙 ⦋2⦌) (φ₄ := 𝟙 ⦋2⦌)
    (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl)
    (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl)
    (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl)
    (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl)
    (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl)
    (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl)
    (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl)
    (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl)
    (by ext j; fin_cases j <;> rfl) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id _) W
  have n := assocIso_naturality (𝟙 ((P.pr a).obj W)) (baseIso (P := P) i rfl W).hom
    (𝟙 ((P.pr b).obj W))
  have h' := congrArg (tensorMap (tensorMap (𝟙 _) (baseIso (P := P) i rfl W).hom) (𝟙 _) ≫ ·) h
  simp only [← Category.assoc, n, tensorMap_comp, Category.comp_id, cancel_mono] at h'
  rw [Category.assoc, tensorMap_comp, Category.id_comp] at h'
  rw [leftIso_eq (SimplexCategory.σ (1 : Fin 2) ≫ b) i b rfl hi (by ext j; fin_cases j <;> rfl)
      (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl),
    rightIso_eq (SimplexCategory.σ (0 : Fin 2) ≫ a) i a rfl rfl (by ext j; fin_cases j <;> rfl)
      (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl)]
  exact h'

/-- The triangle identity. -/
theorem triangle_assocIso (x y : P.Underlying) :
    (assocIso x P.unitObj y).hom ≫ tensorMap (𝟙 x) (leftIso y).hom =
      tensorMap (rightIso x).hom (𝟙 y) := by
  have h := triangle_pr (lift₂ x y)
  let A := fstIso x y
  let B := sndIso x y
  rw [← cancel_epi (tensorIso' (tensorIso' A (Iso.refl P.unitObj)) B).hom]
  simp only [tensorIso'_hom, Iso.refl_hom]
  rw [← Category.assoc, assocIso_naturality, Category.assoc, tensorMap_comp, leftIso_naturality,
    tensorMap_comp, rightIso_naturality, Category.comp_id, Category.comp_id]
  calc _ = ((assocIso _ P.unitObj _).hom ≫ tensorMap (𝟙 _)
          (leftIso ((P.pr (SimplexCategory.δ (2 : Fin 3))).obj (lift₂ x y))).hom) ≫
            tensorMap A.hom B.hom := by
        rw [Category.assoc, tensorMap_comp, Category.id_comp]
    _ = _ := by rw [h, tensorMap_comp, Category.id_comp]

/-- The pentagon follows from five associativity equations of comparisons. -/
theorem pentagon_of_eq {o₀ o₁ o₂ o₃ q₀₁ q₁₂ q₂₃ q₀₁₂ q₁₂₃ q : P.Underlying}
    {s₀₁ : tensor o₀ o₁ ≅ q₀₁} {s₁₂ : tensor o₁ o₂ ≅ q₁₂} {s₂₃ : tensor o₂ o₃ ≅ q₂₃}
    {d : tensor q₀₁ o₂ ≅ q₀₁₂} {d' : tensor o₀ q₁₂ ≅ q₀₁₂} {g : tensor q₁₂ o₃ ≅ q₁₂₃}
    {g' : tensor o₁ q₂₃ ≅ q₁₂₃} {t₁ : tensor q₀₁₂ o₃ ≅ q} {t₂ : tensor o₀ q₁₂₃ ≅ q}
    {t₃ : tensor q₀₁ q₂₃ ≅ q}
    (hA : (assocIso o₁ o₂ o₃).hom ≫ tensorMap (𝟙 _) s₂₃.hom ≫ g'.hom =
      tensorMap s₁₂.hom (𝟙 _) ≫ g.hom)
    (hB : (assocIso o₀ q₁₂ o₃).hom ≫ tensorMap (𝟙 _) g.hom ≫ t₂.hom =
      tensorMap d'.hom (𝟙 _) ≫ t₁.hom)
    (hC : (assocIso o₀ o₁ o₂).hom ≫ tensorMap (𝟙 _) s₁₂.hom ≫ d'.hom =
      tensorMap s₀₁.hom (𝟙 _) ≫ d.hom)
    (hD : (assocIso o₀ o₁ q₂₃).hom ≫ tensorMap (𝟙 _) g'.hom ≫ t₂.hom =
      tensorMap s₀₁.hom (𝟙 _) ≫ t₃.hom)
    (hF : (assocIso q₀₁ o₂ o₃).hom ≫ tensorMap (𝟙 _) s₂₃.hom ≫ t₃.hom =
      tensorMap d.hom (𝟙 _) ≫ t₁.hom) :
    tensorMap (assocIso o₀ o₁ o₂).hom (𝟙 o₃) ≫ (assocIso o₀ (tensor o₁ o₂) o₃).hom ≫
        tensorMap (𝟙 o₀) (assocIso o₁ o₂ o₃).hom =
      (assocIso (tensor o₀ o₁) o₂ o₃).hom ≫ (assocIso o₀ o₁ (tensor o₂ o₃)).hom := by
  rw [← cancel_mono (tensorIso' (Iso.refl o₀)
    (tensorIso' (Iso.refl o₁) s₂₃ ≪≫ g') ≪≫ t₂).hom]
  simp only [Iso.trans_hom, tensorIso'_hom, Iso.refl_hom, Category.assoc]
  conv_lhs =>
    rw [← Category.assoc (tensorMap (𝟙 o₀) (assocIso o₁ o₂ o₃).hom), tensorMap_comp,
      hA, ← tensorMap_comp, Category.assoc,
      ← Category.assoc (assocIso o₀ (tensor o₁ o₂) o₃).hom, ← assocIso_naturality, Category.assoc,
      hB, ← Category.assoc, ← Category.assoc, tensorMap_comp,
      tensorMap_comp, Category.assoc (assocIso _ _ _).hom, hC]
  conv_rhs =>
    rw [← Category.id_comp (𝟙 o₀), ← tensorMap_comp, Category.assoc,
      ← Category.assoc (assocIso o₀ o₁ (tensor o₂ o₃)).hom, ← assocIso_naturality, Category.assoc,
      hD, ← Category.assoc (tensorMap (tensorMap (𝟙 o₀) (𝟙 o₁)) _),
      tensorMap_comp, tensorMap_id, Category.id_comp, Category.comp_id,
      ← Category.comp_id s₀₁.hom, ← Category.id_comp s₂₃.hom,
      ← tensorMap_comp, Category.assoc, ← tensorMap_id o₂ o₃,
      ← Category.assoc (assocIso (tensor o₀ o₁) o₂ o₃).hom,
      ← assocIso_naturality, Category.assoc, hF, ← Category.assoc, tensorMap_comp]
  simp

/-- The pentagon at a chain of four. -/
theorem pentagon_pr (W : P.Level ⦋4⦌) :
    tensorMap (assocIso ((P.pr (e₀ ≫ SimplexCategory.δ (0 : Fin 5))).obj W)
          ((P.pr (e₁ ≫ SimplexCategory.δ (0 : Fin 5))).obj W)
          ((P.pr (e₁ ≫ SimplexCategory.δ (4 : Fin 5))).obj W)).hom
        (𝟙 ((P.pr (e₂ ≫ SimplexCategory.δ (4 : Fin 5))).obj W)) ≫
      (assocIso ((P.pr (e₀ ≫ SimplexCategory.δ (0 : Fin 5))).obj W)
          (tensor ((P.pr (e₁ ≫ SimplexCategory.δ (0 : Fin 5))).obj W)
            ((P.pr (e₁ ≫ SimplexCategory.δ (4 : Fin 5))).obj W))
          ((P.pr (e₂ ≫ SimplexCategory.δ (4 : Fin 5))).obj W)).hom ≫
      tensorMap (𝟙 ((P.pr (e₀ ≫ SimplexCategory.δ (0 : Fin 5))).obj W))
        (assocIso ((P.pr (e₁ ≫ SimplexCategory.δ (0 : Fin 5))).obj W)
          ((P.pr (e₁ ≫ SimplexCategory.δ (4 : Fin 5))).obj W)
          ((P.pr (e₂ ≫ SimplexCategory.δ (4 : Fin 5))).obj W)).hom =
    (assocIso (tensor ((P.pr (e₀ ≫ SimplexCategory.δ (0 : Fin 5))).obj W)
          ((P.pr (e₁ ≫ SimplexCategory.δ (0 : Fin 5))).obj W))
        ((P.pr (e₁ ≫ SimplexCategory.δ (4 : Fin 5))).obj W)
        ((P.pr (e₂ ≫ SimplexCategory.δ (4 : Fin 5))).obj W)).hom ≫
      (assocIso ((P.pr (e₀ ≫ SimplexCategory.δ (0 : Fin 5))).obj W)
        ((P.pr (e₁ ≫ SimplexCategory.δ (0 : Fin 5))).obj W)
        (tensor ((P.pr (e₁ ≫ SimplexCategory.δ (4 : Fin 5))).obj W)
          ((P.pr (e₂ ≫ SimplexCategory.δ (4 : Fin 5))).obj W))).hom := by
  have hA := assocIso_eq (P := P) (SimplexCategory.δ (4 : Fin 5)) (a :=
      (e₁ ≫ SimplexCategory.δ (0 : Fin 5))) (b :=
      (e₁ ≫ SimplexCategory.δ (4 : Fin 5))) (c :=
      (e₂ ≫ SimplexCategory.δ (4 : Fin 5)))
    (ab :=
      (e₁₂ ≫ SimplexCategory.δ (0 : Fin 5))) (bc :=
      (e₁₂ ≫ SimplexCategory.δ (4 : Fin 5))) (abc :=
      (e₀₁₂ ≫ SimplexCategory.δ (4 : Fin 5)))
    (φ₁ := SimplexCategory.δ (3 : Fin 4) ≫
      SimplexCategory.δ (0 : Fin 5))
    (φ₂ := SimplexCategory.δ (3 : Fin 4) ≫
      SimplexCategory.δ (4 : Fin 5))
    (φ₃ := SimplexCategory.δ (2 : Fin 4) ≫
      SimplexCategory.δ (4 : Fin 5))
    (φ₄ := SimplexCategory.δ (1 : Fin 4) ≫
      SimplexCategory.δ (4 : Fin 5))
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (triangle_ext rfl rfl rfl)
    (triangle_ext rfl rfl rfl)
    (triangle_ext rfl rfl rfl)
    (triangle_ext rfl rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    W
  have hB := assocIso_eq (P := P) (SimplexCategory.δ (2 : Fin 5)) (a :=
      (e₀ ≫ SimplexCategory.δ (0 : Fin 5))) (b :=
      (e₁₂ ≫ SimplexCategory.δ (0 : Fin 5))) (c :=
      (e₂ ≫ SimplexCategory.δ (4 : Fin 5)))
    (ab :=
      (e₀₁₂ ≫ SimplexCategory.δ (0 : Fin 5))) (bc :=
      (e₀₁₂ ≫ SimplexCategory.δ (4 : Fin 5))) (abc :=
      (e₀₁₂ ≫ SimplexCategory.δ (2 : Fin 5)))
    (φ₁ := SimplexCategory.δ (1 : Fin 4) ≫
      SimplexCategory.δ (0 : Fin 5))
    (φ₂ := SimplexCategory.δ (2 : Fin 4) ≫
      SimplexCategory.δ (4 : Fin 5))
    (φ₃ := SimplexCategory.δ (2 : Fin 4) ≫
      SimplexCategory.δ (3 : Fin 5))
    (φ₄ := SimplexCategory.δ (1 : Fin 4) ≫
      SimplexCategory.δ (1 : Fin 5))
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (triangle_ext rfl rfl rfl)
    (triangle_ext rfl rfl rfl)
    (triangle_ext rfl rfl rfl)
    (triangle_ext rfl rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    W
  have hC := assocIso_eq (P := P) (SimplexCategory.δ (0 : Fin 5)) (a :=
      (e₀ ≫ SimplexCategory.δ (0 : Fin 5))) (b :=
      (e₁ ≫ SimplexCategory.δ (0 : Fin 5))) (c :=
      (e₁ ≫ SimplexCategory.δ (4 : Fin 5)))
    (ab :=
      (e₀₁ ≫ SimplexCategory.δ (0 : Fin 5))) (bc :=
      (e₁₂ ≫ SimplexCategory.δ (0 : Fin 5))) (abc :=
      (e₀₁₂ ≫ SimplexCategory.δ (0 : Fin 5)))
    (φ₁ := SimplexCategory.δ (0 : Fin 4) ≫
      SimplexCategory.δ (0 : Fin 5))
    (φ₂ := SimplexCategory.δ (3 : Fin 4) ≫
      SimplexCategory.δ (0 : Fin 5))
    (φ₃ := SimplexCategory.δ (2 : Fin 4) ≫
      SimplexCategory.δ (0 : Fin 5))
    (φ₄ := SimplexCategory.δ (1 : Fin 4) ≫
      SimplexCategory.δ (0 : Fin 5))
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (triangle_ext rfl rfl rfl)
    (triangle_ext rfl rfl rfl)
    (triangle_ext rfl rfl rfl)
    (triangle_ext rfl rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    W
  have hD := assocIso_eq (P := P) (SimplexCategory.δ (1 : Fin 5)) (a :=
      (e₀ ≫ SimplexCategory.δ (0 : Fin 5))) (b :=
      (e₁ ≫ SimplexCategory.δ (0 : Fin 5))) (c :=
      (e₁₂ ≫ SimplexCategory.δ (4 : Fin 5)))
    (ab :=
      (e₀₁ ≫ SimplexCategory.δ (0 : Fin 5))) (bc :=
      (e₀₁₂ ≫ SimplexCategory.δ (4 : Fin 5))) (abc :=
      (e₀₁₂ ≫ SimplexCategory.δ (2 : Fin 5)))
    (φ₁ := SimplexCategory.δ (0 : Fin 4) ≫
      SimplexCategory.δ (0 : Fin 5))
    (φ₂ := SimplexCategory.δ (1 : Fin 4) ≫
      SimplexCategory.δ (4 : Fin 5))
    (φ₃ := SimplexCategory.δ (1 : Fin 4) ≫
      SimplexCategory.δ (3 : Fin 5))
    (φ₄ := SimplexCategory.δ (1 : Fin 4) ≫
      SimplexCategory.δ (1 : Fin 5))
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (triangle_ext rfl rfl rfl)
    (triangle_ext rfl rfl rfl)
    (triangle_ext rfl rfl rfl)
    (triangle_ext rfl rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    W
  have hF := assocIso_eq (P := P) (SimplexCategory.δ (3 : Fin 5)) (a :=
      (e₀₁ ≫ SimplexCategory.δ (0 : Fin 5))) (b :=
      (e₁ ≫ SimplexCategory.δ (4 : Fin 5))) (c :=
      (e₂ ≫ SimplexCategory.δ (4 : Fin 5)))
    (ab :=
      (e₀₁₂ ≫ SimplexCategory.δ (0 : Fin 5))) (bc :=
      (e₁₂ ≫ SimplexCategory.δ (4 : Fin 5))) (abc :=
      (e₀₁₂ ≫ SimplexCategory.δ (2 : Fin 5)))
    (φ₁ := SimplexCategory.δ (2 : Fin 4) ≫
      SimplexCategory.δ (0 : Fin 5))
    (φ₂ := SimplexCategory.δ (3 : Fin 4) ≫
      SimplexCategory.δ (4 : Fin 5))
    (φ₃ := SimplexCategory.δ (2 : Fin 4) ≫
      SimplexCategory.δ (3 : Fin 5))
    (φ₄ := SimplexCategory.δ (1 : Fin 4) ≫
      SimplexCategory.δ (3 : Fin 5))
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (triangle_ext rfl rfl rfl)
    (triangle_ext rfl rfl rfl)
    (triangle_ext rfl rfl rfl)
    (triangle_ext rfl rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    (edge_ext rfl rfl)
    W
  exact pentagon_of_eq hA hB hC hD hF

/-- The pentagon identity. -/
theorem pentagon_assocIso (w x y z : P.Underlying) :
    tensorMap (assocIso w x y).hom (𝟙 z) ≫ (assocIso w (tensor x y) z).hom ≫
        tensorMap (𝟙 w) (assocIso x y z).hom =
      (assocIso (tensor w x) y z).hom ≫ (assocIso w x (tensor y z)).hom := by
  obtain ⟨W, ⟨A₀⟩, ⟨B₀⟩, ⟨C₀⟩, ⟨D₀⟩⟩ := P.exists_four w x y z
  suffices h : ∀ (a b c d : ⦋1⦌ ⟶ ⦋4⦌) (_ : e₀ ≫ SimplexCategory.δ (0 : Fin 5) = a)
      (_ : e₁ ≫ SimplexCategory.δ (0 : Fin 5) = b) (_ : e₁ ≫ SimplexCategory.δ (4 : Fin 5) = c)
      (_ : e₂ ≫ SimplexCategory.δ (4 : Fin 5) = d) (A : (P.pr a).obj W ≅ w)
      (B : (P.pr b).obj W ≅ x) (C : (P.pr c).obj W ≅ y) (D : (P.pr d).obj W ≅ z),
      tensorMap (assocIso w x y).hom (𝟙 z) ≫ (assocIso w (tensor x y) z).hom ≫
          tensorMap (𝟙 w) (assocIso x y z).hom =
        (assocIso (tensor w x) y z).hom ≫ (assocIso w x (tensor y z)).hom from
    h _ _ _ _ rfl rfl rfl rfl A₀ B₀ C₀ D₀
  intro a b c d ha hb hc hd A B C D
  have key : tensorMap (assocIso ((P.pr a).obj W) ((P.pr b).obj W) ((P.pr c).obj W)).hom
          (𝟙 ((P.pr d).obj W)) ≫
        (assocIso ((P.pr a).obj W) (tensor ((P.pr b).obj W) ((P.pr c).obj W))
          ((P.pr d).obj W)).hom ≫
        tensorMap (𝟙 ((P.pr a).obj W))
          (assocIso ((P.pr b).obj W) ((P.pr c).obj W) ((P.pr d).obj W)).hom =
      (assocIso (tensor ((P.pr a).obj W) ((P.pr b).obj W)) ((P.pr c).obj W) ((P.pr d).obj W)).hom ≫
        (assocIso ((P.pr a).obj W) ((P.pr b).obj W)
          (tensor ((P.pr c).obj W) ((P.pr d).obj W))).hom := by
    subst ha hb hc hd
    exact pentagon_pr W
  rw [← cancel_epi (tensorIso' (tensorIso' (tensorIso' A B) C) D).hom]
  simp only [tensorIso'_hom]
  conv_lhs =>
    rw [← Category.assoc, tensorMap_comp, Category.comp_id, assocIso_naturality,
      ← Category.id_comp D.hom, ← tensorMap_comp, Category.assoc,
      ← Category.assoc (tensorMap (tensorMap A.hom (tensorMap B.hom C.hom)) D.hom),
      assocIso_naturality, Category.assoc, tensorMap_comp, Category.comp_id, assocIso_naturality,
      ← Category.id_comp A.hom, ← tensorMap_comp]
  conv_rhs =>
    rw [← Category.assoc, assocIso_naturality, Category.assoc, assocIso_naturality]
  simp only [← Category.assoc]
  simp only [Category.assoc] at key ⊢
  exact (congrArg (· ≫ tensorMap A.hom (tensorMap B.hom (tensorMap C.hom D.hom))) key |>.trans
    (Category.assoc _ _ _)) |> fun h ↦ by simpa only [Category.assoc] using h

end Coherence

/-- The monoidal category of chains of length one: the product is composition, the first factor
last. -/
@[implicit_reducible]
noncomputable def monoidalCategory (P : ChainDiagram.{v, u}) : MonoidalCategory P.Underlying :=
  letI : MonoidalCategoryStruct P.Underlying :=
    { tensorObj := tensor
      tensorHom := fun f g => tensorMap f g
      whiskerLeft := fun x _ _ g => tensorMap (𝟙 x) g
      whiskerRight := fun f y => tensorMap f (𝟙 y)
      tensorUnit := P.unitObj
      associator := assocIso
      leftUnitor := leftIso
      rightUnitor := rightIso }
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := tensorMap_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := tensorMap_comp)
    (associator_naturality := assocIso_naturality)
    (leftUnitor_naturality := leftIso_naturality)
    (rightUnitor_naturality := rightIso_naturality)
    (pentagon := pentagon_assocIso)
    (triangle := triangle_assocIso)

end ChainDiagram

end HigherFusion
