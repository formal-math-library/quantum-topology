/-
The operadic nerve of a topological category of embeddings is that of its simplicial operad.
-/
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.CoherentSubcategory
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.OperadicNerveSimplexMap
import Canon.Lemmas.Links2.OperadicNerve.Embeddings
import Canon.Lemmas.FurtherNotions.LittleCubes.OperadicNerve

/-!
# The operadic nerve of a topological category of embeddings

Let `C` be a topological category with underlying sets and maps `U`.  The finite families of objects
of `C` and the families of morphisms with disjoint images make the operadic nerve of `C`.  It is
isomorphic, over the nerve of pointed finite sets, to the operadic nerve of the simplicial coloured
operad of these families of morphisms.

## Main definitions and results

* `Published2.OperadicNerve.nerveIso U hC`: the isomorphism, with `nerveIso_hom_comp_proj`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite MonoidalCategory InfinityCat
open InfinityCat.OperadicNerve (Fam)
open ColoredOperad.Tensor (fiber)
open FurtherNotions.SimplicialOperad (Operators simplices atDim operadicNerve operadicNerveProj)

noncomputable section

namespace Published2.OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- A map of pointed sets `α` and, for every `j`, a family of morphisms with disjoint images from
the members over `j` to `Y j`. -/
abbrev Maps (X Y : Fam U hC) : Type u :=
  Σ α : FinPointed.of X.1 ⟶ FinPointed.of Y.1,
    ∀ j : Fin Y.1, Embeddings U (fun i : fiber α j => X.2 i.1) (Y.2 j)

variable {X Y : Fam U hC}

/-- What the morphism of a map of pointed sets and of families of morphisms does with the member
`i`. -/
def component (p : Maps X Y) (i : Fin X.1) : Fam.Component X Y i :=
  match h : p.1.hom.toFun (some i) with
  | none => Sum.inl PUnit.unit
  | some j => Sum.inr ⟨j, (p.2 j).1 ⟨i, h⟩⟩

/-- A member that the map of pointed sets sends to the base point is discarded. -/
theorem component_eq_inl {p : Maps X Y} {i : Fin X.1} (h : p.1.hom.toFun (some i) = none) :
    component p i = Sum.inl PUnit.unit := by
  unfold component
  split
  · rfl
  · rename_i j h'
    exact absurd (h'.symm.trans h) (Option.some_ne_none j)

/-- A member over `j` goes to `Y j` by its morphism. -/
theorem component_eq_inr {p : Maps X Y} {i : Fin X.1} {j : Fin Y.1}
    (h : p.1.hom.toFun (some i) = some j) :
    component p i = Sum.inr ⟨j, (p.2 j).1 ⟨i, h⟩⟩ := by
  unfold component
  split
  · rename_i h'
    exact absurd (h.symm.trans h') (Option.some_ne_none j)
  · rename_i j' h'
    obtain rfl : j' = j := Option.some_injective _ (h'.symm.trans h)
    rfl

/-- If a member goes to `Y j` by the morphism `f`, then it lies over `j` and `f` is its morphism. -/
theorem eq_of_component_eq_inr {p : Maps X Y} {i : Fin X.1} {j : Fin Y.1} {f : X.2 i ⟶ Y.2 j}
    (h : component p i = Sum.inr ⟨j, f⟩) :
    ∃ h : p.1.hom.toFun (some i) = some j, (p.2 j).1 ⟨i, h⟩ = f := by
  rcases Option.eq_none_or_eq_some (p.1.hom.toFun (some i)) with hα | ⟨j', hα⟩
  · exact (Sum.inl_ne_inr ((component_eq_inl hα).symm.trans h)).elim
  · have h' := Sum.inr.inj ((component_eq_inr hα).symm.trans h)
    obtain rfl : j' = j := congrArg Sigma.fst h'
    exact ⟨hα, eq_of_heq (Sigma.mk.inj h').2⟩

/-- The morphism of families of a map of pointed sets and of families of morphisms. -/
def toHom (p : Maps X Y) : X ⟶ Y :=
  ⟨component p, fun i j f h => by
    obtain ⟨hi, rfl⟩ := eq_of_component_eq_inr h
    exact (p.2 j).2.1 ⟨i, hi⟩, fun i i' j f f' hii' h h' => by
    obtain ⟨hi, rfl⟩ := eq_of_component_eq_inr h
    obtain ⟨hi', rfl⟩ := eq_of_component_eq_inr h'
    exact (p.2 j).2.2 fun e => hii' (congrArg Subtype.val e)⟩

/-- The index map of the morphism of families is the given map of pointed sets. -/
theorem index_toHom (p : Maps X Y) (i : Fin X.1) :
    Fam.Hom.index (toHom p) i = p.1.hom.toFun (some i) := by
  change Sum.elim (fun _ => none) (fun q => some q.1) (component p i) = _
  rcases hα : p.1.hom.toFun (some i) with _ | j
  · rw [component_eq_inl hα]
    rfl
  · rw [component_eq_inr hα]
    rfl

/-- The morphism of families depends continuously on the families of morphisms. -/
theorem continuous_toHom : Continuous (toHom : Maps X Y → (X ⟶ Y)) := by
  refine continuous_sigma fun α => Continuous.subtype_mk (continuous_pi fun i => ?_) _
  rcases hα : α.hom.toFun (some i) with _ | j
  · exact continuous_const.congr fun c => (component_eq_inl (p := ⟨α, c⟩) hα).symm
  · have h : Continuous fun c : ∀ j, Embeddings U (fun i : fiber α j => X.2 i.1) (Y.2 j) =>
        (Sum.inr ⟨j, (c j).1 ⟨i, hα⟩⟩ : Fam.Component X Y i) :=
      continuous_inr.comp (continuous_sigmaMk.comp
        ((Embeddings.continuous_member (⟨i, hα⟩ : fiber α j)).comp (continuous_apply j)))
    exact h.congr fun c => (component_eq_inr (p := ⟨α, c⟩) hα).symm

/-- A morphism of families determines its map of pointed sets and its families of morphisms. -/
theorem toHom_injective : Function.Injective (toHom : Maps X Y → (X ⟶ Y)) := by
  rintro ⟨α, c⟩ ⟨α', c'⟩ h
  obtain rfl : α = α' := by
    refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
    rcases o with _ | i
    · exact α.hom.map_point.trans α'.hom.map_point.symm
    · rw [← index_toHom ⟨α, c⟩ i, h, index_toHom]
  refine congrArg (Sigma.mk α) (funext fun j => Subtype.ext (funext fun i => ?_))
  have h' := congrFun (congrArg Subtype.val h) i.1
  have h₁ := (component_eq_inr (p := ⟨α, c⟩) i.2).symm.trans
    (h'.trans (component_eq_inr (p := ⟨α, c'⟩) i.2))
  exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h₁)).2

/-- A continuous family of morphisms of families with one index map comes from a map of pointed
sets and continuous families of morphisms. -/
theorem exists_toHom_eq {T : Type*} [TopologicalSpace T] {F : T → (X ⟶ Y)} (hF : Continuous F)
    {α : Fin X.1 → Option (Fin Y.1)} (hα : ∀ t, Fam.Hom.index (F t) = α) :
    ∃ c : ∀ j, C(T, Embeddings U (fun i : fiber (FinPointed.ofPartial α) j => X.2 i.1) (Y.2 j)),
      ∀ t, toHom ⟨FinPointed.ofPartial α, fun j => c j t⟩ = F t := by
  choose f hf using fun (j : Fin Y.1) (t : T) (i : fiber (FinPointed.ofPartial α) j) =>
    Fam.Hom.exists_of_index_eq_some (F t) ((congrFun (hα t) i.1).trans i.2)
  refine ⟨fun j => ⟨fun t => ⟨f j t, fun i => (F t).2.1 i.1 j _ (hf j t i), fun i i' h =>
    (F t).2.2 i.1 i'.1 j _ _ (fun e => h (Subtype.ext e)) (hf j t i) (hf j t i')⟩, ?_⟩, fun t => ?_⟩
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have he : Topology.IsEmbedding fun g : X.2 i.1 ⟶ Y.2 j =>
        (Sum.inr ⟨j, g⟩ : Fam.Component X Y i.1) :=
      Topology.IsEmbedding.inr.comp Topology.IsEmbedding.sigmaMk
    exact he.continuous_iff.2 (((continuous_apply i.1).comp
      (continuous_subtype_val.comp hF)).congr fun t => hf j t i)
  · refine Subtype.ext (funext fun i => ?_)
    rcases hi : α i with _ | j
    · refine (component_eq_inl hi).trans ?_
      have h := (congrFun (hα t) i).trans hi
      change Sum.elim (fun _ => none) (fun q => some q.1) ((F t).1 i) = none at h
      rcases hq : (F t).1 i with u | q
      · rfl
      · rw [hq] at h
        exact absurd h (Option.some_ne_none _)
    · exact (component_eq_inr hi).trans (hf j t ⟨i, hi⟩).symm

/-! ### The simplicial categories of operators -/

/-- A sequence of colours of the simplicial operad as a family of objects of `C`. -/
def toFam (X : Operators (operad U hC)) : Fam U hC :=
  ⟨X.len, X.color⟩

variable {X Y Z : Operators (operad U hC)} {d : SimplexCategoryᵒᵖ}

/-- A simplex of operations as a continuous family of families of morphisms. -/
def family {I : Type} [Finite I] {X : I → C} {Y : C} (φ : ((operad U hC).Mul I X Y).obj d) :
    C(stdSimplex ℝ (Fin (d.unop.len + 1)), Embeddings U X Y) :=
  TopCat.toSSetObjEquiv (TopCat.of (Embeddings U X Y)) d φ

/-- A simplex of operations is determined by its continuous family. -/
theorem family_ext {I : Type} [Finite I] {X : I → C} {Y : C}
    {φ φ' : ((operad U hC).Mul I X Y).obj d} (h : ∀ t, family φ t = family φ' t) : φ = φ' :=
  (TopCat.toSSetObjEquiv (TopCat.of (Embeddings U X Y)) d).injective (ContinuousMap.ext h)

/-- Equal simplices of operations over equal families of objects have equal members. -/
theorem family_heq {I : Type} [Finite I] {X X' : I → C} {Y : C} (hX : X = X')
    {φ : ((operad U hC).Mul I X Y).obj d} {φ' : ((operad U hC).Mul I X' Y).obj d} (h : φ ≍ φ')
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) (i : I) :
    (family φ t).1 i ≍ (family φ' t).1 i := by
  subst hX
  cases h
  rfl

/-- The member of the unit operation is the identity. -/
theorem family_unitMul {I : Type} [Finite I] (X : I → C) (i : I) (h : ∀ j, j = i)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    (family (U := U) (hC := hC) (ColoredOperad.Tensor.unitMul (O := simplices (operad U hC) d)
      X i h) t).1 i = 𝟙 (X i) := by
  let e : I ≃ PUnit := ⟨fun _ => PUnit.unit, fun _ => i, fun j => (h j).symm, fun _ => rfl⟩
  exact eq_of_heq (family_heq (U := U) (hC := hC) (funext fun j => congrArg X (h j))
    (ColoredOperad.Tensor.unitMul_heq (O := simplices (operad U hC) d) X i h e) t i)

/-- The map of pointed sets and the families of morphisms at a point of the standard simplex. -/
def evalAt (φ : atDim X d ⟶ atDim Y d) (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    Maps (toFam X) (toFam Y) :=
  ⟨φ.base, fun j => family (hC := hC) (φ.mul j) t⟩

/-- They depend continuously on the point of the standard simplex. -/
theorem continuous_evalAt (φ : atDim X d ⟶ atDim Y d) : Continuous (evalAt φ) := by
  let c (j : Fin (toFam Y).1) : C(stdSimplex ℝ (Fin (d.unop.len + 1)),
      Embeddings U (fun i : fiber φ.base j => (toFam X).2 i.1) ((toFam Y).2 j)) :=
    family (hC := hC) (φ.mul j)
  have h : Continuous fun t j => c j t := continuous_pi fun j => (c j).continuous
  exact continuous_sigmaMk.comp h

/-- A simplex of the simplicial category of operators as a simplex of the space of morphisms of
families. -/
def toSing (φ : atDim X d ⟶ atDim Y d) : (sHom (toFam X) (toFam Y)).obj d :=
  (TopCat.toSSetObjEquiv (TopCat.of (toFam X ⟶ toFam Y)) d).symm
    ⟨fun t => toHom (evalAt φ t), continuous_toHom.comp (continuous_evalAt φ)⟩

/-- The morphism of families at a point of the standard simplex. -/
theorem simplexMap_toSing (φ : atDim X d ⟶ atDim Y d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    Fam.simplexMap (toSing φ) t = toHom (evalAt φ t) :=
  congrFun (congrArg DFunLike.coe (Fam.simplexMap_toSSetObjEquiv_symm _)) t

/-- At every point of the simplex the identity of the category of operators is the identity. -/
theorem toHom_one (X : Operators (operad U hC)) (d : SimplexCategoryᵒᵖ)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    toHom (evalAt (𝟙 (atDim X d)) t) = 𝟙 (toFam X) := by
  refine Subtype.ext (funext fun i => ?_)
  refine (component_eq_inr (p := evalAt (𝟙 (atDim X d)) t) (i := i) (j := i) rfl).trans ?_
  exact congrArg (fun f => (Sum.inr ⟨i, f⟩ : Fam.Component (toFam X) (toFam X) i))
    (family_unitMul (U := U) (hC := hC)
      (fun k : fiber (𝟙 (FinPointed.of X.len)) i => X.color k.1) ⟨i, rfl⟩
      (fun k => Subtype.ext (Option.some_injective _ k.2)) t)

/-- The members of a composite of maps of operators are composites of members. -/
theorem member_comp (φ : atDim X d ⟶ atDim Y d) (ψ : atDim Y d ⟶ atDim Z d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) {l : Fin Z.len} (k : fiber (φ ≫ ψ).base l)
    {q : Σ j : fiber ψ.base l, fiber φ.base j.1}
    (h : ColoredOperad.Tensor.compFiberEquiv φ.base ψ.base l k = q) :
    ((evalAt (φ ≫ ψ) t).2 l).1 k ≍ ((evalAt φ t).2 q.1.1).1 q.2 ≫ ((evalAt ψ t).2 l).1 q.1 := by
  subst h
  rfl

/-- At every point of the simplex a composite of maps of operators is the composite of the morphisms
of families. -/
theorem toHom_comp (φ : atDim X d ⟶ atDim Y d) (ψ : atDim Y d ⟶ atDim Z d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    toHom (evalAt (φ ≫ ψ) t) = toHom (evalAt φ t) ≫ toHom (evalAt ψ t) := by
  refine Subtype.ext (funext fun i => ?_)
  change component (evalAt (φ ≫ ψ) t) i =
    Fam.compComponent (component (evalAt φ t) i) (component (evalAt ψ t))
  have hc : (φ ≫ ψ).base.hom.toFun (some i) = ψ.base.hom.toFun (φ.base.hom.toFun (some i)) := rfl
  rcases Option.eq_none_or_eq_some (φ.base.hom.toFun (some i)) with hi | ⟨j, hi⟩
  · rw [hi, ColoredOperad.Tensor.map_none] at hc
    rw [component_eq_inl (p := evalAt (φ ≫ ψ) t) hc, component_eq_inl (p := evalAt φ t) hi]
    rfl
  rw [hi] at hc
  rcases Option.eq_none_or_eq_some (ψ.base.hom.toFun (some j)) with hj | ⟨l, hj⟩
  · rw [component_eq_inl (p := evalAt (φ ≫ ψ) t) (hc.trans hj),
      component_eq_inr (p := evalAt φ t) hi]
    change _ = Sum.map _root_.id _ (component (evalAt ψ t) j)
    rw [component_eq_inl (p := evalAt ψ t) hj]
    rfl
  · refine Eq.trans ?_ ((Fam.compComponent_eq_inr_iff _ _ _ _).2 ⟨j, _, _,
      component_eq_inr (p := evalAt φ t) hi, component_eq_inr (p := evalAt ψ t) hj, rfl⟩).symm
    have hE : ColoredOperad.Tensor.compFiberEquiv φ.base ψ.base l ⟨i, hc.trans hj⟩ =
        ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ :=
      (Equiv.eq_symm_apply _).1 rfl
    refine (component_eq_inr (p := evalAt (φ ≫ ψ) t) (hc.trans hj)).trans ?_
    refine congrArg (fun f => (Sum.inr ⟨l, f⟩ : Fam.Component (toFam X) (toFam Z) i))
      (eq_of_heq ?_)
    have h := member_comp φ ψ t ⟨i, hc.trans hj⟩ hE
    exact h

variable (U hC) in
/-- The simplicial category of operators of the simplicial operad is the simplicial category of
families. -/
def functor : EnrichedFunctor SSet.{u} (Operators (operad U hC)) (Fam U hC) where
  obj := toFam
  map X Y :=
    { app := fun d => ↾(toSing (X := X) (Y := Y))
      naturality := fun d d' f => by
        ext φ
        rfl }
  map_id X := by
    ext d u
    refine Fam.simplexMap_injective (ContinuousMap.ext fun t => ?_)
    exact (simplexMap_toSing (𝟙 (atDim X d)) t).trans (toHom_one X d t)
  map_comp X Y Z := by
    ext d φ
    refine Fam.simplexMap_injective (ContinuousMap.ext fun t => ?_)
    refine (simplexMap_toSing (X := X) (Y := Z) (φ.1 ≫ φ.2) t).trans ?_
    refine (toHom_comp (X := X) (Y := Y) (Z := Z) φ.1 φ.2 t).trans ?_
    exact (Fam.simplexMap_sComp (toSing (X := X) (Y := Y) φ.1) (toSing (X := Y) (Y := Z) φ.2)
      t).symm

/-- The simplices of maps of operators between two objects are the singular simplices of the space
of morphisms of families. -/
theorem bijective_toSing (X Y : Operators (operad U hC)) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective (toSing (X := X) (Y := Y) (d := d)) := by
  have t₀ : stdSimplex ℝ (Fin (d.unop.len + 1)) := stdSimplex.vertex 0
  constructor
  · intro φ ψ h
    have h' (t) : evalAt φ t = evalAt ψ t := toHom_injective ((simplexMap_toSing φ t).symm.trans
      ((congrArg (fun x => Fam.simplexMap x t) h).trans (simplexMap_toSing ψ t)))
    obtain ⟨α, c⟩ := φ
    obtain ⟨β, c'⟩ := ψ
    obtain rfl : α = β := congrArg Sigma.fst (h' t₀)
    exact congrArg (ColoredOperad.Tensor.Hom.mk α) (funext fun j =>
      family_ext (U := U) (hC := hC) fun t => congrFun (eq_of_heq (Sigma.mk.inj (h' t)).2) j)
  · intro σ
    have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
      isPreconnected_iff_preconnectedSpace.1
        (convex_stdSimplex ℝ (Fin (d.unop.len + 1))).isPreconnected
    obtain ⟨c, hc⟩ := exists_toHom_eq (Fam.simplexMap σ).continuous fun t =>
      ((Fam.isLocallyConstant_hom_index (toFam X) (toFam Y)).comp_continuous
        (Fam.simplexMap σ).continuous).apply_eq_of_preconnectedSpace t t₀
    refine ⟨ColoredOperad.Tensor.Hom.mk (FinPointed.ofPartial _) fun j =>
      (TopCat.toSSetObjEquiv (TopCat.of (Embeddings U _ _)) d).symm (c j),
        Fam.simplexMap_injective (ContinuousMap.ext fun t => ?_)⟩
    exact (simplexMap_toSing _ t).trans (hc t)

variable (U hC) in
/-- The map of the operadic nerve of the simplicial operad to the operadic nerve of `C` that
composes a simplex with the functor between the categories of operators. -/
def nerveMap : operadicNerve (operad U hC) ⟶ InfinityCat.OperadicNerve U hC :=
  CoherentNerve.mapOfEnriched (functor U hC)

variable (U hC) in
/-- In every dimension the map between the operadic nerves is a bijection. -/
theorem bijective_nerveMap_app (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((nerveMap U hC).app d) := by
  have hmap X Y d : Function.Injective (((functor U hC).map X Y).app d) :=
    (bijective_toSing X Y d).1
  refine ⟨CoherentNerve.comp_injective (G := functor U hC) ?_ hmap, fun S => ?_⟩
  · rintro ⟨m, c⟩ ⟨m', c'⟩ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    exact congrArg (ColoredOperad.Tensor.mk m) (eq_of_heq h)
  · exact CoherentNerve.exists_comp_eq hmap S (fun a => ⟨(S.obj ⟨a⟩).1, (S.obj ⟨a⟩).2⟩)
      (fun _ => rfl) fun a b d s => (bijective_toSing _ _ d).2 _

variable (U hC) in
/-- The operadic nerve of a topological category with underlying sets and maps is the operadic nerve
of the simplicial operad of families of morphisms with disjoint images. -/
def nerveIso : operadicNerve (operad U hC) ≅ InfinityCat.OperadicNerve U hC :=
  NatIso.ofComponents (fun d => (Equiv.ofBijective _ (bijective_nerveMap_app U hC d)).toIso)
    fun f => (nerveMap U hC).naturality f

/-- The comparison of the two categories of operators keeps the map of pointed sets of every
morphism. -/
theorem map_underlying_functor {X Y : Operators (operad U hC)} (φ : X ⟶ Y) :
    (Fam.indexFunctor U hC).map ((CoherentNerve.underlying (functor U hC)).map φ) =
      (FurtherNotions.SimplicialOperad.indexFunctor (operad U hC)).map φ := by
  funext i
  rw [CoherentNerve.underlying_map, FurtherNotions.SimplicialOperad.homEquiv'_eq,
    Fam.homEquiv'_symm_eq]
  exact index_toHom (evalAt φ _) i

variable (U hC) in
/-- The isomorphism lies over the nerve of pointed finite sets. -/
theorem nerveIso_hom_comp_proj :
    (nerveIso U hC).hom ≫ InfinityCat.OperadicNerve.proj U hC =
      operadicNerveProj (operad U hC) := by
  ext d S
  change CoherentNerve.toNerveApp (Fam.isConstantOnEdges_indexFunctor U hC) d.unop.len
      (EnrichedFunctor.comp SSet S (functor U hC)) =
    CoherentNerve.toNerveApp FurtherNotions.SimplicialOperad.isConstantOnEdges_indexFunctor
      d.unop.len S
  unfold CoherentNerve.toNerveApp
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_
  refine (congrArg (Fam.indexFunctor U hC).map
    (CoherentNerve.underlying_comp_map S (functor U hC) _)).trans ?_
  exact map_underlying_functor _

end Published2.OperadicNerve
