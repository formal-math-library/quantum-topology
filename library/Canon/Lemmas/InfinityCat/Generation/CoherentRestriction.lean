import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.Stable.FullInclusion

/-!
# Restriction of coherent diagrams to subobjects

A part of a presentable infinity-category `Y` is a presentable infinity-category with an
embedding into `Y` that is injective and full, preserves small colimits and detects the maps
that preserve them.  A coherent diagram of presentable infinity-categories with a part of each
value, such that every map of the diagram carries part into part, restricts to a coherent
diagram of the parts, uniquely.

## Main definitions

* `InfinityCat.Generation.Part`: parts of a presentable infinity-category.
* `InfinityCat.Generation.restrict`: the restriction of a coherent diagram to parts.
-/

universe w v u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet

namespace InfinityCat

namespace Generation

section HomLift

variable {A A' B B' : SSet.{v}} {d : SimplexCategoryᵒᵖ}

/-- The value of a simplex of a simplicial set of maps. -/
def value (φ : (sHom A B).obj d) (c : SimplexCategoryᵒᵖ) (f : d ⟶ c) : A.obj c ⟶ B.obj c :=
  Functor.HomObj.app φ c f

theorem value_ext {φ ψ : (sHom A B).obj d}
    (h : ∀ c f x, value φ c f x = value ψ c f x) : φ = ψ :=
  Functor.functorHom_ext fun c f => ConcreteCategory.hom_ext _ _ (h c f)

theorem value_map {d' : SimplexCategoryᵒᵖ} (g : d ⟶ d') (φ : (sHom A B).obj d)
    (c : SimplexCategoryᵒᵖ) (f : d' ⟶ c) :
    value ((sHom A B).map g φ) c f = value φ c (g ≫ f) :=
  rfl

theorem map_value (φ : (sHom A B).obj d) {c c' : SimplexCategoryᵒᵖ} (g : c ⟶ c') (f : d ⟶ c)
    (x : A.obj c) : B.map g (value φ c f x) = value φ c' (f ≫ g) (A.map g x) :=
  (ConcreteCategory.congr_hom (Functor.HomObj.naturality φ g f) x).symm

theorem value_homEquiv' (g : A ⟶ B) (c : SimplexCategoryᵒᵖ) (f : op ⦋0⦌ ⟶ c) (x : A.obj c) :
    value (homEquiv' A B g) c f x = g.app c x :=
  rfl

theorem homEquiv'_symm_app (φ : (sHom A B) _⦋0⦌) (c : SimplexCategoryᵒᵖ) (f : op ⦋0⦌ ⟶ c)
    (x : A.obj c) : ((homEquiv' A B).symm φ).app c x = value φ c f x := by
  rw [← value_homEquiv' ((homEquiv' A B).symm φ) c f x, Equiv.apply_symm_apply]

/-- A simplex whose vertices are values of a full inclusion is a value of it. -/
theorem mem_range_of_isFullInclusion {i : A ⟶ B} (hi : IsFullInclusion i)
    {c : SimplexCategoryᵒᵖ} (z : B.obj c)
    (hz : ∀ v : ⦋0⦌ ⟶ c.unop, B.map v.op z ∈ Set.range (i.app (op ⦋0⦌))) :
    z ∈ Set.range (i.app c) := by
  obtain ⟨g, hg⟩ := hi.exists_lift (SSet.yonedaEquiv.symm z) fun t =>
    hz (SSet.stdSimplex.objEquiv t)
  refine ⟨SSet.yonedaEquiv g, ?_⟩
  rw [← SSet.yonedaEquiv_comp, hg, Equiv.apply_symm_apply]

/-- A full inclusion reflects invertible edges. -/
theorem isInvertibleEdge_of_isFullInclusion {i : A ⟶ B} (hi : IsFullInclusion i) {x y : A _⦋0⦌}
    (e : Edge x y) (he : IsInvertibleEdge (e.map i)) : IsInvertibleEdge e := by
  have := hi.mono
  have hinj : ∀ {n : ℕ}, Function.Injective (i.app (op ⦋n⦌)) := fun {n} =>
    (mono_iff_injective _).1 inferInstance
  have edge : ∀ {a b : A _⦋0⦌} (g : Edge (i.app _ a) (i.app _ b)),
      ∃ g' : Edge a b, g'.edge ∈ i.app _ ⁻¹' {g.edge} := by
    intro a b g
    obtain ⟨g', hg'⟩ := mem_range_of_isFullInclusion hi g.edge fun v => by
      obtain ⟨j, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
      fin_cases j
      · refine ⟨a, g.src_eq.symm.trans ?_⟩
        exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => B.map φ.op g.edge) (by ext l; fin_cases l; rfl)
      · refine ⟨b, g.tgt_eq.symm.trans ?_⟩
        exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => B.map φ.op g.edge) (by ext l; fin_cases l; rfl)
    refine ⟨Edge.mk g' (hinj ?_) (hinj ?_), hg'⟩
    · rw [SSet.δ_naturality_apply, hg', g.src_eq]
    · rw [SSet.δ_naturality_apply, hg', g.tgt_eq]
  have triangle : ∀ {a b c : A _⦋0⦌} (f : Edge a b) (g : Edge b c) (k : Edge a c)
      (f₁ : Edge (i.app _ a) (i.app _ b)) (g₁ : Edge (i.app _ b) (i.app _ c))
      (k₁ : Edge (i.app _ a) (i.app _ c)), i.app _ f.edge = f₁.edge → i.app _ g.edge = g₁.edge →
      i.app _ k.edge = k₁.edge → Edge.CompStruct f₁ g₁ k₁ →
      Nonempty (Edge.CompStruct f g k) := by
    intro a b c f g k f₁ g₁ k₁ hf hg hk σ
    obtain ⟨s, hs⟩ := mem_range_of_isFullInclusion hi σ.simplex fun v => by
      obtain ⟨j, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
      have face : ∀ (l : Fin 3) (m : Fin 2), B.map (SimplexCategory.δ m ≫
          SimplexCategory.δ l).op σ.simplex = B.δ m (B.δ l σ.simplex) := fun l m => by
        rw [op_comp, Functor.map_comp_apply]
        rfl
      fin_cases j
      · refine ⟨a, (f₁.src_eq.symm.trans ((congrArg (B.δ 1) σ.d₂.symm).trans (face 2 1).symm)).trans
          (congrArg (fun φ : ⦋0⦌ ⟶ ⦋2⦌ => B.map φ.op σ.simplex) (by ext l; fin_cases l; rfl))⟩
      · refine ⟨b, (f₁.tgt_eq.symm.trans ((congrArg (B.δ 0) σ.d₂.symm).trans (face 2 0).symm)).trans
          (congrArg (fun φ : ⦋0⦌ ⟶ ⦋2⦌ => B.map φ.op σ.simplex) (by ext l; fin_cases l; rfl))⟩
      · refine ⟨c, (g₁.tgt_eq.symm.trans ((congrArg (B.δ 0) σ.d₀.symm).trans (face 0 0).symm)).trans
          (congrArg (fun φ : ⦋0⦌ ⟶ ⦋2⦌ => B.map φ.op σ.simplex) (by ext l; fin_cases l; rfl))⟩
    refine ⟨Edge.CompStruct.mk s (hinj ?_) (hinj ?_) (hinj ?_)⟩
    · rw [SSet.δ_naturality_apply, hs, σ.d₂, hf]
    · rw [SSet.δ_naturality_apply, hs, σ.d₀, hg]
    · rw [SSet.δ_naturality_apply, hs, σ.d₁, hk]
  have hid : ∀ a : A _⦋0⦌, i.app _ (Edge.id a).edge = (Edge.id (i.app _ a)).edge := fun a =>
    congrArg Edge.edge (Edge.map_id (X := A) a i)
  obtain ⟨g, l, ⟨σ⟩, ⟨τ⟩⟩ := he
  obtain ⟨g', hg'⟩ := edge g
  obtain ⟨l', hl'⟩ := edge l
  exact ⟨g', l', triangle e g' (Edge.id x) (e.map i) g (Edge.id _) rfl hg' (hid x) σ,
    triangle l' e (Edge.id y) l (e.map i) (Edge.id _) hl' rfl (hid y) τ⟩

variable (A) in
/-- Composition with a map, on simplicial sets of maps. -/
def postMap (i : A' ⟶ B') : sHom A A' ⟶ sHom A B' where
  app _ := ↾fun φ => Functor.HomObj.comp φ (Functor.HomObj.ofNatTrans i)
  naturality _ _ _ := rfl

variable (B') in
/-- Precomposition with a map, on simplicial sets of maps. -/
def preMap (i : A ⟶ B) : sHom B B' ⟶ sHom A B' where
  app _ := ↾fun φ => Functor.HomObj.comp (Functor.HomObj.ofNatTrans i) φ
  naturality _ _ _ := rfl

theorem value_postMap (i : A' ⟶ B') (φ : (sHom A A').obj d) (c : SimplexCategoryᵒᵖ) (f : d ⟶ c)
    (x : A.obj c) : value ((postMap A i).app d φ) c f x = i.app c (value φ c f x) :=
  rfl

/-- Composition with a full inclusion is a full inclusion. -/
theorem isFullInclusion_postMap {i : A' ⟶ B'} (hi : IsFullInclusion i) :
    IsFullInclusion (postMap A i) :=
  hi.ihom A

/-- A simplex of maps whose vertices carry the vertices of `A` into the values of a full map
lifts along it. -/
theorem exists_postMap_eq {i : A' ⟶ B'} (hi : IsFullInclusion i) [Mono i] (φ : (sHom A B').obj d)
    (h : ∀ (x : A _⦋0⦌) (f : d ⟶ op ⦋0⦌), value φ _ f x ∈ Set.range (i.app (op ⦋0⦌))) :
    ∃ ψ : (sHom A A').obj d, (postMap A i).app d ψ = φ := by
  have hinj : ∀ c, Function.Injective (i.app c) := fun c =>
    (mono_iff_injective _).1 inferInstance
  have hex : ∀ c (f : d ⟶ c) (x : A.obj c), ∃ y, i.app c y = value φ c f x := fun c f x =>
    mem_range_of_isFullInclusion hi _ fun v => by
      rw [map_value φ v.op f x]
      exact h _ _
  choose g hg using hex
  refine ⟨{ app := fun c f => ↾fun x => g c f x, naturality := fun {c c'} k f => ?_ },
    value_ext fun c f x => hg c f x⟩
  refine ConcreteCategory.hom_ext _ _ fun x => hinj _ ?_
  change i.app c' (g c' (f ≫ k) (A.map k x)) = i.app c' (A'.map k (g c f x))
  rw [hg, NatTrans.naturality_apply, hg, map_value]

end HomLift

/-- A part of a presentable infinity-category `Y`: a presentable infinity-category with an
injective full map to `Y` that preserves small colimits and detects the maps preserving them. -/
structure Part (Y : PresentableObj.{w, u}) where
  /-- The presentable infinity-category of the part. -/
  obj : PresentableObj.{w, u}
  /-- The embedding. -/
  map : obj.carrier ⟶ Y.carrier
  mono : Mono map
  full : IsFullInclusion map
  preserves : PreservesSmallColimits.{w} map
  detects : ∀ {Z : SSet.{u}} (f : Z ⟶ obj.carrier),
    PreservesSmallColimits.{w} (f ≫ map) → PreservesSmallColimits.{w} f

instance Part.instMonoMap {Y : PresentableObj.{w, u}} (P : Part Y) : Mono P.map := P.mono

namespace Part

/-- A presentable infinity-category as a part of itself. -/
def whole (Y : PresentableObj.{w, u}) : Part Y where
  obj := Y
  map := 𝟙 _
  mono := inferInstance
  full := ⟨inferInstance, fun f _ => ⟨f, Category.comp_id f⟩⟩
  preserves := PresentableObj.preservesSmallColimits_id _
  detects f hf := by rwa [Category.comp_id] at hf

variable {Y : PresentableObj.{w, u}}

/-- The vertices of `Y` in a part. -/
def vertices (P : Part Y) : Set (Y.carrier _⦋0⦌) :=
  Set.range (P.map.app (op ⦋0⦌))

theorem vertices_whole (Y : PresentableObj.{w, u}) : (whole Y).vertices = Set.univ :=
  Set.range_id

theorem map_injective (P : Part Y) (c : SimplexCategoryᵒᵖ) : Function.Injective (P.map.app c) :=
  (mono_iff_injective _).1 inferInstance

/-- A simplex of maps from `Y` to `Y'` that carries a part into a part restricts to a simplex of
maps of the parts. -/
theorem exists_restriction {Y' : PresentableObj.{w, u}} (P : Part Y) (P' : Part Y')
    {d : SimplexCategoryᵒᵖ} (φ : (PresentableObj.mappingSpace Y Y' : SSet.{u}).obj d)
    (h : ∀ (x : P.obj.carrier _⦋0⦌) (f : d ⟶ op ⦋0⦌),
      value φ.1 _ f (P.map.app _ x) ∈ P'.vertices) :
    ∃ ψ : (PresentableObj.mappingSpace P.obj P'.obj : SSet.{u}).obj d,
      ∀ c f x, P'.map.app c (value ψ.1 c f x) = value φ.1 c f (P.map.app c x) := by
  obtain ⟨ψ, hψ⟩ := exists_postMap_eq P'.full ((preMap Y'.carrier P.map).app d φ.1) h
  refine ⟨⟨ψ, fun e => ?_, fun v => ?_⟩, fun c f x => congrArg (fun t => value t c f x) hψ⟩
  · refine isInvertibleEdge_of_isFullInclusion (isFullInclusion_postMap P'.full) _
      (isInvertibleEdge_of_edge_eq ?_
      (IsInvertibleEdge.map (φ.2.1 e) (preMap Y'.carrier P.map)))
    change (preMap Y'.carrier P.map).app _ ((sHom Y.carrier Y'.carrier).map e.op φ.1) =
      (postMap P.obj.carrier P'.map).app _ ((sHom P.obj.carrier P'.obj.carrier).map e.op ψ)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hψ]
  · refine P'.detects _ ?_
    have key : (homEquiv' P.obj.carrier P'.obj.carrier).symm
        ((sHom P.obj.carrier P'.obj.carrier).map v.op ψ) ≫ P'.map =
        P.map ≫ (homEquiv' Y.carrier Y'.carrier).symm
          ((sHom Y.carrier Y'.carrier).map v.op φ.1) := by
      refine NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _ fun x => ?_)
      let f : op ⦋0⦌ ⟶ c := (SimplexCategory.const c.unop ⦋0⦌ 0).op
      refine (congrArg (P'.map.app c) (homEquiv'_symm_app _ c f x)).trans
        (Eq.trans ?_ (homEquiv'_symm_app _ c f (P.map.app c x)).symm)
      exact congrArg (fun t => value t c (v.op ≫ f) x) hψ
    rw [key]
    exact PresentableObj.preservesSmallColimits_comp P.preserves (φ.2.2 v)

end Part

section Restrict

variable {J : Type u} [LinearOrder J]
  (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) (PresentableObj.{w, u}))
  (P : ∀ i, Part (S.obj i))

/-- The condition on parts of the values of a coherent diagram: each of its maps carries part
into part. -/
def Compatible : Prop :=
  ∀ (i j : SimplicialThickening J) (p : i ⟶ j) (x : (P i).obj.carrier _⦋0⦌),
    ((CoherentNerve.underlying S).map p).1.app (op ⦋0⦌) ((P i).map.app _ x) ∈ (P j).vertices

variable {S P}

theorem Compatible.exists_map (hP : Compatible S P) (i j : SimplicialThickening J)
    (d : SimplexCategoryᵒᵖ) (σ : (i ⟶[SSet.{u}] j).obj d) :
    ∃ ψ : (PresentableObj.mappingSpace (P i).obj (P j).obj : SSet.{u}).obj d,
      ∀ c f x, (P j).map.app c (value ψ.1 c f x) =
        value ((S.map i j).app d σ).1 c f ((P i).map.app c x) := by
  refine (P i).exists_restriction (P j) ((S.map i j).app d σ) fun x f => ?_
  obtain ⟨p, hp⟩ := (homEquiv' i j).surjective ((i ⟶[SSet.{u}] j).map f σ)
  have h := hP i j p x
  rw [CoherentNerve.underlying_map, hp, NatTrans.naturality_apply] at h
  change ((homEquiv' _ _).symm ((sHom (S.obj i).carrier (S.obj j).carrier).map f
    ((S.map i j).app d σ).1)).app (op ⦋0⦌) ((P i).map.app _ x) ∈ _ at h
  rwa [homEquiv'_symm_app _ _ (𝟙 _), value_map, Category.comp_id] at h

/-- The restriction of the map of mapping objects. -/
noncomputable def restrictMap (hP : Compatible S P) (i j : SimplicialThickening J) :
    (i ⟶[SSet.{u}] j) ⟶ sHom (P i).obj (P j).obj where
  app d := ↾fun σ => (hP.exists_map i j d σ).choose
  naturality d d' g := by
    refine ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext (value_ext fun c f x =>
      (P j).map_injective c ?_)
    change (P j).map.app c (value (hP.exists_map i j d' _).choose.1 c f x) =
      (P j).map.app c (value (hP.exists_map i j d σ).choose.1 c (g ≫ f) x)
    refine ((hP.exists_map i j d' _).choose_spec c f x).trans
      (Eq.trans ?_ ((hP.exists_map i j d σ).choose_spec c (g ≫ f) x).symm)
    exact congrArg (fun t : (PresentableObj.mappingSpace (S.obj i) (S.obj j) : SSet.{u}).obj d' =>
      value t.1 c f ((P i).map.app c x)) (NatTrans.naturality_apply (S.map i j) g σ)

theorem restrictMap_spec (hP : Compatible S P) (i j : SimplicialThickening J)
    (d : SimplexCategoryᵒᵖ) (σ : (i ⟶[SSet.{u}] j).obj d) (c : SimplexCategoryᵒᵖ) (f : d ⟶ c)
    (x : (P i).obj.carrier.obj c) :
    (P j).map.app c (value ((restrictMap hP i j).app d σ).1 c f x) =
      value ((S.map i j).app d σ).1 c f ((P i).map.app c x) :=
  (hP.exists_map i j d σ).choose_spec c f x

theorem value_eId (X : PresentableObj.{w, u}) (d c : SimplexCategoryᵒᵖ) (f : d ⟶ c)
    (z : (𝟙_ SSet.{u}).obj d) (x : X.carrier.obj c) :
    value ((eId SSet.{u} X).app d z).1 c f x = x :=
  rfl

theorem value_eComp (X Y Z : PresentableObj.{w, u}) (d c : SimplexCategoryᵒᵖ) (f : d ⟶ c)
    (a : (sHom X Y).obj d) (b : (sHom Y Z).obj d) (x : X.carrier.obj c) :
    value ((eComp SSet.{u} X Y Z).app d (a, b)).1 c f x = value b.1 c f (value a.1 c f x) :=
  rfl

/-- The restriction of a coherent diagram to parts of its values. -/
noncomputable def restrict (hP : Compatible S P) :
    EnrichedFunctor SSet.{u} (SimplicialThickening J) (PresentableObj.{w, u}) where
  obj i := (P i).obj
  map := restrictMap hP
  map_id i := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext
      (value_ext fun c f x => (P i).map_injective c ?_))
    change (P i).map.app c (value ((restrictMap hP i i).app d ((eId SSet i).app d z)).1 c f x) = _
    rw [restrictMap_spec, value_eId]
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (S.map_id i) d) z
    exact (congrArg (fun t : (PresentableObj.mappingSpace (S.obj i) (S.obj i) : SSet.{u}).obj d =>
      value t.1 c f ((P i).map.app c x)) h).trans (value_eId _ d c f z _)
  map_comp i j k := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨σ, τ⟩ => Subtype.ext
      (value_ext fun c f x => (P k).map_injective c ?_))
    change (P k).map.app c
        (value ((restrictMap hP i k).app d ((eComp SSet i j k).app d (σ, τ))).1 c f x) =
      (P k).map.app c (value ((eComp SSet _ _ _).app d
        ((restrictMap hP i j).app d σ, (restrictMap hP j k).app d τ)).1 c f x)
    rw [restrictMap_spec, value_eComp, restrictMap_spec, restrictMap_spec, ← value_eComp]
    have h := NatTrans.congr_app (S.map_comp i j k) d
    exact congrArg (fun t : (PresentableObj.mappingSpace (S.obj i) (S.obj k) : SSet.{u}).obj d =>
      value t.1 c f ((P i).map.app c x)) (congrArg (fun φ => φ (σ, τ)) h)

theorem restrict_congr {P' : ∀ i, Part (S.obj i)} (h : P = P') (hP : Compatible S P)
    (hP' : Compatible S P') : restrict hP = restrict hP' := by
  subst h
  rfl

/-- The restriction to the whole values is the diagram. -/
theorem restrict_whole (hP : Compatible S fun i => Part.whole (S.obj i)) :
    restrict hP = S := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext
    (value_ext fun c f x => ?_))
  exact restrictMap_spec hP i j d σ c f x

/-- Compatibility is kept by reindexing. -/
theorem Compatible.reindex {I : Type u} [LinearOrder I] (hP : Compatible S P) (g : I →o J) :
    Compatible ((SimplicialThickening.functor g).comp SSet S) fun i => P (.mk (g i.as)) := by
  intro i j p x
  have h := hP _ _ ((CoherentNerve.underlying (SimplicialThickening.functor g)).map p) x
  exact (congrArg (fun q : S.obj (.mk (g i.as)) ⟶ S.obj (.mk (g j.as)) =>
    q.1.app (op ⦋0⦌) ((P (.mk (g i.as))).map.app _ x) ∈ (P (.mk (g j.as))).vertices)
      (CoherentNerve.underlying_comp_map (SimplicialThickening.functor g) S p)).mpr h

/-- Restriction commutes with reindexing. -/
theorem restrict_reindex {I : Type u} [LinearOrder I] (g : I →o J) (hP : Compatible S P)
    (hP' : Compatible ((SimplicialThickening.functor g).comp SSet S)
      fun i => P (.mk (g i.as))) :
    restrict hP' = (SimplicialThickening.functor g).comp SSet (restrict hP) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext
    (value_ext fun c f x => (P (.mk (g j.as))).map_injective c ?_))
  exact (restrictMap_spec hP' i j d σ c f x).trans
    (restrictMap_spec hP (.mk (g i.as)) (.mk (g j.as)) d _ c f x).symm

end Restrict

end Generation

end InfinityCat
