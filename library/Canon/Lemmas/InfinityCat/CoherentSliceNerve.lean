import Canon.InfinityCat.PowerFunctor
import Canon.Lemmas.InfinityCat.AltSliceOpposite
import Canon.Lemmas.InfinityCat.CoherentSliceRestriction
import Canon.Lemmas.InfinityCat.DiscreteCoconeLifting
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Functors to a slice of a coherent nerve, and copowers in it

A functor `G` from a category `A` to a simplicial category `C` with a natural family of maps
`η a : o ⟶ G a` gives a map from the nerve of `A` to the slice of the coherent nerve under `o`.
When `A` is the category of finite sets, precomposition with `η 1` is a Kan fibration on mapping
objects and the mapping objects out of `G n` are the strict fibre products over those out of `o`
of those out of `G 1`, the value at `n` is the coproduct of copies of the value at `1`.

## Main definitions and results

* `CoherentNerve.toUnderSlice η`: the map to the slice.
* `CoherentNerve.toUnderSlice_restrictSlice`: restriction along a morphism.
* `CoherentNerve.isColimitCocone_toUnderSlice`: the coproducts.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite HomotopicalAlgebra SSet.modelCategoryQuillen InfinityCat

namespace CoherentNerve

open AdjoinBottom

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {A : Type (max u v)} [Category.{max u v} A]

/-- The map to the coherent nerve given by a functor. -/
noncomputable def nerveFunctor (G : A ⥤ C) : nerve A ⟶ SimplicialNerve C where
  app d := ↾fun σ => (ofNerve C).app d (σ ⋙ G)
  naturality d d' θ := by
    ext σ
    exact NatTrans.naturality_apply (ofNerve C) θ (show (nerve C).obj d from σ ⋙ G)

variable {o : C} {G : A ⥤ C} (η : (Functor.const A).obj o ⟶ G)

/-- The object over `0` and those of `G` over `1`. -/
def extendObj : Fin 2 × A → Obj o := fun p =>
  match p with
  | (0, _) => none
  | (1, a) => some (G.obj a)

/-- The maps from the further object are those of `η`. -/
noncomputable def extendMap : ∀ p q : Fin 2 × A,
    (p ⟶ q) → (extendObj (o := o) (G := G) p ⟶ extendObj (o := o) (G := G) q) := fun p q h =>
  match p, q, h with
  | (0, _), (0, _), _ => 𝟙 _
  | (0, _), (1, b), _ => ⟨η.app b, trivial⟩
  | (1, _), (1, _), h => ⟨G.map h.2, trivial⟩
  | (1, _), (0, _), h => absurd (show (1 : Fin 2) ≤ 0 from leOfHom h.1) (by decide)

/-- The family as a functor from the cylinder on `A`. -/
noncomputable def extend : Fin 2 × A ⥤ Obj o where
  obj := extendObj
  map {p q} h := extendMap η p q h
  map_id p := by
    match p with
    | (0, _) => rfl
    | (1, a) => exact Subtype.ext (G.map_id a)
  map_comp {p q r} g h := by
    obtain ⟨ε, a⟩ := p
    obtain ⟨ε', b⟩ := q
    obtain ⟨ε'', c⟩ := r
    match ε, ε', ε'' with
    | 0, 0, 0 => exact (Category.id_comp _).symm
    | 0, 0, 1 => exact (Category.id_comp _).symm
    | 0, 1, 1 => exact Subtype.ext ((η.naturality h.2).symm.trans (Category.id_comp _)).symm
    | 1, 1, 1 => exact Subtype.ext (G.map_comp _ _)
    | 1, 0, _ => exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom g.1) (by decide)
    | 0, 1, 0 => exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom h.1) (by decide)
    | 1, 1, 0 => exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom h.1) (by decide)

/-- The marked cylinder of the family. -/
noncomputable def markedCylinder : nerve A ⊗ Δ[1] ⟶ SimplicialNerve (Obj o) where
  app d := ↾fun x => (ofNerve (Obj o)).app d
    ((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv x.2)).toFunctor.prod' x.1 ⋙ extend η)
  naturality d d' θ := by
    ext x
    exact NatTrans.naturality_apply (ofNerve (Obj o)) θ (show (nerve (Obj o)).obj d from
      (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv x.2)).toFunctor.prod' x.1 ⋙ extend η)

theorem isMarked_markedCylinder : IsMarked (snd (nerve A) Δ[1]) (markedCylinder η) := by
  intro d x a
  change extendObj (o := o) (G := G)
    ((SSet.stdSimplex.objEquiv x.2).toOrderHom a.down, x.1.obj a.down) = none ↔ _
  have h : (thr.{v, max u v} (snd (nerve A) Δ[1]) x) a =
      (SSet.stdSimplex.objEquiv x.2).toOrderHom a.down := rfl
  rw [h]
  generalize (SSet.stdSimplex.objEquiv x.2).toOrderHom a.down = ε
  match ε with
  | 0 => exact iff_of_true rfl rfl
  | 1 => exact iff_of_false (fun e => Option.some_ne_none (α := C) _ e) (one_ne_zero (α := Fin 2))

/-- The cylinder of the family. -/
noncomputable def familyCylinder : nerve A ⊗ Δ[1] ⟶ SimplicialNerve C :=
  markedCylinder η ≫ mapOfEnriched (incl o)

/-- The cylinder starts at the constant diagram. -/
theorem ι₀_familyCylinder : SSet.ι₀ ≫ familyCylinder η = SSet.const (vertexOf o) := by
  have h : SSet.ι₀ ≫ markedCylinder η = SSet.const (vertexOf (C := Obj o) none) := by
    ext d σ
    refine Eq.trans (congrArg ((ofNerve (Obj o)).app d) (?_ : _ =
      (nerve (Obj o)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (nerveEquiv.symm (none : Obj o)))) (NatTrans.naturality_apply (ofNerve (Obj o))
          (SimplexCategory.const d.unop ⦋0⦌ 0).op _)
    exact Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  rw [familyCylinder, ← Category.assoc, h, SSet.const_comp]
  exact congrArg SSet.const (vertexOf_mapOfEnriched (incl o) none)

/-- The cylinder ends at the diagram. -/
theorem ι₁_familyCylinder : SSet.ι₁ ≫ familyCylinder η = nerveFunctor G := by
  rw [familyCylinder]
  ext d σ
  refine (congrArg (fun φ : nerve (Obj o) ⟶ SimplicialNerve C => φ.app d _)
    (ofNerve_comp_mapOfEnriched (incl o))).trans (congrArg ((ofNerve C).app d) ?_)
  refine Functor.hext (fun _ => rfl) fun a b g => heq_of_eq ?_
  exact (homEquiv' _ _).injective (((homEquiv' _ _).apply_symm_apply _).trans rfl)

/-- **The map to the slice given by the family.** -/
noncomputable def toUnderSlice : nerve A ⟶ underSlice o :=
  altSlice.lift ((snd _ _ ▷ Δ[1]) ≫ familyCylinder η) (nerveFunctor G)
    (by rw [SSet.ι₀_comp_assoc, ι₀_familyCylinder, SSet.comp_const, SSet.comp_const])
    (by rw [SSet.ι₁_comp_assoc, ι₁_familyCylinder])

/-- The family obtained by precomposition. -/
abbrev precompFamily {r : C} (f : r ⟶ o) : (Functor.const A).obj r ⟶ G :=
  (Functor.const A).map f ≫ η

/-- The simplex of a map of `Obj o` is that of the map in `C`. -/
theorem homEquiv'_val {o : C} {x y : Obj o} (g : x ⟶ y) :
    (homEquiv' x y g).1 = homEquiv' _ _ g.1 := by
  have h := (SSet.unitHomEquiv ((subcategory o).hom x y : SSet.{v})).apply_symm_apply
    ⟨homEquiv' _ _ g.1, g.2⟩
  exact congrArg Subtype.val h

/-- The map of `C` under the image of a map of `Obj s` under `restrict f`. -/
theorem homEquiv'_underlying_restrict {r s : C} (f : r ⟶ s) {x y : Obj s} (g : x ⟶ y) :
    homEquiv' _ _ ((underlying (restrict f)).map g).1 =
      (((restrict f).map x y).app _ (homEquiv' x y g)).1 := by
  refine (homEquiv'_val _).symm.trans (congrArg Subtype.val ?_)
  exact (congrArg (homEquiv' _ _) (underlying_map (restrict f) g)).trans
    ((homEquiv' _ _).apply_symm_apply _)

/-- Precomposition with `f` of the functor on the cylinder. -/
theorem extend_restrict {r : C} (f : r ⟶ o) :
    extend η ⋙ underlying (restrict f) = extend (precompFamily η f) := by
  refine Functor.hext (fun p => ?_) fun p q g => ?_
  · obtain ⟨ε, a⟩ := p
    match ε with
    | 0 => rfl
    | 1 => rfl
  · obtain ⟨ε, a⟩ := p
    obtain ⟨ε', b⟩ := q
    match ε, ε' with
    | 0, 0 => exact heq_of_eq ((underlying (restrict f)).map_id (none : Obj o))
    | 1, 1 =>
      refine heq_of_eq (Subtype.ext ((homEquiv' _ _).injective ?_))
      exact (homEquiv'_underlying_restrict f _).trans (homEquiv'_val _)
    | 0, 1 =>
      refine heq_of_eq (Subtype.ext ((homEquiv' _ _).injective ?_))
      refine Eq.trans ?_ (homEquiv'_comp _ _).symm
      refine (homEquiv'_underlying_restrict f _).trans ?_
      exact congrArg₂ sComp (constSimplex_zero f) (homEquiv'_val _)
    | 1, 0 => exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom g.1) (by decide)

/-- **Restriction of the map to the slice.** -/
theorem toUnderSlice_restrictSlice {r : C} (f : r ⟶ o) :
    toUnderSlice η ≫ restrictSlice f = toUnderSlice (precompFamily η f) := by
  rw [toUnderSlice, lift_restrictSlice, toUnderSlice]
  congr 1
  rw [← comp_restrictCylinder f (snd _ _) _ (ι₀_familyCylinder η)]
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans (b := markedCylinder η ≫ mapOfEnriched (restrict f) ≫ mapOfEnriched (incl r))
    (congrArg (· ≫ _) (eq_markedLift _ (isMarked_markedCylinder η) rfl).symm) ?_
  rw [← Category.assoc]
  refine congrArg (· ≫ mapOfEnriched (incl r)) ?_
  ext d x
  refine (congrArg (fun φ : nerve (Obj o) ⟶ SimplicialNerve (Obj r) => φ.app d _)
    (ofNerve_comp_mapOfEnriched (restrict f))).trans (congrArg ((ofNerve (Obj r)).app d) ?_)
  exact congrArg ((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv x.2)).toFunctor.prod' x.1 ⋙ ·)
    (extend_restrict η f)

/-- The functor on the cylinder is natural in the category. -/
theorem extend_whiskerLeft {B : Type (max u v)} [Category.{max u v} B] (K : B ⥤ A) :
    (𝟭 (Fin 2)).prod K ⋙ extend η = extend (Functor.whiskerLeft K η) := by
  refine Functor.hext (fun p => ?_) fun p q g => ?_
  · obtain ⟨ε, a⟩ := p
    match ε with
    | 0 => rfl
    | 1 => rfl
  · obtain ⟨ε, a⟩ := p
    obtain ⟨ε', b⟩ := q
    match ε, ε' with
    | 0, 0 => exact HEq.rfl
    | 0, 1 => exact HEq.rfl
    | 1, 1 => exact HEq.rfl
    | 1, 0 => exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom g.1) (by decide)

/-- The map to the slice is natural in the category. -/
theorem nerveMap_toUnderSlice {B : Type (max u v)} [Category.{max u v} B] (K : B ⥤ A) :
    nerveMap K ≫ toUnderSlice η = toUnderSlice (A := B) (G := K ⋙ G) (Functor.whiskerLeft K η) := by
  rw [toUnderSlice, altSlice.comp_lift, toUnderSlice]
  congr 1
  rw [← comp_whiskerRight_assoc, whiskerLeft_snd, comp_whiskerRight_assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [familyCylinder, familyCylinder, ← Category.assoc]
  refine congrArg (· ≫ mapOfEnriched (incl o)) ?_
  ext d x
  exact congrArg (fun F => (ofNerve (Obj o)).app d
    ((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv x.2)).toFunctor.prod' x.1 ⋙ F))
      (extend_whiskerLeft η K)

/-- The edge of the coherent nerve given by a morphism. -/
noncomputable abbrev morphismEdge {x y : C} (g : x ⟶ y) : SSet.Edge (vertexOf x) (vertexOf y) :=
  (nerve.edgeMk g).map (ofNerve C)

/-- The family at one object is an arrow. -/
theorem sectL_extend (a : A) :
    CategoryTheory.Prod.sectL (Fin 2) a ⋙ extend η ⋙ underlying (incl o) =
      ComposableArrows.mk₁ (η.app a) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (homEquiv' _ _).injective ?_
  let g : @Quiver.Hom (Obj o) _ none (some (G.obj a)) := ⟨η.app a, trivial⟩
  change homEquiv' ((incl o).obj none) ((incl o).obj (some (G.obj a)))
    ((underlying (incl o)).map g) = homEquiv' o (G.obj a) (η.app a)
  exact (congrArg (homEquiv' _ _) (underlying_map (incl o) g)).trans
    (((homEquiv' _ _).apply_symm_apply _).trans (homEquiv'_val g))

/-- A vertex of the nerve goes to the edge of its map. -/
theorem toUnderSlice_app_vertex (a : A) :
    (toUnderSlice η).app (op ⦋0⦌) (nerveEquiv.symm a) =
      altSlice.edgeVertex (vertexOf o) (morphismEdge (η.app a)) := by
  refine SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_comp _ _).symm.trans ?_)
  refine altSlice.hom_ext_cylinder ?_ ?_
  · rw [toUnderSlice, comp_whiskerRight, Category.assoc, altSlice.lift_cylinder,
      ← comp_whiskerRight_assoc _ (snd _ _), lift_snd, id_whiskerRight, Category.id_comp,
      altSlice.edgeVertex_cylinder, familyCylinder]
    ext d ⟨z, t⟩
    refine ((congrArg (fun φ : nerve (Obj o) ⟶ SimplicialNerve C => φ.app d _)
      (ofNerve_comp_mapOfEnriched (incl o))).trans ?_).trans
        (NatTrans.naturality_apply (ofNerve C) (SSet.stdSimplex.objEquiv t).op
          (ComposableArrows.mk₁ (η.app a)))
    refine congrArg ((ofNerve C).app d) ?_
    refine Eq.trans ?_ (congrArg ((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv t)).toFunctor
      ⋙ ·) (sectL_extend η a))
    exact Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (altSlice.lift_forget' _ _ _ _)).trans ?_)
    refine (SSet.yonedaEquiv_symm_comp _ _).trans (Eq.trans ?_
      (SSet.yonedaEquiv_symm_comp _ _).symm)
    refine congrArg _ (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm)
    refine congrArg (fun c : ComposableArrows C 0 => (ofNerve C).app (op ⦋0⦌) c)
      (ComposableArrows.ext₀ (F := nerveEquiv.symm a ⋙ G) (G := nerveEquiv.symm (G.obj a)) rfl)

/-- The family of the maps from `G a`, over the objects under `a`. -/
noncomputable def underFamily (G : A ⥤ C) (a : A) :
    (Functor.const (Under a)).obj (G.obj a) ⟶ Under.forget a ⋙ G where
  app x := G.map x.hom
  naturality x y g := by
    refine (Category.id_comp _).trans ?_
    exact ((congrArg G.map (Under.w g)).symm.trans (G.map_comp _ _))

omit [SimplicialCategory C] in
/-- The family from `o` factors through that from `G a`. -/
theorem precompFamily_underFamily (a : A) :
    precompFamily (underFamily G a) (η.app a) = Functor.whiskerLeft (Under.forget a) η := by
  ext x
  exact ((η.naturality x.hom).symm.trans (Category.id_comp _))

/-- The value of the map to the slice at an object under `a`. -/
theorem toUnderSlice_underFamily_app (a : A) (x : Under a) :
    (toUnderSlice (underFamily G a)).app (op ⦋0⦌) (nerveEquiv.symm x) =
      altSlice.edgeVertex (vertexOf (G.obj a)) (morphismEdge (G.map x.hom)) :=
  toUnderSlice_app_vertex _ x

/-- The vertex of an identity is strongly initial. -/
theorem isStronglyInitial_underFamily [∀ X Y : C, SSet.KanComplex (sHom X Y)] (a : A) :
    IsStronglyInitial ((toUnderSlice (underFamily G a)).app (op ⦋0⦌)
      (nerveEquiv.symm (Under.mk (𝟙 a)))) := by
  rw [toUnderSlice_underFamily_app]
  convert HomInitial.isStronglyInitial_identity (vertexOf (G.obj a)) using 1
  refine altSlice.obj_ext ?_ rfl
  have he : (morphismEdge (G.map (Under.mk (𝟙 a)).hom)).edge =
      (SimplicialNerve C).σ 0 (vertexOf (G.obj a)) := by
    rw [show G.map (Under.mk (𝟙 a)).hom = 𝟙 _ from G.map_id a]
    refine Eq.trans ?_ (NatTrans.naturality_apply (ofNerve C) (SimplexCategory.σ 0).op _)
    exact congrArg ((ofNerve C).app _) (nerve.σ₀_mk₀_eq (G.obj a)).symm
  have hc : SSet.yonedaEquiv.symm (morphismEdge (G.map (Under.mk (𝟙 a)).hom)).edge =
      (SSet.const (vertexOf (G.obj a)) : (Δ[1] : SSet.{max u v}) ⟶ SimplicialNerve C) := by
    rw [Equiv.symm_apply_eq, SSet.yonedaEquiv_const_one, he]
  change (fst _ _ ▷ Δ[1]) ≫ snd _ _ ≫ SSet.yonedaEquiv.symm _ = (fst _ _ ▷ Δ[1]) ≫ SSet.const _
  rw [hc, SSet.comp_const (X := (Δ[0] : SSet.{max u v}) ⊗ Δ[1])]

section Coproducts

variable [∀ X Y : C, SSet.KanComplex (sHom X Y)]
  {G : FintypeCat.Skeleton.{max u v} ⥤ C} (η : (Functor.const _).obj o ⟶ G)
  [∀ y : C, Fibration (sPrecomp (η.app (FintypeCat.Skeleton.mk 1)) y)]

/-- **Copowers in the slice.**  If precomposition with `η 1` is a Kan fibration and the mapping
objects out of `G n` are the strict fibre products over those out of `o` of those out of `G 1`,
the value at `n` of the map to the slice is the coproduct of copies of the value at `1`. -/
theorem isColimitCocone_toUnderSlice (n : ℕ)
    (hp : ∀ (y : C) (d : SimplexCategoryᵒᵖ) (z : (sHom o y).obj d)
      (w : ULift.{max u v} (Fin n) → (sHom (G.obj (FintypeCat.Skeleton.mk 1)) y).obj d),
      (∀ i, sComp (constSimplex (η.app (FintypeCat.Skeleton.mk 1)) d) (w i) = z) →
        ∃! x : (sHom (G.obj (FintypeCat.Skeleton.mk n)) y).obj d,
          sComp (constSimplex (η.app (FintypeCat.Skeleton.mk n)) d) x = z ∧
            ∀ i, sComp (constSimplex (G.map (point n i)) d) x = w i) :
    IsColimitCocone (nerveCocone (pointsCofan n) ≫ toUnderSlice η)
      ((toUnderSlice η).app (op ⦋0⦌) (nerveEquiv.symm (FintypeCat.Skeleton.mk n))) := by
  let one : FintypeCat.Skeleton.{max u v} := FintypeCat.Skeleton.mk 1
  let many : FintypeCat.Skeleton.{max u v} := FintypeCat.Skeleton.mk n
  have hnat : ∀ i, η.app one ≫ G.map (point n i) = η.app many := fun i =>
    (η.naturality (point n i)).symm.trans (Category.id_comp _)
  have hv : ∀ (a : FintypeCat.Skeleton.{max u v}) {r : C} (f : r ⟶ G.obj a),
      (restrictSlice f).app (op ⦋0⦌) ((toUnderSlice (underFamily G a)).app (op ⦋0⦌)
        (nerveEquiv.symm (Under.mk (𝟙 a)))) =
          altSlice.edgeVertex (vertexOf r) (morphismEdge (f ≫ G.map (𝟙 a))) := fun a r f =>
    (congrArg (fun φ : nerve (Under a) ⟶ underSlice r => φ.app (op ⦋0⦌)
      (nerveEquiv.symm (Under.mk (𝟙 a)))) (toUnderSlice_restrictSlice (underFamily G a) f)).trans
        (toUnderSlice_app_vertex _ _)
  have hq : (restrictSlice (η.app many)).app (op ⦋0⦌)
      ((toUnderSlice (underFamily G many)).app (op ⦋0⦌) (nerveEquiv.symm (Under.mk (𝟙 many)))) =
        (toUnderSlice η).app (op ⦋0⦌) (nerveEquiv.symm many) := by
    rw [hv, toUnderSlice_app_vertex]
    simp
  rw [← hq]
  let w : ULift.{max u v} (Fin n) → (Δ[1] ⟶ nerve (Under one)) := fun i =>
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁
      (Under.homMk (U := Under.mk (𝟙 one)) (V := Under.mk (point n i)) (point n i)
        (Category.id_comp _)))
  refine isColimitCocone_of_fibreProduct (π := restrictSlice (η.app one))
    (q := restrictSlice (η.app many)) (r := fun i => restrictSlice (G.map (point n i)))
    (leftFibrations_restrictSlice _) (fun i => by rw [restrictSlice_comp, hnat])
    (fun z ws hws => existsUnique_lift_restrictSlice hp z ws hws)
    (isStronglyInitial_underFamily one) (isStronglyInitial_underFamily many)
    (fun i => w i ≫ toUnderSlice (underFamily G one)) (fun i => ?_) (fun i => ?_) _ fun i => ?_
  · rw [← Category.assoc, SSet.const_comp, SSet.const_comp]
    refine congrArg (fun v => SSet.const ((toUnderSlice (underFamily G one)).app (op ⦋0⦌) v)) ?_
    exact ComposableArrows.ext₀ rfl
  · rw [← Category.assoc, SSet.const_comp, SSet.const_comp, hv]
    refine congrArg SSet.const ?_
    refine (congrArg ((toUnderSlice (underFamily G one)).app (op ⦋0⦌)) (?_ : _ =
      nerveEquiv.symm (Under.mk (point n i)))).trans
        ((toUnderSlice_underFamily_app _ _).trans ?_)
    · exact ComposableArrows.ext₀ rfl
    · simp
  · rw [Category.assoc, toUnderSlice_restrictSlice, precompFamily_underFamily,
      ← nerveMap_toUnderSlice, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ toUnderSlice η) (SSet.yonedaEquiv.injective ?_)
    exact ComposableArrows.ext₁ rfl rfl rfl

end Coproducts

end CoherentNerve
