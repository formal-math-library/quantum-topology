import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Limits.Pi
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Extending functors of several variables to ind-objects

A functor `F` of a finite tuple of objects of `A` to a category with filtered colimits has a
pointwise left Kan extension to tuples of ind-objects, as the category of tuples of objects over a
tuple of ind-objects has a small filtered final subcategory. The extension preserves componentwise
filtered colimits.

## Main results

* `FoamCat.Indization.hasPointwiseLeftKanExtension_piYoneda`: the extension exists.
* `FoamCat.Indization.preservesColimit_of_isPointwiseLeftKanExtension`: it preserves componentwise
  filtered colimits.
-/

noncomputable section

universe v u v' u'

open CategoryTheory CategoryTheory.Limits

namespace FoamCat.Indization

variable (ι : Type) (A : Type u) [Category.{v} A]

/-- Tuples of objects as tuples of ind-objects. -/
abbrev piYoneda : (ι → A) ⥤ (ι → Ind A) := Functor.pi fun _ => Ind.yoneda

instance : (piYoneda ι A).Faithful where
  map_injective h := funext fun i => (Ind.yoneda (C := A)).map_injective (congrFun h i)

instance : (piYoneda ι A).Full where
  map_surjective f :=
    ⟨fun i => (Ind.yoneda (C := A)).preimage (f i),
      funext fun i => (Ind.yoneda (C := A)).map_preimage (f i)⟩

variable {ι A}

/-- The objects over one ind-object are those over its presheaf. -/
def costructuredArrowEquivalence (X : Ind A) :
    CostructuredArrow Ind.yoneda X ≌
      CostructuredArrow CategoryTheory.yoneda ((Ind.inclusion A).obj X) :=
  (CostructuredArrow.post Ind.yoneda (Ind.inclusion A) X).asEquivalence.trans
    (CostructuredArrow.mapNatIso Ind.yonedaCompInclusion)

/-- The stages of a presentation as objects over the ind-object. -/
abbrev stages (X : Ind A) : X.presentation.I ⥤ CostructuredArrow Ind.yoneda X :=
  X.presentation.toCostructuredArrow ⋙ (costructuredArrowEquivalence X).inverse

/-- The tuples of stages as objects over a tuple of ind-objects. -/
def piStages (X : ι → Ind A) :
    (∀ i, (X i).presentation.I) ⥤ CostructuredArrow (piYoneda ι A) X where
  obj c := CostructuredArrow.mk (Y := fun i => ((stages (X i)).obj (c i)).left)
    fun i => ((stages (X i)).obj (c i)).hom
  map φ := CostructuredArrow.homMk (fun i => ((stages (X i)).map (φ i)).left)
    (funext fun i => CostructuredArrow.w ((stages (X i)).map (φ i)))
  map_id c := CostructuredArrow.hom_ext _ _ <| funext fun i =>
    congrArg CommaMorphism.left ((stages (X i)).map_id (c i))
  map_comp φ φ' := CostructuredArrow.hom_ext _ _ <| funext fun i =>
    congrArg CommaMorphism.left ((stages (X i)).map_comp (φ i) (φ' i))

instance piStages_final (X : ι → Ind A) : (piStages X).Final := by
  refine Functor.final_of_exists_of_isFiltered _ (fun d => ?_) (fun {d c} s s' => ?_)
  · choose c hc using fun i => ((Functor.final_iff_of_isFiltered (stages (X i))).1 inferInstance).1
      (CostructuredArrow.mk (d.hom i))
    exact ⟨c, ⟨CostructuredArrow.homMk (fun i => (hc i).some.left)
      (funext fun i => CostructuredArrow.w (hc i).some)⟩⟩
  · choose c' t ht using fun i => ((Functor.final_iff_of_isFiltered (stages (X i))).1
      inferInstance).2 (c := c i)
      (CostructuredArrow.homMk (s.left i) (congrFun (CostructuredArrow.w s) i) :
        CostructuredArrow.mk (d.hom i) ⟶ (stages (X i)).obj (c i))
      (CostructuredArrow.homMk (s'.left i) (congrFun (CostructuredArrow.w s') i))
    exact ⟨c', t, CostructuredArrow.hom_ext _ _ <| funext fun i =>
      congrArg CommaMorphism.left (ht i)⟩

variable {E : Type u'} [Category.{v'} E] [HasFilteredColimitsOfSize.{v, v} E] [Finite ι]

/-- The extension to tuples of ind-objects exists pointwise. -/
instance hasPointwiseLeftKanExtension_piYoneda (F : (ι → A) ⥤ E) :
    (piYoneda ι A).HasPointwiseLeftKanExtension F := fun X =>
  Functor.Final.hasColimit_of_comp (piStages X)

/-- Morphisms out of a representable are the elements of the presheaf. -/
def yonedaHomIso (a : A) : coyoneda.obj (.op (Ind.yoneda.obj a)) ≅
    Ind.inclusion A ⋙ (evaluation Aᵒᵖ (Type v)).obj (.op a) :=
  NatIso.ofComponents (fun X =>
    ((Ind.inclusion.fullyFaithful.homEquiv.trans
      (Ind.yonedaCompInclusion.app a).homFromEquiv).trans yonedaEquiv).toIso)

/-- Morphisms out of a representable commute with filtered colimits. -/
instance preservesColimitsOfShape_coyoneda_yoneda {J : Type v} [SmallCategory J] [IsFiltered J]
    (a : A) : PreservesColimitsOfShape J (coyoneda.obj (.op (Ind.yoneda.obj a))) :=
  preservesColimitsOfShape_of_natIso (yonedaHomIso a).symm

/-- A morphism from a representable to a filtered colimit factors through a stage. -/
theorem exists_hom_stage {J : Type v} [SmallCategory J] [IsFiltered J] {H : J ⥤ Ind A}
    {c : Cocone H} (hc : IsColimit c) {a : A} (f : Ind.yoneda.obj a ⟶ c.pt) :
    ∃ (j : J) (g : Ind.yoneda.obj a ⟶ H.obj j), g ≫ c.ι.app j = f :=
  Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (coyoneda.obj (.op (Ind.yoneda.obj a))) hc) f

/-- Finitely many morphisms out of one stage can be continued to one morphism. -/
theorem exists_common_stage {J : Type*} [Category J] [IsFiltered J] {j : J} (k : ι → J)
    (u : ∀ i, j ⟶ k i) : ∃ (m : J) (w : j ⟶ m), ∀ i, ∃ t : k i ⟶ m, u i ≫ t = w := by
  classical
  cases nonempty_fintype ι
  suffices ∀ s : Finset ι, ∃ (m : J) (w : j ⟶ m), ∀ i ∈ s, ∃ t : k i ⟶ m, u i ≫ t = w by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨j, 𝟙 j, by simp⟩
  | insert a s _ ih =>
    obtain ⟨m, w, hw⟩ := ih
    obtain ⟨m', p, q, hpq⟩ := IsFiltered.span w (u a)
    refine ⟨m', w ≫ p, fun i hi => ?_⟩
    obtain rfl | hi := Finset.mem_insert.1 hi
    · exact ⟨q, hpq.symm⟩
    · obtain ⟨t, ht⟩ := hw i hi
      exact ⟨t ≫ p, by rw [← Category.assoc, ht]⟩

omit [HasFilteredColimitsOfSize.{v, v} E] in
/-- A pointwise extension preserves componentwise filtered colimits. -/
theorem preservesColimit_of_isPointwiseLeftKanExtension {F : (ι → A) ⥤ E}
    {Ψ : (ι → Ind A) ⥤ E} {α : F ⟶ piYoneda ι A ⋙ Ψ}
    (hΨ : (Functor.LeftExtension.mk Ψ α).IsPointwiseLeftKanExtension)
    {J : Type v} [SmallCategory J] [IsFiltered J] (H : J ⥤ (ι → Ind A)) {c : Cocone H}
    (hc : ∀ i, IsColimit ((CategoryTheory.Pi.eval (fun _ : ι => Ind A) i).mapCocone c)) :
    Nonempty (IsColimit (Ψ.mapCocone c)) := by
  classical
  cases nonempty_fintype ι
  -- a morphism from a tuple of representables to the colimit factors through one stage
  have lift : ∀ {a : ι → A} (f : (piYoneda ι A).obj a ⟶ c.pt),
      ∃ (j : J) (g : (piYoneda ι A).obj a ⟶ H.obj j), g ≫ c.ι.app j = f := by
    intro a f
    choose j g hg using fun i => exists_hom_stage (hc i) (f i)
    obtain ⟨m, hm⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j)
    let t : ∀ i, j i ⟶ m := fun i => (hm (Finset.mem_image_of_mem j (Finset.mem_univ i))).some
    refine ⟨m, fun i => g i ≫ H.map (t i) i, funext fun i => ?_⟩
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (hg i))
    exact congrArg (g i ≫ ·) (congrFun (c.w (t i)) i)
  -- and two factorisations agree at a later stage
  have eq : ∀ {a : ι → A} {j : J} (g g' : (piYoneda ι A).obj a ⟶ H.obj j),
      g ≫ c.ι.app j = g' ≫ c.ι.app j → ∃ (m : J) (w : j ⟶ m), g ≫ H.map w = g' ≫ H.map w := by
    intro a j g g' h
    choose k u hu using fun i => (Types.FilteredColimit.isColimit_eq_iff'
      (isColimitOfPreserves (coyoneda.obj (.op (Ind.yoneda.obj (a i)))) (hc i)) (g i) (g' i)).1
      (congrFun h i)
    obtain ⟨m, w, hw⟩ := exists_common_stage k u
    refine ⟨m, w, funext fun i => ?_⟩
    obtain ⟨t, ht⟩ := hw i
    have hcomp : H.map w i = H.map (u i) i ≫ H.map t i := by rw [← ht, H.map_comp]; rfl
    change g i ≫ H.map w i = g' i ≫ H.map w i
    rw [hcomp, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ H.map t i) (hu i)
  let val (s : Cocone (H ⋙ Ψ)) {a : ι → A} {j : J} (g : (piYoneda ι A).obj a ⟶ H.obj j) :
      F.obj a ⟶ s.pt := α.app a ≫ Ψ.map g ≫ s.ι.app j
  have val_map : ∀ s {a : ι → A} {j m : J} (g : (piYoneda ι A).obj a ⟶ H.obj j) (w : j ⟶ m),
      val s (g ≫ H.map w) = val s g := by
    intro s a j m g w
    change α.app a ≫ Ψ.map (g ≫ H.map w) ≫ s.ι.app m = _
    rw [Ψ.map_comp, Category.assoc]
    exact congrArg (fun x => α.app a ≫ Ψ.map g ≫ x) (s.w w)
  have val_eq : ∀ s {a : ι → A} {j j' : J} (g : (piYoneda ι A).obj a ⟶ H.obj j)
      (g' : (piYoneda ι A).obj a ⟶ H.obj j'), g ≫ c.ι.app j = g' ≫ c.ι.app j' →
      val s g = val s g' := by
    intro s a j j' g g' h
    have h' : (g ≫ H.map (IsFiltered.leftToMax j j')) ≫ c.ι.app _ =
        (g' ≫ H.map (IsFiltered.rightToMax j j')) ≫ c.ι.app _ := by
      rw [Category.assoc, Category.assoc, c.w, c.w, h]
    obtain ⟨m, w, hw⟩ := eq _ _ h'
    rw [← val_map s g (IsFiltered.leftToMax j j'), ← val_map s g' (IsFiltered.rightToMax j j'),
      ← val_map s _ w, hw, val_map]
  let stage {a : ι → A} (f : (piYoneda ι A).obj a ⟶ c.pt) := (lift f).choose_spec
  let cocone (s : Cocone (H ⋙ Ψ)) :
      Cocone (CostructuredArrow.proj (piYoneda ι A) c.pt ⋙ F) :=
    { pt := s.pt
      ι :=
        { app := fun d => val s (stage d.hom).choose
          naturality := fun d d' φ => by
            have h1 : (stage d.hom).choose ≫ c.ι.app _ =
                ((piYoneda ι A).map φ.left ≫ (stage d'.hom).choose) ≫ c.ι.app _ := by
              rw [Category.assoc, (stage d.hom).choose_spec, (stage d'.hom).choose_spec,
                CostructuredArrow.w]
            refine Eq.trans ?_ ((val_eq s _ _ h1).symm.trans (Category.comp_id _).symm)
            change F.map φ.left ≫ α.app d'.left ≫ _ = α.app d.left ≫ _
            refine (α.naturality_assoc φ.left _).trans ?_
            erw [Ψ.map_comp, Category.assoc]
            rfl } }
  refine ⟨{
    desc := fun s => (hΨ c.pt).desc (cocone s)
    fac := fun s j => (hΨ (H.obj j)).hom_ext' fun a g => ?_
    uniq := fun s φ hφ => (hΨ c.pt).hom_ext' fun a f => ?_ }⟩
  · have h := (hΨ c.pt).fac (cocone s) (CostructuredArrow.mk (g ≫ c.ι.app j))
    change (α.app a ≫ Ψ.map (g ≫ c.ι.app j)) ≫ _ = _ at h
    erw [Ψ.map_comp, Category.assoc, Category.assoc] at h
    exact h.trans (val_eq s _ g (stage (g ≫ c.ι.app j)).choose_spec)
  · have h := (hΨ c.pt).fac (cocone s) (CostructuredArrow.mk f)
    change (α.app a ≫ Ψ.map f) ≫ _ = _ at h
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans h).symm
    obtain ⟨j, g, hg⟩ := lift f
    change α.app a ≫ Ψ.map f ≫ φ = val s (stage f).choose
    rw [val_eq s (stage f).choose g ((stage f).choose_spec.trans hg.symm), ← hg, Ψ.map_comp]
    erw [Category.assoc]
    exact congrArg (fun x => α.app a ≫ Ψ.map g ≫ x) (hφ j)

end FoamCat.Indization
