/-
Complexes over an idempotent completion among ind-objects of complexes.
-/
import Canon.Algebra.Homology.BoundedHomotopyCategory
import Mathlib.CategoryTheory.Idempotents.FunctorExtension
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Algebra.Homology.Additive
import Mathlib.Data.Set.Finite.Basic

/-!
# Bounded complexes over an idempotent completion

For a preadditive category `C` with a zero object, a bounded complex over the idempotent
completion of `C` is a retract, as a complex, of a bounded complex over `C`: fill each term up to
an object of `C` and let the differential vanish on what was added.  So completing before or
after forming complexes gives the same colours once idempotents split: the homotopy category of
bounded complexes over the completion sits fully faithfully among the ind-objects of that over
`C`.

## Main results

* `KhovanovStudies.exists_retract_boundedKaroubiMap`: every bounded complex over the completion is
  a retract of one over `C`.
* `KhovanovStudies.exists_fullyFaithful_ind_boundedKaroubi`: the embedding among ind-objects.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

namespace KhovanovStudies

universe v u v' u'

/-- A category with colimits of sequences is idempotent complete: the image of an idempotent is
the colimit of the sequence that repeats it. -/
theorem isIdempotentComplete_of_hasColimitsOfShape_nat (D : Type u) [Category.{v} D]
    [HasColimitsOfShape ℕ D] : IsIdempotentComplete D where
  idempotents_split X p hp := by
    let G : ℕ ⥤ D := Functor.ofSequence (X := fun _ => X) fun _ => p
    have hG : ∀ n, G.map (homOfLE (Nat.le_succ n)) = p :=
      fun n => Functor.ofSequence_map_homOfLE_succ _ n
    let ι : ∀ n, X ⟶ colimit G := fun n => colimit.ι G n
    have hw : ∀ n, p ≫ ι (n + 1) = ι n := fun n => by
      have h := colimit.w G (homOfLE (Nat.le_succ n))
      rwa [hG] at h
    have hpι : ∀ n, p ≫ ι n = ι n := fun n => by
      rw [← hw n, ← Category.assoc, hp]
    have h0 : ∀ n, ι n = ι 0 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [← hpι (n + 1), hw n, ih]
    let c : Cocone G := ⟨X, NatTrans.ofSequence (fun _ => p) fun n => by
      rw [hG]
      exact hp.trans (Category.comp_id p).symm⟩
    refine ⟨colimit G, colimit.desc G c, ι 0, colimit.hom_ext fun n => ?_, colimit.ι_desc c 0⟩
    rw [colimit.ι_desc_assoc, Category.comp_id]
    exact (hpι 0).trans (h0 n).symm

section Extension

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D)

/-- The functor of idempotent completions that extends a faithful functor is faithful. -/
theorem functorExtensionTwo_faithful [F.Faithful] :
    ((functorExtension₂ C D).obj F).Faithful where
  map_injective h := Karoubi.hom_ext _ _ (F.map_injective (congrArg Karoubi.Hom.f h))

/-- The functor of idempotent completions that extends a fully faithful functor is full. -/
theorem functorExtensionTwo_full [F.Full] [F.Faithful] :
    ((functorExtension₂ C D).obj F).Full where
  map_surjective {P Q} f := by
    obtain ⟨g, hg⟩ := F.map_surjective f.f
    refine ⟨⟨g, F.map_injective ?_⟩, Karoubi.hom_ext _ _ hg⟩
    rw [F.map_comp, F.map_comp, hg]
    exact f.comm

/-- If every object of the target is a retract of a value of a fully faithful functor, then the
functor of idempotent completions that extends it is essentially surjective. -/
theorem functorExtensionTwo_essSurj [F.Full] [F.Faithful]
    (h : ∀ Y : D, ∃ (X : C) (s : Y ⟶ F.obj X) (r : F.obj X ⟶ Y), s ≫ r = 𝟙 Y) :
    ((functorExtension₂ C D).obj F).EssSurj where
  mem_essImage Q := by
    obtain ⟨X, s, r, hsr⟩ := h Q.X
    obtain ⟨p, hp⟩ := F.map_surjective (r ≫ Q.p ≫ s)
    have hp2 : p ≫ p = p := F.map_injective (by
      rw [F.map_comp, hp]
      simp [reassoc_of% hsr])
    refine ⟨⟨X, p, hp2⟩, ⟨{
      hom := ⟨r ≫ Q.p, ?_⟩
      inv := ⟨Q.p ≫ s, ?_⟩
      hom_inv_id := Karoubi.hom_ext _ _ ?_
      inv_hom_id := Karoubi.hom_ext _ _ ?_ }⟩⟩
    · change F.map p ≫ (r ≫ Q.p) ≫ Q.p = r ≫ Q.p
      rw [hp]
      simp [reassoc_of% hsr]
    · change Q.p ≫ (Q.p ≫ s) ≫ F.map p = Q.p ≫ s
      rw [hp]
      simp [reassoc_of% hsr]
    · change (r ≫ Q.p) ≫ Q.p ≫ s = F.map p
      rw [hp]
      simp
    · change (Q.p ≫ s) ≫ r ≫ Q.p = Q.p
      simp [reassoc_of% hsr]

end Extension

section Complexes

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- A bounded complex over `C`, read over the idempotent completion. -/
def boundedKaroubiMap : BoundedHomotopyCategory C ⥤ BoundedHomotopyCategory (Karoubi C) :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (toKaroubi C).mapHomotopyCategory (ComplexShape.up ℤ))
    fun M => Set.Finite.subset M.property fun _ hn hz => hn ((toKaroubi C).map_isZero hz)

/-- Reading over the completion keeps different classes of chain maps different. -/
theorem boundedKaroubiMap_faithful : (boundedKaroubiMap C).Faithful where
  map_injective {X Y f g} h := by
    obtain ⟨f, rfl⟩ : ∃ f' : X.obj.as ⟶ Y.obj.as, ObjectProperty.homMk
        ((HomotopyCategory.quotient C _).map f') = f :=
      let ⟨f', hf⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective f.hom
      ⟨f', ObjectProperty.hom_ext _ hf⟩
    obtain ⟨g, rfl⟩ : ∃ g' : X.obj.as ⟶ Y.obj.as, ObjectProperty.homMk
        ((HomotopyCategory.quotient C _).map g') = g :=
      let ⟨g', hg⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective g.hom
      ⟨g', ObjectProperty.hom_ext _ hg⟩
    let H : Homotopy (((toKaroubi C).mapHomologicalComplex (ComplexShape.up ℤ)).map f)
        (((toKaroubi C).mapHomologicalComplex (ComplexShape.up ℤ)).map g) :=
      HomotopyCategory.homotopyOfEq _ _
        (congrArg (fun m : (boundedKaroubiMap C).obj X ⟶ (boundedKaroubiMap C).obj Y => m.hom) h)
    refine ObjectProperty.hom_ext _ (HomotopyCategory.eq_of_homotopy f g
      { hom := fun i j => (toKaroubi C).preimage (H.hom i j)
        zero := fun i j hij => (toKaroubi C).map_injective
          ((Functor.map_preimage _ _).trans
            ((H.zero i j hij).trans ((toKaroubi C).map_zero _ _).symm))
        comm := fun i => (toKaroubi C).map_injective ?_ })
    refine (H.comm i).trans ?_
    simp only [dNext, prevD, AddMonoidHom.mk'_apply, Functor.map_add, Functor.map_comp,
      Functor.mapHomologicalComplex_map_f, Functor.mapHomologicalComplex_obj_d]
    erw [Functor.map_preimage, Functor.map_preimage]
    rfl

/-- Every class of chain maps over the completion between complexes over `C` comes from `C`. -/
theorem boundedKaroubiMap_full : (boundedKaroubiMap C).Full where
  map_surjective {X Y} g := by
    obtain ⟨g', hg⟩ :=
      (HomotopyCategory.quotient (Karoubi C) (ComplexShape.up ℤ)).map_surjective
      (X := ((toKaroubi C).mapHomologicalComplex _).obj X.obj.as)
      (Y := ((toKaroubi C).mapHomologicalComplex _).obj Y.obj.as) g.hom
    obtain ⟨f, hf⟩ :=
      ((toKaroubi C).mapHomologicalComplex (ComplexShape.up ℤ)).map_surjective g'
    refine ⟨ObjectProperty.homMk ((HomotopyCategory.quotient C _).map f),
      ObjectProperty.hom_ext _ ?_⟩
    change (HomotopyCategory.quotient (Karoubi C) (ComplexShape.up ℤ)).map
      (((toKaroubi C).mapHomologicalComplex (ComplexShape.up ℤ)).map f) = g.hom
    rw [hf, hg]

/-- **A bounded complex over the completion is a retract of a bounded complex over `C`**, by
chain maps: fill up each nonzero term and extend the differential by zero. -/
theorem exists_retract_boundedKaroubiMap [HasZeroObject C]
    (K : BoundedHomotopyCategory (Karoubi C)) :
    ∃ (X : BoundedHomotopyCategory C) (s : K ⟶ (boundedKaroubiMap C).obj X)
      (r : (boundedKaroubiMap C).obj X ⟶ K), s ≫ r = 𝟙 K := by
  classical
  have fill : ∀ n, ∃ (Y : C) (i : K.obj.as.X n ⟶ (toKaroubi C).obj Y)
      (q : (toKaroubi C).obj Y ⟶ K.obj.as.X n),
      i ≫ q = 𝟙 _ ∧ (IsZero (K.obj.as.X n) → IsZero Y) := fun n => by
    by_cases hn : IsZero (K.obj.as.X n)
    · obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := C)
      exact ⟨Z, 0, 0, hn.eq_of_src _ _, fun _ => hZ⟩
    · exact ⟨_, Karoubi.decompId_i _, Karoubi.decompId_p _, (Karoubi.decompId _).symm,
        fun h => absurd h hn⟩
  choose Y i q hiq hY using fill
  let L : CochainComplex C ℤ :=
    { X := Y
      d := fun a b => (toKaroubi C).preimage (q a ≫ K.obj.as.d a b ≫ i b)
      shape := fun a b hab => (toKaroubi C).map_injective (by
        rw [Functor.map_preimage, K.obj.as.shape a b hab, zero_comp, comp_zero, Functor.map_zero])
      d_comp_d' := fun a b c _ _ => (toKaroubi C).map_injective (by
        simp only [Functor.map_comp, Functor.map_preimage, Functor.map_zero, Category.assoc,
          reassoc_of% hiq b, HomologicalComplex.d_comp_d_assoc, zero_comp, comp_zero]) }
  let s : K.obj.as ⟶ ((toKaroubi C).mapHomologicalComplex _).obj L :=
    { f := i
      comm' := fun a b _ => by
        change i a ≫ (toKaroubi C).map (L.d a b) = K.obj.as.d a b ≫ i b
        rw [Functor.map_preimage, reassoc_of% hiq a] }
  let r : ((toKaroubi C).mapHomologicalComplex _).obj L ⟶ K.obj.as :=
    { f := q
      comm' := fun a b _ => by
        change q a ≫ K.obj.as.d a b = (toKaroubi C).map (L.d a b) ≫ q b
        rw [Functor.map_preimage, Category.assoc, Category.assoc, hiq b, Category.comp_id] }
  have hsr : s ≫ r = 𝟙 _ := HomologicalComplex.hom_ext _ _ hiq
  refine ⟨⟨(HomotopyCategory.quotient C _).obj L,
      Set.Finite.subset K.property fun n hn hz => hn (hY n hz)⟩,
    ObjectProperty.homMk ((HomotopyCategory.quotient (Karoubi C) _).map s),
    ObjectProperty.homMk ((HomotopyCategory.quotient (Karoubi C) _).map r),
    ObjectProperty.hom_ext _ ?_⟩
  change (HomotopyCategory.quotient (Karoubi C) (ComplexShape.up ℤ)).map s ≫
    (HomotopyCategory.quotient (Karoubi C) (ComplexShape.up ℤ)).map r = _
  rw [← Functor.map_comp, hsr, CategoryTheory.Functor.map_id]
  rfl

/-- **Completion before or after forming complexes**: the homotopy category of bounded complexes
over the idempotent completion of `C` is fully faithfully among the ind-objects of that over `C`,
extending the embedding of the latter. -/
theorem exists_fullyFaithful_ind_boundedKaroubi (C : Type u) [Category.{0} C] [Preadditive C]
    [HasZeroObject C] :
    ∃ F : BoundedHomotopyCategory (Karoubi C) ⥤ Ind (BoundedHomotopyCategory C),
      F.Full ∧ F.Faithful ∧ Nonempty (boundedKaroubiMap C ⋙ F ≅ Ind.yoneda) := by
  have := boundedKaroubiMap_full C
  have := boundedKaroubiMap_faithful C
  let E := (functorExtension₂ _ _).obj (boundedKaroubiMap C)
  have : E.Full := functorExtensionTwo_full _
  have : E.Faithful := functorExtensionTwo_faithful _
  have : E.EssSurj := functorExtensionTwo_essSurj _ (exists_retract_boundedKaroubiMap C)
  have : E.IsEquivalence := {}
  have := isIdempotentComplete_of_hasColimitsOfShape_nat (Ind (BoundedHomotopyCategory C))
  let G := (functorExtension₂ _ _).obj (Ind.yoneda (C := BoundedHomotopyCategory C))
  have : G.Full := functorExtensionTwo_full _
  have : G.Faithful := functorExtensionTwo_faithful _
  refine ⟨toKaroubi _ ⋙ E.inv ⋙ G ⋙ (toKaroubiEquivalence _).inverse,
    inferInstance, inferInstance, ⟨?_⟩⟩
  let eE : boundedKaroubiMap C ⋙ toKaroubi _ ≅ toKaroubi _ ⋙ E :=
    ((functorExtension₂CompWhiskeringLeftToKaroubiIso _ _).app (boundedKaroubiMap C)).symm
  let eG : toKaroubi _ ⋙ G ≅ Ind.yoneda ⋙ toKaroubi _ :=
    (functorExtension₂CompWhiskeringLeftToKaroubiIso _ _).app Ind.yoneda
  exact (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eE _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight E.asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eG _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (toKaroubiEquivalence _).unitIso.symm ≪≫ Functor.rightUnitor _

end Complexes

end KhovanovStudies
