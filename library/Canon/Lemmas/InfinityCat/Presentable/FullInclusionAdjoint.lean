import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Left adjoints to inclusions of full subcategories

The inclusion of a full subcategory induces a fully faithful functor on homotopy categories, so
every left adjoint to it has an invertible counit.

## Main results

* `InfinityCat.fullyFaithful_functor_fullQCatι`: the functor of homotopy categories.
* `InfinityCat.Adjunction.isInvertibleTransformation_counit_fullQCatι`: the counit.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.QCat.{u}} {P : Set (C.obj _⦋0⦌)}

/-- The inclusion of a full subcategory is fully faithful on homotopy categories. -/
theorem fullyFaithful_functor_fullQCatι :
    Nonempty (HoCat.functor (fullQCatι C P)).FullyFaithful := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory (fullSubcomplex C.obj P : SSet.{u}) := quasicategory_fullSubcomplex P
  let Z : SSet.{u} := (fullSubcomplex C.obj P : SSet.{u})
  have hP : ∀ z : Z _⦋0⦌, z.1 ∈ P := fun z => (vertex_mem_fullSubcomplex_iff _).1 z.2
  have hfull : (HoCat.functor (fullQCatι C P)).Full := ⟨fun {X Y} m => by
    obtain ⟨a, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨b, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (x := a.1) (y := b.1) m
    let e' : Edge (X := Z) a b :=
      Edge.mk ⟨e.edge, mem_fullSubcomplex_of_edge e (hP a) (hP b)⟩ (Subtype.ext e.src_eq)
        (Subtype.ext e.tgt_eq)
    exact ⟨Truncated.HomotopyCategory.homMk e'.toTruncated, he⟩⟩
  have hfaith : (HoCat.functor (fullQCatι C P)).Faithful := ⟨fun {X Y} {m m'} h => by
    obtain ⟨(a : Z _⦋0⦌), rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨(b : Z _⦋0⦌), rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (E := Z) (x := a) (y := b) m
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq (E := Z) (x := a) (y := b) m'
    let ι := (fullSubcomplex C.obj P).ι
    let idb : Edge (X := Z) b b := Edge.id (X := Z) b
    have h' : Truncated.HomotopyCategory.homMk (e.map ι).toTruncated ≫
        Truncated.HomotopyCategory.homMk (Edge.id (b.1 : C.obj _⦋0⦌)).toTruncated =
          Truncated.HomotopyCategory.homMk (e'.map ι).toTruncated :=
      (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
        ((Category.comp_id _).trans h)
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (e.map ι) (Edge.id b.1) (e'.map ι)).2 h'
    have hmem : s.simplex ∈ (fullSubcomplex C.obj P).obj (op ⦋2⦌) :=
      CoherentNerve.mem_fullSubcomplex_of_δ_two_of_δ_zero P _
        (s.d₂.symm ▸ e.edge.2) (s.d₀.symm ▸ idb.edge.2)
    have hs := (TwoCells.nonempty_compStruct_iff e idb e').1
      ⟨Edge.CompStruct.mk (X := Z) ⟨s.simplex, hmem⟩ (Subtype.ext s.d₂) (Subtype.ext s.d₀)
        (Subtype.ext s.d₁)⟩
    exact (Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _).symm).trans hs)⟩
  exact ⟨Functor.FullyFaithful.ofFullyFaithful _⟩

/-- A left adjoint to the inclusion of a full subcategory has invertible counit. -/
theorem Adjunction.isInvertibleTransformation_counit_fullQCatι {L : C ⟶ fullQCat C P}
    (adj : InfinityCat.Adjunction L (fullQCatι C P)) :
    IsInvertibleTransformation adj.counit :=
  adj.isInvertibleTransformation_counit_iff_fullyFaithful.2 fullyFaithful_functor_fullQCatι

end InfinityCat
