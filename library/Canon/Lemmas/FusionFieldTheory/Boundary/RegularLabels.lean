/-
The regular boundary of a finite tensor category in a reading of the 3-category.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.FreeTranslation
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularTranslations
import Canon.Lemmas.FusionFieldTheory.Dualizable.ReadingPureTensors
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The labels at the regular boundary

In a reading of the 3-category of finite tensor categories the 2-morphisms around the regular
boundary `p` of `E`, the category `E` from `Vect` to `E`, are objects up to isomorphism: its
endomorphisms are the translations, the 2-morphisms into `p` from a left adjoint `c` of `e` are
the objects of the composite of `p` and `e`, and those out of that composite to the identity are
the functors to `Vect`.

* `FusionFieldTheory.Boundary.exists_translationClasses`: translations.
* `FusionFieldTheory.Boundary.exists_mateClasses`: 2-morphisms out of a left adjoint.
* `FusionFieldTheory.Boundary.exists_functionalClasses`: 2-morphisms out of the composite.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat
open scoped Bicategory MonoidalLeftAction MonoidalRightAction

universe w w₁ v₁ u₁

namespace FusionFieldTheory.Boundary

variable {k : Type w} [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B]
  (R : Dualizable.TCReading k B)

/-- The endomorphisms of the regular boundary are the translations: objects up to isomorphism,
composed by the tensor product in the opposite order. -/
theorem exists_translationClasses (C : FinTensorCat.{w, w, w + 1} k) :
    ∃ Φ : C.carrier → (R.one (vectRegular C) ⟶ R.one (vectRegular C)),
      (∀ a b, Φ a = Φ b ↔ Nonempty (a ≅ b)) ∧ Function.Surjective Φ ∧
      Φ (𝟙_ C.carrier) = 𝟙 _ ∧ (∀ a b, Φ a ≫ Φ b = Φ (b ⊗ a)) ∧
      ∀ (f : vectRegular C ⟶ vectRegular C) (a : C.carrier),
        Nonempty (f.toFunctor.obj (𝟙_ C.carrier) ≅ a) → R.two f = Φ a := by
  choose t ht using fun a : C.carrier => exists_obj_unit (N := vectRegular C) a
  have key : ∀ (f : vectRegular C ⟶ vectRegular C) (a : C.carrier),
      Nonempty (f.toFunctor.obj (𝟙_ C.carrier) ≅ a) → R.two f = R.two (t a) := fun f a ⟨i⟩ =>
    R.two_eq_iff.2 (nonempty_iso_iff_obj_unit.2 ⟨i ≪≫ (ht a).some.symm⟩)
  refine ⟨fun a => R.two (t a), fun a b => ?_, fun φ => ?_, ?_, fun a b => ?_, key⟩
  · refine ⟨fun h => ?_, fun ⟨i⟩ => R.two_eq_iff.2 (nonempty_iso_iff_obj_unit.2
      ⟨(ht a).some ≪≫ i ≪≫ (ht b).some.symm⟩)⟩
    obtain ⟨i⟩ := nonempty_iso_iff_obj_unit.1 (R.two_eq_iff.1 h)
    exact ⟨(ht a).some.symm ≪≫ i ≪≫ (ht b).some⟩
  · obtain ⟨f, rfl⟩ := R.exists_two φ
    exact ⟨_, (key f _ ⟨Iso.refl _⟩).symm⟩
  · rw [← R.two_id]
    exact (key (𝟙 _) (𝟙_ C.carrier) ⟨Iso.refl _⟩).symm
  · rw [← R.two_comp]
    obtain ⟨i⟩ := nonempty_comp_obj_unit_iso (t a) (t b)
    let ga : C.carrier := (t a).toFunctor.obj (𝟙_ C.carrier)
    let gb : C.carrier := (t b).toFunctor.obj (𝟙_ C.carrier)
    let ea : ga ≅ a := (ht a).some
    let eb : gb ≅ b := (ht b).some
    let e2 : gb ⊗ ga ≅ b ⊗ a := eb ⊗ᵢ ea
    exact key _ (b ⊗ a) ⟨i ≪≫ e2⟩

variable {E : FinTensorCat.{w, w, w + 1} k} {c N : FinBimodCat k (FinTensorCat.vect k) E}
  {e : FinBimodCat k E (FinTensorCat.vect k)}
  {Q : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)}

/-- The 2-morphisms from a left adjoint of `e` to a boundary `N` are the objects of the composite
of `N` and `e` up to isomorphism, an endofunctor of `N` acting by the induced one. -/
theorem exists_mateClasses (adj : R.one c ⊣ R.one e) (cQ : Composite N e Q) :
    ∃ m : Q.carrier → (R.one c ⟶ R.one N),
      (∀ q q', m q = m q' ↔ Nonempty (q ≅ q')) ∧ Function.Surjective m ∧
      (∀ {f : N ⟶ N} {H : Q ⟶ Q}, cQ.IsInduced cQ f (𝟙 e) H →
        ∀ q, m q ≫ R.two f = m (H.toFunctor.obj q)) ∧
      ∀ q, ∃ t : FinBimodCat.regular (FinTensorCat.vect k) ⟶ Q,
        Nonempty (t.toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier) ≅ q) ∧
          adj.unit ≫ m q ▷ R.one e = (R.unit _).inv ≫ R.two t ≫ (R.comp cQ).inv := by
  let U := FinTensorCat.vect k
  let j : (R.one c ⟶ R.one N) ≃ (𝟙 (R.pt U) ⟶ R.one N ≫ R.one e) :=
    ((Bicategory.leftUnitor (R.one c)).symm.homCongr (Iso.refl _)).trans adj.homEquiv₂
  have hj : ∀ (β : R.one c ⟶ R.one N) (φ : R.one N ⟶ R.one N),
      j (β ≫ φ) = j β ≫ φ ▷ R.one e := fun β φ => by
    simp [j, Bicategory.Adjunction.homEquiv₂_apply]
  have := isEquivalence_evalUnit_vect Q
  let t : Q.carrier → (FinBimodCat.regular U ⟶ Q) := fun q => (evalUnit Q).objPreimage q
  let n : Q.carrier → (𝟙 (R.pt U) ⟶ R.one N ≫ R.one e) := fun q =>
    (R.unit U).inv ≫ R.two (t q) ≫ (R.comp cQ).inv
  have key : ∀ (g : FinBimodCat.regular U ⟶ Q) (q : Q.carrier),
      Nonempty ((evalUnit Q).obj g ≅ q) →
        (R.unit U).inv ≫ R.two g ≫ (R.comp cQ).inv = n q := fun g q ⟨i⟩ => by
    rw [R.two_eq_iff.2 ⟨(evalUnit Q).preimageIso
      (i ≪≫ ((evalUnit Q).objObjPreimageIso q).symm)⟩]
  refine ⟨fun q => j.symm (n q), fun q q' => ?_, fun β => ?_, fun {f H} h q => ?_,
    fun q => ⟨t q, ⟨(evalUnit Q).objObjPreimageIso q⟩, ?_⟩⟩
  · refine ⟨fun hq => ?_, fun hq => congrArg j.symm ?_⟩
    · have h' := j.symm.injective hq
      simp only [n, cancel_epi, cancel_mono] at h'
      obtain ⟨i⟩ := R.two_eq_iff.1 h'
      exact ⟨((evalUnit Q).objObjPreimageIso q).symm ≪≫ (evalUnit Q).mapIso i ≪≫
        (evalUnit Q).objObjPreimageIso q'⟩
    · exact key (t q) q' ⟨(evalUnit Q).objObjPreimageIso q ≪≫ hq.some⟩
  · obtain ⟨g, hg⟩ := R.exists_two ((R.unit U).hom ≫ j β ≫ (R.comp cQ).hom)
    refine ⟨(evalUnit Q).obj g, j.injective ?_⟩
    rw [Equiv.apply_symm_apply, ← key g _ ⟨Iso.refl _⟩, hg]
    simp
  · refine j.injective ?_
    rw [hj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hn := R.comp_natural h
    rw [R.two_id, Bicategory.whiskerLeft_id, Category.comp_id, ← Iso.eq_comp_inv,
      Category.assoc, ← Iso.inv_comp_eq] at hn
    change ((R.unit U).inv ≫ R.two (t q) ≫ (R.comp cQ).inv) ≫ R.two f ▷ R.one e = _
    rw [Category.assoc, Category.assoc, hn, ← reassoc_of% (R.two_comp (t q) H)]
    exact key _ _ ⟨H.toFunctor.mapIso ((evalUnit Q).objObjPreimageIso q)⟩
  · have hu : ∀ β : R.one c ⟶ R.one N, adj.unit ≫ β ▷ R.one e = j β := fun β => by
      simp [j, Bicategory.Adjunction.homEquiv₂_apply]
    exact (hu _).trans (j.apply_symm_apply _)

/-- The 2-morphisms from the composite of a boundary `N` and `e` to the identity are the functors
from the composite to `Vect` up to isomorphism, an endofunctor of `N` acting by the induced
one. -/
theorem exists_functionalClasses (cQ : Composite N e Q) :
    ∃ n : (Q ⟶ FinBimodCat.regular (FinTensorCat.vect k)) →
        (R.one N ≫ R.one e ⟶ 𝟙 (R.pt (FinTensorCat.vect k))),
      (∀ L L', n L = n L' ↔ Nonempty (L ≅ L')) ∧ Function.Surjective n ∧
      (∀ {f : N ⟶ N} {H : Q ⟶ Q}, cQ.IsInduced cQ f (𝟙 e) H →
        ∀ L, R.two f ▷ R.one e ≫ n L = n (H ≫ L)) ∧
      ∀ L, n L = (R.comp cQ).hom ≫ R.two L ≫ (R.unit _).hom := by
  refine ⟨fun L => (R.comp cQ).hom ≫ R.two L ≫ (R.unit _).hom, fun L L' => ?_, fun φ => ?_,
    fun {f H} h L => ?_, fun L => rfl⟩
  · rw [cancel_epi, cancel_mono, R.two_eq_iff]
  · obtain ⟨L, hL⟩ := R.exists_two ((R.comp cQ).inv ≫ φ ≫ (R.unit _).inv)
    exact ⟨L, by simp [hL]⟩
  · have hn := R.comp_natural h
    rw [R.two_id, Bicategory.whiskerLeft_id, Category.comp_id] at hn
    beta_reduce
    rw [R.two_comp, reassoc_of% hn]
    simp only [Category.assoc]

end FusionFieldTheory.Boundary
