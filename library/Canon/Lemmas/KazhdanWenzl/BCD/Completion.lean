import Canon.Lemmas.CategoryTheory.MatMonoidal.Mono
import Canon.Lemmas.KazhdanWenzl.BCD.Completion.Envelope
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.FPdimCatOne
import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-!
# The semisimple tensor category completing a small braided category

Let `D` be a small linear braided category with right duals, finite-dimensional spaces of
morphisms, regular endomorphisms, nondegenerate composition and scalar endomorphisms of the unit
object.

* `TubaWenzl.exists_completion`: for any two universes `v`, `u` there are an abelian semisimple
  braided tensor category `C : Type u` with morphisms in `Type v` and a fully faithful linear
  braided functor `D ⥤ C` whose values generate `C` under finite sums and summands.

The category is the full subcategory of the Karoubi envelope of `Mat_ D` on the objects carried by
families indexed by `Fin m`, with the tensor product and the braiding carried over.
-/

universe w v u v' u'

namespace TubaWenzl

open CategoryTheory MonoidalCategory Limits Idempotents

attribute [local instance] Mat_.instMonoidalCategoryStruct_canon
  Mat_.instMonoidalCategory_canon Karoubi.monoidalCategoryStruct Karoubi.monoidalCategory
  TensorCat.matCompletionLinear Karoubi.linear Mat_.embeddingFunctorMonoidal Mat_.embeddingBraided
  Mat_.embedding_linear Mat_.monoidalLinear_envelope Karoubi.toKaroubi_linear Karoubi.rightRigidCategory
  Karoubi.braidedCategory Karoubi.toKaroubiBraided TensorCat.shrinkHomsSMul
  TensorCat.shrinkHomsLinear

variable (k : Type w) [Field k] {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [BraidedCategory D]

/-- A tensor category with a braiding and a fully faithful generating functor into it, repackaged
with an abelian structure in place of the preadditive one. -/
theorem exists_abelian_of_isTensor {C : Type u} [Category.{v} C] [P : Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] (hC : TensorCat.IsTensor k C)
    (hs : TensorCat.IsSemisimple C) (F : D ⥤ C) [F.Braided] [F.Full] [F.Faithful]
    (hadd : F.Additive) (hlin : F.Linear k) (hgen : GeneratesSummands F.obj) :
    ∃ (C : Type u) (_ : Category.{v} C) (_ : Abelian C) (_ : Linear k C) (_ : MonoidalCategory C)
      (_ : BraidedCategory C) (F : D ⥤ C) (_ : F.Braided), TensorCat.IsTensor k C ∧
        TensorCat.IsSemisimple C ∧ F.Additive ∧ F.Linear k ∧ F.Full ∧ F.Faithful ∧
          GeneratesSummands F.obj := by
  obtain ⟨a, ha⟩ := hC.toIsLocallyFinite.abelian
  subst ha
  exact ⟨C, inferInstance, a, inferInstance, inferInstance, inferInstance, F, inferInstance, hC,
    hs, hadd, hlin, inferInstance, inferInstance, hgen⟩

/-- A braided tensor category equivalent to `E`, by a functor with a linear inverse, receives the
completion of `D` when `E` does. -/
theorem exists_completion_of_equivalence {E : Type*} [Category E] [Preadditive E] [Linear k E]
    [MonoidalCategory E] [BraidedCategory E] [TensorCat.IsTensor k E] [TensorCat.IsSemisimple E]
    (F : D ⥤ E) [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (hgen : GeneratesSummands F.obj)
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] (e : E ≌ C) [e.inverse.Additive]
    [e.inverse.Linear k] :
    ∃ (C : Type u) (_ : Category.{v} C) (_ : Abelian C) (_ : Linear k C) (_ : MonoidalCategory C)
      (_ : BraidedCategory C) (F : D ⥤ C) (_ : F.Braided), TensorCat.IsTensor k C ∧
        TensorCat.IsSemisimple C ∧ F.Additive ∧ F.Linear k ∧ F.Full ∧ F.Faithful ∧
          GeneratesSummands F.obj := by
  let _ : MonoidalCategory C := Monoidal.transport e
  let _ : BraidedCategory C := Monoidal.Transported.instBraidedCategory e
  let _ : e.functor.Braided :=
    (inferInstance : (Monoidal.equivalenceTransported e).functor.Braided)
  have : e.functor.Additive :=
    haveI : e.symm.functor.Additive := ‹e.inverse.Additive›
    e.symm.inverse_additive
  have : e.functor.Linear k :=
    haveI : e.symm.functor.Additive := ‹e.inverse.Additive›
    haveI : e.symm.functor.Linear k := ‹e.inverse.Linear k›
    e.symm.inverseLinear k
  refine exists_abelian_of_isTensor k (TensorCat.IsTensor.of_equivalence k e)
    (TensorCat.IsSemisimple.of_isEquivalence e.functor) (F ⋙ e.functor) inferInstance
    inferInstance fun Z => ?_
  obtain ⟨n, j, p, s, hps⟩ := hgen (e.inverse.obj Z)
  refine ⟨n, j, fun i => e.counitIso.inv.app Z ≫ e.functor.map (p i),
    fun i => e.functor.map (s i) ≫ e.counitIso.hom.app Z, ?_⟩
  calc ∑ i, (e.counitIso.inv.app Z ≫ e.functor.map (p i)) ≫
        e.functor.map (s i) ≫ e.counitIso.hom.app Z
      = e.counitIso.inv.app Z ≫ e.functor.map (∑ i, p i ≫ s i) ≫ e.counitIso.hom.app Z := by
        simp only [Functor.map_sum, Functor.map_comp, Preadditive.sum_comp, Preadditive.comp_sum,
          Category.assoc]
    _ = 𝟙 Z := by rw [hps]; simp

/-- The completion in universes `v`, `u` from a braided tensor category whose isomorphism classes
are met by a family indexed by a type of `Type u` and whose morphisms are small. -/
theorem exists_completion_of_family {E : Type*} [Category E] [Preadditive E] [Linear k E]
    [MonoidalCategory E] [BraidedCategory E] [TensorCat.IsTensor k E] [TensorCat.IsSemisimple E]
    (F : D ⥤ E) [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (hgen : GeneratesSummands F.obj) {ι : Type u} (obj : ι → E)
    (hobj : ∀ X, ∃ i, Nonempty (obj i ≅ X)) [LocallySmall.{v} (InducedCategory E obj)] :
    ∃ (C : Type u) (_ : Category.{v} C) (_ : Abelian C) (_ : Linear k C) (_ : MonoidalCategory C)
      (_ : BraidedCategory C) (F : D ⥤ C) (_ : F.Braided), TensorCat.IsTensor k C ∧
        TensorCat.IsSemisimple C ∧ F.Additive ∧ F.Linear k ∧ F.Full ∧ F.Faithful ∧
          GeneratesSummands F.obj := by
  have : (inducedFunctor obj).EssSurj := ⟨hobj⟩
  have : (inducedFunctor obj).IsEquivalence := { }
  have : (ShrinkHoms.inverse (InducedCategory E obj)).IsEquivalence :=
    (ShrinkHoms.equivalence (InducedCategory E obj)).isEquivalence_inverse
  have : (ShrinkHoms.inverse (InducedCategory E obj)).Linear k :=
    ⟨fun f r => TensorCat.shrinkHoms_inverse_map_smul k _ r f⟩
  have : (ShrinkHoms.inverse (InducedCategory E obj) ⋙
      inducedFunctor obj).asEquivalence.symm.inverse.Additive :=
    inferInstanceAs (ShrinkHoms.inverse (InducedCategory E obj) ⋙ inducedFunctor obj).Additive
  have : (ShrinkHoms.inverse (InducedCategory E obj) ⋙
      inducedFunctor obj).asEquivalence.symm.inverse.Linear k :=
    inferInstanceAs ((ShrinkHoms.inverse (InducedCategory E obj) ⋙ inducedFunctor obj).Linear k)
  exact exists_completion_of_equivalence k F hgen
    (ShrinkHoms.inverse (InducedCategory E obj) ⋙ inducedFunctor obj).asEquivalence.symm

section Small

variable {D : Type} [SmallCategory D] [Preadditive D]

/-- Every object of the Karoubi envelope of the additive envelope is isomorphic to one carried by
a family indexed by some `Fin m`. -/
theorem exists_iso_fin (X : Karoubi (Mat_ D)) :
    ∃ (m : ℕ) (o : Fin m → D) (p : (⟨Fin m, o⟩ : Mat_ D) ⟶ ⟨Fin m, o⟩) (hp : p ≫ p = p),
      Nonempty (X ≅ ⟨⟨Fin m, o⟩, p, hp⟩) := by
  let e := Fintype.equivFin X.X.ι
  let M : Mat_ D := ⟨Fin (Fintype.card X.X.ι), fun i => X.X.X (e.symm i)⟩
  let a : X.X ⟶ M := Mat_.comono (M := X.X) (N := M) e.symm fun i => 𝟙 (X.X.X (e.symm i))
  let b : M ⟶ X.X := Mat_.mono (M := M) (N := X.X) e.symm fun i => 𝟙 (X.X.X (e.symm i))
  have hba : b ≫ a = 𝟙 M := by
    ext i j
    change (Mat_.mono (M := M) (N := X.X) e.symm (fun i => 𝟙 _) ≫ a) i j = _
    rw [Mat_.mono_comp_apply, Category.id_comp]
    by_cases h : i = j
    · subst h
      rw [Mat_.id_apply_self]
      exact Mat_.comono_apply_self (M := X.X) (N := M) _ _ i
    · rw [Mat_.id_apply_of_ne _ _ _ h]
      exact Mat_.comono_apply_of_ne (M := X.X) (N := M) _ _
        fun h' => h (e.symm.injective h').symm
  have hab : a ≫ b = 𝟙 X.X := by
    ext i j
    rw [Mat_.comp_apply, Finset.sum_eq_single (e i)]
    · by_cases h : i = j
      · subst h
        rw [Mat_.id_apply_self]
        change a i (e i) ≫ b (e i) i = _
        simp [a, b, M, Mat_.comono, Mat_.mono]
      · rw [Mat_.id_apply_of_ne _ _ _ h]
        change a i (e i) ≫ b (e i) j = 0
        rw [show b (e i) j = 0 from Mat_.mono_apply_of_ne (M := M) (N := X.X) _ _ (by simpa using
          h),
          comp_zero]
    · intro c _ hc
      change a i c ≫ b c j = 0
      rw [show a i c = 0 from Mat_.comono_apply_of_ne (M := X.X) (N := M) _ _
        (fun h => hc (by rw [← h, Equiv.apply_symm_apply])), zero_comp]
    · exact fun h => absurd (Finset.mem_univ _) h
  refine ⟨_, M.X, b ≫ X.p ≫ a, ?_,
    ⟨{ hom := ⟨X.p ≫ a, ?_⟩, inv := ⟨b ≫ X.p, ?_⟩, hom_inv_id := ?_, inv_hom_id := ?_ }⟩⟩
  · simp only [Category.assoc]
    rw [reassoc_of% hab, X.idem_assoc]
  · simp [reassoc_of% hab]
  · simp [reassoc_of% hab]
  · ext1
    simp [reassoc_of% hab]
  · ext1
    simp

variable [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [BraidedCategory D] [RightRigidCategory D]

/-- **Completion.** A small linear braided category with right duals, finite-dimensional spaces of
morphisms, regular endomorphisms, nondegenerate composition and scalar endomorphisms of the unit
object maps fully faithfully, by a linear braided functor whose values generate, to an abelian
semisimple braided tensor category in any two universes. -/
theorem exists_completion (hfin : ∀ a b : D, Module.Finite k (a ⟶ b))
    (hreg : ∀ (a : D) (f : a ⟶ a), ∃ g, f ≫ g ≫ f = f)
    (hnd : ∀ {a b : D} (f : a ⟶ b), f ≠ 0 → ∃ g : b ⟶ a, f ≫ g ≠ 0)
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ D)))) :
    ∃ (C : Type u) (_ : Category.{v} C) (_ : Abelian C) (_ : Linear k C) (_ : MonoidalCategory C)
      (_ : BraidedCategory C) (F : D ⥤ C) (_ : F.Braided), TensorCat.IsTensor k C ∧
        TensorCat.IsSemisimple C ∧ F.Additive ∧ F.Linear k ∧ F.Full ∧ F.Faithful ∧
          GeneratesSummands F.obj := by
  let F₀ : D ⥤ Karoubi (Mat_ D) := Mat_.embedding D ⋙ toKaroubi (Mat_ D)
  have : TensorCat.IsTensor k (Karoubi (Mat_ D)) :=
    Karoubi.isTensor_envelope k hfin hreg hnd hunit
  have : TensorCat.IsSemisimple (Karoubi (Mat_ D)) :=
    Karoubi.isSemisimple_envelope k hfin hreg hnd
  let obj : ULift.{u} (Σ (m : ℕ) (o : Fin m → D),
      {p : (⟨Fin m, o⟩ : Mat_ D) ⟶ ⟨Fin m, o⟩ // p ≫ p = p}) → Karoubi (Mat_ D) :=
    fun t => ⟨⟨Fin t.down.1, t.down.2.1⟩, t.down.2.2.1, t.down.2.2.2⟩
  have hobj : ∀ X, ∃ t, Nonempty (obj t ≅ X) := fun X => by
    obtain ⟨m, o, p, hp, ⟨φ⟩⟩ := exists_iso_fin X
    exact ⟨⟨⟨m, o, p, hp⟩⟩, ⟨φ.symm⟩⟩
  have : LocallySmall.{v} (InducedCategory (Karoubi (Mat_ D)) obj) := ⟨fun X Y =>
    small_of_injective InducedCategory.homEquiv.injective⟩
  exact exists_completion_of_family k F₀ Karoubi.generatesSummands_envelope obj hobj

end Small

end TubaWenzl
