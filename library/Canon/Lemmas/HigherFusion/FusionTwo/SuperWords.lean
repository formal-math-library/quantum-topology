import Canon.Lemmas.DouglasReutter.Strictification.Delooping
import Canon.Lemmas.HigherFusion.FusionTwo.DeloopingCopies
import Canon.Lemmas.HigherFusion.FusionTwo.DeloopingGrayCat
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.WittGroup.SuperPresentation

/-!
# Words of super vector spaces

The words of a fusion category form a fusion category, and the words of `sVect` give linear Gray
categories with a central functor from `sVect`: the delooping on one object and labelled copies.

## Main definitions

* `HigherFusion.Delooping.superCentralCat k`: the delooping with the map from `sVect`.
* `HigherFusion.Delooping.superCopies k ι M`: labelled copies with the map from `sVect`.
-/

universe w u

open CategoryTheory Bicategory MonoidalCategory DouglasReutter TensorCat

namespace HigherFusion.Delooping

section Word

variable (C : Type u) [Category.{u} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The inverse of forgetting words. -/
noncomputable abbrev toWord : C ⥤ SignedWord C := (SignedWord.forget C).asEquivalence.inverse

noncomputable instance toWordBraided [BraidedCategory C] : (toWord C).Braided :=
  letI : (SignedWord.forget C).asEquivalence.functor.Braided :=
    inferInstanceAs (SignedWord.forget C).Braided
  TensorCat.inverseBraided (SignedWord.forget C).asEquivalence

instance toWordAdditive [Preadditive C] : (toWord C).Additive :=
  haveI : (SignedWord.forget C).asEquivalence.functor.Additive :=
    inferInstanceAs (SignedWord.forget C).Additive
  inferInstanceAs (SignedWord.forget C).asEquivalence.inverse.Additive

instance toWordLinear {k : Type w} [Field k] [Preadditive C] [Linear k C] : (toWord C).Linear k :=
  haveI : (SignedWord.forget C).asEquivalence.functor.Additive :=
    inferInstanceAs (SignedWord.forget C).Additive
  haveI : (SignedWord.forget C).asEquivalence.functor.Linear k :=
    inferInstanceAs ((SignedWord.forget C).Linear k)
  inferInstanceAs ((SignedWord.forget C).asEquivalence.inverse.Linear k)

end Word

section General

variable (k : Type w) [Field k] (C : Type u) [Category.{u} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

/-- The words of a fusion category form a fusion category. -/
theorem isFusion_signedWord : IsFusion k (SignedWord C) :=
  haveI : (SignedWord.forget C).asEquivalence.functor.Monoidal :=
    inferInstanceAs (SignedWord.forget C).Monoidal
  haveI : (SignedWord.forget C).asEquivalence.functor.Additive :=
    inferInstanceAs (SignedWord.forget C).Additive
  haveI : (SignedWord.forget C).asEquivalence.functor.Linear k :=
    inferInstanceAs ((SignedWord.forget C).Linear k)
  letI := (SignedWord.forget C).asEquivalence.inverseMonoidal
  haveI : (SignedWord.forget C).asEquivalence.symm.functor.Monoidal :=
    (SignedWord.forget C).asEquivalence.inverseMonoidal
  haveI : (SignedWord.forget C).asEquivalence.symm.functor.Additive :=
    inferInstanceAs (SignedWord.forget C).asEquivalence.inverse.Additive
  haveI : (SignedWord.forget C).asEquivalence.symm.functor.Linear k :=
    inferInstanceAs ((SignedWord.forget C).asEquivalence.inverse.Linear k)
  IsFusion.of_equivalence k (SignedWord.forget C).asEquivalence.symm

/-- The words of a fusion category are finite semisimple. -/
theorem isFiniteSemisimple_signedWord : Linear.IsFiniteSemisimple k (SignedWord C) := by
  classical
  obtain ⟨n, S, -, hS⟩ :=
    (isFusion_signedWord k C).toIsMultifusion.finite_simples
  exact ⟨(SignedWord.isFiniteSemisimpleCategory k (C := C)).toIsSemisimpleCategory,
    fun X Y => SignedWord.finiteDimensional_hom k X Y, Finset.univ.image S, fun T hT =>
      (hS T hT).elim fun i hi => ⟨S i, Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩, hi⟩⟩

variable [BraidedCategory C]

/-- The endomorphisms of the unit of the delooping form a fusion category. -/
theorem isFusion_endUnit (i : Fin 1) : IsFusion k ((grayCat k C).EndUnit i) := by
  have := isFusion_signedWord k C
  have : (toEndUnit k C i).IsEquivalence := inferInstanceAs (𝟭 (SignedWord C)).IsEquivalence
  have : (toEndUnit k C i).Additive := inferInstanceAs (𝟭 (SignedWord C)).Additive
  have : (toEndUnit k C i).Linear k := inferInstanceAs ((𝟭 (SignedWord C)).Linear k)
  let _ : (toEndUnit k C i).asEquivalence.functor.Monoidal :=
    (inferInstance : (toEndUnit k C i).Monoidal)
  have : (toEndUnit k C i).asEquivalence.functor.Additive :=
    inferInstanceAs (toEndUnit k C i).Additive
  have : (toEndUnit k C i).asEquivalence.functor.Linear k :=
    inferInstanceAs ((toEndUnit k C i).Linear k)
  exact IsFusion.of_equivalence k (toEndUnit k C i).asEquivalence

/-- The 1-morphisms of the delooping have both adjoints. -/
theorem hasAdjoints {i j : Fin 1} {x y : (grayCat k C).hom i j} (f : x ⟶ y) :
    HasAdjoints f := by
  let V : (⟨⟩ : Deloop C) ⟶ ⟨⟩ := f
  refine ⟨⟨SignedWord.dual (C := C) V, ⟨Deloop.adjunction (Iso.refl _) V⟩⟩,
    SignedWord.dual (C := C) V, ⟨?_⟩⟩
  exact Deloop.adjunction (Iso.refl _) (Deloop.hom (SignedWord.dual (C := C) V)) |>
    fun e => by rwa [show SignedWord.dual (C := C) (Deloop.hom (SignedWord.dual (C := C) V)) = V
      from SignedWord.dual_dual (C := C) V] at e

/-- The only object of the delooping is its own dual. -/
theorem hasDuals : (grayCat k C).HasDuals := by
  intro i j x
  have h : ∀ {i j : Fin 1} (x : (grayCat k C).hom i j) (y : (grayCat k C).hom j i),
      (grayCat k C).IsDualPair x y := fun x y => by
    refine ⟨Deloop.hom (𝟙_ (SignedWord C)), Deloop.hom (𝟙_ (SignedWord C)), ⟨eqToIso ?_⟩,
      ⟨eqToIso ?_⟩⟩ <;>
    exact Deloop.hom_eq_of_letters_eq (by rfl)
  exact ⟨⟨(grayCat k C).unit 0, h _ _⟩, (grayCat k C).unit 0, h _ _⟩

end General

variable (k : Type 1) [Field k]

noncomputable instance superVecRightRigid : RightRigidCategory (SuperVec k).1 :=
  ((SuperVec.isFusion k).rigid).some.toRightRigidCategory

instance superVecIsFusion : IsFusion k (SuperVec k).1 := SuperVec.isFusion k

/-- The inverse of forgetting words, as a functor from `sVect`. -/
noncomputable abbrev superWord : (SuperVec k).1 ⥤ SignedWord (SuperVec k).1 := toWord (SuperVec k).1

/-- Every word of `sVect` is transparent. -/
theorem mugerCenter_superWord (z : SignedWord (SuperVec k).1) :
    mugerCenter (SignedWord (SuperVec k).1) z := by
  intro f _
  apply (SignedWord.forget (SuperVec k).1).map_injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_braiding, CategoryTheory.Functor.map_braiding]
  simp

/-- The delooping of `sVect` with the map from `sVect`. -/
noncomputable def superCentralCat : CentralCat.{1, 1} k (Fin 1) (SuperVec k).1 where
  toGrayCat := grayCat k (SuperVec k).1
  central := centralFunctor (superWord k) fun _ => mugerCenter_superWord k _

variable (ι : Type) (M : Type 1) [Monoid M]

/-- Labelled copies of the delooping of `sVect` with the map from `sVect`. -/
noncomputable def superCopies : CentralCat.{1, 1} k ι (SuperVec k).1 where
  toGrayCat := copies k (SuperVec k).1 ι M
  central := copiesCentralFunctor ι M (superWord k) fun _ => mugerCenter_superWord k _

instance (i : ι) : (toCopyUnit k (SuperVec k).1 ι M i).IsEquivalence where
  faithful := ⟨fun h => h⟩
  full := ⟨fun f => ⟨f, rfl⟩⟩
  essSurj := ⟨fun V => ⟨V.obj, ⟨Copy.isoMk (Iso.refl _)⟩⟩⟩

instance (i : ι) : (toCopyUnit k (SuperVec k).1 ι M i).Additive := ⟨rfl⟩

instance (i : ι) : (toCopyUnit k (SuperVec k).1 ι M i).Linear k := ⟨fun _ _ => rfl⟩

/-- The endomorphisms of a unit of the copies form a fusion category. -/
theorem isFusion_endUnit_superCopies (i : ι) :
    IsFusion k ((superCopies k ι M).toGrayCat.EndUnit i) := by
  change IsFusion k ((copies k (SuperVec k).1 ι M).EndUnit i)
  have := isFusion_signedWord k (SuperVec k).1
  let _ : (toCopyUnit k (SuperVec k).1 ι M i).asEquivalence.functor.Monoidal :=
    (inferInstance : (toCopyUnit k (SuperVec k).1 ι M i).Monoidal)
  have : (toCopyUnit k (SuperVec k).1 ι M i).asEquivalence.functor.Additive :=
    inferInstanceAs (toCopyUnit k (SuperVec k).1 ι M i).Additive
  have : (toCopyUnit k (SuperVec k).1 ι M i).asEquivalence.functor.Linear k :=
    inferInstanceAs ((toCopyUnit k (SuperVec k).1 ι M i).Linear k)
  exact IsFusion.of_equivalence k (toCopyUnit k (SuperVec k).1 ι M i).asEquivalence

/-- `sVect` is identified with the Müger centre of the endomorphisms of each unit of the copies. -/
theorem mugerCenter_eq_superCopies (i : ι) :
    ((superCopies k ι M).central.fn i).Full ∧ ((superCopies k ι M).central.fn i).Faithful ∧
      ((superCopies k ι M).central.fn i).essImage =
        mugerCenter ((superCopies k ι M).toGrayCat.EndUnit i) := by
  refine ⟨inferInstanceAs (superWord k ⋙ toCopyUnit k (SuperVec k).1 ι M i).Full,
    inferInstanceAs (superWord k ⋙ toCopyUnit k (SuperVec k).1 ι M i).Faithful, ?_⟩
  ext z
  refine ⟨fun _ => ?_, fun _ => Functor.EssSurj.mem_essImage
    (F := superWord k ⋙ toCopyUnit k (SuperVec k).1 ι M i) z⟩
  obtain ⟨W, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := toCopyUnit k (SuperVec k).1 ι M i) z
  intro y hy
  exact ((mugerCenter_map_of_essSurj (toCopyUnit k (SuperVec k).1 ι M i)
    (mugerCenter_superWord k W)) y hy).of_iso_left e

end HigherFusion.Delooping
