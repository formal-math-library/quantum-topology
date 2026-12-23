/-
Linear Gray monoids with multifusion base changes are multifusion.
-/
import Canon.Lemmas.Bicategory.SimpleObjectFiniteness.Finite
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Reach
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Cover
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.ReflectSemisimple

/-!
# Base changes reflect multifusion 2-categories

Let `X` be a linear Gray monoid with a central functor from a symmetric multifusion category, whose
base changes along all super fibre functors are multifusion 2-categories.

* `FurtherProofs.MultifusionClassification.HasBaseChanges.isFiniteSemisimple`: `X` is locally
  finite semisimple if its 1-morphisms have biproducts and split idempotents.
* `FurtherProofs.MultifusionClassification.HasBaseChanges.isMultifusion`: `X` is a multifusion
  2-category if it is complete and has adjoints and duals. Finitely many objects reach all simple
  objects, since their images reach the images of all objects in the base changes of a cover.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat Limits

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {E : Type (u + 1)} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [SymmetricCategory E] [IsMultifusion k E]
  {X : CentralCat.{u, u} k (Fin 1) E}

/-- A linear Gray monoid with base changes to multifusion 2-categories is locally finite
semisimple. -/
theorem HasBaseChanges.isFiniteSemisimple (h : HasBaseChanges X) (x y : X.toGrayCat.hom 0 0)
    (h₁ : HasFiniteBiproducts (x ⟶ y)) (h₂ : IsIdempotentComplete (x ⟶ y)) :
    Linear.IsFiniteSemisimple k (x ⟶ y) := by
  obtain ⟨n, t, A, e, c, r, he, hc, hr⟩ := exists_cover k E
  exact h.isFiniteSemisimple_of_cover x y he hc hr h₁ h₂

/-- A linear Gray monoid with base changes to multifusion 2-categories is multifusion if it is
complete and has adjoints and duals. -/
theorem HasBaseChanges.isMultifusion (h : HasBaseChanges X)
    (h₁ : ∀ x y : X.toGrayCat.hom 0 0, HasFiniteBiproducts (x ⟶ y) ∧ IsIdempotentComplete (x ⟶ y))
    (h₂ : ∀ {x y : X.toGrayCat.hom 0 0} (f : x ⟶ y), Bicategory.HasAdjoints f)
    (h₃ : Bicategory.HasFiniteDirectSums (X.toGrayCat.hom 0 0).Obj)
    (h₄ : Bicategory.SeparableMonadsSplit (X.toGrayCat.hom 0 0).Obj) (h₅ : X.toGrayCat.HasDuals) :
    X.toGrayCat.IsMultifusion := by
  have hB (x y : X.toGrayCat.hom 0 0) : Linear.IsFiniteSemisimple k (x ⟶ y) :=
    h.isFiniteSemisimple x y (h₁ x y).1 (h₁ x y).2
  obtain ⟨n, t, A, e, c, r, he, hc, hr⟩ := exists_cover k E
  choose Y Φ hΦ using fun i => h (t i)
  choose m a ha using fun i => exists_hom_of_generates
    (Y i).isMultifusion.isFiniteSemisimpleTwoCategory ((hΦ i).generates 0 0)
  obtain ⟨o, ho⟩ := exists_retract_family h₃ fun j : Σ i, Fin (m i) => a j.1 j.2
  refine ⟨⟨hB, h₂, h₃, h₄, Bicategory.finite_equivalenceClasses_of_forall_exists_hom hB h₂ o
    fun b hb => ?_⟩, h₅⟩
  obtain ⟨i, hi⟩ : ∃ i, ¬ IsZero (𝟙 ((Φ i).functor.obj 0 0 b)) := by
    by_contra! hcon
    refine Simple.not_isZero (𝟙 b) ((IsZero.iff_id_eq_zero _).2 ?_)
    refine eq_zero_of_map_eq_zero he hr hΦ fun i => ?_
    have h₀ : IsZero ((((Φ i).functor.fn 0 0).map b b).obj (𝟙 b)) :=
      (hcon i).of_iso (eqToIso (((Φ i).functor.fn 0 0).map_id b))
    exact h₀.eq_of_src _ _
  obtain ⟨j, g, hg⟩ := ha i _ hi
  obtain ⟨f, s, ⟨ρ'⟩⟩ := (hΦ i).exists_retract g
  obtain ⟨ι, ρ, ⟨e'⟩⟩ := ho ⟨i, j⟩
  refine ⟨ρ ≫ f, fun h₀ => hg ((IsZero.iff_id_eq_zero _).2 ?_)⟩
  have := (((Φ i).functor.fn 0 0).linear (a i j) b).1
  have hf : IsZero f := (LinearTwoCat.isZero_comp_left ι h₀).of_iso
    ((Bicategory.leftUnitor f).symm ≪≫ Bicategory.whiskerRightIso e'.symm f ≪≫
      Bicategory.associator ι ρ f)
  have hz : IsZero ((((Φ i).functor.fn 0 0).map (a i j) b).obj f ≫
      (centralAct (Y i).toCentralCat ((Φ i).functor.obj 0 0 b)).obj s) :=
    LinearTwoCat.isZero_comp_right _ ((((Φ i).functor.fn 0 0).map (a i j) b).map_isZero hf)
  rw [← ρ'.retract, hz.eq_zero_of_tgt ρ'.i, zero_comp]

end FurtherProofs.MultifusionClassification
