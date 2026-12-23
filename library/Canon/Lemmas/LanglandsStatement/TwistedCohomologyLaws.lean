import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LineBundleDual
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.LanglandsStatement.RightAdjointOn
import Canon.Lemmas.LanglandsStatement.TensorWith
import Canon.Lemmas.LanglandsStatement.Whittaker.TwistedCohomologyExists

/-!
# Laws of tensoring with a sheaf, of right adjoints on values and of pullback from the point

The tensor product with a sheaf exists, is unique, symmetric, associative and neutral at the
structure sheaf, on every prestack.  A right adjoint on all values is the right adjoint of an
adjunction of infinity-categories, and right adjoints on values compose.  The structure sheaf is
pulled back from the point, and what is pulled back from the point is read off at every point.

## Main results

* `LanglandsStatement.isTensorWith_structureSheaf_right`,
  `LanglandsStatement.isTensorWith_structureSheaf_left`: the unit laws.
* `LanglandsStatement.exists_isTensorWith_and_unique`: existence and uniqueness.
* `LanglandsStatement.isRightAdjointOn_id_iff`,
  `LanglandsStatement.isRightAdjointOn_comp_adjunction`: adjunctions of infinity-categories.
* `LanglandsStatement.isPullbackToPoint_structureSheaf`,
  `LanglandsStatement.IsPullbackToPoint.areNaturallyEquivalent`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace LanglandsStatement

open DerivedGeometry

section Tensor

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : SSet.{u + 1}} {Z : Prestack k}

/-- The sheaves on a prestack form a symmetric monoidal infinity-category. -/
theorem isSymmetricMonoidal_sheaves (Z : Prestack k) :
    IsSymmetricMonoidal (Prestack.qcohProj Z) :=
  have := quasicategory_dgAlgebra k
  Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z

/-- **The structure sheaf is neutral on the right**: `Q F ⊗ O` is `Q F`, naturally in `F`. -/
theorem isTensorWith_structureSheaf_right (Q : X ⟶ Prestack.QCoh Z) :
    IsTensorWith (Prestack.structureSheaf Z) Q Q := by
  have hZ := isSymmetricMonoidal_sheaves Z
  have := hZ.isCoCartesianFibration.1
  have : Quasicategory (Prestack.QCoh Z : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Z) _
  obtain ⟨T, hT⟩ := exists_isTensorWith hZ (Prestack.structureSheaf Z) Q
  exact hT.congr hZ (areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _)
    (hT.unit hZ (Prestack.isUnitVertex_structureSheaf Z))

/-- **The structure sheaf is neutral on the left**: `O ⊗ x` is `x`. -/
theorem isTensorWith_structureSheaf_left (x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌) :
    IsTensorWith x (SSet.const (Prestack.structureSheaf Z) : X ⟶ Prestack.QCoh Z)
      (SSet.const x) :=
  (isTensorWith_structureSheaf_right (SSet.const x)).comm (isSymmetricMonoidal_sheaves Z)

/-- **The tensor product with a sheaf exists and is unique** up to natural equivalence. -/
theorem exists_isTensorWith_and_unique (x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌)
    (Q : X ⟶ Prestack.QCoh Z) :
    ∃ T, IsTensorWith x Q T ∧ ∀ T', IsTensorWith x Q T' ↔ AreNaturallyEquivalent T T' := by
  have hZ := isSymmetricMonoidal_sheaves Z
  have := hZ.isCoCartesianFibration.1
  have : Quasicategory (Prestack.QCoh Z : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Z) _
  obtain ⟨T, hT⟩ := exists_isTensorWith hZ x Q
  exact ⟨T, hT, fun T' => ⟨fun h => hT.unique hZ h (areNaturallyEquivalent_refl _)
    (areNaturallyEquivalent_refl _), fun h => hT.congr hZ (areNaturallyEquivalent_refl _)
      (areNaturallyEquivalent_refl _) h⟩⟩

end Tensor

section Adjoint

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj TwoCells.homCategoryQCat

variable {C D E : SSet.QCat.{u}}

/-- **A right adjoint on all objects is the right adjoint of an adjunction** of
infinity-categories, and conversely. -/
theorem isRightAdjointOn_id_iff (F : C ⟶ D) (R : D ⟶ C) :
    IsRightAdjointOn F.hom (𝟙 D.obj) R.hom ↔ Nonempty (InfinityCat.Adjunction F R) := by
  refine ⟨fun h => ?_, fun ⟨adj⟩ => (isRightAdjointOn_iff adj _ _).2 ?_⟩
  · obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_overObjects F fun d => by
      obtain ⟨ε, -, -, hε⟩ := h
      obtain ⟨v, hv, -, -⟩ := hε d
      have := quasicategory_overObjects F.hom d
      exact ⟨v, (isStronglyFinal_iff_isHomTerminal v).2 hv⟩
    have e := (isRightAdjointOn_iff adj (𝟙 D.obj) R.hom).1 h
    rw [Category.id_comp] at e
    obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent (f := R) (g := G) e
    obtain ⟨a⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory F G).1 ⟨adj⟩
    exact (InfinityCat.Adjunction.nonempty_iff_bicategory F R).2
      (Bicategory.Adjunction.nonempty_of_isoRight a i.symm)
  · rw [Category.id_comp]
    exact areNaturallyEquivalent_refl _

/-- **Right adjoints on values compose.** -/
theorem isRightAdjointOn_comp_adjunction {F : C ⟶ D} {G : D ⟶ C} {F' : D ⟶ E} {G' : E ⟶ D}
    (adj : InfinityCat.Adjunction F G) (adj' : InfinityCat.Adjunction F' G') {X : SSet.{u}}
    {T : X ⟶ E.obj} {R : X ⟶ D.obj} {S : X ⟶ C.obj} (h' : IsRightAdjointOn F'.hom T R)
    (h : IsRightAdjointOn F.hom R S) : IsRightAdjointOn (F.hom ≫ F'.hom) T S := by
  obtain ⟨a⟩ := InfinityCat.Adjunction.nonempty_comp adj adj'
  refine (isRightAdjointOn_iff a T S).2 (((isRightAdjointOn_iff adj R S).1 h).trans ?_)
  exact (Category.assoc T G'.hom G.hom) ▸ ((isRightAdjointOn_iff adj' T R).1 h').comp_right G.hom

end Adjoint

section Point

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : SSet.{u + 1}} {Z : Prestack k}

/-- **The structure sheaf is pulled back from the point**, with value the structure sheaf. -/
theorem isPullbackToPoint_structureSheaf (Z : Prestack k) :
    IsPullbackToPoint (SSet.const (Prestack.structureSheaf Z) : X ⟶ Prestack.QCoh Z)
      (SSet.const (Prestack.structureSheaf (Prestack.point k))) := by
  have := (isSymmetricMonoidal_sheaves Z).isCoCartesianFibration.1
  have : Quasicategory (Prestack.QCoh Z : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Z) _
  rw [IsPullbackToPoint, const_comp]
  rw [show (Prestack.underlyingPullback (Prestack.toPoint Z)).app _
    (Prestack.structureSheaf (Prestack.point k)) = Prestack.structureSheaf Z from
      Subtype.ext (Prestack.pullback_structureSheaf _)]
  exact areNaturallyEquivalent_refl _

omit [Algebra ℚ k] in
/-- A point of a prestack is a section of its map to the point. -/
theorem comp_toPoint_eq_id (q : Prestack.point k ⟶ Z) : q ≫ Prestack.toPoint Z = 𝟙 _ :=
  have h (f : Prestack.point k ⟶ Prestack.point k) : f.hom.left = 𝟙 _ :=
    (Category.comp_id _).symm.trans (Over.w f.hom)
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((h _).trans (h _).symm))

/-- **What is pulled back from the point is read off at every point**: if `c` reads `Q`, then `c`
is the pullback of `Q` to each point of the prestack. -/
theorem IsPullbackToPoint.areNaturallyEquivalent {Q : X ⟶ Prestack.QCoh Z}
    {c : X ⟶ Prestack.QCoh (Prestack.point k)} (h : IsPullbackToPoint Q c)
    (q : Prestack.point k ⟶ Z) :
    AreNaturallyEquivalent c (Q ≫ Prestack.underlyingPullback q) := by
  have e := AreNaturallyEquivalent.comp_right h (Prestack.underlyingPullback q)
  rwa [Category.assoc, ← Prestack.underlyingPullback_comp, comp_toPoint_eq_id,
    Prestack.underlyingPullback_id, Category.comp_id] at e

end Point

end LanglandsStatement

end
