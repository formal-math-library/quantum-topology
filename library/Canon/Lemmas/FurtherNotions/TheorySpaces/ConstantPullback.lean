import Canon.Lemmas.FurtherNotions.TheorySpaces.SpaceInvariance

/-!
# The homotopy pullback of the constant homotopy fixed points

Positive theories are maps of spectra, and their Hermitian theories are constant families. So the
components of the homotopy pullback of positivity are those of the homotopy pullback of
`Map_{ℤ/2}(B, A) → Map_{ℤ/2}(C, A) ← Map(P, A)`.

## Main definitions

* `FurtherNotions.TheorySpaces.constantPullback D A`: the homotopy pullback of the constant homotopy
  fixed points.
* `FurtherNotions.TheorySpaces.constantComponents A D`: the bijection of the components.

## Main statements

* `FurtherNotions.TheorySpaces.isWeakEquivalence_constantPullback_restrict`
* `FurtherNotions.TheorySpaces.constantComponents_restrict`: the bijection is natural.
-/

open CategoryTheory MonoidalCategory Opposite HigherCat CobordismProgram Supplements

noncomputable section

namespace FurtherNotions.TheorySpaces

/-- The homotopy pullback of `Map_{ℤ/2}(B, A) → Map_{ℤ/2}(C, A) ← Map(P, A)` for a span
`B ← C → P` of `ℤ/2`-spectra, with the trivial actions on `P` and `A`. -/
def constantPullback (D : PositivitySpan (GSpectrum.trivial ℤˣ)) (A : SequentialSpectrum.{0}) :
    SSet.{0} :=
  hoPullback (equivariantMaps.map D.incl (𝟙 ((GSpectrum.trivial ℤˣ).obj A)))
    (constantFixedPoint D.positive A ≫ equivariantMaps.map D.proj (𝟙 _))

/-- Restriction of the homotopy pullbacks of the constant homotopy fixed points along a map of
spans. -/
def constantPullback.restrict {D D' : PositivitySpan (GSpectrum.trivial ℤˣ)} (f : D ⟶ D')
    (A : SequentialSpectrum.{0}) : constantPullback D' A ⟶ constantPullback D A :=
  hoPullback.map (equivariantMaps.map f.bulk (𝟙 _)) (restriction f.positive A)
    (equivariantMaps.map f.boundary (𝟙 _)) (map_bulk_comp_map_incl f _)
    (by
      rw [Category.assoc, ← equivariantMaps.map_comp, ← f.proj_comm, equivariantMaps.map_comp,
        ← Category.assoc, constantFixedPoint_restriction, Category.assoc])

/-- **A weak equivalence of spans induces a weak equivalence of homotopy pullbacks.** -/
theorem isWeakEquivalence_constantPullback_restrict
    {D D' : PositivitySpan (GSpectrum.trivial ℤˣ)} (f : D ⟶ D') (hf : spanWeakEquivalences _ f)
    (A : SequentialSpectrum.{0}) :
    IsWeakEquivalence (constantPullback.restrict f A) :=
  isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_equivariantMaps_map _ _ hf.1 (MorphismProperty.id_mem _ _))
    (isWeakEquivalence_restriction _ hf.2.2 A)
    (isWeakEquivalence_equivariantMaps_map _ _ hf.2.1 (MorphismProperty.id_mem _ _)) _ _

variable (A : SequentialSpectrum.{0}) (D : PositivitySpan (GSpectrum.trivial ℤˣ))

theorem borelWeakEquivalences_familyUnit :
    GSpectrum.borelWeakEquivalences ℤˣ (familyUnit A) :=
  A.weakEquivalences_loopUnit

/-- The homotopy pullback of the constant families with values in `Ω (A ∧ S¹)`. -/
abbrev familyPullback : SSet.{0} :=
  hoPullback (equivariantMaps.map D.incl (𝟙 (familyTarget A)))
    (constantFamily D.positive A ≫ equivariantMaps.map D.proj (𝟙 _))

/-- The map of cospans from the constant homotopy fixed points with values in `A` to those with
values in `Ω (A ∧ S¹)`. -/
def unitCospanMap : constantPullback D A ⟶ familyPullback A D :=
  hoPullback.map (equivariantMaps.map (𝟙 _) (familyUnit A)) (𝟙 _)
    (equivariantMaps.map (𝟙 _) (familyUnit A)) (equivariantMaps.map_comm _ _).symm (by
      rw [Category.assoc, ← equivariantMaps.map_comm, Category.id_comp, constantFamily,
        Category.assoc])

theorem isWeakEquivalence_unitCospanMap : IsWeakEquivalence (unitCospanMap A D) :=
  have h (X : GSpectrum.{0} ℤˣ) : IsWeakEquivalence (equivariantMaps.map (𝟙 X) (familyUnit A)) :=
    isWeakEquivalence_equivariantMaps_map _ _ (MorphismProperty.id_mem _ _)
      (borelWeakEquivalences_familyUnit A)
  isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (h _) (isWeakEquivalence_id _) (h _) _ _

/-- The map of cospans from the positive theories to the constant families. -/
def positiveCospanMap : positivityPullback D A ⟶ familyPullback A D :=
  hoPullback.map (equivariantMaps.map (𝟙 _) (familyEval A)) (positiveMaps.toMap D.positive A)
    (𝟙 _) (by
      rw [Category.comp_id, ← equivariantMaps.map_comp, Category.comp_id, Category.comp_id])
    ((Category.comp_id _).trans (Category.assoc _ _ _))

theorem isWeakEquivalence_positiveCospanMap : IsWeakEquivalence (positiveCospanMap A D) :=
  isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_equivariantMaps_map _ _ (MorphismProperty.id_mem _ _)
      (borelWeakEquivalences_familyEval A)) (isWeakEquivalence_toMap _ A)
    (isWeakEquivalence_id _) _ _

/-- **The components of the homotopy pullback of positivity** are those of the homotopy pullback of
the constant homotopy fixed points. -/
def constantComponents : SSet.π₀ (constantPullback D A) ≃ SSet.π₀ (positivityPullback D A) :=
  (Equiv.ofBijective _ (isWeakEquivalence_unitCospanMap A D).bijective_mapπ₀).trans
    (Equiv.ofBijective _ (isWeakEquivalence_positiveCospanMap A D).bijective_mapπ₀).symm

theorem mapπ₀_constantComponents (c : SSet.π₀ (constantPullback D A)) :
    SSet.mapπ₀ (positiveCospanMap A D) (constantComponents A D c) =
      SSet.mapπ₀ (unitCospanMap A D) c :=
  (Equiv.ofBijective _ (isWeakEquivalence_positiveCospanMap A D).bijective_mapπ₀).apply_symm_apply _

/-- The part on the bulk, with values in `Ω (A ∧ S¹)`. -/
theorem mapπ₀_fst_constantComponents (c : SSet.π₀ (constantPullback D A)) :
    SSet.mapπ₀ (hoPullback.fst _ _ ≫ equivariantMaps.map (𝟙 _) (familyEval A))
        (constantComponents A D c) =
      SSet.mapπ₀ (hoPullback.fst _ _ ≫ equivariantMaps.map (𝟙 _) (familyUnit A)) c := by
  refine (congrArg (fun k => SSet.mapπ₀ k _) (hoPullback.map_fst _ _ _ _ _).symm).trans
    ((SSet.mapπ₀_comp_apply _ _ _).trans ((congrArg (SSet.mapπ₀ _)
      (mapπ₀_constantComponents A D c)).trans ((SSet.mapπ₀_comp_apply _ _ c).symm.trans
        (congrArg (fun k => SSet.mapπ₀ k c) (hoPullback.map_fst _ _ _ _ _)))))

/-- The positive part. -/
theorem mapπ₀_snd_constantComponents (c : SSet.π₀ (constantPullback D A)) :
    SSet.mapπ₀ (hoPullback.snd _ _ ≫ positiveMaps.toMap D.positive A)
      (constantComponents A D c) = SSet.mapπ₀ (hoPullback.snd _ _) c := by
  refine (congrArg (fun k => SSet.mapπ₀ k _) (hoPullback.map_snd _ _ _ _ _).symm).trans
    ((SSet.mapπ₀_comp_apply _ _ _).trans ((congrArg (SSet.mapπ₀ _)
      (mapπ₀_constantComponents A D c)).trans ((SSet.mapπ₀_comp_apply _ _ c).symm.trans
        (congrArg (fun k => SSet.mapπ₀ k c)
          ((hoPullback.map_snd _ _ _ _ _).trans (Category.comp_id _))))))

variable {D} {D' : PositivitySpan (GSpectrum.trivial ℤˣ)} (f : D ⟶ D')

/-- Restriction of the homotopy pullbacks of the constant families along a map of spans. -/
def familyPullback.restrict : familyPullback A D' ⟶ familyPullback A D :=
  hoPullback.map (equivariantMaps.map f.bulk (𝟙 _)) (restriction f.positive A)
    (equivariantMaps.map f.boundary (𝟙 _)) (map_bulk_comp_map_incl f _)
    (by
      rw [Category.assoc, ← equivariantMaps.map_comp, ← f.proj_comm, equivariantMaps.map_comp,
        ← Category.assoc, constantFamily_restriction, Category.assoc])

/-- **The bijection is natural in the span.** -/
theorem constantComponents_restrict (c : SSet.π₀ (constantPullback D' A)) :
    constantComponents A D (SSet.mapπ₀ (constantPullback.restrict f A) c) =
      SSet.mapπ₀ (positivityPullback.restrict f A) (constantComponents A D' c) := by
  refine (isWeakEquivalence_positiveCospanMap A D).bijective_mapπ₀.1
    ((mapπ₀_constantComponents A D _).trans ?_)
  have h₁ : constantPullback.restrict f A ≫ unitCospanMap A D =
      unitCospanMap A D' ≫ familyPullback.restrict A f :=
    (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans (Eq.trans (by
      congr 1
      · exact (equivariantMaps.map_comm _ _).symm
      · exact (equivariantMaps.map_comm _ _).symm) (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  have h₂ : positivityPullback.restrict f A ≫ positiveCospanMap A D =
      positiveCospanMap A D' ≫ familyPullback.restrict A f :=
    (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans (Eq.trans (by
      congr 1
      exact (equivariantMaps.map_comm _ _).symm) (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  refine (SSet.mapπ₀_comp_apply _ _ c).symm.trans ((congrArg (fun k => SSet.mapπ₀ k c) h₁).trans
    ((SSet.mapπ₀_comp_apply _ _ c).trans ((congrArg (SSet.mapπ₀ _)
      (mapπ₀_constantComponents A D' c).symm).trans ?_)))
  exact (SSet.mapπ₀_comp_apply _ _ _).symm.trans ((congrArg (fun k => SSet.mapπ₀ k _) h₂.symm).trans
    (SSet.mapπ₀_comp_apply _ _ _))

end FurtherNotions.TheorySpaces
