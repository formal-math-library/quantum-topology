import Canon.Lemmas.DerivedGeometry.IndCoherent.QCohColimits
import Canon.Lemmas.DerivedGeometry.NegatedSheaves.Colimits
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.GroundSimple
import Mathlib.CategoryTheory.Simple

/-!
# Direct sums of perverse crystals

A direct sum of two perverse crystals is perverse, and it is not simple if neither of them is zero.
A direct sum of sheaves that an involutive loop negates is negated by it.

## Main results

* `LanglandsStatement.isPerverse_of_iso_biprod`: direct sums of perverse crystals.
* `LanglandsStatement.not_isSimplePerverse_of_iso_biprod`: they are not simple.
* `DerivedGeometry.Prestack.IsInvolutiveLoop.isNegatedBy_of_iso_biprod`: direct sums of negated
  sheaves.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet DerivedGeometry InfinityCat SatakeTheory

noncomputable section

section Additive

variable {D T : Type*} [Category* D] [Category* T] [Preadditive D] [Preadditive T] (E : D ⥤ T)
  [E.Additive] {F F₁ F₂ : D} [HasBinaryBiproduct F₁ F₂] (e : F ≅ F₁ ⊞ F₂)

include e

/-- The identity of the image of a direct sum is the sum of the projections to the summands. -/
theorem CategoryTheory.Limits.id_obj_eq_of_iso_biprod : 𝟙 (E.obj F) =
    E.map (e.hom ≫ biprod.fst) ≫ E.map (biprod.inl ≫ e.inv) +
      E.map (e.hom ≫ biprod.snd) ≫ E.map (biprod.inr ≫ e.inv) := by
  rw [← E.map_comp, ← E.map_comp, ← E.map_add, ← E.map_id, Category.assoc, Category.assoc,
    ← Preadditive.comp_add, ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp,
    biprod.total, Category.id_comp, e.hom_inv_id]

/-- There are no morphisms but zero to the image of a direct sum exactly when there are none to
those of the summands. -/
theorem CategoryTheory.Limits.forall_eq_zero_iff_of_iso_biprod {U : T} :
    (∀ g : U ⟶ E.obj F, g = 0) ↔
      (∀ g : U ⟶ E.obj F₁, g = 0) ∧ ∀ g : U ⟶ E.obj F₂, g = 0 := by
  refine ⟨fun h => ⟨fun g => ?_, fun g => ?_⟩, fun ⟨h₁, h₂⟩ g => ?_⟩
  · exact (cancel_mono (E.map biprod.inl ≫ E.map e.inv)).1 ((h _).trans zero_comp.symm)
  · exact (cancel_mono (E.map biprod.inr ≫ E.map e.inv)).1 ((h _).trans zero_comp.symm)
  · rw [← Category.comp_id g, id_obj_eq_of_iso_biprod E e, Preadditive.comp_add, ← Category.assoc,
      h₁ (g ≫ _), ← Category.assoc, h₂ (g ≫ _), zero_comp, zero_comp, add_zero]

/-- An endomorphism of an additive functor that is minus one on the summands is so on the sum. -/
theorem CategoryTheory.Limits.app_eq_neg_id_of_iso_biprod (η : E ⟶ E) (h₁ : η.app F₁ = -𝟙 _)
    (h₂ : η.app F₂ = -𝟙 _) : η.app F = -𝟙 _ := by
  rw [← Category.id_comp (η.app F), id_obj_eq_of_iso_biprod E e, Preadditive.add_comp,
    Category.assoc, Category.assoc, η.naturality, η.naturality, h₁, h₂]
  simp [add_comm]

end Additive

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : ClassicalPrestack k}
  {F F₁ F₂ : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
  (e : stableObj (SheafSuspensions.qcoh_stable_colimits X.deRham).1 F ≅
    stableObj _ F₁ ⊞ stableObj _ F₂)

include e

/-- The values of a direct sum have homology exactly where those of a summand have some. -/
theorem valueVanishes_iff_of_iso_biprod {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    {n : ℤ} : ValueVanishes X F y n ↔ ValueVanishes X F₁ y n ∧ ValueVanishes X F₂ y n := by
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((Prestack.dgPoints.algebra X.deRham).app _ y)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := (SheafSuspensions.qcoh_stable_colimits X.deRham).1)
    (hD := FurtherNotions.PerfectModules.isStableCategory_moduleCategory R)
    (Prestack.preservesSmallColimits_value hR.symm)
  simp_rw [valueVanishes_iff_stableValue hR.symm]
  exact forall_eq_zero_iff_of_iso_biprod (stableValue hR.symm) e

/-- **A direct sum of perverse crystals is perverse.** -/
theorem isPerverse_of_iso_biprod (h₁ : IsPerverse X F₁) (h₂ : IsPerverse X F₂) :
    IsPerverse X F := by
  refine ⟨fun G hG G' hs => ⟨fun f g => ?_⟩, fun d y hy n hn =>
    (valueVanishes_iff_of_iso_biprod e).2 ⟨h₁.2 d y hy n hn, h₂.2 d y hy n hn⟩⟩
  refine (cancel_epi e.inv).1 (biprod.hom_ext' _ _ ?_ ?_)
  · exact (h₁.1 G hG G' hs).elim _ _
  · exact (h₂.1 G hG G' hs).elim _ _

/-- **It is not simple** if neither summand is zero. -/
theorem not_isSimplePerverse_of_iso_biprod (h₁ : IsPerverse X F₁)
    (hz₁ : ¬ IsZeroVertex (Prestack.QCoh X.deRham : SSet.{u + 1}) F₁)
    (hz₂ : ¬ IsZeroVertex (Prestack.QCoh X.deRham : SSet.{u + 1}) F₂) : ¬ IsSimplePerverse X F := by
  intro h
  let f : stableObj _ F₁ ⟶ stableObj _ F := biprod.inl ≫ e.inv
  have : IsIso f := (h.2 F₁ h₁ f fun w _ f' g hfg => (cancel_mono f).1 hfg).2 hz₁
  have : IsIso (biprod.inl : stableObj _ F₁ ⟶ stableObj _ F₁ ⊞ stableObj _ F₂) :=
    IsIso.of_isIso_comp_right _ e.inv
  exact hz₂ ((FurtherTheory.isZeroVertex_iff_isZero
    (SheafSuspensions.qcoh_stable_colimits X.deRham).1).2
      ((Biprod.isIso_inl_iff_isZero (stableObj _ F₁) _).1 this))

end LanglandsStatement

/-- **A direct sum of sheaves that an involutive loop negates** is negated by it. -/
theorem DerivedGeometry.Prestack.IsInvolutiveLoop.isNegatedBy_of_iso_biprod {k : Type u} [Field k]
    [CharZero k] {Y : Prestack k} {ε : (dgPoints Y : SSet.{u + 1}) _⦋1⦌} (hε : IsInvolutiveLoop ε)
    {F F₁ F₂ : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (e : stableObj (SheafSuspensions.qcoh_stable_colimits Y).1 F ≅ stableObj _ F₁ ⊞ stableObj _ F₂)
    (h₁ : IsNegatedBy Y F₁ ε) (h₂ : IsNegatedBy Y F₂ ε) : IsNegatedBy Y F ε := by
  have hM := StableSheaves.isStableCategory_underlying
    ((dgPoints.algebra Y).app _ ((dgPoints Y : SSet.{u + 1}).δ 1 ε))
  have := hM.quasicategory
  let _ := hoPreadditive hM
  rw [isNegatedBy_iff rfl hε.target hε.algebra] at h₁ h₂ ⊢
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := (SheafSuspensions.qcoh_stable_colimits Y).1) (hD := hM)
    (preservesSmallColimits_underlyingEvaluation Y ((dgPoints Y : SSet.{u + 1}).δ 1 ε))
  exact app_eq_neg_id_of_iso_biprod (StableHomotopy.map _ hM (underlyingEvaluation Y _)) e
    (loopAction rfl hε.target hε.algebra) h₁ h₂
