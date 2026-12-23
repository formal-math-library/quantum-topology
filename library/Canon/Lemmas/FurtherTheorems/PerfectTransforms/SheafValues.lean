import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.MonoidalFunctorModule
import Canon.InfinityCat.SymmetricMonoidalFamily
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# The values of sheaves on a family of points

Let `q : E ⟶ S ⊗ N(Fin_*)` be a family of symmetric monoidal infinity-categories and `w : T ⟶ S`.
The coCartesian sections of `q` over `w`, read over `N(Δᵒᵖ)`, are a monoidal infinity-category.  Its
simplices have values at the points of `T`, which determine them, and an edge is coCartesian exactly
when its values are.

## Main definitions and results

* `FurtherTheorems.PerfectTransforms.sheaves`: the sheaves, with `sheafValues` and `restrictSheaves`.
* `FurtherTheorems.PerfectTransforms.exists_sheaves`, `sheaves_hom_ext`: maps into the sheaves.
* `FurtherTheorems.PerfectTransforms.isCoCartesianEdge_sheaves_iff`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FurtherTheorems.PerfectTransforms

variable {E S T T' Z : SSet.{u}} (q : E ⟶ S ⊗ NFin.{u}) (w : T ⟶ S)

/-- The monoidal infinity-category of coCartesian sections over `w`. -/
abbrev sheaves : SSet.{u} :=
  associativeMonoidalTotal (coCartesianSectionsProj q (w ▷ NFin.{u}))

/-- The map of the sheaves to `N(Δᵒᵖ)`. -/
abbrev sheavesProj : sheaves q w ⟶ NDelta.{u} 1 :=
  associativeMonoidal (coCartesianSectionsProj q (w ▷ NFin.{u}))

/-- The values of sheaves at the points of `T`. -/
def sheafValues : T ⊗ sheaves q w ⟶ E :=
  T ◁ pullback.fst _ _ ≫ familiesMap q (w ▷ NFin.{u})

/-- The values lie over the points. -/
theorem sheafValues_comp :
    sheafValues q w ≫ q = w ⊗ₘ (sheavesProj q w ≫ NDelta.cut.{u} 1) := by
  rw [sheafValues, Category.assoc, familiesMap_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
    pullback.condition, tensorHom_def']
  rfl

variable {q w}

/-- Families with coCartesian edges along `T` are the values of maps to the sheaves. -/
theorem exists_sheaves (φ : T ⊗ Z ⟶ E) (n : Z ⟶ NDelta.{u} 1)
    (hφ : φ ≫ q = w ⊗ₘ (n ≫ NDelta.cut.{u} 1))
    (hc : ∀ (e : T _⦋1⦌) (z : Z _⦋0⦌), IsCoCartesianEdge q (φ.app _ (e, Z.σ 0 z))) :
    ∃ h : Z ⟶ sheaves q w, T ◁ h ≫ sheafValues q w = φ ∧ h ≫ sheavesProj q w = n := by
  obtain ⟨h, h₁, h₂⟩ := exists_hom_coCartesianFamilies (q := q) (g := w ▷ NFin.{u}) φ
    (n ≫ NDelta.cut.{u} 1) (by rw [hφ, tensorHom_def']) hc
  refine ⟨pullback.lift h n h₂, ?_, pullback.lift_snd _ _ _⟩
  rw [sheafValues, ← MonoidalCategory.whiskerLeft_comp_assoc, pullback.lift_fst,
    ← uncurry_eq_familiesMap, h₁]

/-- Maps to the sheaves are determined by their values. -/
theorem sheaves_hom_ext {h h' : Z ⟶ sheaves q w}
    (hv : T ◁ h ≫ sheafValues q w = T ◁ h' ≫ sheafValues q w)
    (hn : h ≫ sheavesProj q w = h' ≫ sheavesProj q w) : h = h' := by
  refine pullback.hom_ext (coCartesianFamilies_hom_ext ?_ ?_) hn
  · rw [uncurry_eq_familiesMap, uncurry_eq_familiesMap, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]
    exact hv
  · rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ NDelta.cut.{u} 1) hn

/-- The values of a sheaf move along coCartesian edges. -/
theorem isCoCartesianEdge_sheafValues (e : T _⦋1⦌) (z : (sheaves q w) _⦋0⦌) :
    IsCoCartesianEdge q ((sheafValues q w).app _ (e, (sheaves q w).σ 0 z)) := by
  have h := isCoCartesianEdge_familiesMap (q := q) (g := w ▷ NFin.{u}) e
    ((pullback.fst (coCartesianSectionsProj q (w ▷ NFin.{u})) (NDelta.cut.{u} 1)).app _ z)
  rw [← σ_naturality_apply] at h
  exact h

section Restriction

variable (q w) (τ : T' ⟶ T)

/-- Sheaves have restrictions. -/
theorem exists_restrictSheaves : ∃ c : sheaves q w ⟶ sheaves q (τ ≫ w),
    T' ◁ c ≫ sheafValues q (τ ≫ w) = τ ▷ _ ≫ sheafValues q w ∧
      c ≫ sheavesProj q (τ ≫ w) = sheavesProj q w :=
  exists_sheaves _ _ (by rw [Category.assoc, sheafValues_comp, whiskerRight_comp_tensorHom])
    fun e z => isCoCartesianEdge_sheafValues (τ.app _ e) z

/-- **Restriction of sheaves** along a map of families of points. -/
def restrictSheaves : sheaves q w ⟶ sheaves q (τ ≫ w) :=
  (exists_restrictSheaves q w τ).choose

/-- The values of the restriction. -/
theorem whiskerLeft_restrictSheaves_sheafValues :
    T' ◁ restrictSheaves q w τ ≫ sheafValues q (τ ≫ w) = τ ▷ _ ≫ sheafValues q w :=
  (exists_restrictSheaves q w τ).choose_spec.1

/-- Restriction is a map over `N(Δᵒᵖ)`. -/
theorem restrictSheaves_proj :
    restrictSheaves q w τ ≫ sheavesProj q (τ ≫ w) = sheavesProj q w :=
  (exists_restrictSheaves q w τ).choose_spec.2

end Restriction

variable [Quasicategory (S ⊗ NFin.{u})]

/-- Sheaves are a coCartesian fibration over `N(Δᵒᵖ)`. -/
theorem isCoCartesianFibration_sheavesProj (hq : IsCoCartesianFibration q) :
    IsCoCartesianFibration (sheavesProj q w) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  exact hq.isCoCartesianFibration_familiesProj.of_isPullback (IsPullback.of_hasPullback _ _)

/-- **An edge of sheaves is coCartesian exactly when its values are.** -/
theorem isCoCartesianEdge_sheaves_iff (hq : IsCoCartesianFibration q) (e : (sheaves q w) _⦋1⦌) :
    IsCoCartesianEdge (sheavesProj q w) e ↔
      ∀ t : T _⦋0⦌, IsCoCartesianEdge q ((sheafValues q w).app _ (T.σ 0 t, e)) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  refine Iff.trans (Straightening.isCoCartesianEdge_app_iff_of_isPullback
    hq.isCoCartesianFibration_familiesProj (IsPullback.of_hasPullback _ _) e).symm ?_
  exact hq.isCoCartesianEdge_familiesProj_iff _

/-- Restriction of sheaves is monoidal. -/
theorem isMonoidalFunctor_restrictSheaves (hq : IsCoCartesianFibration q) (τ : T' ⟶ T) :
    IsMonoidalFunctor (sheavesProj q w) (sheavesProj q (τ ≫ w)) (restrictSheaves q w τ) := by
  refine ⟨restrictSheaves_proj q w τ, fun e he =>
    (isCoCartesianEdge_sheaves_iff hq _).2 fun t => ?_⟩
  have h := congrArg (fun φ => φ.app (op ⦋1⦌) (T'.σ 0 t, e))
    (whiskerLeft_restrictSheaves_sheafValues q w τ)
  have hσ := σ_naturality_apply τ 0 t
  exact (congrArg (IsCoCartesianEdge q) (h.trans (congrArg (fun x => (sheafValues q w).app (op ⦋1⦌)
    (x, e)) hσ))).mpr ((isCoCartesianEdge_sheaves_iff hq e).1 he _)

end FurtherTheorems.PerfectTransforms

end
