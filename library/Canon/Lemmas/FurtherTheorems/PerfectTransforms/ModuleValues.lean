import Canon.Lemmas.FurtherTheory.ModuleAlong.ModuleMap
import Canon.Lemmas.InfinityCat.RelativeAdjoint.EndsUnion
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.SheafValues

/-!
# The values of modules of sheaves

Sheaves on `w : T ⟶ S` are tensored over every monoidal infinity-category `A` that maps to them.
An object of this module category is a family of sheaves with a coCartesian edge to the family that
leaves out its last entry, so its simplices have values at the points of `T` and the edges of
`Δ[1]`, which determine them.

## Main definitions and results

* `FurtherTheorems.PerfectTransforms.moduleValues`
* `FurtherTheorems.PerfectTransforms.exists_module`, `module_hom_ext`: maps into the module category.
* `FurtherTheorems.PerfectTransforms.isCoCartesianEdge_module_iff`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open MonoidalClosed (curry uncurry)

noncomputable section

namespace FurtherTheorems.PerfectTransforms

variable {A E S T Z : SSet.{u}} {q : E ⟶ S ⊗ NFin.{u}} {w : T ⟶ S}

/-- The edge of a cylinder at an object. -/
theorem yonedaEquiv_lift_const {X : SSet.{u}} (f : Δ[1] ⊗ Z ⟶ X) (z : Z _⦋0⦌) :
    SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const z) ≫ f) =
      f.app _ (SSet.yonedaEquiv (𝟙 Δ[1]), Z.σ 0 z) :=
  congrArg (f.app _) (Prod.ext rfl (const_app_one (A := Δ[1]) z (SSet.yonedaEquiv (𝟙 Δ[1]))))

section

variable (F : A ⟶ sheaves q w)

/-- The values of the objects of the module category. -/
def moduleValues : T ⊗ (Δ[1] ⊗ leftModuleOfFunctor (sheavesProj q w) F) ⟶ E :=
  T ◁ uncurry (leftModuleOfFunctor.arrow (sheavesProj q w) F) ≫ sheafValues q w

/-- The shape of the families over a map to `N(Δᵒᵖ)`: the last entry is there at the start of
`Δ[1]` only. -/
abbrev markedShape (n : Z ⟶ NDelta.{u} 1) : Δ[1] ⊗ Z ⟶ NFin.{u} :=
  uncurry (n ≫ NDelta.markedArrow) ≫ NDelta.cut.{u} 1

/-- The marked edge lies over the marked shape. -/
theorem arrow_map : leftModuleOfFunctor.arrow (sheavesProj q w) F ≫
    (ihom (Δ[1] : SSet.{u})).map (sheavesProj q w) =
      leftModuleOfFunctor.toAlgebra (sheavesProj q w) F ≫ F ≫ sheavesProj q w ≫
        NDelta.markedArrow := by
  rw [leftModuleOfFunctor.arrow, Category.assoc, selfTensored.ι_map, selfTensored.toBase,
    Category.assoc, ← pullback.condition_assoc]
  rfl

/-- The marked edge ends at the acting sheaf. -/
theorem arrow_end : leftModuleOfFunctor.arrow (sheavesProj q w) F ≫ arrowEnd _ 1 =
    leftModuleOfFunctor.toAlgebra (sheavesProj q w) F ≫ F :=
  (Category.assoc _ _ _).trans pullback.condition.symm

/-- The values lie over the points, in the marked shape. -/
theorem moduleValues_comp : moduleValues F ≫ q = w ⊗ₘ
    markedShape (leftModuleOfFunctor.toAlgebra (sheavesProj q w) F ≫ F ≫ sheavesProj q w) := by
  rw [moduleValues, Category.assoc, sheafValues_comp, whiskerLeft_comp_tensorHom, ← Category.assoc,
    ← MonoidalClosed.uncurry_natural_right, arrow_map]
  simp only [markedShape, Category.assoc]

/-- At the end of `Δ[1]` the values are those of the acting sheaf. -/
theorem whiskerLeft_endIncl_moduleValues : T ◁ endIncl 1 _ ≫ moduleValues F =
    T ◁ (leftModuleOfFunctor.toAlgebra (sheavesProj q w) F ≫ F) ≫ sheafValues q w := by
  rw [moduleValues, ← MonoidalCategory.whiskerLeft_comp_assoc, InfinityCat.lift_const_uncurry,
    arrow_end]

/-- At the start of `Δ[1]` the values are those of the marked sheaf. -/
theorem whiskerLeft_endIncl_zero_moduleValues : T ◁ endIncl 0 _ ≫ moduleValues F =
    T ◁ leftModuleOfFunctor.source (sheavesProj q w) F ≫ sheafValues q w := by
  rw [moduleValues, ← MonoidalCategory.whiskerLeft_comp_assoc, InfinityCat.lift_const_uncurry]
  rfl

/-- The values move along coCartesian edges. -/
theorem isCoCartesianEdge_moduleValues (e : T _⦋1⦌)
    (z : (Δ[1] ⊗ leftModuleOfFunctor (sheavesProj q w) F : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge q ((moduleValues F).app _ (e,
      (Δ[1] ⊗ leftModuleOfFunctor (sheavesProj q w) F : SSet.{u}).σ 0 z)) := by
  have h := isCoCartesianEdge_sheafValues (q := q) (w := w) e
    ((uncurry (leftModuleOfFunctor.arrow (sheavesProj q w) F)).app _ z)
  rw [← σ_naturality_apply] at h
  exact h

end

variable {F : A ⟶ sheaves q w}

/-- Maps into the module category are determined by their values. -/
theorem module_hom_ext {h h' : Z ⟶ leftModuleOfFunctor (sheavesProj q w) F}
    (ha : h ≫ leftModuleOfFunctor.toAlgebra (sheavesProj q w) F =
      h' ≫ leftModuleOfFunctor.toAlgebra (sheavesProj q w) F)
    (hv : T ◁ Δ[1] ◁ h ≫ moduleValues F = T ◁ Δ[1] ◁ h' ≫ moduleValues F) : h = h' := by
  refine FurtherTheory.moduleMap_ext ha (MonoidalClosed.uncurry_injective (sheaves_hom_ext ?_ ?_))
  · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc]
    exact hv
  · rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right,
      Category.assoc, Category.assoc, arrow_map, reassoc_of% ha]

variable [Quasicategory (S ⊗ NFin.{u})]

/-- The edges of `Δ[1]` give coCartesian values. -/
theorem isCoCartesianEdge_moduleValues_edge (hq : IsCoCartesianFibration q) (t : T _⦋0⦌)
    (z : (leftModuleOfFunctor (sheavesProj q w) F) _⦋0⦌) :
    IsCoCartesianEdge q ((moduleValues F).app _ (T.σ 0 t, SSet.yonedaEquiv (𝟙 Δ[1]),
      (leftModuleOfFunctor (sheavesProj q w) F).σ 0 z)) := by
  have h := selfTensored.isCoCartesianEdge_vertex
    ((pullback.snd F (selfTensored.toOperad (sheavesProj q w))).app _ z)
  change IsCoCartesianEdge _
    (ihomEdge ((leftModuleOfFunctor.arrow (sheavesProj q w) F).app _ z)) at h
  rw [ihomEdge_app, yonedaEquiv_lift_const] at h
  exact (isCoCartesianEdge_sheaves_iff hq _).1 h t

/-- **An edge of modules is coCartesian exactly when its image in `A` and its values at the start of
`Δ[1]` are.** -/
theorem isCoCartesianEdge_module_iff {p : A ⟶ NDelta.{u} 1} (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) (hF : IsMonoidalFunctor p (sheavesProj q w) F)
    (e : (leftModuleOfFunctor (sheavesProj q w) F) _⦋1⦌) :
    IsCoCartesianEdge (leftModuleOfFunctor.toAlgebra (sheavesProj q w) F ≫ p) e ↔
      IsCoCartesianEdge p ((leftModuleOfFunctor.toAlgebra (sheavesProj q w) F).app _ e) ∧
        ∀ t : T _⦋0⦌, IsCoCartesianEdge q ((moduleValues F).app _
          (T.σ 0 t, (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), e)) := by
  rw [hF.isCoCartesianEdge_module_iff hp (isCoCartesianFibration_sheavesProj hq),
    isCoCartesianEdge_sheaves_iff hq]
  refine and_congr_right fun _ => forall_congr' fun t => ?_
  have h := congrArg (fun φ : T ⊗ leftModuleOfFunctor (sheavesProj q w) F ⟶ E =>
    IsCoCartesianEdge q (φ.app (op ⦋1⦌) (T.σ 0 t, e))) (whiskerLeft_endIncl_zero_moduleValues F)
  exact Iff.of_eq h.symm

/-- **Maps into the module category are given by their values.** -/
theorem exists_module (hq : IsCoCartesianFibration q) (Φ : T ⊗ (Δ[1] ⊗ Z) ⟶ E) (a : Z ⟶ A)
    (hΦ : Φ ≫ q = w ⊗ₘ markedShape (a ≫ F ≫ sheavesProj q w))
    (h₁ : T ◁ endIncl 1 Z ≫ Φ = T ◁ (a ≫ F) ≫ sheafValues q w)
    (hT : ∀ (e : T _⦋1⦌) (z : (Δ[1] ⊗ Z : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge q (Φ.app _ (e, (Δ[1] ⊗ Z : SSet.{u}).σ 0 z)))
    (hΔ : ∀ (t : T _⦋0⦌) (z : Z _⦋0⦌),
      IsCoCartesianEdge q (Φ.app _ (T.σ 0 t, SSet.yonedaEquiv (𝟙 Δ[1]), Z.σ 0 z))) :
    ∃ h : Z ⟶ leftModuleOfFunctor (sheavesProj q w) F,
      h ≫ leftModuleOfFunctor.toAlgebra (sheavesProj q w) F = a ∧
        T ◁ Δ[1] ◁ h ≫ moduleValues F = Φ := by
  obtain ⟨k, hk, hkp⟩ := exists_sheaves Φ (uncurry ((a ≫ F ≫ sheavesProj q w) ≫
    NDelta.markedArrow)) hΦ hT
  have hend : endIncl 1 Z ≫ k = a ≫ F := by
    refine sheaves_hom_ext ?_ ?_
    · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hk, h₁]
    · rw [Category.assoc, hkp, InfinityCat.lift_const_uncurry, Category.assoc,
        NDelta.markedArrow_arrowEnd_one, Category.comp_id, Category.assoc]
  have hcurry : curry k ≫ arrowEnd _ 1 = a ≫ F := (curry_arrowEnd k 1).trans hend
  have hr : Subcomplex.range (curry k) ≤ selfTensored (sheavesProj q w) := by
    refine selfTensored.range_le _ ?_ fun z => ?_
    · rw [← MonoidalClosed.curry_natural_right, hkp, MonoidalClosed.curry_uncurry,
        reassoc_of% hcurry]
    · rw [ihomEdge_app, MonoidalClosed.uncurry_curry, yonedaEquiv_lift_const,
        isCoCartesianEdge_sheaves_iff hq]
      intro t
      have h := hΔ t z
      rw [← hk] at h
      exact h
  refine ⟨pullback.lift a (Subcomplex.lift (curry k) hr) ?_, pullback.lift_fst _ _ _, ?_⟩
  · rw [selfTensored.toOperad, Subcomplex.lift_ι_assoc, hcurry]
  · rw [moduleValues, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalClosed.uncurry_natural_left, leftModuleOfFunctor.arrow, pullback.lift_snd_assoc,
      Subcomplex.lift_ι, MonoidalClosed.uncurry_curry, hk]

end FurtherTheorems.PerfectTransforms

end
