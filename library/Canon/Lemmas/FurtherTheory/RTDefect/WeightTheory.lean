/-
The defect theory in which only the weight acts.
-/
import Canon.DefectTQFT.RTDefect.Theory
import Canon.Lemmas.DefectTQFT.RTDefect.EmptyModels
import Canon.Lemmas.LinearAlgebra.MaslovVanishing
import Canon.Lemmas.Bordism.Lagrangian

/-!
# A defect theory with a weight anomaly

Over defect data without labels all defect surfaces are empty, so weights simply add up under
composition and for every unit `ζ` of the field the cobordisms of weight `n` may act on a line by
`ζ ^ n`.  If `ζ ^ N = 1` only the weights modulo `N` count.

## Main definitions

* `FurtherTheory.RTDefect.weightTheory`: this theory.
-/

open CategoryTheory MonoidalCategory BordismB DefectTQFT DefectTQFT.RTDefect

noncomputable section

universe v u

namespace FurtherTheory.RTDefect

variable {D : DefectData.{u} 3} {k : Type v} [Field k]

/-- Over defect data without labels no defect surface has a point. -/
theorem isEmpty_carrier (hD : ∀ j, IsEmpty (D.Label j)) (S : DefectSurface D) :
    IsEmpty S.surface.carrier := by
  refine ⟨fun x => ?_⟩
  obtain ⟨s, hs, -⟩ := Set.mem_iUnion₂.1 (S.triangulation.toHomeomorph.symm x).2
  obtain ⟨y, -⟩ := Option.isSome_iff_exists.1 ((S.isRealisation.2.2.1 s).1 hs)
  exact (hD y.1).false y.2

/-- **The weight theory**: `ζ` to the weight, over defect data without labels. -/
def weightTheory (hD : ∀ j, IsEmpty (D.Label j)) {N : ℕ} (ζ : kˣ) (hζ : ζ ^ N = 1) :
    DefectTheory k D N where
  obj _ := 𝟙_ (ModuleCat.{v} k)
  map M := ((ζ ^ M.weight : kˣ) : k) • 𝟙 _
  μ _ := λ_ _
  ε _ := Iso.refl _
  map_comp {S T U} M M' X h := by
    obtain ⟨⟨j₁, j₂, -, β, -, hw⟩, -⟩ := h
    have := isEmpty_carrier hD T
    have := AlgebraicTopology.isEmpty_singularSimplex (X := T.surface.carrier) 1
    have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ T.surface.carrier ℝ 1) := by
      unfold AlgebraicTopology.singularCohomologyB
      infer_instance
    rw [LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem β
      (fun a _ b _ => by simp [Subsingleton.elim a 0])
      (fun x _ _ _ _ => by simp [Subsingleton.elim x 0]), sub_zero] at hw
    rw [hw, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, zpow_add,
      Units.val_mul]
  map_congr M M' h := by
    obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.2
    rw [← sub_add_cancel M'.weight M.weight, hc, zpow_add, zpow_mul, zpow_natCast, hζ, one_zpow,
      one_mul]
  map_id S I h := by rw [h.1, zpow_zero, Units.val_one, one_smul]
  μ_natural _ _ M M' X h := by
    rw [h.1, zpow_add, Units.val_mul, mul_smul]
    simp [MonoidalCategory.tensorHom_def]
    exact smul_comm _ _ _
  associativity _ _ _ _ A h := by
    rw [h.1, zpow_zero, Units.val_one, one_smul]
    monoidal
  left_unitality _ _ A h := by
    rw [h.1, zpow_zero, Units.val_one, one_smul]
    simp
  right_unitality _ _ A h := by
    rw [h.1, zpow_zero, Units.val_one, one_smul]
    simp [unitors_equal]
  braided _ _ B h := by
    rw [h.1, zpow_zero, Units.val_one, one_smul]
    simp [← unitors_equal]
  finite _ := Module.Finite.self k

end FurtherTheory.RTDefect

end
