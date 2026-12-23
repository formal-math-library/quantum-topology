/-
Combinations of dotted surfaces among sl2 foams.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.BarNatanFoamZero
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.DotIndependence

/-!
# Combinations of dotted surfaces

The dotted surfaces in the regions and at the uprights of a ladder obey the relations of Bar-Natan's
category and no others.

* `FurtherTheory.BarNatan.sum_foam_mem`: relations of Bar-Natan's category hold for the dotted
  surfaces among foams.
* `FurtherTheory.BarNatan.sum_foam_mem_iff`: in regions and at uprights no other relations hold.
* `FurtherTheory.BarNatan.foam_addHandle_id_sub_mem`: a handle on a sheet is twice the elementary
  dot.
-/

open BarNatan CategoryTheory PresentedBicategory FoamCat.Sl2 FurtherTheory.FreeFoam

noncomputable section

namespace FurtherTheory.BarNatan

variable {m : ℕ} (p : Place m) (c : p.Surface →₀ ℤ)

/-- A combination of surfaces in Bar-Natan's category. -/
theorem sum_homMk_eq : (c.sum fun C n => n • Cob3Dotl.homMk ℤ C) =
    (c.sum fun C n => n * (coords p C).1) • 𝟙 (Cob3Dotl.of ℤ p.curve) +
      (c.sum fun C n => n * (coords p C).2) • Cob3Dotl.homMk ℤ p.shape.2.2 := by
  simp only [Finsupp.sum, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  conv_lhs => rw [homMk_eq_coords p C]
  module

/-- A combination of surfaces vanishes exactly when that of their values does. -/
theorem sum_foam_mem_iff_coords :
    (c.sum fun C n => n • p.foam C) ∈ surfaceIdeal p.1.reg p.1.dom p.1.cod ↔
      (c.sum fun C n => n * (coords p C).1) • 1 +
        (c.sum fun C n => n * (coords p C).2) • FreeAlgebra.ι ℤ ([], p.1, []) ∈
      zeroIdeal p.1.reg p.1.dom p.1.cod := by
  have h : (c.sum fun C n => n • p.foam C) - ladderFoam ((c.sum fun C n => n * (coords p C).1) • 1 +
      (c.sum fun C n => n * (coords p C).2) • FreeAlgebra.ι ℤ ([], p.1, [])) ∈
      surfaceIdeal p.1.reg p.1.dom p.1.cod := by
    convert Submodule.sum_mem _ fun C (_ : C ∈ c.support) =>
      Submodule.smul_mem _ (c C) (foam_sub_value_mem p C) using 1
    simp only [Finsupp.sum, Finset.sum_smul, ← Finset.sum_add_distrib, map_sum,
      ← Finset.sum_sub_distrib, value]
    refine Finset.sum_congr rfl fun C _ => ?_
    simp only [map_add, map_zsmul]
    module
  rw [← ladderFoam_mem_surfaceIdeal_iff]
  exact ⟨fun h' => by simpa using sub_mem h' h, fun h' => by simpa using add_mem h' h⟩

/-- **Relations of surfaces in Bar-Natan's category hold at every place.** -/
theorem sum_foam_mem (h : (c.sum fun C n => n • Cob3Dotl.homMk ℤ C) = 0) :
    (c.sum fun C n => n • p.foam C) ∈ surfaceIdeal p.1.reg p.1.dom p.1.cod := by
  rw [sum_homMk_eq] at h
  obtain ⟨h₁, h₂⟩ := eq_zero_of_homMk_eq_zero (shape_cases p) h
  rw [sum_foam_mem_iff_coords, h₁, zero_smul, zero_add]
  rcases (place_cases p).2 with ⟨-, h⟩ | h
  · exact Submodule.smul_mem _ _ h
  · rw [h₂ h, zero_smul]
    exact zero_mem _

/-- **In regions and at uprights the dotted surfaces obey exactly the relations of Bar-Natan's
category.** -/
theorem sum_foam_mem_iff (hp : p.1.dom = []) :
    (c.sum fun C n => n • p.foam C) ∈ surfaceIdeal p.1.reg p.1.dom p.1.cod ↔
      (c.sum fun C n => n • Cob3Dotl.homMk ℤ C) = 0 := by
  refine ⟨fun h => ?_, sum_foam_mem p c⟩
  rw [sum_foam_mem_iff_coords, ← foamCell_gen] at h
  rw [sum_homMk_eq]
  obtain ⟨⟨⟨ℓ, lo, hi, g⟩, hg⟩, hp'⟩ := p
  cases g
  case param =>
    have h' := (Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ param_mem_zeroIdeal)).1 h
    rw [eq_zero_of_smul_one_mem_zeroIdeal h', zero_smul, zero_add]
    exact smul_eq_zero_of_right _ (Cob3Dotl.homMk_eq_zero_of_two_le_closed ℤ _ (0, 3)
      (Multiset.mem_cons_self (0, 3) 0) (by decide))
  case dot j =>
    obtain ⟨h₁, h₂⟩ := eq_zero_of_dot_mem_zeroIdeal hg.2.2 h
    rw [h₁, h₂, zero_smul, zero_smul, add_zero]
  all_goals simp [Gen.dom, Gen.cod] at hp hp'

/-- The sheet at a place with one dot is the surface that stands for the elementary dot. -/
theorem addDots_id (y : Port p.curve p.curve) :
    (DottedCobordism.id p.curve).addDots y 1 = p.shape.2.2 := by
  have h (s : Σ (k : ℕ) (O : Smoothing k), DottedCobordism O O)
      (hs : s = threeDottedSphere ∨ s = dottedSheet) (y : Port s.2.1 s.2.1) :
      (DottedCobordism.id s.2.1).addDots y 1 = s.2.2 := by
    rcases hs with rfl | rfl <;> revert y <;> decide
  exact h p.shape (shape_cases p) y

/-- **A handle** on the sheet at a place is twice the elementary dot. -/
theorem foam_addHandle_id_sub_mem (y : Port p.curve p.curve) :
    p.foam ((DottedCobordism.id p.curve).addHandle y) -
      2 • ladderFoam (FreeAlgebra.ι ℤ ([], p.1, [])) ∈ surfaceIdeal p.1.reg p.1.dom p.1.cod := by
  have h := (Submodule.Quotient.eq _).1 ((dottedFunction_foam p).addHandle (.id _) y)
  rw [addDots_id] at h
  simpa [smul_sub] using add_mem h (nsmul_mem (foam_shape_sub_mem p) 2)

end FurtherTheory.BarNatan

end
