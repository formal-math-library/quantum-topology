/-
The Lagrangian subspace of the double of a world sheet.
-/
import Canon.DefectTQFT.FRS.GluingMap
import Canon.Lemmas.SingularCohomology.Chains

/-!
# The Lagrangian subspace of a double

The region between the two sheets of the double of a world sheet retracts to the sheet, so the
Lagrangian subspace of the double consists of the classes that come from the sheet.

## Main definitions

* `FurtherTheory.FRSGluing.sheetMap D`: the projection of the double to the sheet.

## Main results

* `FurtherTheory.FRSGluing.lagrangian_eq_range`.
* `FurtherTheory.FRSGluing.incl_eq_sheetPoint_self`: the points of the double are those of its two
  sheets.
-/

open AlgebraicTopology CategoryTheory MonoidalCategory Set
open DefectTQFT DefectTQFT.FRS

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A}

/-- The projection of the double to the sheet. -/
def sheetMap (D : Double X) : C(D.surface.surface.carrier, X.carrier) :=
  (ContinuousMap.fst).comp D.incl

/-- The region between the two sheets. -/
private abbrev Region (D : Double X) : Type :=
  {p : X.carrier × ℝ // p.2 ^ 2 ≤ D.height p.1}

/-- **The Lagrangian subspace of the double consists of the classes that come from the sheet.** -/
theorem lagrangian_eq_range (D : Double X) :
    D.surface.lagrangian = LinearMap.range (singularCohomologyB.map ℝ ℝ 1 (sheetMap D)) := by
  let i : C(D.surface.surface.carrier, Region D) := ⟨fun s => ⟨D.incl s,
    (show D.incl s ∈ {p : X.carrier × ℝ | p.2 ^ 2 = D.height p.1} from
      D.range_incl ▸ mem_range_self s).le⟩, D.incl.continuous.subtype_mk _⟩
  let r : C(Region D, X.carrier) := ⟨fun p => p.1.1, by fun_prop⟩
  let j : C(X.carrier, Region D) :=
    ⟨fun x => ⟨(x, 0), by simpa using D.isBoundaryDefining.nonneg x⟩, by fun_prop⟩
  have H : (j.comp r).Homotopic (ContinuousMap.id (Region D)) :=
    ⟨{  toFun := fun q : unitInterval × Region D => ⟨(q.2.1.1, q.1 * q.2.1.2), by
          refine le_trans ?_ q.2.2
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ q.1.2.1 q.1.2.2)⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun p => Subtype.ext (Prod.ext rfl (zero_mul _))
        map_one_left := fun p => Subtype.ext (Prod.ext rfl (one_mul _)) }⟩
  have e : sheetMap D = r.comp i := rfl
  refine D.lagrangian_eq.trans (le_antisymm ?_ ?_)
  · rintro _ ⟨c, rfl⟩
    refine ⟨singularCohomologyB.map ℝ ℝ 1 j c, ?_⟩
    rw [e, singularCohomologyB.map_comp, LinearMap.comp_apply]
    refine congrArg _ ?_
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 H, singularCohomologyB.map_id]
    rfl
  · rintro _ ⟨c, rfl⟩
    refine ⟨singularCohomologyB.map ℝ ℝ 1 r c, ?_⟩
    rw [e, singularCohomologyB.map_comp, LinearMap.comp_apply]

/-- The points of the double over a point of the sheet. -/
theorem incl_eq_sheetPoint_self (D : Double X) (s : D.surface.surface.carrier) {σ : ℝ}
    (hσ : 0 ≤ (D.incl s).2 * Real.sign σ) (h0 : σ = 0 → (D.incl s).2 = 0) :
    D.incl s = sheetPoint D (D.incl s).1 σ := by
  have h : (D.incl s).2 ^ 2 = D.height (D.incl s).1 :=
    show D.incl s ∈ {p : X.carrier × ℝ | p.2 ^ 2 = D.height p.1} from
      D.range_incl ▸ mem_range_self s
  refine Prod.ext rfl ?_
  show _ = Real.sign σ * √(D.height (D.incl s).1)
  rw [← h, Real.sqrt_sq_eq_abs]
  rcases lt_trichotomy σ 0 with hs | hs | hs
  · rw [Real.sign_of_neg hs] at hσ ⊢
    rw [abs_of_nonpos (by linarith)]
    ring
  · simp [h0 hs]
  · rw [Real.sign_of_pos hs] at hσ ⊢
    rw [abs_of_nonneg (by linarith)]
    ring

end FurtherTheory.FRSGluing
