/-
A saddle in a column is half of a tube.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SaddleTube
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.TubesExist

/-!
# Half of a tube

In a column over a plane a saddle may join the curve in the plane with the link over it.  Its map,
followed by some other map, is that of the tube in the column, up to sign.

## Main definition

* `FurtherProofs.SingularCube.IsSaddleBand`: a saddle in a column.

## Main result

* `FurtherProofs.SingularCube.PlaneTubes.exists_apply_eq_tube`
-/

open Set Filter Function Metric
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

/-- The saddle in the chart `β` lies in the plane of the band of the column `l`. -/
def IsSaddleBand {Y : Type*} (β : EuclideanSpace ℝ (Fin 3) → Y) (l : ℂ × ℝ → Y) : Prop :=
  ∃ e, IsSaddlePlane e ∧ ∀ p, ∃ r, columnBand l p = β !₂[r, (e p.1).1, (e p.1).2] ∧
    (r = chartHeight (e p.1) ↔ p.2 = 0)

/-- **The saddle in a column is half of the tube** there: the other half is the way back. -/
theorem PlaneTubes.exists_apply_eq_tube {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y] {U L₀ K L : Set Y} {T : LinkGroups U L₀}
    {κ : ℂ × ℝ → Y} {part : ∀ L, ZMod 4 → AddSubgroup (T.Group L)} {X : Type*} {V S : X → Set ℂ}
    (𝒯 : PlaneTubes T part K κ V S) {o f : ℂ → ℝ} (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0)
    (hf : IsPicture o f) {x : X} (hx : f ⁻¹' {0} ∩ V x = S x) {β : EuclideanSpace ℝ (Fin 3) → Y}
    (hβ : Injective β) (h : IsSaddleBand β (𝒯.column x)) {D : Set (ℝ × Y)} {a b : ℝ}
    (ha : a < 1 / 8) (hb : 7 / 8 < b) {m : T.Group (planeLink κ K (f ⁻¹' {0})) →+ T.Group L}
    (hm : T.IsMap D a b (planeLink κ K (f ⁻¹' {0})) L m)
    (hD : ∀ t, ∀ y ∉ β '' closedBall 0 1, (t, y) ∈ D ↔ y ∈ L)
    (hD' : ∀ t q, ‖q‖ ≤ 1 → ((t, β q) ∈ D ↔ turnEquation 1 (t, q) = 0)) :
    ∃ m', T.IsGrowth (columnBand (𝒯.column x)) L (planeLink κ K (f ⁻¹' {0})) m' ∧
      ∃ s : ℤˣ, ∀ y, m' (m y) = s • 𝒯.tube x _ y := by
  obtain ⟨e, he, h⟩ := h
  have hc := 𝒯.isColumn x
  have hDa (y) : (a, y) ∈ D ↔ y ∈ planeLink κ K (f ⁻¹' {0}) :=
    (T.isSurface hm).eventually_left.self_of_nhds y
  have hoff {y} (hy : y ∉ β '' closedBall 0 1) (t) : (t, y) ∈ D ↔ (a, y) ∈ D :=
    (hD t y hy).trans (hD a y hy).symm
  obtain ⟨θ, hθ, s, hs⟩ := (𝒯.isTubeAction x).exists_isMap (𝒯.isLink_planeLink ho hf)
    fun _ hy => 𝒯.mem_planeLink_iff_of_mem_place hx hy
  have hmem (p) := hc.columnBand_mem_iff 𝒯.isChartOff hx (p := p)
  have hband (t) (p : ℂ × ℝ) : (t, columnBand (𝒯.column x) p) ∈ D ↔
      chartLevel (saddleTime t) (e p.1) = 0 ∧ p.2 = 0 := by
    obtain ⟨r, hr, hrp⟩ := h p
    have h1 := turnEquation_one_eq_zero_iff t !₂[r, (e p.1).1, (e p.1).2]
    rw [← hrp, and_comm, hr]
    refine Iff.trans ?_ h1
    rcases le_or_gt ‖!₂[r, (e p.1).1, (e p.1).2]‖ 1 with hq | hq
    · exact hD' t _ hq
    · rw [hoff (fun h2 => (mem_closedBall_zero_iff.1 (hβ.mem_set_image.1 h2)).not_gt hq), hDa, ← hr,
        hmem, ← he.chartLevel_eq_zero_iff, ← hrp, turnEquation_eq_zero_iff_of_one_le 1 t hq.le,
        ← turnEquation_eq_zero_iff_of_one_le 1 0 hq.le,
        turnEquation_one_eq_zero_iff, saddleTime_of_le (by norm_num), and_comm]
      rfl
  have hstill (t) (y) (hy : y ∉ range (columnBand (𝒯.column x))) :
      (t, y) ∈ D ↔ y ∈ planeLink κ K (f ⁻¹' {0}) := by
    rw [← hDa]
    by_cases h1 : y ∈ β '' closedBall 0 1
    · obtain ⟨q, hq, rfl⟩ := h1
      have hq := mem_closedBall_zero_iff.1 hq
      rw [hD' t q hq, hD' a q hq, turnEquation_one_eq_zero_iff, turnEquation_one_eq_zero_iff]
      refine and_congr_right fun h2 => ?_
      rcases le_or_gt (3 * (q 1 ^ 2 + q 2 ^ 2)) (7 / 4) with h3 | h3
      · obtain ⟨z, hz⟩ := he.mem_range (p := (q 1, q 2)) h3
        obtain ⟨r, hr, hrp⟩ := h (z, 0)
        refine (hy ⟨(z, 0), hr.trans (congrArg β ?_)⟩).elim
        ext k
        fin_cases k
        · exact (hrp.2 rfl).trans ((congrArg chartHeight hz).trans h2.symm)
        · exact congrArg Prod.fst hz
        · exact congrArg Prod.snd hz
      · rw [chartLevel, chartLevel, bend_of_le (by linarith), mul_zero, mul_zero]
    · exact hoff h1 t
  obtain ⟨m', hm₁, s', hm'⟩ := T.exists_apply_eq_tube he
    (hc.isBand 𝒯.isChartOff hx).toIsChartOff hmem ha hb hm (fun t _ => hband t)
    (fun t _ => hstill t) hθ
  exact ⟨m', hm₁, s' * s, fun y => by
    rw [hm', hs, smul_smul, mul_assoc, Int.units_mul_self, mul_one]⟩

end FurtherProofs.SingularCube
