/-
Pairs without zeros are homotopic to a constant inside a given open set, off finitely many points.
-/
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.HomotopyOne

/-!
# Homotopies to a constant inside an open set

A map without zeros to `ℝ × ℝ³` of a compact three-manifold with boundary that is `(1, 0)` outside
a compact subset of an open set `U` of interior points is homotopic to `(1, 0)` through maps that
are `(1, 0)` outside `U` and whose zeros lie in a finite subset of `U`: a smooth map near it meets
some line through the origin in finitely many points only, by Sard's theorem.  This is the form of
`Sutured.exists_homotopy_one_off_finite` with the support in a given open set.

## Main results

* `FarFloer.Sutured.exists_finite_line_inter`: the line.
* `FarFloer.Sutured.exists_homotopy_one_within`: the homotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarFloer.Sutured

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]

/-- **A line met finitely often.**  A smooth map to `ℝ × ℝ³` without zeros on a compact set of
interior points meets some line `ℝ (1, c)` at only finitely many points of the set. -/
theorem exists_finite_line_inter {P : M → ℝ × E3} (hP : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ × E3) ∞ P)
    {C : Set M} (hC : IsCompact C) (hCi : C ⊆ (𝓡∂ 3).interior M) (hP0 : ∀ x ∈ C, P x ≠ 0) :
    ∃ c : E3, {x ∈ C | (P x).2 = (P x).1 • c}.Finite := by
  set φ := fun x : M => extChartAt (𝓡∂ 3) x
  set q : M → E3 := fun x => (P x).1⁻¹ • (P x).2
  set T : M → Set E3 := fun a => (φ a).target ∩ interior (range (𝓡∂ 3))
  set crit : M → Set E3 := fun a => {y ∈ T a | (P ((φ a).symm y)).1 ≠ 0 ∧
    (fderiv ℝ (q ∘ (φ a).symm) y).det = 0}
  have hd : ∀ a, ∀ y ∈ T a, (P ((φ a).symm y)).1 ≠ 0 →
      ContDiffAt ℝ 1 (q ∘ (φ a).symm) y := fun a y hy hne =>
    let h := _root_.Sutured.contDiffAt_comp_extChartAt_symm hP hy
    (h.fst.inv hne).smul h.snd
  have hnull : ∀ a, volume ((q ∘ (φ a).symm) '' crit a) = 0 := fun a =>
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (fun y hy =>
      ((hd a y hy.1 hy.2.1).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
      fun y hy => hy.2.2
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun x : M => (φ x).source)
    (fun x => isOpen_extChartAt_source x) fun x _ => mem_iUnion.2 ⟨x, mem_extChartAt_source x⟩
  obtain ⟨c, hc⟩ := Filter.nonempty_of_mem ((compl_mem_ae_iff (μ := volume)).2
    ((measure_biUnion_null_iff s.countable_toSet).2 fun a _ => hnull a))
  refine ⟨c, ?_⟩
  set F : Set M := {x ∈ C | (P x).2 = (P x).1 • c}
  have hval : ∀ x ∈ F, (P x).1 ≠ 0 ∧ q x = c := fun x ⟨hxC, hx⟩ => by
    have hne : (P x).1 ≠ 0 := fun h0 => hP0 x hxC (Prod.ext h0 (by simpa [h0] using hx))
    exact ⟨hne, by simp [q, hx, hne]⟩
  have hFc : IsClosed F := hC.isClosed.inter
    (isClosed_eq hP.continuous.snd (hP.continuous.fst.smul continuous_const))
  refine hFc.isCompact.finite ⟨discreteTopology_subtype_iff.2 fun x hx => ?_⟩
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hs hx.1)
  have hxT : φ a x ∈ T a := by
    refine ⟨(φ a).map_source hxa, interior_mono (extChartAt_target_subset_range a) ?_⟩
    exact (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ a) (by rwa [extChartAt_source] at hxa)).1 (hCi hx.1)
  have hinv : (φ a).symm (φ a x) = x := (φ a).left_inv hxa
  have hne : (P ((φ a).symm (φ a x))).1 ≠ 0 := by rw [hinv]; exact (hval x hx).1
  have hdet : (fderiv ℝ (q ∘ (φ a).symm) (φ a x)).det ≠ 0 := fun h0 =>
    hc <| mem_iUnion₂.2 ⟨a, ha, φ a x, ⟨hxT, hne, h0⟩, by
      rw [Function.comp_apply, hinv]
      exact (hval x hx).2⟩
  have hstrict : HasStrictFDerivAt (q ∘ (φ a).symm)
      ((fderiv ℝ (q ∘ (φ a).symm) (φ a x)).toContinuousLinearEquivOfDetNeZero hdet : E3 →L[ℝ] E3)
      (φ a x) := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hd a _ hxT hne).hasStrictFDerivAt one_ne_zero
  have hev : ∀ᶠ y in 𝓝 x, y ∈ F → y = x := by
    filter_upwards [(isOpen_extChartAt_source a).mem_nhds hxa,
      (continuousAt_extChartAt' hxa).eventually hstrict.eventually_left_inverse] with y hys hy hyF
    have hy' := hy
    rw [Function.comp_apply, (φ a).left_inv hys, (hval y hyF).2] at hy'
    have hx' := hstrict.eventually_left_inverse.self_of_nhds
    rw [Function.comp_apply, hinv, (hval x hx).2] at hx'
    exact (φ a).injOn hys hxa (hy'.symm.trans hx')
  rw [inf_principal_eq_bot, mem_nhdsWithin_iff_eventually]
  exact hev.mono fun y hy hyx hyF => hyx (hy hyF)

/-- **Homotopy to a constant inside an open set.**  A map without zeros to `ℝ × ℝ³` that is
`(1, 0)` outside a compact subset of an open set of interior points is homotopic to `(1, 0)`
through maps that are `(1, 0)` outside the open set and have their zeros in a finite subset
of it. -/
theorem exists_homotopy_one_within {G : M → ℝ × E3} (hG : Continuous G) (hG0 : ∀ x, G x ≠ 0)
    {C U : Set M} (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hUi : U ⊆ (𝓡∂ 3).interior M) (hG1 : ∀ x ∉ C, G x = (1, 0)) :
    ∃ (F : Set M) (H : ℝ → M → ℝ × E3), F.Finite ∧ F ⊆ U ∧
      Continuous (fun p : ℝ × M => H p.1 p.2) ∧ (∀ x, H 0 x = G x ∧ H 1 x = (1, 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ F, H t x ≠ 0) ∧ ∀ t, ∀ x ∉ U, H t x = (1, 0) := by
  obtain ⟨P₀, hP₀, hsupp⟩ :=
    (hG.sub (continuous_const (y := ((1 : ℝ), (0 : E3))))).exists_contMDiff_approx (𝓡∂ 3) ⊤
    hG.norm fun x => norm_pos_iff.2 (hG0 x)
  set P : M → ℝ × E3 := fun x => P₀ x + (1, 0) with hPdef
  have hPC : ∀ x ∉ C, P x = (1, 0) := fun x hx => by
    have h0 : P₀ x = 0 := of_not_not fun hne => hsupp hne (by simp [hG1 x hx])
    simp [hPdef, h0]
  have hPd : ∀ x, ‖G x - P x‖ < ‖G x‖ := fun x => by
    have h := hP₀ x
    rw [dist_comm, dist_eq_norm] at h
    have e : G x - P x = (G x - ((1 : ℝ), (0 : E3))) - P₀ x := by
      show G x - (P₀ x + (1, 0)) = _
      abel
    rw [e]
    exact h
  have hP : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ × E3) ∞ P := P₀.contMDiff.add contMDiff_const
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (1 - t) • G x + t • P x ≠ 0 := fun t ht x h => by
    have h1 : G x = t • (G x - P x) := by
      rw [smul_sub, eq_sub_iff_add_eq, ← sub_eq_zero]
      exact Eq.trans (by module) h
    refine (hPd x).not_ge ?_
    conv_lhs => rw [h1, norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  obtain ⟨c, hF⟩ := exists_finite_line_inter hP hC (hCU.trans hUi) fun x _ => by
    simpa using hseg 1 (by simp) x
  obtain ⟨χ, hχ1, hχ0, -, -⟩ := exists_continuous_one_zero_of_isCompact hC hU.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hCU)
  -- the three stages: to the smooth map, to the line, to the constant
  let a : ℕ → ℝ → ℝ := fun k t => max 0 (min 1 (3 * t - k))
  have ha : ∀ k, Continuous (a k) := fun k => by fun_prop
  let H : ℝ → M → ℝ × E3 := fun t x => (1 - a 0 t) • G x + (a 0 t - a 1 t) • P x +
    (a 1 t • ((1 : ℝ), (0 : E3)) + (a 1 t - a 2 t) • ((0 : ℝ), χ x • c))
  refine ⟨_, H, hF, fun x hx => hCU hx.1, ?_, fun x => ?_, fun t ht x hx h => ?_,
    fun t x hx => ?_⟩
  · have := hP.continuous
    simp only [H]
    fun_prop
  · constructor <;> norm_num [H, a]
  · simp only [H] at h
    rcases le_total t (1 / 3) with h3 | h3
    · have e1 : a 1 t = 0 := max_eq_left (min_le_of_right_le (by push_cast; linarith))
      have e2 : a 2 t = 0 := max_eq_left (min_le_of_right_le (by push_cast; linarith))
      have e0 : a 0 t = 3 * t := by
        show max 0 (min 1 (3 * t - ((0 : ℕ) : ℝ))) = _
        rw [Nat.cast_zero, sub_zero, min_eq_right (by linarith), max_eq_right (by linarith [ht.1])]
      refine hseg (3 * t) ⟨by linarith [ht.1], by linarith⟩ x ?_
      simpa [e0, e1, e2] using h
    have e0 : a 0 t = 1 := by
      show max 0 (min 1 (3 * t - ((0 : ℕ) : ℝ))) = _
      rw [Nat.cast_zero, sub_zero, min_eq_left (by linarith), max_eq_right zero_le_one]
    rw [e0] at h
    have hb : a 1 t ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    rcases le_total t (2 / 3) with h2 | h2
    · have e2 : a 2 t = 0 := max_eq_left (min_le_of_right_le (by push_cast; linarith))
      rw [e2] at h
      have e₁ := congrArg Prod.fst h
      have e₂ := congrArg Prod.snd h
      simp at e₁ e₂
      by_cases hxC : x ∈ C
      · rw [hχ1 hxC, Pi.one_apply, one_smul] at e₂
        rcases eq_or_ne (a 1 t) 1 with hb1 | hb1
        · rw [hb1] at e₁
          norm_num at e₁
        · refine hx ⟨hxC, smul_right_injective _ (sub_ne_zero.2 hb1.symm) ?_⟩
          show (1 - a 1 t) • (P x).2 = (1 - a 1 t) • ((P x).1 • c)
          rw [eq_neg_of_add_eq_zero_left e₂, smul_smul,
            show (1 - a 1 t) * (P x).1 = -a 1 t by linarith, neg_smul]
      · rw [hPC x hxC] at e₁
        norm_num at e₁
    · have e1 : a 1 t = 1 := by
        show max 0 (min 1 (3 * t - ((1 : ℕ) : ℝ))) = _
        rw [Nat.cast_one, min_eq_left (by linarith), max_eq_right zero_le_one]
      have e₁ := congrArg Prod.fst h
      simp [e1] at e₁
  · have hxC : x ∉ C := fun h => hx (hCU h)
    simp only [H, hG1 x hxC, hPC x hxC, hχ0 hx, Pi.zero_apply, zero_smul]
    refine Prod.ext ?_ ?_ <;> simp

end FarFloer.Sutured
