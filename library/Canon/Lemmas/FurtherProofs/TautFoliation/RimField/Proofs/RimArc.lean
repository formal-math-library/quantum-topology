/-
Where the orbits near an arc of a rim between two saddles go.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Branches

/-!
# The orbits near an arc of a rim

The rim of a disc runs from the saddles of index one to the saddles of index two.  The orbits near
such an arc go to the sink in the box, or to the saddle at its end, or along the outer branch of
this saddle.

## Main results

* `RimField.eventually_tendsto_sink`: the points whose orbits go to a sink form an open set;
* `RimField.FlowBoxes.flow_arcPoint`: the orbits near the arc;
* `RimField.FlowBoxes.eventually_fate`: where they go.
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- **The points whose orbits go to a sink** form an open set. -/
theorem eventually_tendsto_sink {X : M → Space} {φ : ℝ → M → M} (hφ : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) {s : M}
    (hs : IsLinearZero X s 3) {x : M} (hx : Tendsto (fun t => φ t x) atTop (𝓝 s)) :
    ∀ᶠ y in 𝓝 x, Tendsto (fun t => φ t y) atTop (𝓝 s) := by
  obtain ⟨χ, hχ⟩ := hs.exists_chart
  obtain ⟨r, hr, hsub⟩ := exists_coordBox_subset (χ.open_target.mem_nhds
    (hχ.map_center ▸ χ.map_source hχ.mem_source))
  have hU : ∀ᶠ y in 𝓝 s, y ∈ χ.source ∧ χ y ∈ coordBox r :=
    (χ.open_source.eventually_mem hχ.mem_source).and
      ((χ.continuousAt hχ.mem_source).eventually (by
        rw [hχ.map_center]
        exact coordBox_mem_nhds hr))
  obtain ⟨t, ht⟩ := (hx.eventually hU.eventually_nhds).exists
  have hc : Continuous (φ t) :=
    hφ.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  filter_upwards [hc.continuousAt.eventually ht] with y hy
  exact (hχ.tendsto_atTop_iff hφ hX hr hsub).2 ⟨t, hy.1, hy.2, fun l hl => by
    simp [morseSign, l.2] at hl
    norm_num at hl⟩

namespace FlowBoxes

variable {N : ℕ} {B : FlowBoxes M N} {ψ : ℝ → M → M} (hψ : IsFlowOf ψ B.newField) {i : Fin N}
  {u : ℝ → ℂ} {w w' : ℂ}
include hψ

/-- **The orbits near an arc of a rim.** -/
theorem flow_arcPoint (hu : ∀ τ, ‖u τ‖ = 1)
    (hd : ∀ τ, HasDerivAt u (B.turning i (u τ) * I * u τ) τ) {η : ℝ} (hη : η < 1)
    (h : ∀ x, |x| ≤ η → 1 / 2 ≤ cayley x ∧ cayley x ^ 2 ≤ 1 + B.thickness) {A D τ τ' : ℝ}
    (hτ : τ ≤ τ') (hA : |A| * Real.exp τ' ≤ η) (hD : |D| * Real.exp (-τ) ≤ η) :
    ψ (τ' - τ) (B.point i (arcPoint u A D τ)) = B.point i (arcPoint u A D τ') := by
  obtain ⟨Θ, -, hΘ0, hΘ, -⟩ := exists_flow B.thickness_pos (2 / B.halfHeight)
    (B.isTurning i).contDiff
  have hA' : ∀ s ∈ Icc τ τ', |A * Real.exp s| ≤ η := fun s hs => by
    rw [abs_mul, Real.abs_exp]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hs.2) (abs_nonneg A)).trans hA
  have hD' : ∀ s ∈ Icc τ τ', |D * Real.exp (-s)| ≤ η := fun s hs => by
    rw [abs_mul, Real.abs_exp]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hs.1)) (abs_nonneg D)).trans hD
  set γ : ℝ → ℂ × ℝ := fun s => Θ (s - τ) (arcPoint u A D τ)
  have hγ : ∀ s, HasDerivAt γ (spaceField B.thickness (2 / B.halfHeight) (B.turning i) (γ s)) s :=
    fun s => (hΘ (s - τ) _).comp_sub_const s τ
  have hγe : EqOn γ (arcPoint u A D) (Icc τ τ') := FlowOrbit.eqOn_of_hasDerivWithinAt
    ((contDiff_spaceField _ _ (B.isTurning i).contDiff).of_le (by simp)) ⟨le_rfl, hτ⟩
    (fun s _ => (hγ s).hasDerivWithinAt) (fun s hs => (hasDerivAt_arcPoint B.thickness_pos
      (B.isTurning i) hu hd hη h (hA' s hs) (hD' s hs)).hasDerivWithinAt) (by simp [γ, hΘ0])
  have h1 := B.flow_point hψ i hγ hτ fun s hs => B.mem_box_of_level_le (by
    rw [hγe hs, arcPoint, level_sheetPoint (hu s)]
    linarith [(h _ (hA' s hs)).2, (h _ (hD' s hs)).2, B.thickness_pos])
  rwa [hγe ⟨le_rfl, hτ⟩, hγe ⟨hτ, le_rfl⟩] at h1

omit [T2Space M] hψ in
theorem mem_box_sheetPoint {v : ℂ} (hv : ‖v‖ = 1) {a b : ℝ}
    (ha : a ^ 2 ≤ 1 + B.thickness) (hb : b ^ 2 ≤ 1 + B.thickness) :
    sheetPoint v a b ∈ box B.thickness :=
  B.mem_box_of_level_le (by
    rw [level_sheetPoint hv]
    linarith [B.thickness_pos])

variable (hu : IsRimOrbit (B.turning i) u w w')
include hu

/-- The orbits in the sheet `|z| + t = 1` go to the saddle at the end of the arc. -/
theorem tendsto_saddle {η : ℝ} (hη : η < 1)
    (h : ∀ x, |x| ≤ η → 1 / 2 ≤ cayley x ∧ cayley x ^ 2 ≤ 1 + B.thickness) {D τ : ℝ}
    (hD : |D| * Real.exp (-τ) ≤ η) :
    Tendsto (fun t => ψ t (B.point i (arcPoint u 0 D τ))) atTop (𝓝 (B.point i (w', 0))) := by
  have h0 : 0 ≤ η := (mul_nonneg (abs_nonneg D) (Real.exp_pos _).le).trans hD
  have hlim : Tendsto (arcPoint u 0 D) atTop (𝓝 (w', 0)) := by
    have h1 : Tendsto (fun s => cayley (D * Real.exp (-s))) atTop (𝓝 1) := by
      have h2 : Tendsto (fun s => D * Real.exp (-s)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul D
      have h3 := (contDiffAt_cayley (a := 0) (by norm_num)).continuousAt.tendsto.comp h2
      rwa [cayley_zero] at h3
    have h2 : sheetPoint w' 1 1 = (w', 0) := by simp [sheetPoint]
    have h3 : ∀ s, arcPoint u 0 D s = sheetPoint (u s) 1 (cayley (D * Real.exp (-s))) := fun s => by
      rw [arcPoint, zero_mul, cayley_zero]
    rw [← h2]
    simp only [funext h3]
    exact ((Complex.continuous_ofReal.tendsto _).comp ((h1.const_add 1).div_const 2)).mul
      hu.tendsto_atTop |>.prodMk_nhds ((h1.const_sub 1).div_const 2)
  refine (((B.continuousAt_point i (B.mem_box_rim hu.target_mem.1)).tendsto.comp hlim).comp
    (tendsto_atTop_add_const_right atTop τ tendsto_id)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h1 := flow_arcPoint hψ hu.norm_eq hu.hasDerivAt hη h (A := 0) (τ' := t + τ)
    (le_add_of_nonneg_left ht) (by simpa using h0) hD
  rw [add_sub_cancel_right] at h1
  exact h1.symm

/-- The orbits on one side of this sheet follow one orbit out of the saddle. -/
theorem eventually_tendsto_of_side {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (h : ∀ x, |x| ≤ η → 1 / 2 ≤ cayley x ∧ cayley x ^ 2 ≤ 1 + B.thickness) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {s : M} (hs : IsLinearZero B.newField s 3)
    (hlim : Tendsto (fun t => ψ t (B.point i (sheetPoint w' (cayley (σ * η)) 1))) atTop (𝓝 s)) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 0, 0 < σ * p.1 →
      Tendsto (fun t => ψ t (B.point i (arcPoint u p.1 p.2.1 p.2.2))) atTop (𝓝 s) := by
  have hση : |σ * η| ≤ η := by
    rcases hσ with rfl | rfl <;> simp [abs_of_pos hη.1]
  have hbox : sheetPoint w' (cayley (σ * η)) 1 ∈ box B.thickness :=
    mem_box_sheetPoint hu.target_mem.1 (h _ hση).2 (by linarith [B.thickness_pos])
  -- a late point near the outer or inner branch
  have hlate : Tendsto (fun q : ℝ × ℝ => B.point i (sheetPoint (u q.1) (cayley (σ * η))
      (cayley q.2))) (atTop ×ˢ 𝓝 0) (𝓝 (B.point i (sheetPoint w' (cayley (σ * η)) 1))) := by
    have h1 : Tendsto (fun q : ℝ × ℝ => cayley q.2) (atTop ×ˢ 𝓝 0) (𝓝 1) := by
      have h2 := (contDiffAt_cayley (a := 0) (by norm_num)).continuousAt.tendsto.comp
        (tendsto_snd (f := (atTop : Filter ℝ)) (g := 𝓝 (0 : ℝ)))
      rwa [cayley_zero] at h2
    refine (B.continuousAt_point i hbox).tendsto.comp ?_
    exact ((Complex.continuous_ofReal.tendsto _).comp ((h1.const_add _).div_const 2)).mul
      (hu.tendsto_atTop.comp tendsto_fst) |>.prodMk_nhds ((h1.const_sub _).div_const 2)
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 (hlate.eventually
    (eventually_tendsto_sink hψ B.contMDiff_newField hs hlim))
  obtain ⟨T, hT⟩ := hP.exists_forall_of_atTop
  obtain ⟨δ, hδ, hQδ⟩ := Metric.eventually_nhds_iff.1 hQ
  set r : ℝ := min (min 1 δ) (η * Real.exp (-max T 1))
  have hr : 0 < r := lt_min (lt_min one_pos hδ) (mul_pos hη.1 (Real.exp_pos _))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ × ℝ) hr] with p hp hσp
  obtain ⟨hA, hDτ⟩ := max_lt_iff.1 (Prod.norm_def p ▸ mem_ball_zero_iff.1 hp)
  obtain ⟨hD, hτ⟩ := max_lt_iff.1 (Prod.norm_def p.2 ▸ hDτ)
  rw [Real.norm_eq_abs] at hA hD hτ
  have hA0 : |p.1| = σ * p.1 := by
    rcases hσ with rfl | rfl
    · rw [abs_of_pos (by linarith), one_mul]
    · rw [abs_of_neg (by linarith), neg_one_mul]
  have hA1 : 0 < |p.1| := hA0 ▸ hσp
  set τ' : ℝ := Real.log (η / |p.1|)
  have hexp : |p.1| * Real.exp τ' = η := by
    rw [Real.exp_log (div_pos hη.1 hA1), mul_div_cancel₀ _ hA1.ne']
  have hτ' : max T 1 ≤ τ' := by
    rw [Real.le_log_iff_exp_le (div_pos hη.1 hA1), le_div_iff₀ hA1]
    have h1 := mul_le_mul_of_nonneg_left (hA.le.trans (min_le_right _ _))
      (Real.exp_pos (max T 1)).le
    rwa [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
  have hτ1 : 1 ≤ τ' := (le_max_right T 1).trans hτ'
  have hτ2 := abs_lt.1 (hτ.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hD1 : |p.2.1| * Real.exp (-p.2.2) ≤ η := by
    refine (mul_le_mul (hD.le.trans (min_le_right _ _)) (Real.exp_le_exp.2
      (show -p.2.2 ≤ max T 1 by linarith [le_max_right T 1])) (Real.exp_pos _).le
      (mul_pos hη.1 (Real.exp_pos _)).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h2 := flow_arcPoint hψ hu.norm_eq hu.hasDerivAt hη.2 h (show p.2.2 ≤ τ' by linarith)
    hexp.le hD1
  have h3 : p.1 * Real.exp τ' = σ * η := by
    rw [← hexp, hA0]
    rcases hσ with rfl | rfl <;> ring
  rw [show arcPoint u p.1 p.2.1 τ' = sheetPoint (u τ') (cayley (σ * η))
    (cayley (p.2.1 * Real.exp (-τ'))) by rw [arcPoint, h3]] at h2
  refine tendsto_of_flow hψ (s := τ' - p.2.2) ?_
  rw [h2]
  refine hPQ (hT τ' ((le_max_left T 1).trans hτ')) (hQδ ?_)
  rw [Real.dist_eq, sub_zero, abs_mul, Real.abs_exp]
  refine (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by linarith))).trans_lt ?_
  exact hD.trans_le ((min_le_left _ _).trans (min_le_right _ _))

omit hu

/-- The orbits on the outer side of this sheet follow the branch that leaves the box. -/
theorem tendsto_outer_side (hw : w' ∈ rimZeros (B.turning i) (-1)) {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (h : ∀ x, |x| ≤ η → 1 / 2 ≤ cayley x ∧ cayley x ^ 2 ≤ 1 + B.thickness) {s : M}
    (hs : Tendsto (fun t => ψ t (B.point i (B.radius * w', 2))) atTop (𝓝 s)) :
    Tendsto (fun t => ψ t (B.point i (sheetPoint w' (cayley η) 1))) atTop (𝓝 s) := by
  have hbox : sheetPoint w' (cayley η) 1 ∈ box B.thickness :=
    mem_box_sheetPoint hw.1 (h _ (abs_of_pos hη.1).le).2 (by linarith [B.thickness_pos])
  have hpos : 0 < (sheetPoint w' (cayley η) 1).2 := by
    have h1 : 1 < cayley η := (one_lt_div (by linarith [hη.2])).2 (by linarith [hη.1])
    exact div_pos (by linarith) two_pos
  have hback : ∀ t ≤ 0, ψ t (B.point i (sheetPoint w' (cayley η) 1)) =
      B.point i (sheetPoint w' (cayley (η * Real.exp t)) 1) := fun t ht => by
    have h1 := flow_arcPoint hψ (i := i) (u := fun _ => w') (fun _ => hw.1) (fun τ => by
      simpa [eq_zero_of_mem_rimZeros hw] using hasDerivAt_const τ w') hη.2 h (A := η) (D := 0) ht
      (by simp [abs_of_pos hη.1]) (by simpa using hη.1.le)
    simp only [arcPoint, Real.exp_zero, mul_one, zero_mul, cayley_zero] at h1
    rw [← h1, ← hψ.map_add]
    simp [hψ.map_zero]
  have hlim : Tendsto (fun t => ψ t (B.point i (sheetPoint w' (cayley η) 1))) atBot
      (𝓝 (B.point i (w', 0))) := by
    have h1 : Tendsto (fun t => cayley (η * Real.exp t)) atBot (𝓝 1) := by
      have h2 : Tendsto (fun t => η * Real.exp t) atBot (𝓝 0) := by
        simpa using Real.tendsto_exp_atBot.const_mul η
      have h3 := (contDiffAt_cayley (a := 0) (by norm_num)).continuousAt.tendsto.comp h2
      rwa [cayley_zero] at h3
    have h2 : Tendsto (fun t => sheetPoint w' (cayley (η * Real.exp t)) 1) atBot
        (𝓝 (sheetPoint w' 1 1)) :=
      ((Complex.continuous_ofReal.tendsto _).comp ((h1.add_const 1).div_const 2)).mul_const w'
        |>.prodMk_nhds ((h1.sub_const 1).div_const 2)
    rw [show sheetPoint w' 1 1 = (w', 0) by simp [sheetPoint]] at h2
    refine ((B.continuousAt_point i (B.mem_box_rim hw.1)).tendsto.comp h2).congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    exact (hback t ht).symm
  have hne : B.point i (sheetPoint w' (cayley η) 1) ≠ B.point i (w', 0) := fun h1 => by
    have h2 := congrArg (B.coord i) h1
    rw [B.coord_point i hbox, B.coord_point i (B.mem_box_rim hw.1)] at h2
    exact hpos.ne' (congrArg Prod.snd h2)
  rcases flow_eq_or hψ hw hne hlim with ⟨h1, -⟩ | ⟨T, hT⟩
  · obtain ⟨p, hp, hp0, h2⟩ := h1 0
    have h3 := congrArg (B.coord i) ((hψ.map_zero _).symm.trans h2)
    rw [B.coord_point i hbox, B.coord_point i hp] at h3
    exact absurd (h3 ▸ hpos) hp0.not_gt
  · exact tendsto_of_flow hψ (s := T) (hT ▸ hs)

/-- A point of the model below level one in the lower half goes to the sink. -/
theorem tendsto_sink_of_level {p : ℂ × ℝ} (h : p.2 ≤ 0) (hl : level (toPlane p) < 1) :
    Tendsto (fun t => ψ t (B.point i p)) atTop (𝓝 (B.point i (0, -1))) := by
  obtain ⟨Θ, -, hΘ0, hΘ, -⟩ := exists_flow B.thickness_pos (2 / B.halfHeight)
    (B.isTurning i).contDiff
  have h1 := B.tendsto_point hψ i (γ := fun τ => Θ τ p) (fun τ => hΘ τ p)
    (by rw [hΘ0]; exact B.mem_box_of_level_le (by linarith [B.thickness_pos]))
    (tendsto_axis (tendsto_sink (fun τ => hasDerivAt_plane (hΘ τ p)) B.thickness_pos B.speed_pos
      (fun τ => normSq_nonneg _) (a := 0) (by rwa [hΘ0]) (by rwa [hΘ0])))
  rwa [hΘ0] at h1

/-- **Where the orbits near an arc of a rim go**: to the saddle at its end, to the sink in the box,
or to the sink at the end of the branch that leaves the box. -/
theorem eventually_fate (hu : IsRimOrbit (B.turning i) u w w') {s : M}
    (hs : IsLinearZero B.newField s 3)
    (hout : Tendsto (fun t => ψ t (B.point i (B.radius * w', 2))) atTop (𝓝 s)) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 0,
      (p.1 = 0 → Tendsto (fun t => ψ t (B.point i (arcPoint u p.1 p.2.1 p.2.2))) atTop
        (𝓝 (B.point i (w', 0)))) ∧
      (p.1 < 0 → Tendsto (fun t => ψ t (B.point i (arcPoint u p.1 p.2.1 p.2.2))) atTop
        (𝓝 (B.point i (0, -1)))) ∧
      (0 < p.1 → Tendsto (fun t => ψ t (B.point i (arcPoint u p.1 p.2.1 p.2.2))) atTop (𝓝 s)) := by
  obtain ⟨η, hη, h⟩ := exists_cayley_near B.thickness_pos
  have h1 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 0, |p.2.1| * Real.exp (-p.2.2) < η := by
    have h2 : Continuous fun p : ℝ × ℝ × ℝ => |p.2.1| * Real.exp (-p.2.2) := by fun_prop
    exact h2.continuousAt.eventually (gt_mem_nhds (by simpa using hη.1))
  have h2 := eventually_tendsto_of_side hψ hu hη h (σ := 1) (.inl rfl) hs
    (by rw [one_mul]; exact tendsto_outer_side hψ hu.target_mem hη h hout)
  have h3 := eventually_tendsto_of_side hψ hu hη h (σ := -1) (.inr rfl)
    (B.isLinearZero (k := 3) ⟨i, rfl⟩) (by
      have h4 : cayley (-1 * η) < 1 := by
        rw [cayley, div_lt_one] <;> linarith [hη.1]
      have h5 := (h (-1 * η) (by simp [abs_of_pos hη.1])).1
      refine tendsto_sink_of_level hψ ?_ ?_
      · exact div_nonpos_of_nonpos_of_nonneg (by linarith) two_pos.le
      · rw [level_sheetPoint hu.target_mem.1]
        nlinarith)
  filter_upwards [h1, h2, h3] with p h1 h2 h3
  refine ⟨fun h4 => ?_, fun h4 => h3 (by linarith), fun h4 => h2 (by linarith)⟩
  rw [h4]
  exact tendsto_saddle hψ hu hη.2 h h1.le

end FlowBoxes

end FurtherProofs.TautFoliation.RimField

end
