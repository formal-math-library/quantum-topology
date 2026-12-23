/-
Pushed points near one point of a sheet are joined.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.SideTurn
import Canon.Lemmas.FurtherTheory.RegionGleam.SideWings

/-!
# Joins near a point of the sheet

Near an interior point of a cut-open surface any two points off the polyhedron are joined off it,
and near a boundary point any two points of the polyhedron off one graph are joined there.

## Main results

* `FurtherTheory.RegionGleam.IsSheetChart.exists_joined_off`: near interior points.
* `FurtherTheory.RegionGleam.IsSheetChart.exists_joined_wing`: near boundary points.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq V]
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ V} {f : V → E} {g : (Fin 4 → ℝ) → E} {κ : Fin 3}
  {O : Set E} {N : Set V} {z : V} {U : Set E}

/-- A punctured disc of the complex plane is path connected. -/
theorem isPathConnected_punctured_ball {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball (0 : ℂ) r \ {0}) := by
  have h := ((convex_halfSpace_re_lt (Real.log r)).isPathConnected
    ⟨((Real.log r - 1 : ℝ) : ℂ), by simp⟩).image Complex.continuous_exp
  convert h using 1
  ext w
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Complex.log w, ?_, Complex.exp_log h2⟩
    rw [mem_ofPred_eq, Complex.log_re]
    exact Real.log_lt_log (norm_pos_iff.2 h2) (by simpa using h1)
  · rintro ⟨v, hv, rfl⟩
    refine ⟨?_, Complex.exp_ne_zero v⟩
    rw [mem_ball_zero_iff, Complex.norm_exp]
    exact (Real.lt_log_iff_exp_lt hr).1 hv

namespace IsSheetChart

omit [DecidableEq V] in
/-- Near a point of a sheet chart a condition in the coordinates can be imposed. -/
theorem exists_coord_nhds (hc : IsSheetChart ω X C f g κ O N) (hz : z ∈ N)
    (hU : U ∈ 𝓝[W.space] f z) :
    {q : Fin 4 → ℝ | q ∈ ball 0 1 ∧ g q ∈ O ∧ g q ∈ U} ∈ 𝓝 (sheetPoint (sheetParam g f z)) := by
  obtain ⟨-, hg, -, hn⟩ := hc.param_spec hz
  set q₀ := sheetPoint (sheetParam g f z)
  have hb : q₀ ∈ ball (0 : Fin 4 → ℝ) 1 := mem_ball_zero_iff.2 (hn.trans_lt (by norm_num))
  have hcont : Tendsto g (𝓝 q₀) (𝓝[W.space] f z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hg ▸ ((hc.patch.isPositive.1.continuousOn.mono
      (closedBall_zero_one_eq ▸ ball_subset_closedBall)).continuousAt (isOpen_ball.mem_nhds hb)),
      ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hb] with q hq
    exact hc.patch.image_subset
      (mem_image_of_mem g (closedBall_zero_one_eq ▸ ball_subset_closedBall hq))
  filter_upwards [isOpen_ball.mem_nhds hb, hcont.eventually_mem hU, hcont.eventually_mem
    (mem_nhdsWithin_of_mem_nhds (hc.patch.isOpen.mem_nhds (hc.mem z hz).1.1))] with q h1 h2 h3
  exact ⟨h1, h3, h2⟩

/-- **Near an interior point points off the polyhedron are joined off it.** -/
theorem exists_joined_off (hc : IsSheetChart ω X C f g κ O N)
    (h : IsCutSurface X (regionAt X x₀) C f) (hz : z ∈ N) (hzB : z ∉ (C.boundary 2).space)
    (hU : U ∈ 𝓝[W.space] f z) :
    ∃ U' ∈ 𝓝[W.space] f z, ∀ e ∈ U' \ X, ∀ e' ∈ U' \ X,
      JoinedIn {x | x ∈ U ∧ x ∉ X} e e' := by
  obtain ⟨hco, hg, hφ, hn⟩ := hc.param_spec hz
  have hfz : f z ∈ O ∩ W.space := ⟨(hc.mem z hz).1.1, hc.patch.subset (hc.mem z hz).1.2⟩
  set u := sheetParam g f z
  have hcore : u ∈ sheetCore κ := not_not.1 fun hc' => hzB ((hc.mem_boundary_iff h hz).2 hc')
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (hc.exists_coord_nhds hz hU) (eventually_eq_zero_of_mem_sheetCore hcore))
  set S : Set (Fin 4 → ℝ) := sheetCoord.symm '' (ball u (R / 2) ×ˢ (ball (0 : ℂ) (R / 2) \ {0}))
  have hS : IsPathConnected S :=
    (((convex_ball u (R / 2)).isPathConnected ⟨u, mem_ball_self (half_pos hR)⟩).prod
      (isPathConnected_punctured_ball (half_pos hR))).image
        sheetCoord.symm.toLinearMap.continuous_of_finiteDimensional
  have hnorm : ∀ q : Fin 4 → ℝ, ‖planeCoord q - u‖ < R / 2 → ‖normalCoord q‖ < R / 2 →
      q ∈ ball (sheetPoint u) R := fun q h1 h2 => by
    refine mem_ball_iff_norm.2 ((pi_norm_lt_iff hR).2 fun i => ?_)
    fin_cases i
    · have := (Complex.abs_re_le_norm _).trans_lt h1
      simp [planeCoord, sheetPoint] at this ⊢
      linarith
    · have := (Complex.abs_im_le_norm _).trans_lt h1
      simp [planeCoord, sheetPoint] at this ⊢
      linarith
    · have := (Complex.abs_re_le_norm _).trans_lt h2
      simp [normalCoord, sheetPoint] at this ⊢
      linarith
    · have := (Complex.abs_im_le_norm _).trans_lt h2
      simp [normalCoord, sheetPoint] at this ⊢
      linarith
  have hS' : ∀ q ∈ S, q ∈ ball (0 : Fin 4 → ℝ) 1 ∧ g q ∈ U ∧ g q ∉ X := by
    rintro _ ⟨⟨v, w⟩, ⟨hv, hw, hw0⟩, rfl⟩
    have hq := hball (hnorm (sheetCoord.symm (v, w)) (mem_ball_iff_norm.1 hv)
      (mem_ball_zero_iff.1 hw))
    refine ⟨hq.1.1, hq.1.2.2, fun hX => hw0 ?_⟩
    obtain ⟨h3, hm⟩ := (hc.patch.mem_iff _
      (closedBall_zero_one_eq ▸ ball_subset_closedBall hq.1.1)).1 hX
    exact Complex.ext (hq.2.2 hm) h3
  refine ⟨{e | e ∈ W.space ∧ e ∈ O ∧ ‖planeCoord (cubeCoord g e) - u‖ < R / 2 ∧
    ‖normalCoord (cubeCoord g e)‖ < R / 2}, ?_, fun e he e' he' => ?_⟩
  · have hev : ∀ᶠ q in 𝓝 (cubeCoord g (f z)),
        ‖planeCoord q - u‖ < R / 2 ∧ ‖normalCoord q‖ < R / 2 := by
      rw [hco]
      have hnc : Continuous fun q : Fin 4 → ℝ => normalCoord q :=
        continuous_snd.comp sheetCoord.toLinearMap.continuous_of_finiteDimensional
      refine ((continuous_planeCoord.sub continuous_const).norm.continuousAt.eventually_lt_const
        ?_).and (hnc.norm.continuousAt.eventually_lt_const ?_)
      · simpa [u] using half_pos hR
      · simpa [normalCoord, sheetPoint, show (⟨0, 0⟩ : ℂ) = 0 from rfl] using half_pos hR
    exact Eventually.and (f := 𝓝[W.space] f z) self_mem_nhdsWithin
      (hc.patch.eventually_coord hfz hev)
  · have key : ∀ x ∈ ({e | e ∈ W.space ∧ e ∈ O ∧ ‖planeCoord (cubeCoord g e) - u‖ < R / 2 ∧
        ‖normalCoord (cubeCoord g e)‖ < R / 2} : Set E) \ X, cubeCoord g x ∈ S ∧
        g (cubeCoord g x) = x := by
      rintro x ⟨⟨hxW, hxO, h1, h2⟩, hxX⟩
      obtain ⟨hgx, -, hxc⟩ := hc.patch.coord_spec ⟨hxO, hxW⟩
      refine ⟨⟨sheetCoord (cubeCoord g x), ⟨mem_ball_iff_norm.2 h1, mem_ball_zero_iff.2 h2,
        fun e0 => hxX ?_⟩, sheetCoord.symm_apply_apply _⟩, hgx⟩
      rw [← hgx]
      have e0' : normalCoord (cubeCoord g x) = 0 := e0
      refine (hc.patch.mem_iff _ hxc).2 ⟨congrArg Complex.im e0', Or.inl ?_⟩
      have hcx : planeCoord (cubeCoord g x) ∈ sheetCore κ := (hball (hnorm _ h1 h2)).2.1
      rw [planePart_spacePart, sideFun_eq_zero_of_mem_sheetCore hcx, neg_zero, abs_eq_zero]
      exact congrArg Complex.re e0'
    rw [← (key e he).2, ← (key e' he').2]
    refine ((hS.joinedIn _ (key e he).1 _ (key e' he').1).map_continuousOn
      (hc.patch.isPositive.1.continuousOn.mono fun q hq =>
        closedBall_zero_one_eq ▸ ball_subset_closedBall (hS' q hq).1)).mono ?_
    rintro _ ⟨q, hq, rfl⟩
    exact (hS' q hq).2

/-- **Near a boundary point points of the polyhedron off one graph are joined there.** -/
theorem exists_joined_wing (hc : IsSheetChart ω X C f g κ O N)
    (h : IsCutSurface X (regionAt X x₀) C f) (hz : z ∈ N) (hzB : z ∈ (C.boundary 2).space)
    (hU : U ∈ 𝓝[W.space] f z) {σ : ℝ} (hσ : |σ| = 1) :
    ∃ U' ∈ 𝓝[W.space] f z, ∀ e ∈ U' ∩ X, ∀ e' ∈ U' ∩ X,
      sideValue g κ σ e ≠ 0 → sideValue g κ σ e' ≠ 0 →
        JoinedIn {x | x ∈ U ∧ x ∈ X ∧ x ∈ O ∧ sideValue g κ σ x ≠ 0} e e' := by
  obtain ⟨hco, hg, hφ, hn⟩ := hc.param_spec hz
  have hfz : f z ∈ O ∩ W.space := ⟨(hc.mem z hz).1.1, hc.patch.subset (hc.mem z hz).1.2⟩
  obtain ⟨V', hV', hjoin⟩ := exists_joined_inModel hσ hφ ((hc.mem_boundary_iff h hz).1 hzB)
    (hc.exists_coord_nhds hz hU)
  refine ⟨{e | e ∈ W.space ∧ e ∈ O ∧ cubeCoord g e ∈ V'}, ?_, fun e he e' he' h1 h2 => ?_⟩
  · filter_upwards [self_mem_nhdsWithin, hc.patch.eventually_coord hfz
      (p := fun q => q ∈ V') (by rw [hco]; exact hV')] with x hxW hx
    exact ⟨hxW, hx⟩
  · have key : ∀ x ∈ ({e | e ∈ W.space ∧ e ∈ O ∧ cubeCoord g e ∈ V'} : Set E) ∩ X,
        g (cubeCoord g x) = x ∧ InModel κ (cubeCoord g x) := fun x hx => by
      obtain ⟨hgx, -, hxc⟩ := hc.patch.coord_spec ⟨hx.1.2.1, hx.1.1⟩
      exact ⟨hgx, (hc.patch.mem_iff _ hxc).1 (by rw [hgx]; exact hx.2)⟩
    rw [← (key e he).1, ← (key e' he').1]
    refine ((hjoin _ he.1.2.2 _ he'.1.2.2 (key e he).2 h1 (key e' he').2 h2).map_continuousOn
      (hc.patch.isPositive.1.continuousOn.mono fun q hq =>
        closedBall_zero_one_eq ▸ ball_subset_closedBall hq.1.1)).mono ?_
    rintro _ ⟨q, ⟨⟨hb, hO, hqU⟩, hm, hne⟩, rfl⟩
    have hqc : q ∈ Icc (-1 : Fin 4 → ℝ) 1 := closedBall_zero_one_eq ▸ ball_subset_closedBall hb
    exact ⟨hqU, (hc.patch.mem_iff q hqc).2 hm, hO,
      by rw [sideValue, hc.patch.coord_apply hqc]; exact hne⟩

end IsSheetChart

end FurtherTheory.RegionGleam

end
