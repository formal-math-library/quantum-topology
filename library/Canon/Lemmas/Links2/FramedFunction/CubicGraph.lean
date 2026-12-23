/-
Families of framed functions on graphs, and the birth of two critical points.
-/
import Canon.Lemmas.Links2.FramedFunction.Curve
import Canon.Lemmas.Links2.FramedFunction.Graph

/-!
# The height on families of graphs

On a family of graphs of functions of one variable the conditions on a typical framed function for
the height are conditions on the derivatives of these functions.  In the family of the graphs of
`1/2 + (x³ - 3 b x)/2` two critical points are born where `b = 0`.

## Main results

* `Published2.FramedFunction.isTypicalFamily_graph_iff`: the height on a family of graphs.
* `Published2.FramedFunction.cubicGraph`: the functions `1/2 + (x³ - 3 b x)/2`, over the extended
  `1`-simplex, with `b = s₀ / (2 (1 + s₀²))`; their graphs are a family of bordisms
  (`Published2.FramedFunction.exists_cubicBordism`).
* `Published2.FramedFunction.isTypicalFamily_cubicGraph_iff`: the frames of the height on them.
-/

open Filter HigherBord
open scoped ContDiff Manifold Topology

namespace Published2.FramedFunction

variable {l : ℕ} {k : ℤ} {h h' h'' h''' : ℝ → (Fin (l + 1) → ℝ) → ℝ} {x : Total 1 1 l}

/-- The chart of a graph at a point. -/
noncomputable def graphChart (h : ℝ → (Fin (l + 1) → ℝ) → ℝ) (x : Total 1 1 l)
    (y : EuclideanSpace ℝ (Fin 1)) : (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  (fun _ => x.1 0 + lineCoordinate y, fun _ => h (x.1 0 + lineCoordinate y) x.2.2.1)

/-- The differential of the chart. -/
theorem fderiv_graphChart (hd : ∀ s t, HasDerivAt (fun t => h t s) (h' t s) t)
    (u : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (graphChart h x) 0 u =
      lineCoordinate u • ((fun _ => 1, fun _ => h' (x.1 0) x.2.2.1) :
        (Fin 1 → ℝ) × (Fin 1 → ℝ)) := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := lineCoordinate
  have h1 : HasFDerivAt (fun y => x.1 0 + lineCoordinate y) L 0 :=
    lineCoordinate.hasFDerivAt.const_add (x.1 0)
  have h2 : HasDerivAt (fun t => h t x.2.2.1) (h' (x.1 0) x.2.2.1) (x.1 0 + lineCoordinate 0) := by
    simpa using hd x.2.2.1 (x.1 0)
  have h3 : HasFDerivAt (fun y => h (x.1 0 + lineCoordinate y) x.2.2.1)
      (h' (x.1 0) x.2.2.1 • L) 0 := by
    have h4 := h2.comp_hasFDerivAt 0 h1
    exact h4
  have h4 : HasFDerivAt (graphChart h x) ((ContinuousLinearMap.pi fun _ : Fin 1 => L).prod
      (ContinuousLinearMap.pi fun _ : Fin 1 => h' (x.1 0) x.2.2.1 • L)) 0 :=
    (hasFDerivAt_pi.2 fun _ => h1).prodMk (hasFDerivAt_pi.2 fun _ => h3)
  rw [h4.fderiv]
  exact Prod.ext (funext fun _ => (mul_one (lineCoordinate u)).symm)
    (funext fun _ => mul_comm (h' (x.1 0) x.2.2.1) (lineCoordinate u))

/-- The chart is a parametrisation. -/
theorem isParametrization_graphChart
    (hh : ContDiff ℝ ∞ fun p : ℝ × (Fin (l + 1) → ℝ) => h p.1 p.2)
    (hd : ∀ s t, HasDerivAt (fun t => h t s) (h' t s) t) (hx : x ∈ graphSet h) :
    IsParametrization (graphSet h) x (graphChart h x) := by
  have h1 : ContDiff ℝ ∞ (graphChart h x) := by
    have h2 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 1) => x.1 0 + lineCoordinate y :=
      contDiff_const.add lineCoordinate.contDiff
    exact (contDiff_pi.2 fun _ => h2).prodMk (contDiff_pi.2 fun _ =>
      hh.comp (h2.prodMk contDiff_const))
  have h0 : graphChart h x 0 = (x.1, x.2.1) :=
    Prod.ext (funext fun i => by simp [graphChart, Fin.fin_one_eq_zero i])
      (funext fun i => by simp [graphChart, Fin.fin_one_eq_zero i, hx.1])
  refine ⟨.of_forall fun _ => h1.contDiffAt, h0, fun u w huw => ?_, ?_⟩
  · rw [fderiv_graphChart hd, fderiv_graphChart hd] at huw
    exact lineCoordinate.injective (by simpa using congrFun (congrArg Prod.fst huw) 0)
  · have h2 : Continuous fun y => (graphChart h x y).2 0 :=
      (continuous_apply 0).comp (continuous_snd.comp h1.continuous)
    have h3 : (graphChart h x 0).2 0 ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [h0]
      exact hx.2
    filter_upwards [h2.continuousAt (isOpen_Ioo.mem_nhds h3)] with y hy
    exact ⟨rfl, hy⟩

/-- **The height on a family of graphs.** -/
theorem isTypicalFamily_graph_iff
    (hh : ContDiff ℝ ∞ fun p : ℝ × (Fin (l + 1) → ℝ) => h p.1 p.2)
    (hd : ∀ s t, HasDerivAt (fun t => h t s) (h' t s) t)
    (hd' : ∀ s t, HasDerivAt (fun t => h' t s) (h'' t s) t)
    (hd'' : ∀ s t, HasDerivAt (fun t => h'' t s) (h''' t s) t)
    {v : Total 1 1 l → ℕ → (Fin 1 → ℝ) × (Fin 1 → ℝ)} :
    IsTypicalFamily 1 k (graphSet h) (fun x => x.2.1 0) v ↔
      (∀ x ∈ graphSet h, (h' (x.1 0) x.2.2.1 ≠ 0 ∧ v x = 0) ∨
        (h' (x.1 0) x.2.2.1 = 0 ∧ 0 < h'' (x.1 0) x.2.2.1 ∧ 0 ≤ k ∧ v x = 0) ∨
        (h' (x.1 0) x.2.2.1 = 0 ∧ h'' (x.1 0) x.2.2.1 < 0 ∧ 1 ≤ k ∧
          ∃ a : ℝ, a ^ 2 * h'' (x.1 0) x.2.2.1 = -2 ∧
            v x = Pi.single 0 (a • (fun _ => 1, fun _ => 0))) ∨
        (h' (x.1 0) x.2.2.1 = 0 ∧ h'' (x.1 0) x.2.2.1 = 0 ∧ 1 ≤ k ∧ v x = 0 ∧
          ∃ w : ℝ, 0 < w * h''' (x.1 0) x.2.2.1 ∧
            Tendsto (fun y => ‖v y 0‖⁻¹ • v y 0) (𝓝[{y ∈ graphSet h | v y 0 ≠ 0}] x)
              (𝓝 (‖w • ((fun _ => 1, fun _ => 0) : (Fin 1 → ℝ) × (Fin 1 → ℝ))‖⁻¹ •
                w • (fun _ => 1, fun _ => 0))))) ∧
        ∀ i, ContinuousOn (fun x => v x i) {x ∈ graphSet h | v x i ≠ 0} := by
  have hs (s : Fin (l + 1) → ℝ) : ContDiff ℝ ∞ fun t => h t s :=
    hh.comp (contDiff_id.prodMk contDiff_const)
  have h1 (x : Total 1 1 l) :
      IsTypicalPoint k (graphSet h) (fun x => x.2.1 0) v x (graphChart h x) ↔ _ :=
    isTypicalPoint_curve_iff (h := fun t => h (x.1 0 + t) x.2.2.1)
      ((hs _).comp (contDiff_const.add contDiff_id)) (fun _ => rfl) (fderiv_graphChart hd)
  have hd1 {h h' : ℝ → (Fin (l + 1) → ℝ) → ℝ}
      (hd : ∀ s t, HasDerivAt (fun t => h t s) (h' t s) t) (x : Total 1 1 l) :
      (deriv fun t => h (x.1 0 + t) x.2.2.1) = fun t => h' (x.1 0 + t) x.2.2.1 :=
    funext fun t => ((hd x.2.2.1 _).comp_const_add (x.1 0) t).deriv
  simp only [hd1 hd, hd1 hd', hd1 hd'', add_zero] at h1
  have h2 (x : Total 1 1 l) :=
    (h1 x).trans (or_congr Iff.rfl (or_congr Iff.rfl (or_congr
      (and_congr_right fun h0 => by rw [h0]) (and_congr_right fun h0 => by rw [h0]))))
  simp only [← h2]
  constructor
  · exact fun h => ⟨fun x hx => h.isTypicalPoint_of (isParametrization_graphChart hh hd hx),
      h.continuousOn⟩
  · exact fun h => ⟨fun x hx => isSubmersiveOnAt_graphSet hh hx, fun x _ =>
      ⟨fun e => e.2.1 0, by fun_prop, .of_forall fun _ => rfl⟩,
      fun x hx => ⟨_, isParametrization_graphChart hh hd hx, h.1 x hx⟩, h.2⟩

section Cubic

/-- The parameter of the birth of two critical points, a function on the extended `1`-simplex. -/
noncomputable def birthParameter (s : Fin (1 + 1) → ℝ) : ℝ :=
  s 0 / (2 * (1 + s 0 ^ 2))

/-- The functions `1/2 + (x³ - 3 b x)/2` with the parameter `b`. -/
noncomputable def cubicGraph (t : ℝ) (s : Fin (1 + 1) → ℝ) : ℝ :=
  1 / 2 + (t ^ 3 - 3 * birthParameter s * t) / 2

/-- The parameter is at most `1/4`. -/
theorem birthParameter_le (s : Fin (1 + 1) → ℝ) : birthParameter s ≤ 1 / 4 := by
  rw [birthParameter, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1 - s 0)]

/-- The parameter is positive where the first coordinate is. -/
theorem birthParameter_pos_iff {s : Fin (1 + 1) → ℝ} : 0 < birthParameter s ↔ 0 < s 0 :=
  div_pos_iff_of_pos_right (by positivity)

/-- The functions depend smoothly on the parameter. -/
theorem contDiff_cubicGraph :
    ContDiff ℝ ∞ fun p : ℝ × (Fin (1 + 1) → ℝ) => cubicGraph p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × (Fin (1 + 1) → ℝ) => birthParameter p.2 :=
    (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × (Fin (1 + 1) → ℝ) => p.2 0).div
      (by fun_prop) fun p => by positivity
  unfold cubicGraph
  fun_prop

/-- The derivative of the functions. -/
theorem hasDerivAt_cubicGraph (s : Fin (1 + 1) → ℝ) (t : ℝ) :
    HasDerivAt (fun t => cubicGraph t s) (3 / 2 * (t ^ 2 - birthParameter s)) t := by
  refine ((((hasDerivAt_pow 3 t).fun_sub ((hasDerivAt_id' t).const_mul
    (3 * birthParameter s))).div_const 2).const_add (1 / 2)).congr_deriv ?_
  norm_num
  ring

/-- At a critical point the function has the value `1/2 - x³`. -/
theorem cubicGraph_of_sq_eq {t : ℝ} {s : Fin (1 + 1) → ℝ} (h : t ^ 2 = birthParameter s) :
    cubicGraph t s = 1 / 2 - t ^ 3 := by
  rw [cubicGraph, ← h]
  ring

/-- The critical points lie between the levels `3/8` and `5/8`. -/
theorem abs_cubicGraph_sub_le {t : ℝ} {s : Fin (1 + 1) → ℝ} (h : t ^ 2 = birthParameter s) :
    |cubicGraph t s - 1 / 2| ≤ 1 / 8 := by
  have h1 := birthParameter_le s
  rw [← h] at h1
  have h2 : |t| ≤ 1 / 2 := abs_le_of_sq_le_sq (by norm_num; linarith) (by norm_num)
  rw [cubicGraph_of_sq_eq h, sub_sub_cancel_left, abs_neg, abs_pow]
  calc |t| ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
    _ = 1 / 8 := by norm_num

/-- The graphs are a family of bordisms. -/
theorem exists_cubicBordism :
    ∃ B : PBordSimplex 1 1 1 (fun _ => 1) 1,
      B.I = (fun _ => IntSimplex.constPair 1 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) ∧ B.M = graphSet cubicGraph := by
  refine exists_graphBordism contDiff_cubicGraph ⟨2, fun t s h0 h1 => ?_⟩ fun t s _ _ h => ?_
  · by_contra! ht
    have h2 := birthParameter_le s
    have h3 : 1 < |t| * (|t| ^ 2 - 3 * birthParameter s) := by nlinarith
    have h4 : |t ^ 3 - 3 * birthParameter s * t| = |t| * (|t| ^ 2 - 3 * birthParameter s) := by
      rw [sq_abs, show t ^ 3 - 3 * birthParameter s * t =
        t * (t ^ 2 - 3 * birthParameter s) by ring, abs_mul, abs_of_nonneg (a := t ^ 2 - _)]
      rw [← sq_abs t]
      nlinarith
    have h5 : |t ^ 3 - 3 * birthParameter s * t| < 1 := by
      rw [abs_lt]
      unfold cubicGraph at h0 h1
      constructor <;> linarith
    linarith
  · rw [(hasDerivAt_cubicGraph s t).deriv]
    intro h1
    have h2 := abs_le.1 (abs_cubicGraph_sub_le (t := t) (s := s) (by linarith))
    rcases h with h | h <;> linarith

/-- **The birth of two critical points.**  The vector at the maximum points towards the minimum near
the birth, and so it does everywhere. -/
theorem isTypicalFamily_cubicGraph_iff (v : Total 1 1 1 → ℕ → (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    IsTypicalFamily 1 k (graphSet cubicGraph) (fun x => x.2.1 0) v ↔
      1 ≤ k ∧ ∀ x ∈ graphSet cubicGraph, v x =
        if x.1 0 ^ 2 = birthParameter x.2.2.1 ∧ x.1 0 < 0 then
          Pi.single 0 (√(2 / (3 * -x.1 0)) • (fun _ => 1, fun _ => 0)) else 0 := by
  rw [isTypicalFamily_graph_iff (h' := fun t s => 3 / 2 * (t ^ 2 - birthParameter s))
    (h'' := fun t _ => 3 * t) (h''' := fun _ _ => 3) contDiff_cubicGraph hasDerivAt_cubicGraph
    (fun s t => ?_) fun s t => by simpa using (hasDerivAt_id' t).const_mul 3]
  swap
  · refine (((hasDerivAt_pow 2 t).sub_const (birthParameter s)).const_mul
      (3 / 2)).congr_deriv ?_
    norm_num
    ring
  set τ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ => 1, fun _ => 0) with hτ
  have hτ1 : ‖τ‖ = 1 := by simp [hτ, Prod.norm_def, pi_norm_const]
  -- The path of the maxima with `s 0 = u`, and its end, the birth.
  let S (u : ℝ) : ExtSimplex 1 := ⟨![u, 1 - u], by simp [Fin.sum_univ_two]⟩
  let m (u : ℝ) : ℝ := -√(birthParameter (S u).1)
  let P (u : ℝ) : Total 1 1 1 := (fun _ => m u, fun _ => cubicGraph (m u) (S u).1, S u)
  have hS {u : ℝ} (hu : 0 ≤ u) : m u ^ 2 = birthParameter (S u).1 :=
    (neg_sq _).trans (Real.sq_sqrt (div_nonneg hu (mul_nonneg two_pos.le (by positivity))))
  have hPM {u : ℝ} (hu : 0 ≤ u) : P u ∈ graphSet cubicGraph := by
    have h1 := abs_le.1 (abs_cubicGraph_sub_le (hS hu))
    exact ⟨rfl, by change 0 < cubicGraph _ _; linarith, by change cubicGraph _ _ < 1; linarith⟩
  have hPc : Continuous P := by
    have h1 : Continuous S := Continuous.subtype_mk (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop) _
    have h2 : Continuous m := (continuous_id.div
      (by fun_prop : Continuous fun u : ℝ => 2 * (1 + u ^ 2)) fun u => by positivity).sqrt.neg
    have h3 : Continuous fun u => cubicGraph (m u) (S u).1 :=
      contDiff_cubicGraph.continuous.comp (h2.prodMk (continuous_subtype_val.comp h1))
    exact (continuous_pi fun _ => h2).prodMk ((continuous_pi fun _ => h3).prodMk h1)
  constructor
  · rintro ⟨h, hc⟩
    -- At a maximum there is one vector, with known length.
    have h1 (x) (hxM : x ∈ graphSet cubicGraph) (hx : x.1 0 ^ 2 = birthParameter x.2.2.1)
        (ht : x.1 0 < 0) :
        1 ≤ k ∧ ∃ a : ℝ, a ^ 2 = 2 / (3 * -x.1 0) ∧ v x = Pi.single 0 (a • τ) := by
      obtain ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, -, hk, a, ha, hv⟩ | ⟨-, h1, -⟩ := h x hxM
      · exact absurd (by rw [hx, sub_self, mul_zero]) h1
      · linarith
      · refine ⟨hk, a, ?_, hv⟩
        rw [eq_div_iff (by linarith)]
        linarith
      · linarith
    have h2 (x) (hxM : x ∈ graphSet cubicGraph) (hx : x.1 0 ^ 2 = birthParameter x.2.2.1)
        (ht : x.1 0 < 0) : (v x 0).1 0 ≠ 0 := by
      obtain ⟨-, a, ha, hv⟩ := h1 x hxM hx ht
      have h3 : a ≠ 0 := by
        rintro rfl
        have : 0 < 2 / (3 * -x.1 0) := div_pos two_pos (by linarith)
        linarith
      simpa [hv, hτ] using h3
    have hneg (u : ℝ) (hu : 0 < u) : (P u).1 0 < 0 :=
      neg_neg_of_pos (Real.sqrt_pos.2 (birthParameter_pos_iff.2 hu))
    -- It points towards the minimum near the birth, and so on the path of maxima from there.
    have h3 (x) (hxM : x ∈ graphSet cubicGraph) (hx : x.1 0 ^ 2 = birthParameter x.2.2.1)
        (ht : x.1 0 < 0) : 0 < (v x 0).1 0 := by
      have hs : 0 < x.2.2.1 0 := birthParameter_pos_iff.1 (hx ▸ sq_pos_of_neg ht)
      have hPx : P (x.2.2.1 0) = x := by
        have h4 : x.2.2.1 0 + x.2.2.1 1 = 1 := by simpa [Fin.sum_univ_two] using x.2.2.2
        have h5 : S (x.2.2.1 0) = x.2.2 := Subtype.ext (funext fun i => by
          fin_cases i
          · rfl
          · exact (by linarith : 1 - x.2.2.1 0 = x.2.2.1 1))
        have h6 : m (x.2.2.1 0) = x.1 0 := by
          change -√(birthParameter (S _).1) = _
          rw [h5, ← hx, Real.sqrt_sq_eq_abs, abs_of_neg ht, neg_neg]
        refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) h5)
        · rw [Fin.fin_one_eq_zero i]
          exact h6
        · rw [Fin.fin_one_eq_zero i]
          change cubicGraph (m (x.2.2.1 0)) (S (x.2.2.1 0)).1 = _
          rw [h6, h5]
          exact hxM.1.symm
      have hB0 (u : ℝ) (hu : u ∈ Set.Ioi 0) : (v (P u) 0).1 0 ≠ 0 :=
        h2 _ (hPM (le_of_lt hu)) (hS (le_of_lt hu)) (hneg u hu)
      have hB1 (u : ℝ) (hu : u ∈ Set.Ioi 0) : P u ∈ {y ∈ graphSet cubicGraph | v y 0 ≠ 0} :=
        ⟨hPM (le_of_lt hu), fun h => hB0 u hu (by rw [h]; rfl)⟩
      have hBc : ContinuousOn (fun u => (v (P u) 0).1 0) (Set.Ioi 0) :=
        (continuous_apply 0).comp_continuousOn (continuous_fst.comp_continuousOn
          ((hc 0).comp hPc.continuousOn hB1))
      obtain ⟨u, hu, hu'⟩ : ∃ u ∈ Set.Ioi (0 : ℝ), 0 < (v (P u) 0).1 0 := by
        have h00 : (P 0).1 0 = 0 := by simp [P, m, S, birthParameter]
        obtain ⟨h4, -⟩ | ⟨-, h4, -⟩ | ⟨-, h4, -⟩ | ⟨-, -, -, -, w, hw, hwt⟩ := h (P 0) (hPM le_rfl)
        · exact absurd (by rw [hS le_rfl, sub_self, mul_zero]) h4
        · rw [h00] at h4
          linarith
        · rw [h00] at h4
          linarith
        · replace hw : 0 < w := by linarith
          have h4 : Tendsto P (𝓝[>] 0) (𝓝[{y ∈ graphSet cubicGraph | v y 0 ≠ 0}] (P 0)) :=
            hPc.continuousWithinAt.tendsto_nhdsWithin hB1
          have h5 := ((continuous_apply 0).comp continuous_fst).tendsto _ |>.comp (hwt.comp h4)
          have h6 : 0 < (‖w • τ‖⁻¹ • w • τ).1 0 := by
            have : 0 < ‖w • τ‖ := by rw [norm_smul, hτ1, mul_one]; exact norm_pos_iff.2 hw.ne'
            exact mul_pos (inv_pos.2 this) (mul_pos hw one_pos)
          obtain ⟨u, h7, hu⟩ := ((h5.eventually (lt_mem_nhds h6)).and self_mem_nhdsWithin).exists
          exact ⟨u, hu, pos_of_mul_pos_right (a := ‖v (P u) 0‖⁻¹) h7 (by positivity)⟩
      by_contra hx0
      rw [← hPx] at hx0
      obtain ⟨u', hu1, h4⟩ := isPreconnected_Ioi.intermediate_value hs hu hBc
        ⟨not_lt.1 hx0, hu'.le⟩
      exact hB0 u' hu1 h4
    refine ⟨(h1 (P 1) (hPM zero_le_one) (hS zero_le_one) (hneg 1 one_pos)).1, fun x hxM => ?_⟩
    split_ifs with hx
    · obtain ⟨-, a, ha, hv⟩ := h1 x hxM hx.1 hx.2
      have h4 := h3 x hxM hx.1 hx.2
      rw [hv, ← ha, Real.sqrt_sq]
      simpa [hv, hτ] using h4.le
    · obtain ⟨-, h4⟩ | ⟨-, -, -, h4⟩ | ⟨h4, h5, -⟩ | ⟨-, -, -, h4, -⟩ := h x hxM
      · exact h4
      · exact h4
      · exact absurd ⟨by linarith, by linarith⟩ hx
      · exact h4
  · rintro ⟨hk, hv⟩
    have hv0 (x) (hxM : x ∈ graphSet cubicGraph)
        (hx : ¬(x.1 0 ^ 2 = birthParameter x.2.2.1 ∧ x.1 0 < 0)) : v x = 0 := by
      rw [hv x hxM, if_neg hx]
    have hv2 {x} {i : ℕ} (hxM : x ∈ graphSet cubicGraph) (hx : v x i ≠ 0) :
        x.1 0 < 0 ∧ i = 0 ∧ v x i = √(2 / (3 * -x.1 0)) • τ := by
      have h1 : x.1 0 ^ 2 = birthParameter x.2.2.1 ∧ x.1 0 < 0 :=
        not_not.1 fun h => hx (congrFun (hv0 x hxM h) i)
      rw [hv x hxM, if_pos h1] at hx ⊢
      rcases eq_or_ne i 0 with rfl | hi
      · exact ⟨h1.2, rfl, Pi.single_eq_same _ _⟩
      · exact absurd (Pi.single_eq_of_ne hi _) hx
    have hpos {t : ℝ} (ht : t < 0) : 0 < 2 / (3 * -t) := div_pos two_pos (by linarith)
    refine ⟨fun x hxM => ?_, fun i => ?_⟩
    · by_cases hx : x.1 0 ^ 2 = birthParameter x.2.2.1
      · have h1 : 3 / 2 * (x.1 0 ^ 2 - birthParameter x.2.2.1) = 0 := by
          rw [hx, sub_self, mul_zero]
        rcases lt_trichotomy (x.1 0) 0 with ht | ht | ht
        · refine .inr (.inr (.inl ⟨h1, by linarith, hk, _, ?_, (hv x hxM).trans (if_pos ⟨hx, ht⟩)⟩))
          rw [Real.sq_sqrt (hpos ht).le]
          have := ht.ne
          field_simp
        · refine .inr (.inr (.inr ⟨h1, by rw [ht, mul_zero], hk, hv0 x hxM fun h => h.2.ne ht, 1,
            by norm_num, ?_⟩))
          rw [one_smul, hτ1, inv_one, one_smul]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          obtain ⟨h2, -, h3⟩ := hv2 hy.1 hy.2
          have h4 := Real.sqrt_pos.2 (hpos h2)
          rw [h3, norm_smul, hτ1, mul_one, Real.norm_of_nonneg h4.le, smul_smul,
            inv_mul_cancel₀ h4.ne', one_smul]
        · exact .inr (.inl ⟨h1, by linarith, by omega, hv0 x hxM fun h => h.2.not_gt ht⟩)
      · exact .inl ⟨by simpa [sub_eq_zero] using hx, hv0 x hxM fun h => hx h.1⟩
    · have h1 : ContinuousOn (fun x : Total 1 1 1 => √(2 / (3 * -x.1 0)) • τ)
          {x ∈ graphSet cubicGraph | v x i ≠ 0} := by
        have h2 : ContinuousOn (fun x : Total 1 1 1 => 2 / (3 * -x.1 0))
            {x ∈ graphSet cubicGraph | v x i ≠ 0} :=
          continuousOn_const.div (by fun_prop) fun x hx => by
            have := (hv2 hx.1 hx.2).1
            exact mul_ne_zero three_ne_zero (neg_ne_zero.2 this.ne)
        exact h2.sqrt.smul continuousOn_const
      exact h1.congr fun x hx => (hv2 hx.1 hx.2).2.2

end Cubic

end Published2.FramedFunction
