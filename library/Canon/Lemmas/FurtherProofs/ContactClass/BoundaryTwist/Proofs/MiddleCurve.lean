/-
The value of a cocycle on the middle curve of a surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCircles
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.Proofs.CurveValues

/-!
# The value on the middle curve

The middle curve of the frame of a surgery triangle runs next to the longitude and then next to the
meridian backwards.  So the value of a cocycle on it is conjugate to the product of the value on the
longitude and the inverse of that on the meridian.

## Main result

* `FurtherProofs.ContactClass.exists_circleValue_middle`
-/

open Set Topology Function FloerAnalysis FloerAnalysis.Surgery VanKampen
open scoped Manifold Real ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {H : Type*} [Group H]
  {Φ : ∀ a b : S, Path a b → H} {t : ℕ}

/-- The values on the axes of the torus. -/
theorem circleValue_axes (hΦ : IsCocycleOn univ Φ) (F : TriangleFrame S t) :
    circleValue Φ (graphCircle F.longitudeChart 0) = segOn Φ (fun u => F.torus (u, 0)) 0 1 ∧
      circleValue Φ (graphCircle F.meridianChart 0) = segOn Φ (fun v => F.torus (0, v)) 0 1 := by
  have hp := Real.two_pi_pos
  have hcont : ∀ x ∈ cross F.radius, ContinuousAt F.torus x := fun x hx =>
    (F.torus_isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt
  constructor
  · have hper : Periodic (fun s => F.longitudeChart (s, (0 : ℝ → ℝ) s)) (2 * π) :=
      F.periodic_longitudeChart (h := fun _ => 0) fun _ => ⟨0, by simp⟩
    have hF : Continuous fun u => F.torus (u, 0) := continuous_iff_continuousAt.2 fun u =>
      (hcont _ (F.longitude_mem_cross u)).comp (f := fun u : ℝ => (u, (0 : ℝ))) (by fun_prop)
    have h1 := hΦ.segOn_comp (a := 0) (b := 2 * π) (θ := fun s => s / (2 * π)) ordConnected_univ
      hF.continuousOn (fun _ _ => trivial) (by fun_prop) fun _ _ => trivial
    rw [zero_div, div_self hp.ne'] at h1
    rw [← h1]
    exact congrArg (fun f => segOn Φ f 0 (2 * π)) (funext fun s =>
      Manifold.circleDescent_exp hper s)
  · have hper : Periodic (fun s => F.meridianChart (s, (0 : ℝ → ℝ) s)) (2 * π) := fun s => by
      simp only [TriangleFrame.meridianChart, Pi.zero_apply, add_div, div_self hp.ne']
      simpa using F.torus_periodic ((0 : ℝ), s / (2 * π)) 0 1
    have hF : Continuous fun v => F.torus (0, v) := continuous_iff_continuousAt.2 fun v =>
      (hcont _ (F.meridian_mem_cross v)).comp (f := fun v : ℝ => ((0 : ℝ), v)) (by fun_prop)
    have h1 := hΦ.segOn_comp (a := 0) (b := 2 * π) (θ := fun s => s / (2 * π)) ordConnected_univ
      hF.continuousOn (fun _ _ => trivial) (by fun_prop) fun _ _ => trivial
    rw [zero_div, div_self hp.ne'] at h1
    rw [← h1]
    exact congrArg (fun f => segOn Φ f 0 (2 * π)) (funext fun s =>
      Manifold.circleDescent_exp hper s)

/-- The value on the middle curve, in the parameter of the diagonal. -/
theorem circleValue_middle_eq (hΦ : IsCocycleOn univ Φ) (F : TriangleFrame S t) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1) (hr : ε ≤ F.radius) :
    circleValue Φ (F.middleSystem hε hε' (Fin.last t)) =
      segOn Φ (fun s => F.torus (squeeze (1 / 8) ε s, squeeze (1 / 8) ε (3 / 10 - s))) 0 1 := by
  have hp := Real.two_pi_pos
  have hη : (0 : ℝ) < 1 / 8 := by norm_num
  have hη' : (1 / 8 : ℝ) < 1 / 2 := by norm_num
  have hcont : ∀ x ∈ cross F.radius, ContinuousAt F.torus x := fun x hx =>
    (F.torus_isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt
  have hqc : Continuous (squeeze (1 / 8) ε) := (contDiff_squeeze hη hη').continuous
  have hqs : ∀ (s : ℝ) (m : ℤ), |s - m| < 3 / 8 → squeeze (1 / 8) ε s = m + ε * (s - m) :=
    fun s m h => squeeze_of_abs_le hη hη' (h.trans_le (by norm_num))
  have q0 : squeeze (1 / 8) ε 0 = 0 := by simpa using hqs 0 0 (by norm_num)
  have q1 : squeeze (1 / 8) ε 1 = 1 := by simpa using hqs 1 1 (by norm_num)
  set h := diagonalHeight hη hη' hε hε' (3 / 10)
  have hper : Periodic (fun s => F.longitudeChart (s, h (s / (2 * π)))) (2 * π) :=
    F.periodic_longitudeChart fun u => ⟨-1, by
      have := diagonalHeight_add_intCast hη hη' hε hε' (3 / 10) u 1
      push_cast at this ⊢
      linarith⟩
  have hF : Continuous fun u => F.torus (u, h u) := continuous_iff_continuousAt.2 fun u =>
    (hcont _ (diagonalHeight_mem_cross hη hη' hε hε' (by norm_num) (by norm_num) hr u)).comp
      (f := fun u => (u, h u)) (by
        have := (contDiff_diagonalHeight hη hη' hε hε' (3 / 10)).continuous
        fun_prop)
  have h1 := hΦ.segOn_comp (a := 0) (b := 2 * π) (θ := fun s => s / (2 * π)) ordConnected_univ
    hF.continuousOn (fun _ _ => trivial) (by fun_prop) fun _ _ => trivial
  have h2 := hΦ.segOn_comp (a := 0) (b := 1) (θ := squeeze (1 / 8) ε) ordConnected_univ
    hF.continuousOn (fun _ _ => trivial) hqc.continuousOn fun _ _ => trivial
  rw [zero_div, div_self hp.ne'] at h1
  rw [q0, q1, ← h1] at h2
  simp only [h, diagonalHeight_squeeze] at h2
  rw [h2]
  refine congrArg (fun f => segOn Φ f 0 (2 * π)) (funext fun s => ?_)
  show F.middleSystem hε hε' (Fin.last t) (Circle.exp s) = _
  rw [TriangleFrame.middleSystem, Fin.snoc_last]
  exact Manifold.circleDescent_exp hper s

/-- The points of the segment that joins a point to the corner. -/
theorem segment_mem {r w s : ℝ} (hw : |w| < r) (hs : s ∈ uIcc (0 : ℝ) 1) :
    (1 - s) * w ∈ Ioo (-r) r := by
  rw [uIcc_of_le zero_le_one] at hs
  refine abs_lt.1 ?_
  rw [abs_mul, abs_of_nonneg (by linarith [hs.2])]
  nlinarith [hs.1, hs.2, abs_nonneg w]

omit [ChartedSpace ℂ S] in
/-- A path next to the first axis, closed up at the corner. -/
theorem segOn_next_to_axis (hΦ : IsCocycleOn univ Φ) {τ : ℝ × ℝ → S} {r m : ℝ} {P : ℝ → ℝ × ℝ}
    (hτ : ContinuousOn τ (univ ×ˢ Ioo (-r) r)) (hP : Continuous P)
    (hPr : ∀ s ∈ uIcc 0 m, |(P s).2| < r) (h0 : (P 0).1 = 0) :
    segOn Φ (fun s => τ (P s)) 0 m *
        segOn Φ (fun s => τ ((P m).1 + s * (1 - (P m).1), (1 - s) * (P m).2)) 0 1 =
      segOn Φ (fun s => τ (0, s)) (P 0).2 0 * segOn Φ (fun s => τ (s, 0)) 0 1 := by
  have hv := hPr 0 left_mem_uIcc
  have hr : 0 < r := (abs_nonneg _).trans_lt hv
  have hK := convex_univ.prod (convex_Ioo (-r) r) (𝕜 := ℝ) (s := (univ : Set ℝ))
  have hL : MapsTo (fun s => (s, (1 - s) * (P 0).2)) (uIcc (0 : ℝ) 1) (univ ×ˢ Ioo (-r) r) :=
    fun s hs => ⟨trivial, segment_mem hv hs⟩
  have e1 := hΦ.segOn_comp_mul_segOn_comp hK hτ
    (fun _ _ => trivial) (c₁ := P) (a₁ := 0) (b₁ := m)
    (c₂ := fun s => ((P m).1 + s * (1 - (P m).1), (1 - s) * (P m).2)) (a₂ := 0) (b₂ := 1)
    (c₃ := fun s => (s, (1 - s) * (P 0).2)) (a₃ := 0) (b₃ := 1) hP.continuousOn (by fun_prop)
    (by fun_prop) (fun s hs => ⟨trivial, abs_lt.1 (hPr s hs)⟩)
    (fun s hs => ⟨trivial, segment_mem (hPr m right_mem_uIcc) hs⟩) hL
    (by simp) (by simp [Prod.ext_iff, h0]) (by simp)
  have e2 := hΦ.segOn_comp_mul_segOn_comp hK hτ
    (fun _ _ => trivial) (c₁ := fun s => (0, s)) (a₁ := (P 0).2) (b₁ := 0)
    (c₂ := fun s => (s, 0)) (a₂ := 0) (b₂ := 1) (c₃ := fun s => (s, (1 - s) * (P 0).2)) (a₃ := 0)
    (b₃ := 1) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun s hs => ⟨trivial, ordConnected_Ioo.uIcc_subset (abs_lt.1 hv) ⟨by linarith, hr⟩ hs⟩)
    (fun s _ => ⟨trivial, by dsimp only; linarith, hr⟩) hL rfl (by simp) (by simp)
  exact e1.trans e2.symm

omit [ChartedSpace ℂ S] in
/-- A path next to the second axis, begun at the corner. -/
theorem segOn_next_to_axis' (hΦ : IsCocycleOn univ Φ) {τ : ℝ × ℝ → S} {r m : ℝ} {P : ℝ → ℝ × ℝ}
    (hτ : ContinuousOn τ (Ioo (1 - r) (1 + r) ×ˢ univ)) (hP : Continuous P)
    (hPr : ∀ s ∈ uIcc m 1, |(P s).1 - 1| < r) (h1 : (P 1).1 = 1) :
    segOn Φ (fun s => τ ((P m).1 + s * (1 - (P m).1), (1 - s) * (P m).2)) 0 1 *
        segOn Φ (fun s => τ (1, s)) 0 (P 1).2 = segOn Φ (fun s => τ (P s)) m 1 := by
  have hm := hPr m left_mem_uIcc
  have hr : 0 < r := (abs_nonneg _).trans_lt hm
  refine hΦ.segOn_comp_mul_segOn_comp
    ((convex_Ioo (1 - r) (1 + r)).prod (convex_univ (𝕜 := ℝ) (E := ℝ))) hτ (fun _ _ => trivial)
    (c₁ := fun s => ((P m).1 + s * (1 - (P m).1), (1 - s) * (P m).2)) (a₁ := 0) (b₁ := 1)
    (c₂ := fun s => (1, s)) (a₂ := 0) (b₂ := (P 1).2) (c₃ := P)
    (a₃ := m) (b₃ := 1) (by fun_prop) (by fun_prop) hP.continuousOn (fun s hs => ⟨?_, trivial⟩)
    (fun s _ => ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩, trivial⟩)
    (fun s hs => ⟨?_, trivial⟩) (by simp) (by simp) (by simp [Prod.ext_iff, h1])
  · have := segment_mem hm hs
    constructor <;> dsimp only <;> linarith [this.1, this.2]
  · have := abs_lt.1 (hPr s hs)
    constructor <;> linarith [this.1, this.2]

/-- **The value on the middle curve.** -/
theorem exists_circleValue_middle (hΦ : IsCocycleOn univ Φ) (F : TriangleFrame S t) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1) (hr : ε ≤ F.radius) :
    ∃ a : H, circleValue Φ (F.middleSystem hε hε' (Fin.last t)) =
      a * (circleValue Φ (graphCircle F.longitudeChart 0) *
        (circleValue Φ (graphCircle F.meridianChart 0))⁻¹) * a⁻¹ := by
  have hη : (0 : ℝ) < 1 / 8 := by norm_num
  have hη' : (1 / 8 : ℝ) < 1 / 2 := by norm_num
  have hrad := F.radius_pos
  have hcont : ∀ x ∈ cross F.radius, ContinuousAt F.torus x := fun x hx =>
    (F.torus_isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt
  set q : ℝ → ℝ := squeeze (1 / 8) ε with hq
  have hqc : Continuous q := (contDiff_squeeze hη hη').continuous
  have hqs : ∀ (s : ℝ) (m : ℤ), |s - m| < 3 / 8 → q s = m + ε * (s - m) := fun s m h =>
    squeeze_of_abs_le hη hη' (h.trans_le (by norm_num))
  have q0 : q 0 = 0 := by simpa using hqs 0 0 (by norm_num)
  have q1 : q 1 = 1 := by simpa using hqs 1 1 (by norm_num)
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = q (3 / 10) := ⟨_, rfl⟩
  have hv₁ : q (3 / 10 - 1) = v - 1 := by
    have h1 := hqs (3 / 10 - 1) (-1) (by norm_num [abs_lt])
    have h2 := hqs (3 / 10) 0 (by norm_num [abs_lt])
    push_cast at h1 h2
    linarith
  have hPc : Continuous fun s => (q s, q (3 / 10 - s)) := by fun_prop
  -- the two halves of the middle curve
  have hlow : ∀ s ∈ uIcc 0 (13 / 20 : ℝ), |q (3 / 10 - s)| < F.radius := fun s hs => by
    rw [uIcc_of_le (by norm_num)] at hs
    have h1 : |3 / 10 - s| ≤ 7 / 20 := abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have := hqs (3 / 10 - s) 0 (by simpa using h1.trans_lt (by norm_num))
    simp only [Int.cast_zero, zero_add, sub_zero] at this
    rw [this, abs_mul, abs_of_pos hε]
    nlinarith
  have hright : ∀ s ∈ uIcc (13 / 20 : ℝ) 1, |q s - 1| < F.radius := fun s hs => by
    rw [uIcc_of_le (by norm_num)] at hs
    have h1 : |s - 1| ≤ 7 / 20 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have := hqs s 1 (by simpa using h1.trans_lt (by norm_num))
    simp only [Int.cast_one] at this
    rw [this, add_sub_cancel_left, abs_mul, abs_of_pos hε]
    nlinarith
  have e1 := segOn_next_to_axis hΦ (r := F.radius) (fun x hx =>
    (hcont x (mem_cross.2 (Or.inr ⟨0, by simpa using abs_lt.2 hx.2⟩))).continuousWithinAt) hPc
    hlow q0
  have e2 := segOn_next_to_axis' hΦ (r := F.radius) (fun x hx =>
    (hcont x (mem_cross.2 (Or.inl ⟨1, by
      rw [Int.cast_one, abs_lt]
      constructor <;> linarith [hx.1.1, hx.1.2]⟩))).continuousWithinAt) hPc hright q1
  have hP : Continuous fun s => F.torus (q s, q (3 / 10 - s)) := by
    refine continuous_iff_continuousAt.2 fun s =>
      (hcont _ ?_).comp (f := fun s => (q s, q (3 / 10 - s))) hPc.continuousAt
    have := diagonalHeight_mem_cross hη hη' hε hε' (c := 3 / 10) (by norm_num) (by norm_num) hr
      (q s)
    rwa [diagonalHeight_squeeze] at this
  have e3 := hΦ.segOn_mul_segOn (a := 0) (b := 13 / 20) (c := 1) ordConnected_univ hP.continuousOn
    (fun _ _ => trivial) trivial trivial trivial
  -- the meridian, run through backwards
  have hm : Continuous fun s => F.torus (0, s) := continuous_iff_continuousAt.2 fun s =>
    (hcont _ (F.meridian_mem_cross s)).comp (f := fun v : ℝ => ((0 : ℝ), v)) (by fun_prop)
  have hmp : Periodic (fun s => F.torus (0, s)) 1 := fun s => by
    simpa using F.torus_periodic ((0 : ℝ), s) 0 1
  have hm1 : (fun s => F.torus (1, s)) = fun s => F.torus (0, s) := funext fun s => by
    simpa using F.torus_periodic ((0 : ℝ), s) 1 0
  have e4 := hΦ.segOn_mul_segOn (a := 0) (b := -1) (c := v - 1) ordConnected_univ hm.continuousOn
    (fun _ _ => trivial) trivial trivial trivial
  have e5 := segOn_add_period hΦ hm (fun _ => trivial) hmp (-1) 0 v
  have e6 := segOn_add_period hΦ hm (fun _ => trivial) hmp (-1) 0 1
  have e7 := segOn_symm hΦ hm (fun _ => trivial) 0 v
  have e8 := segOn_symm hΦ hm (fun _ => trivial) (-1) 0
  obtain ⟨h1, h2⟩ := circleValue_axes hΦ F
  simp only [sub_zero, ← hv, hv₁, hm1] at e1 e2
  have e9 : segOn Φ (fun s => F.torus (0, s)) (-1) (v - 1) =
      segOn Φ (fun s => F.torus (0, s)) 0 v := by
    rw [← e5]
    congr 1 <;> push_cast <;> ring
  have e10 : segOn Φ (fun s => F.torus (0, s)) (-1) 0 =
      segOn Φ (fun s => F.torus (0, s)) 0 1 := by
    rw [← e6]
    congr 1 <;> push_cast <;> ring
  refine ⟨segOn Φ (fun s => F.torus (0, s)) v 0, ?_⟩
  rw [circleValue_middle_eq hΦ F hε hε' hr, ← e3, ← e2, ← mul_assoc, e1, ← e4, e8, e9, e10, e7, h1,
    h2]
  group

end FurtherProofs.ContactClass

end
