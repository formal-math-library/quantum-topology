/-
The curtains under the arches of a link in grid position, rolled up around the Clifford torus.
-/
import Canon.Lemmas.FloerAnalysis.Grid.TorusEmbedding
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Manifold3.PushedArc
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.CliffordTorusChart

/-!
# Curtains of a rolled grid link

A link in grid position has an arch over every vertical segment and an arch under every
horizontal one.  The curtain between an arch and its segment is a disc, and the rolling map
carries these discs into the two solid tori of the three-sphere.  The discs of the vertical
segments lie in the first solid torus and show that there the rolled link consists of unknotted
arcs; the discs of the horizontal segments do the same in the second.

## Main results

* `FloerAnalysis.Grid.exists_rolled_crossing`: at an `O` the rolled link leaves the first solid
  torus and at an `X` it comes back.
* `FloerAnalysis.Grid.carrier_inter_torus`: it meets the torus in the centres of the decorated
  squares.
* `FloerAnalysis.Grid.exists_lowerDiscs`, `FloerAnalysis.Grid.exists_upperDiscs`: the curtains.
-/

open scoped Manifold Real ContDiff
open Set Metric

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open _root_.FloerAnalysis.Grid
open _root_.Grid (Diagram)
open FurtherProofs.RationalSurgery.Manifold3 (cliffordLowerSide cliffordUpperSide)
open Grid.Diagram (IsGridCurve partLength_pos)

/-- A point of the picture is placed in the first solid torus exactly when its height is not
negative. -/
theorem rollMap_mem_cliffordLowerSide (n : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    rollMap n v ∈ cliffordLowerSide ↔ 0 ≤ v 2 :=
  rollMap_mem_lower_iff n v

/-- A point of the picture is placed in the second solid torus exactly when its height is not
positive. -/
theorem rollMap_mem_cliffordUpperSide (n : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    rollMap n v ∈ cliffordUpperSide ↔ v 2 ≤ 0 :=
  rollMap_mem_upper_iff n v

/-- The centre, in the plane of the picture, of the square of column `j` and row `r`. -/
noncomputable def squareMid {n : ℕ} (j r : Fin n) : EuclideanSpace ℝ (Fin 3) :=
  !₂[((j : ℕ) : ℝ) + 1 / 2, ((r : ℕ) : ℝ) + 1 / 2, 0]

/-- A function with derivative of one sign separates the points of a closed interval and has its
values between those at the two ends. -/
theorem injOn_and_mem_uIcc_of_mul_deriv_pos {f : ℝ → ℝ} {a b d : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hd : ∀ s ∈ Ioo a b, 0 < d * deriv f s) :
    InjOn f (Icc a b) ∧ ∀ s ∈ Icc a b, f s ∈ uIcc (f a) (f b) := by
  have ha := left_mem_Icc.2 hab
  have hb := right_mem_Icc.2 hab
  rcases lt_trichotomy d 0 with h | h | h
  · have hm : StrictAntiOn f (Icc a b) := strictAntiOn_of_deriv_neg (convex_Icc a b)
      hf.continuousOn fun s hs => by
        have := hd s (by rwa [interior_Icc] at hs)
        by_contra hc
        nlinarith [not_lt.1 hc]
    exact ⟨hm.injOn, fun s hs => by
      rw [uIcc_of_ge (hm.antitoneOn ha hb hab)]
      exact ⟨hm.antitoneOn hs hb hs.2, hm.antitoneOn ha hs hs.1⟩⟩
  · subst h
    have hno : ∀ s, s ∉ Ioo a b := fun s hs => by simpa using hd s hs
    have hab' : a = b := by
      by_contra hne
      obtain ⟨s, hs⟩ := exists_between (lt_of_le_of_ne hab hne)
      exact hno s ⟨hs.1, hs.2⟩
    subst hab'
    rw [Icc_self]
    exact ⟨injOn_singleton _ _, fun s hs => by rw [mem_singleton_iff.1 hs]; exact left_mem_uIcc⟩
  · have hm : StrictMonoOn f (Icc a b) := strictMonoOn_of_deriv_pos (convex_Icc a b)
      hf.continuousOn fun s hs => by
        have := hd s (by rwa [interior_Icc] at hs)
        by_contra hc
        nlinarith [not_lt.1 hc]
    exact ⟨hm.injOn, fun s hs => by
      rw [uIcc_of_le (hm.monotoneOn ha hb hab)]
      exact ⟨hm.monotoneOn ha hs hs.1, hm.monotoneOn hs hb hs.2⟩⟩

/-- The parameter over a point of the closed interval `[-1, 1]`. -/
noncomputable def curtainParam (a b x : ℝ) : ℝ := a + (x + 1) / 2 * (b - a)

/-- The point of the curtain under an arch with the parameter `u` of the upper half disc. -/
noncomputable def curtainPoint (c : ℝ → EuclideanSpace ℝ (Fin 3)) (a b : ℝ) (u : ℂ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[c (curtainParam a b u.re) 0, c (curtainParam a b u.re) 1,
    c (curtainParam a b u.re) 2 * (u.im / √(1 - u.re ^ 2))]

/-- The parameter lies on the interval. -/
theorem curtainParam_mem {a b x : ℝ} (hab : a < b) (hx : |x| ≤ 1) :
    curtainParam a b x ∈ Icc a b := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  unfold curtainParam
  constructor <;> nlinarith

/-- **The curtain under an arch.**  If on `[a, b]` the height of the curve `c` has the sign `σ`
inside and vanishes at the ends and the first two coordinates separate the parameters, the
curtain between the arch and its shadow is rolled to an embedded disc. -/
theorem exists_curtain {n : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin 3)} {a b σ : ℝ} (hab : a < b)
    (hc : Continuous c)
    (hbox : ∀ s ∈ Icc a b, c s 0 ∈ Ioo 0 (n : ℝ) ∧ c s 1 ∈ Ioo 0 (n : ℝ))
    (hinj : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, c s 0 = c t 0 → c s 1 = c t 1 → s = t)
    (hσ : ∀ s ∈ Ioo a b, 0 < σ * c s 2) (ha : c a 2 = 0) (hb : c b 2 = 0) :
    ∃ D : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Topology.IsEmbedding D ∧ (∀ s ∈ Icc a b, rollMap n (c s) ∈ range D) ∧
      ∀ x : closedBall (0 : ℂ) 1, ∃ v : EuclideanSpace ℝ (Fin 3), D x = rollMap n v ∧
        0 ≤ σ * v 2 ∧ (∃ s ∈ Icc a b, v 0 = c s 0 ∧ v 1 = c s 1) ∧
        (v 2 = 0 ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
        (v ∈ c '' Icc a b ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) := by
  set T : Set ℂ := {u | ‖u‖ ≤ 1 ∧ 0 ≤ u.im} with hT
  have hre : ∀ u ∈ T, |u.re| ≤ 1 := fun u hu => (Complex.abs_re_le_norm u).trans hu.1
  have him : ∀ u ∈ T, 0 ≤ u.im ∧ u.im ≤ √(1 - u.re ^ 2) := fun u hu =>
    ⟨hu.2, (le_abs_self _).trans (Manifold3.abs_im_le_sqrt hu.1)⟩
  have hratio : ∀ u ∈ T, 0 ≤ u.im / √(1 - u.re ^ 2) ∧ u.im / √(1 - u.re ^ 2) ≤ 1 := fun u hu =>
    ⟨div_nonneg (him u hu).1 (Real.sqrt_nonneg _),
      div_le_one_of_le₀ (him u hu).2 (Real.sqrt_nonneg _)⟩
  have hmem : ∀ u ∈ T, curtainParam a b u.re ∈ Icc a b := fun u hu =>
    curtainParam_mem hab (hre u hu)
  -- inside the interval the height is not zero, at the ends the point is an end of the diameter
  have hinner : ∀ u ∈ T, |u.re| < 1 →
      0 < σ * c (curtainParam a b u.re) 2 ∧ 0 < √(1 - u.re ^ 2) := by
    intro u hu h1
    obtain ⟨h2, h3⟩ := abs_lt.1 h1
    refine ⟨hσ _ ⟨?_, ?_⟩, Real.sqrt_pos.2 (by nlinarith)⟩
    · unfold curtainParam; nlinarith
    · unfold curtainParam; nlinarith
  have houter : ∀ u ∈ T, ¬|u.re| < 1 →
      c (curtainParam a b u.re) 2 = 0 ∧ u.im = 0 ∧ ‖u‖ = 1 := by
    intro u hu h1
    have h2 : |u.re| = 1 := le_antisymm (hre u hu) (not_lt.1 h1)
    have h3 : u.im = 0 := by
      have h4 := (Manifold3.norm_le_one_iff_sq u).1 hu.1
      have h5 : u.re ^ 2 = 1 := by rw [← sq_abs, h2, one_pow]
      nlinarith
    refine ⟨?_, h3, ?_⟩
    · rcases (abs_eq zero_le_one).1 h2 with h | h
      · rw [h]; simpa [curtainParam] using hb
      · rw [h]; simpa [curtainParam] using ha
    · rw [Manifold3.norm_eq_one_iff_sq, h3, ← sq_abs, h2]; norm_num
  have hcomp : ∀ i : Fin 3, Continuous fun s => c s i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hc
  have hpar : Continuous fun u : ℂ => curtainParam a b u.re := by
    unfold curtainParam; fun_prop
  -- the height of the curtain is continuous: it is squeezed at the two ends of the diameter
  have hthird : ContinuousOn
      (fun u : ℂ => c (curtainParam a b u.re) 2 * (u.im / √(1 - u.re ^ 2))) T := by
    intro u hu
    by_cases h1 : |u.re| < 1
    · refine (ContinuousAt.mul ((hcomp 2).comp hpar).continuousAt
        (ContinuousAt.div Complex.continuous_im.continuousAt ?_ (hinner u hu h1).2.ne'))
          |>.continuousWithinAt
      exact (Real.continuous_sqrt.comp
        (continuous_const.sub (Complex.continuous_re.pow 2))).continuousAt
    · have h0 := (houter u hu h1).1
      change Filter.Tendsto _ _ _
      simp only [h0, zero_mul]
      refine squeeze_zero_norm' (a := fun w : ℂ => |c (curtainParam a b w.re) 2|) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with w hw
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hratio w hw).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (hratio w hw).2
      · have h3 := (continuous_abs.comp ((hcomp 2).comp hpar)).continuousWithinAt
          (s := T) (x := u)
        simpa [ContinuousWithinAt, Function.comp_def, h0] using h3
  have hcont : ContinuousOn (curtainPoint c a b) T := by
    have h : ContinuousOn (fun u : ℂ => (WithLp.toLp 2 ![c (curtainParam a b u.re) 0,
        c (curtainParam a b u.re) 1,
        c (curtainParam a b u.re) 2 * (u.im / √(1 - u.re ^ 2))] :
          EuclideanSpace ℝ (Fin 3))) T := by
      refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      fin_cases i
      · exact ((hcomp 0).comp hpar).continuousOn
      · exact ((hcomp 1).comp hpar).continuousOn
      · exact hthird
    exact h
  have hinjT : InjOn (curtainPoint c a b) T := by
    intro u hu w hw h
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp only [curtainPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2
    have hs := hinj _ (hmem u hu) _ (hmem w hw) e0 e1
    have hr : u.re = w.re := by
      unfold curtainParam at hs
      nlinarith
    by_cases h1 : |u.re| < 1
    · obtain ⟨h2, h3⟩ := hinner u hu h1
      have h4 : c (curtainParam a b u.re) 2 ≠ 0 := fun h5 => by simp [h5] at h2
      rw [← hs, ← hr] at e2
      exact Complex.ext hr ((div_left_inj' h3.ne').1 (mul_left_cancel₀ h4 e2))
    · exact Complex.ext hr (((houter u hu h1).2.1).trans ((houter w hw (hr ▸ h1)).2.1).symm)
  have hboxT : ∀ u ∈ T, curtainPoint c a b u ∈
      {v : EuclideanSpace ℝ (Fin 3) | v 0 ∈ Ioo 0 (n : ℝ) ∧ v 1 ∈ Ioo 0 (n : ℝ)} := fun u hu => by
    simpa [curtainPoint] using hbox _ (hmem u hu)
  have hxle : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ ≤ 1 := fun x => mem_closedBall_zero_iff.1 x.2
  have hfold : ∀ x : closedBall (0 : ℂ) 1, Manifold3.foldDisc x ∈ T := fun x =>
    Manifold3.foldDisc_mem (hxle x)
  refine ⟨fun x => rollMap n (curtainPoint c a b (Manifold3.foldDisc x)), ?_, ?_, fun x => ?_⟩
  · refine (Continuous.isClosedEmbedding ((contMDiff_rollMap n).continuous.comp
      (hcont.comp_continuous (Manifold3.continuous_foldDisc.comp continuous_subtype_val) hfold))
      fun x y hxy => ?_).isEmbedding
    exact Subtype.ext (Manifold3.injective_foldDisc (hinjT (hfold x) (hfold y)
      (injOn_rollMap n (hboxT _ (hfold x)) (hboxT _ (hfold y)) hxy)))
  · intro s hs
    set t : ℝ := 2 * (s - a) / (b - a) - 1 with ht
    have hba : (0 : ℝ) < b - a := sub_pos.2 hab
    have htI : t ∈ Icc (-1 : ℝ) 1 := by
      constructor
      · have : 0 ≤ 2 * (s - a) / (b - a) := div_nonneg (by linarith [hs.1]) hba.le
        linarith
      · have : 2 * (s - a) / (b - a) ≤ 2 := by
          rw [div_le_iff₀ hba]; linarith [hs.2]
        linarith
    have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [htI.1, htI.2]
    set v : ℂ := ⟨t, √(1 - t ^ 2)⟩ with hv
    have hv1 : ‖v‖ = 1 := by
      rw [Manifold3.norm_eq_one_iff_sq]
      simp [hv, Real.sq_sqrt ht2]
    refine ⟨⟨(starRingEnd ℂ) v, by rw [mem_closedBall_zero_iff, RCLike.norm_conj, hv1]⟩, ?_⟩
    change rollMap n (curtainPoint c a b (Manifold3.foldDisc ((starRingEnd ℂ) v))) = _
    rw [Manifold3.foldDisc_conj hv1 (Real.sqrt_nonneg _)]
    have hp : curtainParam a b t = s := by
      unfold curtainParam
      rw [ht]; field_simp; ring
    refine congrArg _ ?_
    ext i
    fin_cases i
    · simp [curtainPoint, hv, hp]
    · simp [curtainPoint, hv, hp]
    · simp only [curtainPoint, hv]
      by_cases h0 : 0 < 1 - t ^ 2
      · simp [hp, div_self (Real.sqrt_pos.2 h0).ne']
      · have h00 : 1 - t ^ 2 = 0 := le_antisymm (not_lt.1 h0) ht2
        have h2 : c s 2 = 0 := by
          rcases mul_eq_zero.1 (show (1 - t) * (1 + t) = 0 by linarith) with h | h
          · rw [← hp, show t = 1 by linarith]; simpa [curtainParam] using hb
          · rw [← hp, show t = -1 by linarith]; simpa [curtainParam] using ha
        simp [hp, h2]
  · set u := Manifold3.foldDisc (x : ℂ) with hu
    have huT : u ∈ T := hfold x
    refine ⟨curtainPoint c a b u, rfl, ?_, ⟨_, hmem u huT, rfl, rfl⟩, ?_, ?_⟩
    · by_cases h1 : |u.re| < 1
      · have := mul_nonneg (hinner u huT h1).1.le (hratio u huT).1
        simpa [curtainPoint, mul_assoc] using this
      · simp [curtainPoint, (houter u huT h1).1]
    · rw [← Manifold3.foldDisc_im_eq_zero_iff (hxle x)]
      by_cases h1 : |u.re| < 1
      · obtain ⟨h2, h3⟩ := hinner u huT h1
        have h4 : c (curtainParam a b u.re) 2 ≠ 0 := fun h5 => by simp [h5] at h2
        simp [curtainPoint, h4, h3.ne', ← hu]
      · simp [curtainPoint, (houter u huT h1).1, (houter u huT h1).2.1, ← hu]
    · rw [← Manifold3.norm_foldDisc_eq_one_iff (hxle x)]
      change _ ↔ ‖u‖ = 1
      constructor
      · rintro ⟨s, hs, hsv⟩
        have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hsv
        have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hsv
        have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hsv
        simp only [curtainPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          at e0 e1 e2
        rw [hinj s hs _ (hmem u huT) e0 e1] at e2
        by_cases h1 : |u.re| < 1
        · obtain ⟨h2, h3⟩ := hinner u huT h1
          have h4 : c (curtainParam a b u.re) 2 ≠ 0 := fun h5 => by simp [h5] at h2
          have h5 : u.im / √(1 - u.re ^ 2) = 1 := mul_left_cancel₀ h4 (by linarith)
          rw [div_eq_one_iff_eq h3.ne'] at h5
          rw [Manifold3.norm_eq_one_iff_sq, h5,
            Real.sq_sqrt (by nlinarith [(abs_lt.1 h1).1, (abs_lt.1 h1).2])]
          ring
        · exact (houter u huT h1).2.2
      · intro h
        refine ⟨_, hmem u huT, ?_⟩
        by_cases h1 : |u.re| < 1
        · obtain ⟨-, h3⟩ := hinner u huT h1
          have h5 : u.im = √(1 - u.re ^ 2) := by
            rw [show 1 - u.re ^ 2 = u.im ^ 2 by
              linarith [(Manifold3.norm_eq_one_iff_sq u).1 h], Real.sqrt_sq huT.2]
          ext i
          fin_cases i <;> simp [curtainPoint, h5, div_self h3.ne']
        · ext i
          fin_cases i <;> simp [curtainPoint, (houter u huT h1).1]

section GridCurve

variable {n : ℕ} {G : Diagram n} {i : Fin n} {c : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A coordinate of the centre of a square is inside the picture. -/
theorem natCast_add_half_mem (j : Fin n) : ((j : ℕ) : ℝ) + 1 / 2 ∈ Ioo 0 (n : ℝ) := by
  have h : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  exact ⟨by positivity, by linarith⟩

/-- The data of the vertical segment with index `q` of a curve in grid position: it stands over
the line of one column, inside the picture, and its height is positive inside. -/
theorem vertical_part (h : G.IsGridCurve i c) (hc : ContDiff ℝ ∞ c) (q : ℤ) :
    (∀ s ∈ Icc (2 * q * (π / Function.minimalPeriod G.next i))
        ((2 * q + 1) * (π / Function.minimalPeriod G.next i)),
      c s 0 = ((G.next ^ q) i : ℕ) + 1 / 2 ∧ c s 1 ∈ Ioo 0 (n : ℝ) ∧ 0 ≤ c s 2) ∧
    InjOn (fun s => c s 1) (Icc (2 * q * (π / Function.minimalPeriod G.next i))
      ((2 * q + 1) * (π / Function.minimalPeriod G.next i))) := by
  have he := partLength_pos G i
  have hy : Continuous fun s => c s 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hc.continuous
  have hab : 2 * q * (π / Function.minimalPeriod G.next i) ≤
      (2 * q + 1) * (π / Function.minimalPeriod G.next i) := by nlinarith
  obtain ⟨h1, h2⟩ := injOn_and_mem_uIcc_of_mul_deriv_pos hab hy
    fun s hs => ((h q).2.1 s hs).1
  refine ⟨fun s hs => ⟨(h q).1 s hs, ?_, ?_⟩, h1⟩
  · have h3 := h2 s hs
    rw [(h.apply_even q).2, (h.apply_odd q).2] at h3
    exact ordConnected_Ioo.uIcc_subset (natCast_add_half_mem _) (natCast_add_half_mem _) h3
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
    · exact (h.apply_two_even hc.continuous q).ge
    · exact (h.apply_two_odd hc.continuous q).ge
    · exact ((h q).2.1 s hs').2.le

/-- The data of the horizontal segment with index `q` of a curve in grid position: it stands
under the line of one row, inside the picture, and its height is negative inside. -/
theorem horizontal_part (h : G.IsGridCurve i c) (hc : ContDiff ℝ ∞ c) (q : ℤ) :
    (∀ s ∈ Icc ((2 * q + 1) * (π / Function.minimalPeriod G.next i))
        ((2 * q + 2) * (π / Function.minimalPeriod G.next i)),
      c s 1 = (G.O ((G.next ^ q) i) : ℕ) + 1 / 2 ∧ c s 0 ∈ Ioo 0 (n : ℝ) ∧ c s 2 ≤ 0) ∧
    InjOn (fun s => c s 0) (Icc ((2 * q + 1) * (π / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (π / Function.minimalPeriod G.next i))) := by
  have he := partLength_pos G i
  have hy : Continuous fun s => c s 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hc.continuous
  have hab : (2 * q + 1) * (π / Function.minimalPeriod G.next i) ≤
      (2 * q + 2) * (π / Function.minimalPeriod G.next i) := by nlinarith
  obtain ⟨h1, h2⟩ := injOn_and_mem_uIcc_of_mul_deriv_pos hab hy
    fun s hs => ((h q).2.2.2 s hs).1
  have hend : (2 * q + 2) * (π / Function.minimalPeriod G.next i) =
      2 * ((q + 1 : ℤ) : ℝ) * (π / Function.minimalPeriod G.next i) := by push_cast; ring
  refine ⟨fun s hs => ⟨(h q).2.2.1 s hs, ?_, ?_⟩, h1⟩
  · have h3 := h2 s hs
    rw [(h.apply_odd q).1, hend, (h.apply_even (q + 1)).1] at h3
    exact ordConnected_Ioo.uIcc_subset (natCast_add_half_mem _) (natCast_add_half_mem _) h3
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
    · exact (h.apply_two_odd hc.continuous q).le
    · rw [hend]; exact (h.apply_two_even hc.continuous (q + 1)).le
    · exact ((h q).2.2.2 s hs').2.le

/-- Every parameter lies on a vertical or on a horizontal segment. -/
theorem exists_mem_part (G : Diagram n) (i : Fin n) (s : ℝ) :
    ∃ q : ℤ, s ∈ Icc (2 * q * (π / Function.minimalPeriod G.next i))
        ((2 * q + 1) * (π / Function.minimalPeriod G.next i)) ∨
      s ∈ Icc ((2 * q + 1) * (π / Function.minimalPeriod G.next i))
        ((2 * q + 2) * (π / Function.minimalPeriod G.next i)) := by
  have he := partLength_pos G i
  set e := π / Function.minimalPeriod G.next i
  have h1 := Int.floor_le (s / (2 * e))
  have h2 := Int.lt_floor_add_one (s / (2 * e))
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  refine ⟨⌊s / (2 * e)⌋, ?_⟩
  by_cases h3 : s ≤ (2 * (⌊s / (2 * e)⌋ : ℝ) + 1) * e
  · exact Or.inl ⟨by linarith, h3⟩
  · exact Or.inr ⟨(not_le.1 h3).le, by linarith⟩

/-- **A curve in grid position stays inside the picture.** -/
theorem mem_box (h : G.IsGridCurve i c) (hc : ContDiff ℝ ∞ c) (s : ℝ) :
    c s 0 ∈ Ioo 0 (n : ℝ) ∧ c s 1 ∈ Ioo 0 (n : ℝ) := by
  obtain ⟨q, hs | hs⟩ := exists_mem_part G i s
  · obtain ⟨h1, h2, -⟩ := (vertical_part h hc q).1 s hs
    exact ⟨h1 ▸ natCast_add_half_mem _, h2⟩
  · obtain ⟨h1, h2, -⟩ := (horizontal_part h hc q).1 s hs
    exact ⟨h2, h1 ▸ natCast_add_half_mem _⟩

/-- Two segments of one curve over the same column are the same segment up to full turns. -/
theorem exists_shift_of_zpow_eq (G : Diagram n) (i : Fin n) {q q' : ℤ}
    (h : (G.next ^ q') i = (G.next ^ q) i) :
    ∃ m : ℤ, 2 * (q' : ℝ) * (π / Function.minimalPeriod G.next i) =
      2 * q * (π / Function.minimalPeriod G.next i) + m * (2 * π) := by
  obtain ⟨m, hm⟩ : (Function.minimalPeriod G.next i : ℤ) ∣ q' - q := by
    have := (_root_.Grid.Diagram.zpow_apply_eq_iff G.next i q' q).1 h
    simpa [dvd_sub_comm] using this
  refine ⟨m, ?_⟩
  have hp : (Function.minimalPeriod G.next i : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (_root_.Grid.Diagram.minimalPeriod_pos G.next i).ne'
  have hm' : (q' : ℝ) = q + (Function.minimalPeriod G.next i : ℝ) * m := by
    have := congrArg (Int.cast (R := ℝ)) hm
    push_cast at this
    linarith
  rw [hm']
  field_simp

end GridCurve

section Link

variable {n l : ℕ} {G : Diagram n} {start : Fin l → Fin n}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
  {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}

/-- Every column lies on the component of one of the marked columns. -/
theorem exists_zpow_start_eq (hL : G.IsGridLink L start) (j : Fin n) :
    ∃ (k : Fin l) (q : ℤ), (G.next ^ q) (start k) = j := by
  obtain ⟨k, hk⟩ := hL.1.2 (G.comp j)
  exact ⟨k, (G.comp_eq_comp_iff).1 hk⟩

/-- Two marked columns on the component of one column are one. -/
theorem eq_of_zpow_start_eq (hL : G.IsGridLink L start) {k k' : Fin l} {q q' : ℤ}
    (h : (G.next ^ q) (start k) = (G.next ^ q') (start k')) : k = k' :=
  hL.1.1 (by simpa [_root_.Grid.Diagram.comp_zpow] using congrArg G.comp h)

/-- **The crossings.**  At the `O` of every column the rolled link passes from the first solid
torus into the second, at the `X` from the second into the first. -/
theorem exists_rolled_crossing (hL : G.IsGridLink L start)
    (hroll : ∀ k t, L' k t = rollMap n (L k t)) (j : Fin n) :
    (∃ (k : Fin l) (s ε : ℝ), 0 < ε ∧ L' k s = rollMap n (squareMid j (G.O j)) ∧
      ∀ u ∈ Ioo 0 ε, L' k (s - u) ∉ cliffordUpperSide ∧ L' k (s + u) ∉ cliffordLowerSide) ∧
    ∃ (k : Fin l) (s ε : ℝ), 0 < ε ∧ L' k s = rollMap n (squareMid j (G.X j)) ∧
      ∀ u ∈ Ioo 0 ε, L' k (s - u) ∉ cliffordLowerSide ∧ L' k (s + u) ∉ cliffordUpperSide := by
  obtain ⟨k, q, rfl⟩ := exists_zpow_start_eq hL j
  have h := hL.2 k
  have hc := (L.contDiff k).continuous
  have he := partLength_pos G (start k)
  set e := π / Function.minimalPeriod G.next (start k)
  refine ⟨⟨k, (2 * q + 1) * e, e, he, ?_, fun u hu => ?_⟩,
    k, 2 * q * e, e, he, ?_, fun u hu => ?_⟩
  · rw [hroll]
    refine congrArg _ ?_
    ext i
    fin_cases i
    · simpa [squareMid] using (h.apply_odd q).1
    · simpa [squareMid] using (h.apply_odd q).2
    · simpa [squareMid] using h.apply_two_odd hc q
  · rw [hroll, hroll, rollMap_mem_cliffordUpperSide, rollMap_mem_cliffordLowerSide, not_le, not_le]
    exact ⟨((h q).2.1 _ ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩).2,
      ((h q).2.2.2 _ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩).2⟩
  · rw [hroll]
    refine congrArg _ ?_
    ext i
    fin_cases i
    · simpa [squareMid] using (h.apply_even q).1
    · simpa [squareMid] using (h.apply_even q).2
    · simpa [squareMid] using h.apply_two_even hc q
  · rw [hroll, hroll, rollMap_mem_cliffordUpperSide, rollMap_mem_cliffordLowerSide, not_le, not_le]
    refine ⟨((h (q - 1)).2.2.2 _ ⟨?_, ?_⟩).2,
      ((h q).2.1 _ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩).2⟩
    · push_cast; nlinarith [hu.2]
    · push_cast; nlinarith [hu.1]

/-- **The points on the torus.**  The rolled link meets the common boundary of the two solid
tori exactly in the centres of the decorated squares. -/
theorem carrier_inter_torus (hL : G.IsGridLink L start)
    (hroll : ∀ k t, L' k t = rollMap n (L k t)) :
    L'.carrier ∩ (cliffordLowerSide ∩ cliffordUpperSide) =
      (range fun j => rollMap n (squareMid j (G.O j))) ∪
        range fun j => rollMap n (squareMid j (G.X j)) := by
  ext p
  constructor
  · rintro ⟨hp, hp1, hp2⟩
    obtain ⟨k, s, rfl⟩ : ∃ k s, L' k s = p := by simpa [Knot.Link.carrier] using hp
    rw [hroll, rollMap_mem_cliffordLowerSide] at hp1
    rw [hroll, rollMap_mem_cliffordUpperSide] at hp2
    have h0 : L k s 2 = 0 := le_antisymm hp2 hp1
    have h := hL.2 k
    have hc := (L.contDiff k).continuous
    rw [hroll]
    obtain ⟨q, hs | hs⟩ := exists_mem_part G (start k) s
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
      · refine Or.inr ⟨(G.next ^ q) (start k), congrArg _ ?_⟩
        ext i
        fin_cases i
        · simpa [squareMid] using (h.apply_even q).1.symm
        · simpa [squareMid] using (h.apply_even q).2.symm
        · simpa [squareMid] using h0.symm
      · refine Or.inl ⟨(G.next ^ q) (start k), congrArg _ ?_⟩
        ext i
        fin_cases i
        · simpa [squareMid] using (h.apply_odd q).1.symm
        · simpa [squareMid] using (h.apply_odd q).2.symm
        · simpa [squareMid] using h0.symm
      · exact absurd h0 ((h q).2.1 s hs').2.ne'
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
      · refine Or.inl ⟨(G.next ^ q) (start k), congrArg _ ?_⟩
        ext i
        fin_cases i
        · simpa [squareMid] using (h.apply_odd q).1.symm
        · simpa [squareMid] using (h.apply_odd q).2.symm
        · simpa [squareMid] using h0.symm
      · have hend : (2 * (q : ℝ) + 2) * (π / Function.minimalPeriod G.next (start k)) =
            2 * ((q + 1 : ℤ) : ℝ) * (π / Function.minimalPeriod G.next (start k)) := by
          push_cast; ring
        refine Or.inr ⟨(G.next ^ (q + 1)) (start k), congrArg _ ?_⟩
        rw [hend] at h0 ⊢
        ext i
        fin_cases i
        · simpa [squareMid] using (h.apply_even (q + 1)).1.symm
        · simpa [squareMid] using (h.apply_even (q + 1)).2.symm
        · simpa [squareMid] using h0.symm
      · exact absurd h0 ((h q).2.2.2 s hs').2.ne
  · intro hp
    have hmem : ∀ j r : Fin n,
        rollMap n (squareMid j r) ∈ cliffordLowerSide ∩ cliffordUpperSide := fun j r =>
      ⟨(rollMap_mem_cliffordLowerSide _ _).2 (by simp [squareMid]),
        (rollMap_mem_cliffordUpperSide _ _).2 (by simp [squareMid])⟩
    rcases hp with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · obtain ⟨⟨k, s, -, -, hs, -⟩, -⟩ := exists_rolled_crossing hL hroll j
      exact ⟨mem_iUnion.2 ⟨k, s, hs⟩, hmem _ _⟩
    · obtain ⟨-, k, s, -, -, hs, -⟩ := exists_rolled_crossing hL hroll j
      exact ⟨mem_iUnion.2 ⟨k, s, hs⟩, hmem _ _⟩

/-- **The curtains over the vertical segments.**  There is one disc for each column, in the
first solid torus and over the middle line of the column, and these discs hold the part of the
rolled link in that solid torus on the lower halves of their boundaries. -/
theorem exists_lowerDiscs (hL : G.IsGridLink L start)
    (hroll : ∀ k t, L' k t = rollMap n (L k t)) :
    ∃ D : Fin n → closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ j, Topology.IsEmbedding (D j)) ∧
      (∀ j x, D j x ∈ cliffordLowerSide ∧ ∃ v : EuclideanSpace ℝ (Fin 3), D j x = rollMap n v ∧
        v 0 = ((j : ℕ) : ℝ) + 1 / 2 ∧ v 1 ∈ Ioo 0 (n : ℝ)) ∧
      (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
      (∀ j x, D j x ∈ cliffordUpperSide ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
      (∀ j x, D j x ∈ L'.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
      L'.carrier ∩ cliffordLowerSide ⊆ ⋃ j, range (D j) := by
  choose k q hkq using exists_zpow_start_eq hL
  let e : Fin n → ℝ := fun j => π / Function.minimalPeriod G.next (start (k j))
  have hpart := fun j => vertical_part (hL.2 (k j)) (L.contDiff (k j)) (q j)
  have hcur : ∀ j, ∃ D : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Topology.IsEmbedding D ∧
      (∀ s ∈ Icc (2 * (q j : ℝ) * e j) ((2 * (q j : ℝ) + 1) * e j),
        rollMap n (L (k j) s) ∈ range D) ∧
      ∀ x : closedBall (0 : ℂ) 1, ∃ v : EuclideanSpace ℝ (Fin 3), D x = rollMap n v ∧
        0 ≤ 1 * v 2 ∧ (∃ s ∈ Icc (2 * (q j : ℝ) * e j) ((2 * (q j : ℝ) + 1) * e j),
          v 0 = L (k j) s 0 ∧ v 1 = L (k j) s 1) ∧
        (v 2 = 0 ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
        (v ∈ L (k j) '' Icc (2 * (q j : ℝ) * e j) ((2 * (q j : ℝ) + 1) * e j) ↔
          ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) := fun j =>
    exists_curtain (by nlinarith [partLength_pos G (start (k j))]) (L.contDiff (k j)).continuous
      (fun s hs => mem_box (hL.2 (k j)) (L.contDiff (k j)) s)
      (fun s hs t ht _ h => (hpart j).2 hs ht h)
      (fun s hs => by simpa using ((hL.2 (k j) (q j)).2.1 s hs).2)
      ((hL.2 (k j)).apply_two_even (L.contDiff (k j)).continuous (q j))
      ((hL.2 (k j)).apply_two_odd (L.contDiff (k j)).continuous (q j))
  choose D hemb hcov hD using hcur
  -- the middle line of the column
  have hline : ∀ j x, ∃ v : EuclideanSpace ℝ (Fin 3), D j x = rollMap n v ∧ 0 ≤ v 2 ∧
      v 0 = ((j : ℕ) : ℝ) + 1 / 2 ∧ v 1 ∈ Ioo 0 (n : ℝ) ∧
      (v 2 = 0 ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
      (v ∈ L (k j) '' Icc (2 * (q j : ℝ) * e j) ((2 * (q j : ℝ) + 1) * e j) ↔
        ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) := by
    intro j x
    obtain ⟨v, h1, h2, ⟨s, hs, h3, h4⟩, h5, h6⟩ := hD j x
    obtain ⟨g1, g2, -⟩ := (hpart j).1 s hs
    exact ⟨v, h1, by simpa using h2, by rw [h3, g1, hkq], h4 ▸ g2, h5, h6⟩
  -- a point of the link over the line of a column is on the segment of that column
  have hseg : ∀ (j : Fin n) (k' : Fin l) (s : ℝ), L k' s 0 = ((j : ℕ) : ℝ) + 1 / 2 →
      0 ≤ L k' s 2 → L k' s ∈
        L (k j) '' Icc (2 * (q j : ℝ) * e j) ((2 * (q j : ℝ) + 1) * e j) := by
    intro j k' s h0 h2
    have h := hL.2 k'
    -- the parameter may be taken on a vertical segment
    obtain ⟨q', hq'⟩ : ∃ q' : ℤ, s ∈ Icc (2 * q' * (π / Function.minimalPeriod G.next (start k')))
        ((2 * q' + 1) * (π / Function.minimalPeriod G.next (start k'))) := by
      have he := partLength_pos G (start k')
      obtain ⟨q', hs | hs⟩ := exists_mem_part G (start k') s
      · exact ⟨q', hs⟩
      · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
        · exact ⟨q', by nlinarith, le_rfl⟩
        · exact ⟨q' + 1, by push_cast; nlinarith, by push_cast; nlinarith⟩
        · exact absurd h2 (not_le.2 ((h q').2.2.2 s hs').2)
    have hcol : (G.next ^ q') (start k') = j := by
      have := ((h q').1 s hq').symm.trans h0
      exact Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel this))
    obtain rfl : k' = k j := eq_of_zpow_start_eq hL (hcol.trans (hkq j).symm)
    obtain ⟨m, hm⟩ := exists_shift_of_zpow_eq G _ (hcol.trans (hkq j).symm)
    refine ⟨s - m * (2 * π), ⟨?_, ?_⟩, ?_⟩
    · linarith [hq'.1]
    · have : (2 * (q j : ℝ) + 1) * e j = 2 * (q j : ℝ) * e j + e j := by ring
      linarith [hq'.2]
    · exact (L.periodic (k j)).sub_int_mul_eq m
  have hbox : ∀ j, ((j : Fin n) : ℕ) + (1 / 2 : ℝ) ∈ Ioo 0 (n : ℝ) := natCast_add_half_mem
  refine ⟨D, hemb, fun j x => ?_, fun i j hij => ?_, fun j x => ?_, fun j x => ?_, ?_⟩
  · obtain ⟨v, h1, h2, h3, h4, -⟩ := hline j x
    exact ⟨h1 ▸ (rollMap_mem_cliffordLowerSide _ _).2 h2, v, h1, h3, h4⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    obtain ⟨v, h1, -, h3, h4, -⟩ := hline i x
    obtain ⟨w, g1, -, g3, g4, -⟩ := hline j y
    have hvw : w = v := injOn_rollMap n ⟨g3 ▸ hbox j, g4⟩ ⟨h3 ▸ hbox i, h4⟩
      (g1.symm.trans (hy.trans h1))
    rw [hvw, h3] at g3
    exact hij (Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel g3)))
  · obtain ⟨v, h1, h2, -, -, h5, -⟩ := hline j x
    rw [h1, rollMap_mem_cliffordUpperSide, ← h5]
    exact ⟨fun h => le_antisymm h h2, fun h => h.le⟩
  · obtain ⟨v, h1, h2, h3, h4, -, h6⟩ := hline j x
    rw [← h6]
    constructor
    · intro hx
      obtain ⟨k', s, hs⟩ : ∃ k' s, L' k' s = D j x := by simpa [Knot.Link.carrier] using hx
      rw [hroll, h1] at hs
      have hv := injOn_rollMap n (mem_box (hL.2 k') (L.contDiff k') s) ⟨h3 ▸ hbox j, h4⟩ hs
      rw [← hv] at h2 h3 ⊢
      exact hseg j k' s h3 h2
    · rintro ⟨s, -, rfl⟩
      exact mem_iUnion.2 ⟨k j, s, (hroll _ _).trans h1.symm⟩
  · rintro p ⟨hp, hp1⟩
    obtain ⟨k', s, rfl⟩ : ∃ k' s, L' k' s = p := by simpa [Knot.Link.carrier] using hp
    rw [hroll, rollMap_mem_cliffordLowerSide] at hp1
    -- the column of the point
    obtain ⟨j, hj⟩ : ∃ j : Fin n, L k' s 0 = ((j : ℕ) : ℝ) + 1 / 2 := by
      have h := hL.2 k'
      obtain ⟨q', hs | hs⟩ := exists_mem_part G (start k') s
      · exact ⟨_, (h q').1 s hs⟩
      · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
        · exact ⟨_, (h.apply_odd q').1⟩
        · refine ⟨(G.next ^ (q' + 1)) (start k'), ?_⟩
          rw [show (2 * (q' : ℝ) + 2) * (π / Function.minimalPeriod G.next (start k')) =
            2 * ((q' + 1 : ℤ) : ℝ) * (π / Function.minimalPeriod G.next (start k')) by
              push_cast; ring]
          exact (h.apply_even (q' + 1)).1
        · exact absurd hp1 (not_le.2 ((h q').2.2.2 s hs').2)
    obtain ⟨t, ht, hts⟩ := hseg j k' s hj hp1
    refine mem_iUnion.2 ⟨j, ?_⟩
    rw [hroll, ← hts]
    exact hcov j t ht

/-- **The curtains under the horizontal segments.**  There is one disc for each column, in the
second solid torus and under the middle line of the row of its `O`, and these discs hold the part
of the rolled link in that solid torus on the lower halves of their boundaries. -/
theorem exists_upperDiscs (hL : G.IsGridLink L start)
    (hroll : ∀ k t, L' k t = rollMap n (L k t)) :
    ∃ D : Fin n → closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ j, Topology.IsEmbedding (D j)) ∧
      (∀ j x, D j x ∈ cliffordUpperSide ∧ ∃ v : EuclideanSpace ℝ (Fin 3), D j x = rollMap n v ∧
        v 1 = ((G.O j : ℕ) : ℝ) + 1 / 2 ∧ v 0 ∈ Ioo 0 (n : ℝ)) ∧
      (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
      (∀ j x, D j x ∈ cliffordLowerSide ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
      (∀ j x, D j x ∈ L'.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
      L'.carrier ∩ cliffordUpperSide ⊆ ⋃ j, range (D j) := by
  choose k q hkq using exists_zpow_start_eq hL
  let e : Fin n → ℝ := fun j => π / Function.minimalPeriod G.next (start (k j))
  have hpart := fun j => horizontal_part (hL.2 (k j)) (L.contDiff (k j)) (q j)
  have hcur : ∀ j, ∃ D : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Topology.IsEmbedding D ∧
      (∀ s ∈ Icc ((2 * (q j : ℝ) + 1) * e j) ((2 * (q j : ℝ) + 2) * e j),
        rollMap n (L (k j) s) ∈ range D) ∧
      ∀ x : closedBall (0 : ℂ) 1, ∃ v : EuclideanSpace ℝ (Fin 3), D x = rollMap n v ∧
        0 ≤ (-1) * v 2 ∧ (∃ s ∈ Icc ((2 * (q j : ℝ) + 1) * e j) ((2 * (q j : ℝ) + 2) * e j),
          v 0 = L (k j) s 0 ∧ v 1 = L (k j) s 1) ∧
        (v 2 = 0 ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
        (v ∈ L (k j) '' Icc ((2 * (q j : ℝ) + 1) * e j) ((2 * (q j : ℝ) + 2) * e j) ↔
          ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) := fun j =>
    exists_curtain (by nlinarith [partLength_pos G (start (k j))]) (L.contDiff (k j)).continuous
      (fun s hs => mem_box (hL.2 (k j)) (L.contDiff (k j)) s)
      (fun s hs t ht h _ => (hpart j).2 hs ht h)
      (fun s hs => by linarith [((hL.2 (k j) (q j)).2.2.2 s hs).2])
      ((hL.2 (k j)).apply_two_odd (L.contDiff (k j)).continuous (q j))
      (by
        have := (hL.2 (k j)).apply_two_even (L.contDiff (k j)).continuous (q j + 1)
        push_cast at this
        rw [show (2 * (q j : ℝ) + 2) * e j = 2 * ((q j : ℝ) + 1) * e j by ring]
        exact this)
  choose D hemb hcov hD using hcur
  -- the middle line of the row
  have hline : ∀ j x, ∃ v : EuclideanSpace ℝ (Fin 3), D j x = rollMap n v ∧ v 2 ≤ 0 ∧
      v 1 = ((G.O j : ℕ) : ℝ) + 1 / 2 ∧ v 0 ∈ Ioo 0 (n : ℝ) ∧
      (v 2 = 0 ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
      (v ∈ L (k j) '' Icc ((2 * (q j : ℝ) + 1) * e j) ((2 * (q j : ℝ) + 2) * e j) ↔
        ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) := by
    intro j x
    obtain ⟨v, h1, h2, ⟨s, hs, h3, h4⟩, h5, h6⟩ := hD j x
    obtain ⟨g1, g2, -⟩ := (hpart j).1 s hs
    exact ⟨v, h1, by linarith, by rw [h4, g1, hkq], h3 ▸ g2, h5, h6⟩
  -- a point of the link under the line of a row is on the segment of that row
  have hseg : ∀ (j : Fin n) (k' : Fin l) (s : ℝ), L k' s 1 = ((G.O j : ℕ) : ℝ) + 1 / 2 →
      L k' s 2 ≤ 0 → L k' s ∈
        L (k j) '' Icc ((2 * (q j : ℝ) + 1) * e j) ((2 * (q j : ℝ) + 2) * e j) := by
    intro j k' s h1 h2
    have h := hL.2 k'
    -- the parameter may be taken on a horizontal segment
    obtain ⟨q', hq'⟩ : ∃ q' : ℤ,
        s ∈ Icc ((2 * q' + 1) * (π / Function.minimalPeriod G.next (start k')))
        ((2 * q' + 2) * (π / Function.minimalPeriod G.next (start k'))) := by
      have he := partLength_pos G (start k')
      obtain ⟨q', hs | hs⟩ := exists_mem_part G (start k') s
      · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
        · exact ⟨q' - 1, by push_cast; nlinarith, by push_cast; nlinarith⟩
        · exact ⟨q', le_rfl, by nlinarith⟩
        · exact absurd h2 (not_le.2 ((h q').2.1 s hs').2)
      · exact ⟨q', hs⟩
    have hcol : (G.next ^ q') (start k') = j := by
      have := ((h q').2.2.1 s hq').symm.trans h1
      exact G.O.injective (Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel this)))
    obtain rfl : k' = k j := eq_of_zpow_start_eq hL (hcol.trans (hkq j).symm)
    obtain ⟨m, hm⟩ := exists_shift_of_zpow_eq G _ (hcol.trans (hkq j).symm)
    refine ⟨s - m * (2 * π), ⟨?_, ?_⟩, ?_⟩
    · have : (2 * (q j : ℝ) + 1) * e j = 2 * (q j : ℝ) * e j + e j := by ring
      linarith [hq'.1]
    · have : (2 * (q j : ℝ) + 2) * e j = 2 * (q j : ℝ) * e j + 2 * e j := by ring
      linarith [hq'.2]
    · exact (L.periodic (k j)).sub_int_mul_eq m
  have hbox : ∀ j, ((j : Fin n) : ℕ) + (1 / 2 : ℝ) ∈ Ioo 0 (n : ℝ) := natCast_add_half_mem
  refine ⟨D, hemb, fun j x => ?_, fun i j hij => ?_, fun j x => ?_, fun j x => ?_, ?_⟩
  · obtain ⟨v, h1, h2, h3, h4, -⟩ := hline j x
    exact ⟨h1 ▸ (rollMap_mem_cliffordUpperSide _ _).2 h2, v, h1, h3, h4⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    obtain ⟨v, h1, -, h3, h4, -⟩ := hline i x
    obtain ⟨w, g1, -, g3, g4, -⟩ := hline j y
    have hvw : w = v := injOn_rollMap n ⟨g4, g3 ▸ hbox _⟩ ⟨h4, h3 ▸ hbox _⟩
      (g1.symm.trans (hy.trans h1))
    rw [hvw, h3] at g3
    exact hij (G.O.injective (Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel g3))))
  · obtain ⟨v, h1, h2, -, -, h5, -⟩ := hline j x
    rw [h1, rollMap_mem_cliffordLowerSide, ← h5]
    exact ⟨fun h => le_antisymm h2 h, fun h => h.ge⟩
  · obtain ⟨v, h1, h2, h3, h4, -, h6⟩ := hline j x
    rw [← h6]
    constructor
    · intro hx
      obtain ⟨k', s, hs⟩ : ∃ k' s, L' k' s = D j x := by simpa [Knot.Link.carrier] using hx
      rw [hroll, h1] at hs
      have hv := injOn_rollMap n (mem_box (hL.2 k') (L.contDiff k') s) ⟨h4, h3 ▸ hbox _⟩ hs
      rw [← hv] at h2 h3 ⊢
      exact hseg j k' s h3 h2
    · rintro ⟨s, -, rfl⟩
      exact mem_iUnion.2 ⟨k j, s, (hroll _ _).trans h1.symm⟩
  · rintro p ⟨hp, hp1⟩
    obtain ⟨k', s, rfl⟩ : ∃ k' s, L' k' s = p := by simpa [Knot.Link.carrier] using hp
    rw [hroll, rollMap_mem_cliffordUpperSide] at hp1
    -- the row of the point
    obtain ⟨j, hj⟩ : ∃ j : Fin n, L k' s 1 = ((G.O j : ℕ) : ℝ) + 1 / 2 := by
      have h := hL.2 k'
      obtain ⟨q', hs | hs⟩ := exists_mem_part G (start k') s
      · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
        · refine ⟨G.O.symm (G.X ((G.next ^ q') (start k'))), ?_⟩
          rw [Equiv.apply_symm_apply]
          exact (h.apply_even q').2
        · exact ⟨_, (h.apply_odd q').2⟩
        · exact absurd hp1 (not_le.2 ((h q').2.1 s hs').2)
      · exact ⟨_, (h q').2.2.1 s hs⟩
    obtain ⟨t, ht, hts⟩ := hseg j k' s hj hp1
    refine mem_iUnion.2 ⟨j, ?_⟩
    rw [hroll, ← hts]
    exact hcov j t ht

end Link

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid
