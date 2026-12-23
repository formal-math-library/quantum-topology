/-
Surgery along the parallel of a surface tube, cut into two pieces with two-handles.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.TwoHandle
import Canon.Lemmas.Knot.TubeTopology
import Canon.Knot.Complement
import Canon.Manifold3.HeegaardSplitting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Surgery along the surface slope

Let `U` be a surface tube of a knot on the surface of a splitting `(H₁, H₂)` and let the new solid
torus `V` of the surgery along the parallel of `U` be glued by
`U (φ, ρ e^{iψ}) ↦ V (-ψ, ρ e^{i(φ + sψ)})`.  Pushing each piece off the open unit tube along
vertical segments of the disc coordinate (`tubePush`) embeds it in the surgered manifold, and each
of the halves `±t ∈ [0, π]` of the solid torus is a two-handle on it along the annulus of `U`.

## Main results

* `FloerLinks.Greene.exists_handlePieces`: the surgered manifold is the union of the two pieces
  with their two-handles, meeting in their common new boundary.
-/

open Set Metric Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerLinks.Greene

/-- Push the half plane `σ * im ≤ 0` off the open unit disc along vertical segments; the points
outside the disc of radius two stay where they are. -/
def discSqueeze (σ : ℝ) (w : ℂ) : ℂ :=
  w - ((σ * √(1 - w.re ^ 2) * max 0 (1 - 2 / 3 * |w.im|) : ℝ) : ℂ) * Complex.I

/-- The discSqueeze is continuous. -/
theorem continuous_discSqueeze (σ : ℝ) : Continuous (discSqueeze σ) := by
  unfold discSqueeze
  fun_prop

/-- The discSqueeze keeps the real part. -/
theorem discSqueeze_re (σ : ℝ) (w : ℂ) : (discSqueeze σ w).re = w.re := by
  simp [discSqueeze]

/-- The imaginary part of the discSqueeze, in the coordinate `σ * im`. -/
theorem discSqueeze_im {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {w : ℂ} (hw : σ * w.im ≤ 0) :
    σ * (discSqueeze σ w).im =
      σ * w.im - √(1 - w.re ^ 2) * max 0 (1 + 2 / 3 * (σ * w.im)) := by
  rcases hσ with rfl | rfl
  · have h : |w.im| = -w.im := abs_of_nonpos (by linarith)
    simp [discSqueeze, h]
  · have h : |w.im| = w.im := abs_of_nonneg (by linarith)
    simp [discSqueeze, h, ← sub_eq_add_neg]
    ring

/-- The height of the unit circle over `x` is at most one. -/
theorem sqrt_one_sub_sq_le_one (x : ℝ) : √(1 - x ^ 2) ≤ 1 := by
  rw [Real.sqrt_le_one]
  nlinarith

/-- The discSqueeze keeps the half plane and pushes it off the open unit disc. -/
theorem discSqueeze_mem {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {w : ℂ} (hw : σ * w.im ≤ 0) :
    σ * (discSqueeze σ w).im ≤ 0 ∧ 1 ≤ ‖discSqueeze σ w‖ := by
  have ha0 := Real.sqrt_nonneg (1 - w.re ^ 2)
  have ha1 := sqrt_one_sub_sq_le_one w.re
  have him : σ * (discSqueeze σ w).im ≤ -√(1 - w.re ^ 2) := by
    rw [discSqueeze_im hσ hw]
    rcases le_total 0 (1 + 2 / 3 * (σ * w.im)) with h | h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
      nlinarith
  refine ⟨him.trans (by linarith), ?_⟩
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.one_le_sqrt, discSqueeze_re]
  have h2 : (σ * (discSqueeze σ w).im) ^ 2 = (discSqueeze σ w).im ^ 2 := by
    rcases hσ with rfl | rfl <;> ring
  by_cases h : 0 ≤ 1 - w.re ^ 2
  · nlinarith [Real.sq_sqrt h]
  · nlinarith

/-- The discSqueeze is injective on the half plane. -/
theorem discSqueeze_injOn {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    InjOn (discSqueeze σ) {w | σ * w.im ≤ 0} := by
  intro v hv w hw h
  have hre : v.re = w.re := by rw [← discSqueeze_re σ v, h, discSqueeze_re]
  refine Complex.ext hre ?_
  have e := congrArg (fun z : ℂ => σ * z.im) h
  simp only [discSqueeze_im hσ hv, discSqueeze_im hσ hw, hre] at e
  have ha0 := Real.sqrt_nonneg (1 - w.re ^ 2)
  have ha1 := sqrt_one_sub_sq_le_one w.re
  have hm : σ * v.im = σ * w.im := by
    rcases le_total 0 (1 + 2 / 3 * (σ * v.im)) with hp | hp <;>
      rcases le_total 0 (1 + 2 / 3 * (σ * w.im)) with hq | hq
    · rw [max_eq_right hp, max_eq_right hq] at e
      nlinarith
    · rw [max_eq_right hp, max_eq_left hq] at e
      nlinarith
    · rw [max_eq_left hp, max_eq_right hq] at e
      nlinarith
    · rw [max_eq_left hp, max_eq_left hq] at e
      linarith
  rcases hσ with rfl | rfl <;> linarith

/-- The discSqueeze covers the half plane off the open unit disc. -/
theorem exists_discSqueeze_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {w : ℂ} (hw : σ * w.im ≤ 0)
    (h1 : 1 ≤ ‖w‖) : ∃ v : ℂ, σ * v.im ≤ 0 ∧ discSqueeze σ v = w := by
  set a := √(1 - w.re ^ 2) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a ≤ 1 := sqrt_one_sub_sq_le_one _
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hle : σ * w.im ≤ -a := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.one_le_sqrt] at h1
    have : a ≤ -(σ * w.im) := by
      rw [ha, Real.sqrt_le_left (by linarith)]
      linear_combination h1 - w.im ^ 2 * hσ2
    linarith
  -- the height of the preimage
  obtain ⟨u, hu, hfu⟩ : ∃ u : ℝ, u ≤ 0 ∧ u - a * max 0 (1 + 2 / 3 * u) = σ * w.im := by
    by_cases h : σ * w.im ≤ -(3 / 2)
    · exact ⟨σ * w.im, hw, by rw [max_eq_left (by linarith)]; ring⟩
    have hd : 0 < 1 - 2 / 3 * a := by linarith
    refine ⟨(σ * w.im + a) / (1 - 2 / 3 * a),
      div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le, ?_⟩
    rw [max_eq_right]
    · linear_combination div_mul_cancel₀ (σ * w.im + a) hd.ne'
    · have : -(3 / 2) ≤ (σ * w.im + a) / (1 - 2 / 3 * a) := by
        rw [le_div_iff₀ hd]
        linarith
      linarith
  refine ⟨⟨w.re, σ * u⟩, by nlinarith, Complex.ext (discSqueeze_re _ _) ?_⟩
  have e := discSqueeze_im hσ (w := ⟨w.re, σ * u⟩) (by nlinarith)
  simp only [← mul_assoc σ σ u, hσ2, one_mul, ← ha, hfu] at e
  rcases hσ with rfl | rfl <;> linarith

/-- The discSqueeze fixes the points outside the disc of radius two. -/
theorem discSqueeze_of_two_le (σ : ℝ) {w : ℂ} (hw : 2 ≤ ‖w‖) : discSqueeze σ w = w := by
  have h4 : 4 ≤ w.re ^ 2 + w.im ^ 2 := by
    have : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith
  by_cases h : 1 ≤ w.re ^ 2
  · simp [discSqueeze, Real.sqrt_eq_zero_of_nonpos (by linarith : 1 - w.re ^ 2 ≤ 0)]
  · have h3 : (3 / 2 : ℝ) ≤ |w.im| := by nlinarith [sq_abs w.im, abs_nonneg w.im]
    simp [discSqueeze, max_eq_left (by linarith : 1 - 2 / 3 * |w.im| ≤ 0)]

/-- The discSqueeze fixes the real points outside the unit disc. -/
theorem discSqueeze_of_one_le_re (σ : ℝ) {w : ℂ} (hw : 1 ≤ w.re ^ 2) : discSqueeze σ w = w := by
  simp [discSqueeze, Real.sqrt_eq_zero_of_nonpos (by linarith : 1 - w.re ^ 2 ≤ 0)]

/-- The discSqueeze carries the diameter to the half circle. -/
theorem discSqueeze_ofReal {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    discSqueeze σ (x : ℂ) = Circle.exp (-(σ * Real.arccos x)) := by
  refine Complex.ext ?_ ?_
  · rw [discSqueeze_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rcases hσ with rfl | rfl <;> simp [Real.cos_arccos hx.1 hx.2]
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rcases hσ with rfl | rfl <;> simp [discSqueeze, Real.sin_arccos]

section Tube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {K : Knot.Link (𝓡 3) Y 1}

/-- The discSqueeze in the disc coordinate of a tube, the identity off the tube. -/
def tubePush (U : Knot.Tube K) (σ : ℝ) : Y → Y :=
  extend (U 0) (fun p => U 0 (p.1, discSqueeze σ p.2)) id

/-- The push in the tube. -/
theorem tubePush_apply (U : Knot.Tube K) (σ φ : ℝ) (w : ℂ) :
    tubePush U σ (U 0 (φ, w)) = U 0 (φ, discSqueeze σ w) := by
  refine FactorsThrough.extend_apply ?_ _ (φ, w)
  rintro ⟨a, v⟩ ⟨b, w'⟩ h
  obtain ⟨-, rfl, hk⟩ := U.apply_eq_iff.1 h
  exact U.apply_eq_iff.2 ⟨rfl, rfl, hk⟩

/-- The push off the tube. -/
theorem tubePush_of_notMem (U : Knot.Tube K) (σ : ℝ) {y : Y} (hy : y ∉ range (U 0)) :
    tubePush U σ y = y :=
  extend_apply' _ _ _ hy

/-- The push fixes the complement of the tube of radius two. -/
theorem tubePush_eq_self (U : Knot.Tube K) (σ : ℝ) {y : Y}
    (hy : y ∉ U 0 '' (univ ×ˢ ball 0 2)) : tubePush U σ y = y := by
  by_cases h : y ∈ range (U 0)
  · obtain ⟨⟨φ, w⟩, rfl⟩ := h
    rw [tubePush_apply, discSqueeze_of_two_le]
    by_contra hw
    exact hy ⟨(φ, w), ⟨mem_univ _, mem_ball_zero_iff.2 (not_le.1 hw)⟩, rfl⟩
  · exact tubePush_of_notMem U σ h

/-- The push is continuous. -/
theorem continuous_tubePush [T2Space Y] (U : Knot.Tube K) (σ : ℝ) : Continuous (tubePush U σ) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases h : y ∈ range (U 0)
  · obtain ⟨p, rfl⟩ := h
    have hc : Continuous (tubePush U σ ∘ U 0) := by
      rw [show tubePush U σ ∘ U 0 = fun p => U 0 (p.1, discSqueeze σ p.2) from
        funext fun p => tubePush_apply U σ p.1 p.2]
      exact (U.continuous 0).comp
        (continuous_fst.prodMk ((continuous_discSqueeze σ).comp continuous_snd))
    exact (Filter.tendsto_map'_iff.2 (hc.tendsto p)).mono_left ((U.isOpenMap 0).nhds_le p)
  · set S : Set Y := U 0 '' (Icc 0 (2 * π) ×ˢ closedBall (0 : ℂ) 2)
    have hS : IsClosed S :=
      ((isCompact_Icc.prod (isCompact_closedBall _ _)).image (U.continuous 0)).isClosed
    refine continuousAt_id.congr (Filter.eventually_of_mem (hS.isOpen_compl.mem_nhds ?_) ?_)
    · rintro ⟨p, -, hp⟩
      exact h ⟨p, hp⟩
    · intro x hx
      refine (tubePush_eq_self U σ ?_).symm
      rintro ⟨⟨φ, w⟩, ⟨-, hw⟩, rfl⟩
      refine hx ⟨(toIcoMod Real.two_pi_pos 0 φ, w), ⟨?_, ball_subset_closedBall hw⟩, ?_⟩
      · have := toIcoMod_mem_Ico' Real.two_pi_pos φ
        exact Ico_subset_Icc_self this
      · refine U.apply_eq_iff.2 ⟨rfl, rfl, -toIcoDiv Real.two_pi_pos 0 φ, ?_⟩
        rw [toIcoMod_sub_self, neg_zsmul, zsmul_eq_mul]
        push_cast
        ring

/-- A point of the tube off its core is off the knot. -/
theorem tube_apply_mem_complement [T2Space Y] (U : Knot.Tube K) (φ : ℝ) {w : ℂ} (hw : w ≠ 0) :
    U 0 (φ, w) ∈ K.complement := by
  refine (K.mem_complement _).2 fun i t h => hw ?_
  rw [← U.core] at h
  exact (U.injective h).2.1.symm

variable {U : Knot.Tube K} {H : Set Y} {σ : ℝ}

/-- The push of a point of the piece. -/
theorem tubePush_spec (hσ : σ = 1 ∨ σ = -1) (hH : ∀ t w, U 0 (t, w) ∈ H ↔ σ * w.im ≤ 0) {y : Y}
    (hy : y ∈ H) :
    tubePush U σ y ∈ H ∧ ((∃ φ w, y = U 0 (φ, w) ∧ σ * w.im ≤ 0 ∧
      tubePush U σ y = U 0 (φ, discSqueeze σ w)) ∨ (y ∉ range (U 0) ∧ tubePush U σ y = y)) := by
  by_cases h : y ∈ range (U 0)
  · obtain ⟨⟨φ, w⟩, rfl⟩ := h
    have hw := (hH φ w).1 hy
    exact ⟨by rw [tubePush_apply, hH]; exact (discSqueeze_mem hσ hw).1,
      Or.inl ⟨φ, w, rfl, hw, tubePush_apply U σ φ w⟩⟩
  · exact ⟨by rwa [tubePush_of_notMem U σ h], Or.inr ⟨h, tubePush_of_notMem U σ h⟩⟩

/-- The push takes the piece off the knot. -/
theorem tubePush_mem_complement [T2Space Y] (hσ : σ = 1 ∨ σ = -1)
    (hH : ∀ t w, U 0 (t, w) ∈ H ↔ σ * w.im ≤ 0) {y : Y} (hy : y ∈ H) :
    tubePush U σ y ∈ K.complement := by
  obtain ⟨-, ⟨φ, w, -, hw, e⟩ | ⟨h, e⟩⟩ := tubePush_spec hσ hH hy <;> rw [e]
  · refine tube_apply_mem_complement U φ fun h0 => ?_
    have := (discSqueeze_mem hσ hw).2
    rw [h0, norm_zero] at this
    linarith
  · refine (K.mem_complement _).2 fun i t ht => h ⟨(t, 0), ?_⟩
    rw [U.core, ← ht, Subsingleton.elim i 0]

/-- A pushed point in the tube comes from a point of the tube, outside the open unit disc. -/
theorem tubePush_eq_apply (hσ : σ = 1 ∨ σ = -1) (hH : ∀ t w, U 0 (t, w) ∈ H ↔ σ * w.im ≤ 0)
    {y : Y} (hy : y ∈ H) {φ : ℝ} {v : ℂ} (h : tubePush U σ y = U 0 (φ, v)) :
    σ * v.im ≤ 0 ∧ 1 ≤ ‖v‖ ∧ ∃ w, σ * w.im ≤ 0 ∧ discSqueeze σ w = v ∧ y = U 0 (φ, w) := by
  obtain ⟨-, ⟨ψ, w, rfl, hw, e⟩ | ⟨hn, e⟩⟩ := tubePush_spec hσ hH hy
  · obtain ⟨-, rfl, hk⟩ := U.apply_eq_iff.1 (e.symm.trans h)
    exact ⟨(discSqueeze_mem hσ hw).1, (discSqueeze_mem hσ hw).2, w, hw, rfl,
      U.apply_eq_iff.2 ⟨rfl, rfl, hk⟩⟩
  · exact absurd ⟨(φ, v), (e.symm.trans h).symm⟩ hn

/-- The push is injective on the piece. -/
theorem injOn_tubePush (hσ : σ = 1 ∨ σ = -1) (hH : ∀ t w, U 0 (t, w) ∈ H ↔ σ * w.im ≤ 0) :
    InjOn (tubePush U σ) H := by
  intro x hx y hy h
  obtain ⟨-, ⟨φ, w, rfl, hw, e⟩ | ⟨hn, e⟩⟩ := tubePush_spec hσ hH hx
  · obtain ⟨-, -, v, hv, hvw, rfl⟩ := tubePush_eq_apply hσ hH hy (h.symm.trans e)
    rw [discSqueeze_injOn hσ hv hw hvw]
  · obtain ⟨-, ⟨φ, w, rfl, -, e'⟩ | ⟨-, e'⟩⟩ := tubePush_spec hσ hH hy
    · exact absurd ⟨_, (e.symm.trans (h.trans e')).symm⟩ hn
    · rw [← e, h, e']

/-- Every point of the piece off the open unit tube is pushed. -/
theorem exists_tubePush_eq (hσ : σ = 1 ∨ σ = -1) (hH : ∀ t w, U 0 (t, w) ∈ H ↔ σ * w.im ≤ 0)
    {y : Y} (hy : y ∈ H) (hout : ∀ φ w, ‖w‖ < 1 → y ≠ U 0 (φ, w)) :
    ∃ x ∈ H, tubePush U σ x = y := by
  by_cases h : y ∈ range (U 0)
  · obtain ⟨⟨φ, w⟩, rfl⟩ := h
    obtain ⟨v, hv, hvw⟩ := exists_discSqueeze_eq hσ ((hH φ w).1 hy)
      (not_lt.1 fun hlt => hout φ w hlt rfl)
    exact ⟨_, (hH φ v).2 hv, by rw [tubePush_apply, hvw]⟩
  · exact ⟨y, hy, tubePush_of_notMem U σ h⟩

/-- The push fixes the surface outside the open annulus. -/
theorem tubePush_of_surface {y : Y} (hout : ∀ t x : ℝ, |x| < 1 → y ≠ tubeAnnulus U t x)
    (himz : ∀ φ w, y = U 0 (φ, w) → w.im = 0) : tubePush U σ y = y := by
  by_cases h : y ∈ range (U 0)
  · obtain ⟨⟨φ, w⟩, rfl⟩ := h
    rw [tubePush_apply, discSqueeze_of_one_le_re]
    rw [one_le_sq_iff_one_le_abs]
    refine not_lt.1 fun hlt => hout φ w.re hlt ?_
    exact congrArg (U 0) (Prod.ext rfl (Complex.ext rfl (himz φ w rfl)))
  · exact tubePush_of_notMem U σ h

end Tube

section Surgery

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) Y 1} {U : Knot.Tube K} {C : Knot.Link (𝓡 3) M 1} {V : Knot.Tube C}
  {s : ℤ} {H : Set Y} {σ : ℝ} {Φ : K.complement ≃ₜ (C.carrierᶜ : Set M)}

/-- The half `σ t ∈ [0, π]` of the new solid torus, as a two-handle: the height `x` is `cos t` and
the meridian discs are turned so that the round part matches the annulus. -/
def surgeryHandle (V : Knot.Tube C) (s : ℤ) (σ : ℝ)
    (p : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1) : M :=
  V 0 (σ * Real.arccos p.2, (p.1 : ℂ) * Circle.exp (-(s * (σ * Real.arccos p.2))))

omit [T2Space M] in
/-- The handle is continuous. -/
theorem continuous_surgeryHandle (V : Knot.Tube C) (s : ℤ) (σ : ℝ) :
    Continuous (surgeryHandle V s σ) := by
  unfold surgeryHandle
  refine (V.continuous 0).comp ?_
  fun_prop

omit [T2Space M] in
/-- The handle is injective. -/
theorem injective_surgeryHandle (hσ : σ = 1 ∨ σ = -1) :
    Injective (surgeryHandle V s σ) := by
  rintro ⟨z, x⟩ ⟨z', x'⟩ h
  obtain ⟨-, hz, k, hk⟩ := V.injective h
  have hk0 : k = 0 := by
    have := Real.arccos_nonneg (x : ℝ)
    have := Real.arccos_le_pi (x : ℝ)
    have := Real.arccos_nonneg (x' : ℝ)
    have := Real.arccos_le_pi (x' : ℝ)
    have h1 : |(k : ℝ)| < 1 := by
      have : |(k : ℝ)| * (2 * π) ≤ π := by
        rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, ← hk, abs_le]
        rcases hσ with rfl | rfl <;> constructor <;> linarith
      nlinarith [Real.pi_pos, abs_nonneg (k : ℝ)]
    rw [← Int.cast_abs] at h1
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  subst hk0
  have ha : Real.arccos x = Real.arccos x' := by
    rcases hσ with rfl | rfl <;> simp at hk <;> linarith
  obtain rfl : x = x' := Subtype.ext (Real.arccos_injOn x.2 x'.2 ha)
  exact Prod.ext (Subtype.ext (mul_right_cancel₀ (Circle.coe_ne_zero _) hz)) rfl

omit [T2Space M] in
/-- The identification of the complements in polar coordinates of the disc: a point of the handle
off the core. -/
theorem surgery_apply_eq_iff
    (hΦ : ∀ (y : K.complement) (φ ρ ψ : ℝ), 0 < ρ →
      (y : Y) = U 0 (φ, (ρ : ℂ) * Circle.exp ψ) →
      (Φ y : M) = V 0 (-ψ, (ρ : ℂ) * Circle.exp (φ + s * ψ)))
    (y : K.complement) (τ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (Φ y : M) = V 0 (τ, z * Circle.exp (-(s * τ))) ↔
      (y : Y) = U 0 (z.arg, (‖z‖ : ℂ) * Circle.exp (-τ)) := by
  have key : ∀ y : K.complement, (y : Y) = U 0 (z.arg, (‖z‖ : ℂ) * Circle.exp (-τ)) →
      (Φ y : M) = V 0 (τ, z * Circle.exp (-(s * τ))) := fun y hy => by
    rw [hΦ y _ _ _ (norm_pos_iff.2 hz) hy, neg_neg, Circle.exp_add, Circle.coe_mul, ← mul_assoc,
      mul_neg]
    congr 3
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  refine ⟨fun h => ?_, key y⟩
  have hne : (‖z‖ : ℂ) * Circle.exp (-τ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)) (Circle.coe_ne_zero _)
  have e : Φ y = Φ ⟨_, tube_apply_mem_complement U z.arg hne⟩ :=
    Subtype.ext (h.trans (key ⟨_, _⟩ rfl).symm)
  exact congrArg Subtype.val (Φ.injective e)

omit [T2Space M] in
/-- The core of the new solid torus is missed by the complement. -/
theorem surgery_apply_ne_core (y : K.complement) (t : ℝ) : (Φ y : M) ≠ V 0 (t, 0) := fun h =>
  (Φ y).2 (h ▸ mem_iUnion.2 ⟨0, t, (V.core 0 t).symm⟩)

omit [T2Space M] in
/-- A point of the handle on a pushed piece: off the core and on the round part of the handle. -/
theorem surgeryHandle_meet
    (hΦ : ∀ (y : K.complement) (φ ρ ψ : ℝ), 0 < ρ →
      (y : Y) = U 0 (φ, (ρ : ℂ) * Circle.exp ψ) →
      (Φ y : M) = V 0 (-ψ, (ρ : ℂ) * Circle.exp (φ + s * ψ)))
    (hσ : σ = 1 ∨ σ = -1) (hH : ∀ t w, U 0 (t, w) ∈ H ↔ σ * w.im ≤ 0) {y : Y} (hy : y ∈ H)
    {y' : K.complement} (hy' : (y' : Y) = tubePush U σ y) {σ' : ℝ}
    {z : closedBall (0 : ℂ) 1} {x : Icc (-1 : ℝ) 1}
    (h : (Φ y' : M) = surgeryHandle V s σ' (z, x)) :
    (z : ℂ) = Circle.exp (z : ℂ).arg ∧
      tubePush U σ y = U 0 ((z : ℂ).arg, Circle.exp (-(σ' * Real.arccos x))) ∧
      σ * (Circle.exp (-(σ' * Real.arccos x)) : ℂ).im ≤ 0 := by
  have hz : (z : ℂ) ≠ 0 := fun h0 => by
    rw [surgeryHandle, h0, zero_mul] at h
    exact surgery_apply_ne_core y' _ h
  have he := hy' ▸ (surgery_apply_eq_iff hΦ y' _ hz).1 h
  obtain ⟨him, h1, -⟩ := tubePush_eq_apply hσ hH hy he
  have hn : ‖(z : ℂ)‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 z.2) ?_
    rwa [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, norm_norm] at h1
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (z : ℂ), hn]
    simp [Circle.coe_exp]
  · rwa [hn, Complex.ofReal_one, one_mul] at he
  · rwa [hn, Complex.ofReal_one, one_mul] at him

variable [CompactSpace Y]

/-- **One side of the surgery**: the pushed piece and its half of the new solid torus. -/
theorem isHandleAttached_surgery
    (hΦ : ∀ (y : K.complement) (φ ρ ψ : ℝ), 0 < ρ →
      (y : Y) = U 0 (φ, (ρ : ℂ) * Circle.exp ψ) →
      (Φ y : M) = V 0 (-ψ, (ρ : ℂ) * Circle.exp (φ + s * ψ)))
    (hσ : σ = 1 ∨ σ = -1) (hH : ∀ t w, U 0 (t, w) ∈ H ↔ σ * w.im ≤ 0) (hHc : IsClosed H)
    (hG : ∀ y : H, tubePush U σ y ∈ K.complement) :
    IsHandleAttached H (tubeAnnulus U) (fun y : H => (Φ ⟨tubePush U σ y, hG y⟩ : M))
      (surgeryHandle V s σ) where
  isClosedEmbedding_piece := by
    have : CompactSpace H := isCompact_iff_compactSpace.1 hHc.isCompact
    refine Continuous.isClosedEmbedding (continuous_subtype_val.comp (Φ.continuous.comp
      (((continuous_tubePush U σ).comp continuous_subtype_val).subtype_mk _))) fun a b h => ?_
    exact Subtype.ext (injOn_tubePush hσ hH a.2 b.2
      (congrArg Subtype.val (Φ.injective (Subtype.ext h))))
  isClosedEmbedding_handle :=
    (continuous_surgeryHandle V s σ).isClosedEmbedding (injective_surgeryHandle hσ)
  glue := fun t x y z hy hz => by
    have hz0 : (z : ℂ) ≠ 0 := hz ▸ Circle.coe_ne_zero _
    refine (surgery_apply_eq_iff hΦ _ _ hz0).2 ?_
    show tubePush U σ (y : Y) = _
    rw [hy, tubeAnnulus, tubePush_apply, discSqueeze_ofReal hσ x.2, hz, Circle.norm_coe,
      Complex.ofReal_one, one_mul]
    refine U.apply_eq_iff.2 ⟨rfl, rfl, ?_⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    exact ⟨-k, by rw [hk]; push_cast; ring⟩
  meet := fun y z x h => by
    obtain ⟨hz, he, -⟩ := surgeryHandle_meet hΦ hσ hH y.2 rfl h
    obtain ⟨-, -, w, hw, hwe, hy⟩ := tubePush_eq_apply hσ hH y.2 he
    refine ⟨(z : ℂ).arg, ?_, hz⟩
    rw [hy, tubeAnnulus, discSqueeze_injOn hσ hw (x₂ := ((x : ℝ) : ℂ)) (by simp)
      (hwe.trans (discSqueeze_ofReal hσ x.2).symm)]

variable [IsManifold (𝓡 3) ∞ Y] {H₁ H₂ : Set Y} {g : ℕ}

omit [T2Space M] [CompactSpace Y] in
/-- The two halves agree on their discs at the ends. -/
theorem surgeryHandle_neg {p : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1}
    (hp : |(p.2 : ℝ)| = 1) : surgeryHandle V s (-1) p = surgeryHandle V s 1 p := by
  rcases (abs_eq zero_le_one).1 hp with h | h <;> simp only [surgeryHandle, h]
  · simp
  · rw [Real.arccos_neg_one]
    refine V.apply_eq_iff.2 ⟨rfl, ?_, -1, by push_cast; ring⟩
    congr 2
    exact Circle.exp_eq_exp.2 ⟨s, by ring⟩

/-- **The surgery along the parallel of a surface tube** is the union of the two handlebodies,
each with a two-handle along the annulus of the tube, meeting in their common new boundary.  The
first piece is the given identification of the complements outside the tube of radius two. -/
theorem exists_handlePieces (hs : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂)
    (hU : IsSurfaceTube H₁ H₂ U)
    (hglue : ∀ (y : K.complement) (t u θ : ℝ),
      (y : Y) = U 0 (θ + (s : ℝ) * t,
        Complex.exp ((u : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) →
      (Φ y : M) = V 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    ∃ (g₁ : H₁ → M) (d₁ : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → M)
      (g₂ : H₂ → M) (d₂ : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → M),
      IsHandleAttached H₁ (tubeAnnulus U) g₁ d₁ ∧ IsHandleAttached H₂ (tubeAnnulus U) g₂ d₂ ∧
      (range g₁ ∪ range d₁) ∪ (range g₂ ∪ range d₂) = univ ∧
      (range g₁ ∪ range d₁) ∩ (range g₂ ∪ range d₂) =
        handleBoundary H₁ (tubeAnnulus U) g₁ d₁ ∧
      handleBoundary H₂ (tubeAnnulus U) g₂ d₂ = handleBoundary H₁ (tubeAnnulus U) g₁ d₁ ∧
      ∀ (y : H₁) (y' : K.complement), (y' : Y) = y →
        (∀ t z, ‖z‖ < 2 → U 0 (t, z) ≠ y) → g₁ y = Φ y' := by
  have hΦ : ∀ (y : K.complement) (φ ρ ψ : ℝ), 0 < ρ →
      (y : Y) = U 0 (φ, (ρ : ℂ) * Circle.exp ψ) →
      (Φ y : M) = V 0 (-ψ, (ρ : ℂ) * Circle.exp (φ + s * ψ)) := fun y φ ρ ψ hρ hy => by
    have key : ∀ θ : ℝ, (ρ : ℂ) * Circle.exp θ =
        Complex.exp ((Real.log ρ : ℂ) + (θ : ℂ) * Complex.I) := fun θ => by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ, Circle.coe_exp]
    rw [key]
    refine hglue y (-ψ) (Real.log ρ) (φ + s * ψ) ?_
    rw [hy, key]
    norm_num
  have h1 : ∀ t w, U 0 (t, w) ∈ H₁ ↔ (1 : ℝ) * w.im ≤ 0 := fun t w => by
    rw [one_mul]
    exact (hU t w).1
  have h2 : ∀ t w, U 0 (t, w) ∈ H₂ ↔ (-1 : ℝ) * w.im ≤ 0 := fun t w => by
    rw [neg_one_mul, neg_nonpos]
    exact (hU t w).2
  have hc₁ : IsClosed H₁ := isClosed_of_closure_subset <| by
    rw [closure_eq_self_union_frontier, ← hs.inter_eq_frontier_fst]
    exact union_subset subset_rfl inter_subset_left
  have hc₂ : IsClosed H₂ := isClosed_of_closure_subset <| by
    rw [closure_eq_self_union_frontier, ← hs.inter_eq_frontier_snd]
    exact union_subset subset_rfl inter_subset_right
  have hG₁ : ∀ y : H₁, tubePush U 1 y ∈ K.complement := fun y =>
    tubePush_mem_complement (Or.inl rfl) h1 y.2
  have hG₂ : ∀ y : H₂, tubePush U (-1) y ∈ K.complement := fun y =>
    tubePush_mem_complement (Or.inr rfl) h2 y.2
  set g₁ : H₁ → M := fun y => Φ ⟨tubePush U 1 y, hG₁ y⟩
  set g₂ : H₂ → M := fun y => Φ ⟨tubePush U (-1) y, hG₂ y⟩
  set d₁ := surgeryHandle V s 1
  set d₂ := surgeryHandle V s (-1)
  -- the common boundary
  have hfix : ∀ (y : Y), y ∈ H₁ ∩ H₂ → (∀ t x : ℝ, |x| < 1 → y ≠ tubeAnnulus U t x) →
      ∀ σ, tubePush U σ y = y := fun y hy hout σ => tubePush_of_surface hout fun φ w e => by
    subst e
    exact le_antisymm ((hU φ w).1.1 hy.1) ((hU φ w).2.1 hy.2)
  have hbd : handleBoundary H₂ (tubeAnnulus U) g₂ d₂ =
      handleBoundary H₁ (tubeAnnulus U) g₁ d₁ := by
    refine congrArg₂ (· ∪ ·) ?_ (image_congr fun p hp => surgeryHandle_neg hp)
    ext m
    rw [← hs.inter_eq_frontier_fst, ← hs.inter_eq_frontier_snd]
    constructor
    · rintro ⟨y, ⟨hy, hout⟩, rfl⟩
      exact ⟨⟨y, hy.1⟩, ⟨hy, hout⟩, congrArg (fun p => (Φ p : M))
        (Subtype.ext ((hfix _ hy hout 1).trans (hfix _ hy hout (-1)).symm))⟩
    · rintro ⟨y, ⟨hy, hout⟩, rfl⟩
      exact ⟨⟨y, hy.2⟩, ⟨hy, hout⟩, congrArg (fun p => (Φ p : M))
        (Subtype.ext ((hfix _ hy hout (-1)).trans (hfix _ hy hout 1).symm))⟩
  refine ⟨g₁, d₁, g₂, d₂, isHandleAttached_surgery hΦ (Or.inl rfl) h1 hc₁ hG₁,
    isHandleAttached_surgery hΦ (Or.inr rfl) h2 hc₂ hG₂, ?_, ?_, hbd, ?_⟩
  · -- the cover
    have hV : ∀ t z, ‖z‖ ≤ 1 → V 0 (t, z) ∈ range d₁ ∪ range d₂ := fun t z hz => by
      set τ := toIocMod Real.two_pi_pos (-π) t with hτ
      have hτmem := toIocMod_mem_Ioc Real.two_pi_pos (-π) t
      have hVt : V 0 (t, z) = V 0 (τ, z) := V.apply_eq_iff.2
        ⟨rfl, rfl, toIocDiv Real.two_pi_pos (-π) t, by rw [hτ, self_sub_toIocMod, zsmul_eq_mul]⟩
      have hd : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → 0 ≤ σ * τ →
          V 0 (τ, z) ∈ range (surgeryHandle V s σ) := fun σ hσ h0 => by
        have hst : σ * Real.arccos (Real.cos τ) = τ := by
          rcases hσ with rfl | rfl
          · rw [Real.arccos_cos (by linarith) (by linarith [hτmem.2]), one_mul]
          · rw [← Real.cos_neg, Real.arccos_cos (by linarith) (by linarith [hτmem.1])]
            ring
        refine ⟨(⟨z * Circle.exp (s * τ), ?_⟩, ⟨Real.cos τ, Real.cos_mem_Icc τ⟩), ?_⟩
        · simpa using hz
        · simp only [surgeryHandle, hst, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
          simp
      rw [hVt]
      rcases le_total 0 τ with h | h
      · exact Or.inl (hd 1 (Or.inl rfl) (by linarith))
      · exact Or.inr (hd (-1) (Or.inr rfl) (by linarith))
    refine eq_univ_of_forall fun m => ?_
    have key : ∀ t z, ‖z‖ ≤ 1 → V 0 (t, z) ∈
        (range g₁ ∪ range d₁) ∪ (range g₂ ∪ range d₂) := fun t z hz =>
      (hV t z hz).elim (fun h => Or.inl (Or.inr h)) (fun h => Or.inr (Or.inr h))
    by_cases hm : m ∈ C.carrier
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hm
      rw [Subsingleton.elim i 0, ← V.core]
      exact key t 0 (by simp)
    obtain ⟨y, hy⟩ := Φ.surjective ⟨m, hm⟩
    rw [show m = (Φ y : M) by rw [hy]]
    by_cases hin : ∃ φ w, ‖w‖ < 1 ∧ (y : Y) = U 0 (φ, w)
    · obtain ⟨φ, w, hw, e⟩ := hin
      have hw0 : w ≠ 0 := fun h0 => by
        refine (K.mem_complement _).1 y.2 0 φ ?_
        rw [e, h0, U.core]
      rw [hΦ y φ ‖w‖ w.arg (norm_pos_iff.2 hw0)
        (by rw [e, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I])]
      refine key _ _ ?_
      simpa using hw.le
    · push Not at hin
      rcases hs.union_eq_univ ▸ mem_univ (y : Y) with h | h
      · obtain ⟨x, hx, e⟩ := exists_tubePush_eq (Or.inl rfl) h1 h hin
        exact Or.inl (Or.inl ⟨⟨x, hx⟩, congrArg (fun p => (Φ p : M)) (Subtype.ext e)⟩)
      · obtain ⟨x, hx, e⟩ := exists_tubePush_eq (Or.inr rfl) h2 h hin
        exact Or.inr (Or.inl ⟨⟨x, hx⟩, congrArg (fun p => (Φ p : M)) (Subtype.ext e)⟩)
  · -- the intersection
    refine Subset.antisymm ?_ (subset_inter ?_ ?_)
    · rintro m ⟨⟨y, rfl⟩ | ⟨⟨z, x⟩, rfl⟩, ⟨y', e⟩ | ⟨⟨z', x'⟩, e⟩⟩
      · have e' : tubePush U 1 (y : Y) = tubePush U (-1) (y' : Y) :=
          congrArg Subtype.val (Φ.injective (Subtype.ext e.symm))
        obtain ⟨hp₁, hc⟩ := tubePush_spec (Or.inl rfl) h1 y.2
        have hp : tubePush U 1 (y : Y) ∈ H₁ ∩ H₂ :=
          ⟨hp₁, e' ▸ (tubePush_spec (Or.inr rfl) h2 y'.2).1⟩
        refine Or.inl ⟨y, ?_, rfl⟩
        rcases hc with ⟨φ, w, hy, hw, hq⟩ | ⟨hn, hq⟩
        · rw [hq] at hp
          have him : (discSqueeze 1 w).im = 0 :=
            le_antisymm ((hU _ _).1.1 hp.1) ((hU _ _).2.1 hp.2)
          have h1w := (discSqueeze_mem (Or.inl rfl) hw).2
          rw [← Complex.abs_re_eq_norm.2 him] at h1w
          have hfixw : discSqueeze 1 w = w := discSqueeze_of_one_le_re 1 <| by
            rw [← discSqueeze_re 1 w, one_le_sq_iff_one_le_abs]
            exact h1w
          rw [hfixw] at him h1w
          refine ⟨hs.inter_eq_frontier_fst ▸ ⟨y.2, ?_⟩, fun t x hx he => ?_⟩
          · rw [hy, (hU _ _).2, him]
          · rw [hy] at he
            rw [(U.apply_eq_iff.1 he).2.1] at h1w
            simp at h1w
            linarith
        · rw [hq] at hp
          exact ⟨hs.inter_eq_frontier_fst ▸ hp, fun t x _ he => hn ⟨_, he.symm⟩⟩
      · obtain ⟨-, -, him⟩ := surgeryHandle_meet hΦ (Or.inl rfl) h1 y.2 rfl e.symm
        have hx : |(x' : ℝ)| = 1 := by
          refine le_antisymm (abs_le.2 x'.2) ?_
          rw [← one_le_sq_iff_one_le_abs, ← sub_nonpos, ← Real.sqrt_eq_zero']
          rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at him
          simp [Real.sin_arccos] at him
          exact le_antisymm him (Real.sqrt_nonneg _)
        exact Or.inr ⟨(z', x'), hx, (surgeryHandle_neg (p := (z', x')) hx).symm.trans e⟩
      · obtain ⟨-, -, him⟩ := surgeryHandle_meet hΦ (Or.inr rfl) h2 y'.2 rfl e
        refine Or.inr ⟨(z, x), ?_, rfl⟩
        refine le_antisymm (abs_le.2 x.2) ?_
        rw [← one_le_sq_iff_one_le_abs, ← sub_nonpos, ← Real.sqrt_eq_zero']
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at him
        simp [Real.sin_arccos] at him
        exact le_antisymm him (Real.sqrt_nonneg _)
      · obtain ⟨-, -, k, hk⟩ := V.injective e
        refine Or.inr ⟨(z, x), ?_, rfl⟩
        have := Real.arccos_nonneg (x : ℝ)
        have := Real.arccos_le_pi (x : ℝ)
        have := Real.arccos_nonneg (x' : ℝ)
        have := Real.arccos_le_pi (x' : ℝ)
        have hk0 : k = 0 ∨ k = -1 := by
          have hlo : (-1 : ℝ) ≤ k := by nlinarith [Real.pi_pos]
          have hhi : (k : ℝ) ≤ 0 := by nlinarith [Real.pi_pos]
          have : (-1 : ℤ) ≤ k := by exact_mod_cast hlo
          have : k ≤ 0 := by exact_mod_cast hhi
          omega
        have ha : Real.arccos x = 0 ∨ Real.arccos x = π := by
          rcases hk0 with rfl | rfl <;> push_cast at hk
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        show |(x : ℝ)| = 1
        rw [← Real.cos_arccos x.2.1 x.2.2]
        rcases ha with ha | ha <;> simp [ha]
    · exact union_subset_union (image_subset_range _ _) (image_subset_range _ _)
    · rw [← hbd]
      exact union_subset_union (image_subset_range _ _) (image_subset_range _ _)
  · refine fun y y' e h => congrArg (fun p => (Φ p : M))
      (Subtype.ext ((tubePush_eq_self U 1 ?_).trans e.symm))
    rintro ⟨⟨t, z⟩, ⟨-, hz⟩, he⟩
    exact h t z (mem_ball_zero_iff.1 hz) he

end Surgery

end FloerLinks.Greene

end
