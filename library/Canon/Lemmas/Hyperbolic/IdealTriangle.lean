/-
Geodesic lines inside the ideal triangle with vertices `0`, `1`, `∞` of hyperbolic 3-space.
-/
import Canon.Lemmas.Hyperbolic.GeodesicLine

/-!
# The sides of the ideal triangle with vertices `0`, `1` and `∞`

In the vertical half-plane over the real axis of the upper half-space, the triangle
`0 ≤ x ≤ 1`, `x (1 - x) ≤ t²` contains exactly three images of the vertical line over `0` under
`SL(2, ℂ)`: the vertical lines over `0` and over `1` and the half-circle `x (1 - x) = t²`
(`image_axis_subset_triangle_iff`); they are pairwise disjoint (`disjoint_sides`).  The same
holds for the image of the triangle under any matrix (`image_axis_subset_image_triangle_iff`).
The matrix `scaleMatrix` sends the triangle onto the triangle with vertices `-2`, `2`, `∞`, the
matrix `rotationMatrix` of order three sends it onto itself (`image_rotationMatrix_triangle`),
and for three distinct points of the boundary plane some matrix sends its sides onto the
half-circles that join them (`exists_image_sides_eq`).  Any two sides contain points that are
arbitrarily close (`exists_dist_lt_sides`).

All statements are about explicit subsets, so that they can be used below and above the
definition of ideal triangles.
-/

open ComplexConjugate Matrix

namespace Hyperbolic

namespace Geodesic

open UpperHalfSpace

/-- A continuous function that is nonpositive on an open interval is nonpositive at its end
points. -/
theorem nonpos_endpoints {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (h : ∀ τ, a < τ → τ < b → f τ ≤ 0) : f a ≤ 0 ∧ f b ≤ 0 := by
  have h1 : Set.Icc a b ⊆ {τ | f τ ≤ 0} := by
    rw [← closure_Ioo hab.ne]
    exact closure_minimal (fun τ hτ => h τ hτ.1 hτ.2) (isClosed_le hf continuous_const)
  exact ⟨h1 (Set.left_mem_Icc.mpr hab.le), h1 (Set.right_mem_Icc.mpr hab.le)⟩

/-- A vertical line inside the triangle `0 ≤ x ≤ 1`, `x (1 - x) ≤ t²` of the vertical half-plane
over the real axis lies over `0` or over `1`. -/
theorem verticalLine_subset_triangle {b : ℂ}
    (h : {p : UpperHalfSpace | p.z = b} ⊆
      {p | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t}) :
    b = 0 ∨ b = 1 := by
  have h1 : ∀ t : ℝ, 0 < t → b.im = 0 ∧ 0 ≤ b.re ∧ b.re ≤ 1 ∧ b.re * (1 - b.re) ≤ t * t :=
    fun t ht => h (show mk b t ht ∈ {p : UpperHalfSpace | p.z = b} from rfl)
  obtain ⟨him, h0, h1', -⟩ := h1 1 one_pos
  have h2 : b.re * (1 - b.re) ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    have h3 := (h1 _ hpos).2.2.2
    have hw : b.re * (1 - b.re) ≤ 1 / 4 := by nlinarith [sq_nonneg (b.re - 1 / 2)]
    nlinarith [mul_le_mul_of_nonneg_left hw hpos.le]
  have h3 : b.re = 0 ∨ b.re = 1 := by
    have h4 : b.re * (1 - b.re) = 0 := le_antisymm h2 (mul_nonneg h0 (by linarith))
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact Or.inl h5
    · exact Or.inr (by linarith)
  rcases h3 with h3 | h3
  · exact Or.inl (Complex.ext h3 him)
  · exact Or.inr (Complex.ext h3 him)

/-- A half-circle orthogonal to the boundary plane inside the triangle `0 ≤ x ≤ 1`,
`x (1 - x) ≤ t²` of the vertical half-plane over the real axis is the half-circle
`x (1 - x) = t²` with end points `0` and `1`. -/
theorem halfCircle_subset_triangle {c u : ℂ} {r : ℝ} (hu : u ≠ 0) (hr : r ≠ 0)
    (h : {p : UpperHalfSpace | (∃ s : ℝ, p.z = c + s * u) ∧
        Complex.normSq (p.z - c) + p.t * p.t = r * r} ⊆
      {p | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t}) :
    {p : UpperHalfSpace | (∃ s : ℝ, p.z = c + s * u) ∧
        Complex.normSq (p.z - c) + p.t * p.t = r * r} =
      {p | p.z.im = 0 ∧ p.z.re * (1 - p.z.re) = p.t * p.t} := by
  have hU : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
  have hr2 : 0 < r * r := mul_self_pos.mpr hr
  -- the points of the half-circle
  have hpt : ∀ s : ℝ, ∀ hs : s * s * Complex.normSq u < r * r,
      mk (c + s * u) (√(r * r - s * s * Complex.normSq u)) (Real.sqrt_pos.mpr (by linarith)) ∈
        {p : UpperHalfSpace | (∃ s : ℝ, p.z = c + s * u) ∧
          Complex.normSq (p.z - c) + p.t * p.t = r * r} := by
    intro s hs
    refine ⟨⟨s, rfl⟩, ?_⟩
    rw [mk_z, mk_t, add_sub_cancel_left, Complex.normSq_mul, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by linarith)]
    ring
  -- the centre and the direction are real
  have hc : c.im = 0 := by
    have h1 := (h (hpt 0 (by simpa using hr2))).1
    simpa using h1
  have hv : u.im = 0 := by
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hs : |r| / (2 * ‖u‖) * (|r| / (2 * ‖u‖)) * Complex.normSq u < r * r := by
      have e : |r| / (2 * ‖u‖) * (|r| / (2 * ‖u‖)) * Complex.normSq u = r * r / 4 := by
        rw [Complex.normSq_eq_norm_sq, ← abs_mul_abs_self r]
        field_simp
        norm_num
      linarith
    have h1 : (c + (|r| / (2 * ‖u‖) : ℝ) * u).im = 0 := (h (hpt _ hs)).1
    rw [Complex.add_im, Complex.im_ofReal_mul, hc, zero_add] at h1
    have h2 : |r| / (2 * ‖u‖) ≠ 0 := (div_pos (abs_pos.mpr hr) (by positivity)).ne'
    exact (mul_eq_zero.mp h1).resolve_left h2
  have hv0 : u.re ≠ 0 := fun h0 => hu (Complex.ext h0 hv)
  have hUre : Complex.normSq u = u.re * u.re := by
    rw [Complex.normSq_apply, hv]
    ring
  -- the conditions along the half-circle
  have key : ∀ τ : ℝ, τ * τ < r * r →
      0 ≤ c.re + τ ∧ c.re + τ ≤ 1 ∧ (c.re + τ) * (1 - (c.re + τ)) ≤ r * r - τ * τ := by
    intro τ hτ
    have e : τ / u.re * (τ / u.re) * Complex.normSq u = τ * τ := by
      rw [hUre]
      field_simp
    have hs : τ / u.re * (τ / u.re) * Complex.normSq u < r * r := by rw [e]; exact hτ
    obtain ⟨-, h2, h3, h4⟩ := h (hpt _ hs)
    rw [mk_z, mk_t, Real.mul_self_sqrt (by linarith), e] at *
    have hre : (c + (τ / u.re : ℝ) * u).re = c.re + τ := by
      rw [Complex.add_re, Complex.re_ofReal_mul]
      field_simp
    rw [hre] at h2 h3 h4
    exact ⟨h2, h3, h4⟩
  have hρ : 0 < |r| := abs_pos.mpr hr
  have hlt : ∀ τ : ℝ, -|r| < τ → τ < |r| → τ * τ < r * r := by
    intro τ h1 h2
    rw [← abs_mul_abs_self r]
    nlinarith
  have e1 := (nonpos_endpoints (f := fun τ => -(c.re + τ)) (by fun_prop)
    (show -|r| < |r| by linarith) fun τ h1 h2 => by
      have := (key τ (hlt τ h1 h2)).1
      show -(c.re + τ) ≤ 0
      linarith).1
  have e2 := (nonpos_endpoints (f := fun τ => c.re + τ - 1) (by fun_prop)
    (show -|r| < |r| by linarith) fun τ h1 h2 => by
      have := (key τ (hlt τ h1 h2)).2.1
      show c.re + τ - 1 ≤ 0
      linarith).2
  have e3 := nonpos_endpoints
    (f := fun τ => (c.re + τ) * (1 - (c.re + τ)) - (r * r - τ * τ)) (by fun_prop)
    (show -|r| < |r| by linarith) fun τ h1 h2 => by
      have := (key τ (hlt τ h1 h2)).2.2
      show (c.re + τ) * (1 - (c.re + τ)) - (r * r - τ * τ) ≤ 0
      linarith
  obtain ⟨e3, e4⟩ := e3
  have hrr : r * r = |r| * |r| := (abs_mul_abs_self r).symm
  rw [hrr] at e3 e4
  have ha : c.re - |r| = 0 := by nlinarith
  have hb : c.re + |r| = 1 := by nlinarith
  have hc2 : c.re = 1 / 2 := by linarith
  have hr4 : r * r = 1 / 4 := by
    rw [hrr]
    have : |r| = 1 / 2 := by linarith
    rw [this]
    norm_num
  -- the two descriptions agree
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨s, hs⟩, h2⟩
    have him : p.z.im = 0 := by
      rw [hs, Complex.add_im, Complex.im_ofReal_mul, hc, hv]
      ring
    refine ⟨him, ?_⟩
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, him, hc, hc2, hr4] at h2
    linarith
  · rintro ⟨him, h2⟩
    refine ⟨⟨(p.z.re - 1 / 2) / u.re, Complex.ext ?_ ?_⟩, ?_⟩
    · rw [Complex.add_re, Complex.re_ofReal_mul, hc2]
      field_simp
      ring
    · rw [Complex.add_im, Complex.im_ofReal_mul, hc, hv, him]
      ring
    · rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, him, hc, hc2, hr4]
      linarith

/-- The vertical line over `0` lies in the triangle `0 ≤ x ≤ 1`, `x (1 - x) ≤ t²`. -/
theorem verticalLine_zero_subset_triangle :
    {p : UpperHalfSpace | p.z = 0} ⊆
      {p | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t} := by
  intro p hp
  have hp' : p.z = 0 := hp
  simp only [Set.mem_ofPred_eq, hp', Complex.zero_im, Complex.zero_re, le_refl, zero_le_one,
    zero_mul, true_and]
  exact mul_self_nonneg _

/-- The vertical line over `1` lies in the triangle `0 ≤ x ≤ 1`, `x (1 - x) ≤ t²`. -/
theorem verticalLine_one_subset_triangle :
    {p : UpperHalfSpace | p.z = 1} ⊆
      {p | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t} := by
  intro p hp
  have hp' : p.z = 1 := hp
  simp only [Set.mem_ofPred_eq, hp', Complex.one_im, Complex.one_re, le_refl, zero_le_one,
    sub_self, mul_zero, true_and]
  exact mul_self_nonneg _

/-- The half-circle `x (1 - x) = t²` lies in the triangle `0 ≤ x ≤ 1`, `x (1 - x) ≤ t²`. -/
theorem halfCircle_zero_one_subset_triangle :
    {p : UpperHalfSpace | p.z.im = 0 ∧ p.z.re * (1 - p.z.re) = p.t * p.t} ⊆
      {p | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t} := by
  rintro p ⟨h1, h2⟩
  have h3 : 0 < p.t * p.t := mul_pos p.t_pos p.t_pos
  refine ⟨h1, ?_, ?_, h2.le⟩ <;> nlinarith

/-- The images of the vertical line over `0` under `SL(2, ℂ)` that lie in the triangle
`0 ≤ x ≤ 1`, `x (1 - x) ≤ t²` of the vertical half-plane over the real axis are its three sides:
the vertical lines over `0` and `1` and the half-circle `x (1 - x) = t²`. -/
theorem image_axis_subset_triangle_iff (k : SpecialLinearGroup (Fin 2) ℂ) :
    (fun p : UpperHalfSpace => k • p) '' {p | p.z = 0} ⊆
        {p | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t} ↔
      (fun p : UpperHalfSpace => k • p) '' {p | p.z = 0} = {p | p.z = 0} ∨
      (fun p : UpperHalfSpace => k • p) '' {p | p.z = 0} = {p | p.z = 1} ∨
      (fun p : UpperHalfSpace => k • p) '' {p | p.z = 0} =
        {p | p.z.im = 0 ∧ p.z.re * (1 - p.z.re) = p.t * p.t} := by
  constructor
  · intro h
    rcases (verticalLine_or_halfCircle_iff _).mpr ⟨k, rfl⟩ with ⟨b, hb⟩ | ⟨c, u, r, hu, hr, hL⟩
    · rw [hb] at h ⊢
      rcases verticalLine_subset_triangle h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rw [hL] at h ⊢
      exact Or.inr (Or.inr (halfCircle_subset_triangle hu hr h))
  · rintro (h | h | h) <;> rw [h]
    · exact verticalLine_zero_subset_triangle
    · exact verticalLine_one_subset_triangle
    · exact halfCircle_zero_one_subset_triangle

/-- The image of a set under a matrix of `SL(2, ℂ)` is contained in the image of another set
exactly when the first set is contained in the second. -/
theorem image_smul_subset_image_smul_iff (g : SpecialLinearGroup (Fin 2) ℂ)
    (A B : Set UpperHalfSpace) :
    (fun p : UpperHalfSpace => g • p) '' A ⊆ (fun p : UpperHalfSpace => g • p) '' B ↔ A ⊆ B :=
  Set.image_subset_image_iff (MulAction.injective g)

/-- The images of the vertical line over `0` under `SL(2, ℂ)` that lie in the image under `g` of
the triangle `0 ≤ x ≤ 1`, `x (1 - x) ≤ t²` are the images under `g` of its three sides. -/
theorem image_axis_subset_image_triangle_iff (g h : SpecialLinearGroup (Fin 2) ℂ) :
    (fun p : UpperHalfSpace => h • p) '' {p | p.z = 0} ⊆
        (fun p : UpperHalfSpace => g • p) ''
          {p | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t} ↔
      (fun p : UpperHalfSpace => h • p) '' {p | p.z = 0} =
          (fun p : UpperHalfSpace => g • p) '' {p | p.z = 0} ∨
      (fun p : UpperHalfSpace => h • p) '' {p | p.z = 0} =
          (fun p : UpperHalfSpace => g • p) '' {p | p.z = 1} ∨
      (fun p : UpperHalfSpace => h • p) '' {p | p.z = 0} =
          (fun p : UpperHalfSpace => g • p) ''
            {p | p.z.im = 0 ∧ p.z.re * (1 - p.z.re) = p.t * p.t} := by
  have e : (fun p : UpperHalfSpace => h • p) '' {p | p.z = 0} =
      (fun p : UpperHalfSpace => g • p) ''
        ((fun p : UpperHalfSpace => (g⁻¹ * h) • p) '' {p | p.z = 0}) := by
    rw [image_smul_image_smul, mul_inv_cancel_left]
  have inj := (MulAction.injective g).image_injective (β := UpperHalfSpace)
  rw [e, image_smul_subset_image_smul_iff, image_axis_subset_triangle_iff]
  exact or_congr inj.eq_iff.symm (or_congr inj.eq_iff.symm inj.eq_iff.symm)

/-- The three sides of the triangle `0 ≤ x ≤ 1`, `x (1 - x) ≤ t²` are pairwise disjoint. -/
theorem disjoint_sides :
    Disjoint {p : UpperHalfSpace | p.z = 0} {p | p.z = 1} ∧
      Disjoint {p : UpperHalfSpace | p.z = 0}
        {p | p.z.im = 0 ∧ p.z.re * (1 - p.z.re) = p.t * p.t} ∧
      Disjoint {p : UpperHalfSpace | p.z = 1}
        {p | p.z.im = 0 ∧ p.z.re * (1 - p.z.re) = p.t * p.t} := by
  refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
  · intro p h0 h1
    exact zero_ne_one ((show p.z = 0 from h0).symm.trans h1)
  · rintro p h0 ⟨-, h2⟩
    rw [show p.z = 0 from h0, Complex.zero_re, zero_mul] at h2
    exact (mul_pos p.t_pos p.t_pos).ne h2
  · rintro p h1 ⟨-, h2⟩
    rw [show p.z = 1 from h1, Complex.one_re, sub_self, mul_zero] at h2
    exact (mul_pos p.t_pos p.t_pos).ne h2

/-- The matrix `!![2, -1; 0, 1 / 2]` of `SL(2, ℂ)`; it acts on the upper half-space by
`(z, t) ↦ (4 z - 2, 4 t)`. -/
noncomputable def scaleMatrix : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![2, -1; 0, 1 / 2], by simp [Matrix.det_fin_two]⟩

/-- The complex coordinate of the image of a point under `scaleMatrix`. -/
theorem scaleMatrix_smul_z (p : UpperHalfSpace) : (scaleMatrix • p).z = 4 * p.z - 2 := by
  rw [smul_z_of_lower_left_eq_zero _ (by simp [scaleMatrix])]
  simp only [scaleMatrix, SpecialLinearGroup.coe_mk, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one]
  ring

/-- The height of the image of a point under `scaleMatrix`. -/
theorem scaleMatrix_smul_t (p : UpperHalfSpace) : (scaleMatrix • p).t = 4 * p.t := by
  rw [smul_t_of_lower_left_eq_zero _ (by simp [scaleMatrix])]
  simp only [scaleMatrix, SpecialLinearGroup.coe_mk, of_apply, cons_val', cons_val_one,
    cons_val_fin_one]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.normSq_ofReal]
  ring

/-- The matrix `scaleMatrix` sends the triangle `0 ≤ x ≤ 1`, `x (1 - x) ≤ t²` onto the triangle
`-2 ≤ x ≤ 2`, `4 ≤ x² + t²` with vertices `-2`, `2` and `∞`. -/
theorem image_triangle_eq_triangle_neg_two_two :
    (fun p : UpperHalfSpace => scaleMatrix • p) ''
        {p | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t} =
      {p | p.z.im = 0 ∧ -2 ≤ p.z.re ∧ p.z.re ≤ 2 ∧ 4 ≤ p.z.re ^ 2 + p.t ^ 2} := by
  ext q
  constructor
  · rintro ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩
    have e1 : (4 * p.z - 2).im = 4 * p.z.im := by simp
    have e2 : (4 * p.z - 2).re = 4 * p.z.re - 2 := by simp
    simp only [Set.mem_ofPred_eq, scaleMatrix_smul_z, scaleMatrix_smul_t, e1, e2]
    exact ⟨by rw [h1, mul_zero], by linarith, by linarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hq := q.t_pos
    have e1 : ((q.z + 2) / 4).im = q.z.im / 4 := by simp
    have e2 : ((q.z + 2) / 4).re = (q.z.re + 2) / 4 := by simp
    refine ⟨mk ((q.z + 2) / 4) (q.t / 4) (by positivity), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [mk_z, e1, h1, zero_div]
    · rw [mk_z, e2]
      linarith
    · rw [mk_z, e2]
      linarith
    · rw [mk_z, mk_t, e2]
      nlinarith
    · apply UpperHalfSpace.ext
      · rw [scaleMatrix_smul_z, mk_z]
        ring
      · rw [scaleMatrix_smul_t, mk_t]
        ring

/-- If a set contains the vertical lines over infinitely many points, and these lines have a
property, then the subsets with the property that it contains are not three in number. -/
theorem ncard_ne_three_of_verticalLines (T : Set UpperHalfSpace)
    (P : Set UpperHalfSpace → Prop) (b : ℕ → ℂ) (hb : Function.Injective b)
    (h : ∀ n, P {p | p.z = b n} ∧ {p : UpperHalfSpace | p.z = b n} ⊆ T) :
    {L | P L ∧ L ⊆ T}.ncard ≠ 3 := by
  have hinf : {L | P L ∧ L ⊆ T}.Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun n => {p : UpperHalfSpace | p.z = b n}) ?_ h
    intro n m hnm
    have h1 : mk (b n) 1 one_pos ∈ {p : UpperHalfSpace | p.z = b n} := rfl
    rw [show {p : UpperHalfSpace | p.z = b n} = {p | p.z = b m} from hnm] at h1
    exact hb h1
  rw [hinf.ncard]
  norm_num

/-- The matrix `!![0, -1; 1, -1]` of `SL(2, ℂ)`, of order three, whose Möbius transformation
`z ↦ 1 / (1 - z)` permutes `0`, `1` and `∞` cyclically. -/
noncomputable def rotationMatrix : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![0, -1; 1, -1], by simp [Matrix.det_fin_two]⟩

/-- The matrix `rotationMatrix` has order three. -/
theorem rotationMatrix_pow_three : rotationMatrix * rotationMatrix * rotationMatrix = 1 := by
  apply Subtype.ext
  show (rotationMatrix : Matrix (Fin 2) (Fin 2) ℂ) * rotationMatrix * rotationMatrix = 1
  simp only [rotationMatrix, SpecialLinearGroup.coe_mk]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix `rotationMatrix` sends the triangle `0 ≤ x ≤ 1`, `x (1 - x) ≤ t²` into
itself. -/
theorem image_rotationMatrix_triangle_subset :
    (fun p : UpperHalfSpace => rotationMatrix • p) ''
        {p | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t} ⊆
      {p | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t} := by
  rintro _ ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩
  have hp := p.t_pos
  have hz : p.z = (p.z.re : ℂ) := Complex.ext rfl (by simpa using h1)
  set x := p.z.re with hx
  set N : ℝ := (1 - x) ^ 2 + p.t ^ 2 with hN
  have hNpos : 0 < N := by positivity
  have e0 : Complex.normSq ((rotationMatrix : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * p.z +
      (rotationMatrix : Matrix (Fin 2) (Fin 2) ℂ) 1 1) +
      Complex.normSq ((rotationMatrix : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * p.t ^ 2 = N := by
    simp only [rotationMatrix, SpecialLinearGroup.coe_mk, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, one_mul, map_one]
    rw [hz, show ((x : ℂ) + -1) = ((x - 1 : ℝ) : ℂ) by push_cast; ring, Complex.normSq_ofReal, hN]
    ring
  have et : (rotationMatrix • p).t = p.t / N := by rw [smul_t, e0]
  have ez : (rotationMatrix • p).z = (((1 - x) / N : ℝ) : ℂ) := by
    rw [smul_z, e0]
    simp only [rotationMatrix, SpecialLinearGroup.coe_mk, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, one_mul, map_one, zero_mul, zero_add, mul_one]
    rw [hz]
    simp only [map_add, map_neg, map_one, Complex.conj_ofReal]
    push_cast
    ring
  simp only [Set.mem_ofPred_eq, ez, et, Complex.ofReal_im, Complex.ofReal_re, true_and]
  have hNx : N - (1 - x) = p.t * p.t - x * (1 - x) := by rw [hN]; ring
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_one hNpos]
    linarith
  · have : (1 - x) / N * (1 - (1 - x) / N) = ((1 - x) * (N - (1 - x))) / (N * N) := by
      field_simp
    rw [this, div_mul_div_comm, div_le_div_iff_of_pos_right (by positivity)]
    have : p.t * p.t - (1 - x) * (N - (1 - x)) = x * N := by rw [hN]; ring
    nlinarith [mul_nonneg h2 hNpos.le]

/-- The matrix `rotationMatrix` sends the triangle `0 ≤ x ≤ 1`, `x (1 - x) ≤ t²` onto itself:
the triangle has a symmetry of order three that permutes its vertices `0`, `1`, `∞`. -/
theorem image_rotationMatrix_triangle :
    (fun p : UpperHalfSpace => rotationMatrix • p) ''
        {p | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t} =
      {p | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t} := by
  refine subset_antisymm image_rotationMatrix_triangle_subset ?_
  have h := image_rotationMatrix_triangle_subset
  have h3 : (fun p : UpperHalfSpace => rotationMatrix • p) ''
      ((fun p : UpperHalfSpace => rotationMatrix • p) ''
        ((fun p : UpperHalfSpace => rotationMatrix • p) ''
          {p | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t})) =
      {p | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t} := by
    rw [image_smul_image_smul, image_smul_image_smul, rotationMatrix_pow_three]
    simp
  conv_lhs => rw [← h3]
  exact Set.image_mono ((Set.image_mono h).trans h)

/-- The matrix `rotationMatrix` sends none of the three sides of the triangle `0 ≤ x ≤ 1`,
`x (1 - x) ≤ t²` onto itself. -/
theorem image_rotationMatrix_side_ne :
    (fun p : UpperHalfSpace => rotationMatrix • p) '' {p | p.z = 0} ≠ {p | p.z = 0} ∧
      (fun p : UpperHalfSpace => rotationMatrix • p) '' {p | p.z = 1} ≠ {p | p.z = 1} ∧
      (fun p : UpperHalfSpace => rotationMatrix • p) ''
          {p | p.z.im = 0 ∧ p.z.re * (1 - p.z.re) = p.t * p.t} ≠
        {p | p.z.im = 0 ∧ p.z.re * (1 - p.z.re) = p.t * p.t} := by
  have r00 : rotationMatrix 0 0 = 0 := rfl
  have r01 : rotationMatrix 0 1 = -1 := rfl
  have r10 : rotationMatrix 1 0 = 1 := rfl
  have r11 : rotationMatrix 1 1 = -1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [image_axis_of_ne_zero rotationMatrix (by rw [r10]; exact one_ne_zero)
      (by rw [r11]; norm_num)]
    exact (verticalLine_ne_halfCircle 0 _ _ _).symm
  · intro h
    have h1 : rotationMatrix • mk 1 1 one_pos ∈ {p : UpperHalfSpace | p.z = 1} := by
      rw [← h]
      exact ⟨_, rfl, rfl⟩
    have h2 : (rotationMatrix • mk 1 1 one_pos).z = 1 := h1
    rw [smul_z, r00, r01, r10, r11, mk_z, mk_t] at h2
    simp at h2
  · intro h
    have hm : mk (1 / 2) (1 / 2) (by norm_num) ∈
        {p : UpperHalfSpace | p.z.im = 0 ∧ p.z.re * (1 - p.z.re) = p.t * p.t} := by
      have e1 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
      have e2 : (1 / 2 : ℂ).im = 0 := by norm_num
      refine ⟨by rw [mk_z, e2], ?_⟩
      rw [mk_z, mk_t, e1]
      norm_num
    have h1 : rotationMatrix • mk (1 / 2) (1 / 2) (by norm_num) ∈
        {p : UpperHalfSpace | p.z.im = 0 ∧ p.z.re * (1 - p.z.re) = p.t * p.t} := by
      rw [← h]
      exact ⟨_, hm, rfl⟩
    have hN : Complex.normSq ((1 : ℂ) * (1 / 2) + -1) + Complex.normSq 1 * (1 / 2 : ℝ) ^ 2 =
        1 / 2 := by
      rw [show (1 : ℂ) * (1 / 2) + -1 = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.normSq_ofReal, Complex.normSq_one]
      norm_num
    have hz : (rotationMatrix • mk (1 / 2) (1 / 2) (by norm_num)).z = 1 := by
      have hc : conj ((1 : ℂ) * (1 / 2) + -1) = -1 / 2 := by
        rw [show (1 : ℂ) * (1 / 2) + -1 = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.conj_ofReal]
        push_cast
        ring
      rw [smul_z, r00, r01, r10, r11, mk_z, mk_t, hN, hc]
      push_cast
      norm_num
    have ht : (rotationMatrix • mk (1 / 2) (1 / 2) (by norm_num)).t = 1 := by
      rw [smul_t, r10, r11, mk_z, mk_t, hN]
      norm_num
    have h2 := h1.2
    rw [hz, ht, Complex.one_re] at h2
    norm_num at h2

/-- Two points at the same height `t` over points of the boundary plane at distance `√D`, with
`D / (2 t²) < cosh ε - 1`, are at hyperbolic distance less than `ε`. -/
theorem dist_lt_of_t_eq {p q : UpperHalfSpace} {ε : ℝ} (hε : 0 < ε) (ht : p.t = q.t)
    (h : Complex.normSq (p.z - q.z) / (2 * p.t * p.t) < Real.cosh ε - 1) : dist p q < ε := by
  have h1 : Real.cosh (dist p q) < Real.cosh ε := by
    rw [cosh_dist, ← ht, sub_self]
    have : (Complex.normSq (p.z - q.z) + (0 : ℝ) ^ 2) / (2 * p.t * p.t) =
        Complex.normSq (p.z - q.z) / (2 * p.t * p.t) := by
      rw [zero_pow two_ne_zero, add_zero]
    rw [this]
    linarith
  have h2 := Real.cosh_lt_cosh.mp h1
  rwa [abs_of_nonneg dist_nonneg, abs_of_pos hε] at h2

/-- Any two of the three sides of the triangle `0 ≤ x ≤ 1`, `x (1 - x) ≤ t²` contain points at
arbitrarily small hyperbolic distance: the sides have common end points at infinity. -/
theorem exists_dist_lt_sides {ε : ℝ} (hε : 0 < ε) :
    (∃ p ∈ {p : UpperHalfSpace | p.z = 0}, ∃ q ∈ {p : UpperHalfSpace | p.z = 1}, dist p q < ε) ∧
    (∃ p ∈ {p : UpperHalfSpace | p.z = 0},
      ∃ q ∈ {p : UpperHalfSpace | p.z.im = 0 ∧ p.z.re * (1 - p.z.re) = p.t * p.t},
        dist p q < ε) ∧
    (∃ p ∈ {p : UpperHalfSpace | p.z = 1},
      ∃ q ∈ {p : UpperHalfSpace | p.z.im = 0 ∧ p.z.re * (1 - p.z.re) = p.t * p.t},
        dist p q < ε) := by
  have hη : 0 < Real.cosh ε - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hε.ne')
  set η := Real.cosh ε - 1 with hηdef
  have h1η : 0 < 1 + η := by linarith
  refine ⟨?_, ?_, ?_⟩
  · -- the two vertical sides, at a large height
    have ht : 0 < 1 / √η := by positivity
    refine ⟨mk 0 (1 / √η) ht, rfl, mk 1 (1 / √η) ht, rfl, dist_lt_of_t_eq hε rfl ?_⟩
    simp only [mk_z, mk_t, zero_sub, Complex.normSq_neg, Complex.normSq_one]
    have : 2 * (1 / √η) * (1 / √η) = 2 / η := by
      rw [mul_assoc, div_mul_div_comm, one_mul, Real.mul_self_sqrt hη.le]
      ring
    rw [this, one_div_div]
    linarith
  · -- the vertical side over `0` and the half-circle, near `0`
    have hx : 0 < η / (1 + η) := by positivity
    have hx1 : 1 - η / (1 + η) = 1 / (1 + η) := by field_simp; ring
    have hT : 0 < η / (1 + η) * (1 - η / (1 + η)) := by rw [hx1]; positivity
    have ht : 0 < √(η / (1 + η) * (1 - η / (1 + η))) := Real.sqrt_pos.mpr hT
    refine ⟨mk 0 _ ht, rfl, mk ((η / (1 + η) : ℝ) : ℂ) _ ht, ⟨?_, ?_⟩, dist_lt_of_t_eq hε rfl ?_⟩
    · rw [mk_z, Complex.ofReal_im]
    · rw [mk_z, mk_t, Complex.ofReal_re, Real.mul_self_sqrt hT.le]
    · simp only [mk_z, mk_t, zero_sub, Complex.normSq_neg, Complex.normSq_ofReal]
      rw [mul_assoc, Real.mul_self_sqrt hT.le, hx1]
      have : η / (1 + η) * (η / (1 + η)) / (2 * (η / (1 + η) * (1 / (1 + η)))) = η / 2 := by
        field_simp
      rw [this]
      linarith
  · -- the vertical side over `1` and the half-circle, near `1`
    have hx : 0 < 1 / (1 + η) := by positivity
    have hx1 : 1 - 1 / (1 + η) = η / (1 + η) := by field_simp; ring
    have hT : 0 < 1 / (1 + η) * (1 - 1 / (1 + η)) := by rw [hx1]; positivity
    have ht : 0 < √(1 / (1 + η) * (1 - 1 / (1 + η))) := Real.sqrt_pos.mpr hT
    refine ⟨mk 1 _ ht, rfl, mk ((1 / (1 + η) : ℝ) : ℂ) _ ht, ⟨?_, ?_⟩, dist_lt_of_t_eq hε rfl ?_⟩
    · rw [mk_z, Complex.ofReal_im]
    · rw [mk_z, mk_t, Complex.ofReal_re, Real.mul_self_sqrt hT.le]
    · simp only [mk_z, mk_t]
      rw [mul_assoc, Real.mul_self_sqrt hT.le,
        show (1 : ℂ) - ((1 / (1 + η) : ℝ) : ℂ) = ((1 - 1 / (1 + η) : ℝ) : ℂ) by push_cast; ring,
        Complex.normSq_ofReal, hx1]
      have : η / (1 + η) * (η / (1 + η)) / (2 * (1 / (1 + η) * (η / (1 + η)))) = η / 2 := by
        field_simp
      rw [this]
      linarith

/-- The vertical line over `1` is the image of the vertical line over `0` under the translation
`!![1, 1; 0, 1]`. -/
theorem image_axis_eq_verticalLine_one (τ : SpecialLinearGroup (Fin 2) ℂ) (h01 : τ 0 1 = 1)
    (h10 : τ 1 0 = 0) (h11 : τ 1 1 = 1) :
    (fun p : UpperHalfSpace => τ • p) '' {p | p.z = 0} = {p | p.z = 1} := by
  rw [image_axis_of_lower_left_eq_zero τ h10, h01, h11, div_one]

/-- The half-circle `x (1 - x) = t²` with end points `0` and `1` is the image of the vertical
line over `0` under the matrix `!![1, 0; 1, 1]`. -/
theorem image_axis_eq_halfCircle_zero_one (κ : SpecialLinearGroup (Fin 2) ℂ) (h00 : κ 0 0 = 1)
    (h01 : κ 0 1 = 0) (h10 : κ 1 0 = 1) (h11 : κ 1 1 = 1) :
    (fun p : UpperHalfSpace => κ • p) '' {p | p.z = 0} =
      {p | p.z.im = 0 ∧ p.z.re * (1 - p.z.re) = p.t * p.t} := by
  rw [image_axis_of_ne_zero κ (by rw [h10]; exact one_ne_zero) (by rw [h11]; exact one_ne_zero),
    h00, h01, h10, h11]
  ext p
  simp only [Set.mem_ofPred_eq, div_one, zero_add, sub_zero, norm_one, mul_one,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  have e1 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have e2 : (1 / 2 : ℂ).im = 0 := by norm_num
  rw [e1, e2]
  constructor
  · rintro ⟨⟨s, hs⟩, h2⟩
    have h1 : p.z.im = 0 := by
      rw [hs]
      simp
    exact ⟨h1, by rw [h1] at h2; linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨p.z.re - 1 / 2, Complex.ext ?_ ?_⟩, ?_⟩
    · simp
    · simpa using h1
    · rw [h1]
      linarith

/-- For three distinct points `a`, `b`, `c` of the boundary plane there is a matrix of
`SL(2, ℂ)` whose Möbius transformation sends `0`, `1`, `∞` to `a`, `b`, `c`: it sends the three
sides of the triangle `0 ≤ x ≤ 1`, `x (1 - x) ≤ t²` onto the half-circles orthogonal to the
boundary plane with end points `a, c`, then `b, c`, then `a, b`. -/
theorem exists_image_sides_eq {a b c : ℂ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ,
      (fun p : UpperHalfSpace => g • p) '' {p | p.z = 0} =
        {p | (∃ s : ℝ, p.z = (a + c) / 2 + s * (c - a)) ∧
          Complex.normSq (p.z - (a + c) / 2) + p.t * p.t = ‖c - a‖ / 2 * (‖c - a‖ / 2)} ∧
      (fun p : UpperHalfSpace => g • p) '' {p | p.z = 1} =
        {p | (∃ s : ℝ, p.z = (b + c) / 2 + s * (c - b)) ∧
          Complex.normSq (p.z - (b + c) / 2) + p.t * p.t = ‖c - b‖ / 2 * (‖c - b‖ / 2)} ∧
      (fun p : UpperHalfSpace => g • p) ''
          {p | p.z.im = 0 ∧ p.z.re * (1 - p.z.re) = p.t * p.t} =
        {p | (∃ s : ℝ, p.z = (a + b) / 2 + s * (b - a)) ∧
          Complex.normSq (p.z - (a + b) / 2) + p.t * p.t = ‖b - a‖ / 2 * (‖b - a‖ / 2)} := by
  have h1 : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have h2 : c - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hbc)
  have h3 : c - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hac)
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq ((c - a) * (b - a) * (c - b)) two_pos
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hδ
    exact mul_ne_zero (mul_ne_zero h3 h1) h2 hδ.symm
  let g : SpecialLinearGroup (Fin 2) ℂ :=
    ⟨!![c * (b - a) / δ, a * (c - b) / δ; (b - a) / δ, (c - b) / δ], by
      rw [Matrix.det_fin_two_of]
      field_simp
      rw [hδ]
      ring⟩
  let τ : SpecialLinearGroup (Fin 2) ℂ := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let κ : SpecialLinearGroup (Fin 2) ℂ := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  have g00 : g 0 0 = c * (b - a) / δ := rfl
  have g01 : g 0 1 = a * (c - b) / δ := rfl
  have g10 : g 1 0 = (b - a) / δ := rfl
  have g11 : g 1 1 = (c - b) / δ := rfl
  have hC : g 1 0 ≠ 0 := by rw [g10]; exact div_ne_zero h1 hδ0
  have hD : g 1 1 ≠ 0 := by rw [g11]; exact div_ne_zero h2 hδ0
  have hCD : g 1 0 + g 1 1 ≠ 0 := by
    rw [g10, g11, ← add_div, show b - a + (c - b) = c - a by ring]
    exact div_ne_zero h3 hδ0
  have e1 : g 0 1 / g 1 1 = a := by rw [g01, g11]; field_simp
  have e2 : g 0 0 / g 1 0 = c := by rw [g00, g10]; field_simp
  have e3 : (g 0 0 + g 0 1) / (g 1 0 + g 1 1) = b := by
    rw [div_eq_iff hCD, g00, g01, g10, g11]
    field_simp
    ring
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [image_axis_of_ne_zero g hC hD, e1, e2]
  · rw [← image_axis_eq_verticalLine_one τ rfl rfl rfl, image_smul_image_smul]
    obtain ⟨m00, m01, m10, m11⟩ := mul_entries g τ
    have t00 : τ 0 0 = 1 := rfl
    have t01 : τ 0 1 = 1 := rfl
    have t10 : τ 1 0 = 0 := rfl
    have t11 : τ 1 1 = 1 := rfl
    rw [t00, t10, mul_one, mul_zero, add_zero] at m00 m10
    rw [t01, t11, mul_one, mul_one] at m01 m11
    rw [image_axis_of_ne_zero (g * τ) (by rw [m10]; exact hC) (by rw [m11]; exact hCD),
      m00, m01, m10, m11, e2, e3]
  · rw [← image_axis_eq_halfCircle_zero_one κ rfl rfl rfl rfl, image_smul_image_smul]
    obtain ⟨m00, m01, m10, m11⟩ := mul_entries g κ
    have k00 : κ 0 0 = 1 := rfl
    have k01 : κ 0 1 = 0 := rfl
    have k10 : κ 1 0 = 1 := rfl
    have k11 : κ 1 1 = 1 := rfl
    rw [k00, k10, mul_one, mul_one] at m00 m10
    rw [k01, k11, mul_zero, mul_one, zero_add] at m01 m11
    rw [image_axis_of_ne_zero (g * κ) (by rw [m10]; exact hCD) (by rw [m11]; exact hD),
      m00, m01, m10, m11, e1, e3]

end Geodesic

end Hyperbolic
