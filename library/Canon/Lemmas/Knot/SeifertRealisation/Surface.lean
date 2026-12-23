/-
A surface of genus g bounded by a knot in a cylinder.
-/
import Canon.Lemmas.GordonLitherland.LineLink
import Canon.Lemmas.Knot.OrientedSpan
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.Knot.SeifertRealisation.Profile

/-!
# Two sheets joined by a row of strips

For the polynomial `p` with the zeros `0, …, n - 1` the equation `x z = p y` is a smooth surface
in `ℝ³`.  The part with `x² + z² ≤ 2` is compact; its boundary is one closed curve if `n` is odd.
The plane `x = 0` meets it in vertical segments over the zeros of `p`, the strips, and cuts it
into two sheets that can be contracted.

## Main definitions

* `Knot.SeifertRealisation.surface`, `Knot.SeifertRealisation.edge`: the surface and its boundary.
* `Knot.SeifertRealisation.slide`: the contraction of a sheet onto an arc of the boundary.

## Main results

* `Knot.SeifertRealisation.exists_isOrientedSpan`: the boundary is a knot with the surface as a
  two-sided spanning surface.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.SeifertRealisation

/-- The surface `x z = p y` in the cylinder `x² + z² ≤ 2`. -/
def surface (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 0 * q 2 = profile n (q 1) ∧ q 0 ^ 2 + q 2 ^ 2 ≤ 2}

/-- The boundary of the surface. -/
def edge (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 0 * q 2 = profile n (q 1) ∧ q 0 ^ 2 + q 2 ^ 2 = 2}

variable {n : ℕ}

/-- The boundary lies in the surface. -/
theorem edge_subset_surface : edge n ⊆ surface n := fun _ h => ⟨h.1, h.2.le⟩

/-- The polynomial has modulus at most one along the surface. -/
theorem abs_profile_le_one {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ surface n) :
    |profile n (q 1)| ≤ 1 := by
  rw [← hq.1, abs_le]
  constructor <;> nlinarith [hq.2, sq_nonneg (q 0 + q 2), sq_nonneg (q 0 - q 2)]

/-- The surface lies over an interval of the second axis. -/
theorem mem_Icc_of_mem_surface (hn : n ≠ 0) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ surface n) :
    q 1 ∈ Icc (-1 : ℝ) n :=
  (abs_profile_le_one_iff hn).1 (abs_profile_le_one hq)

/-- The surface is closed. -/
theorem isClosed_surface (n : ℕ) : IsClosed (surface n) := by
  have hp := (contDiff_profile n).continuous
  have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 * q 2 := by fun_prop
  have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => profile n (q 1) := by fun_prop
  have h3 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 ^ 2 + q 2 ^ 2 := by fun_prop
  exact (isClosed_eq h1 h2).inter (isClosed_le h3 continuous_const)

/-- The surface is compact. -/
theorem isCompact_surface (hn : n ≠ 0) : IsCompact (surface n) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_surface n)
    ((Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3)))
      (r := Real.sqrt (2 + (n + 1) ^ 2))).subset fun q hq => ?_)
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  obtain ⟨h1, h2⟩ := mem_Icc_of_mem_surface hn hq
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  nlinarith [hq.2]

/-! ### The charts -/

/-- The gradient of the equation. -/
def gradient (n : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 2, -deriv (profile n) (q 1), q 0]

/-- The derivative of the equation. -/
theorem hasFDerivAt_equation (n : ℕ) (q : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 0 * q 2 - profile n (q 1))
      (innerSL ℝ (gradient n q)) q := by
  have h : ∀ i : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hp := (((contDiff_profile n).differentiable (by simp)) (q 1)).hasDerivAt
  refine (((h 0).fun_mul (h 2)).fun_sub (hp.comp_hasFDerivAt q (h 1))).congr_fderiv ?_
  ext v
  simp [gradient, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The gradient does not vanish at the points of the surface. -/
theorem gradient_ne_zero (hn : n ≠ 0) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ surface n) :
    gradient n q ≠ 0 := fun h => by
  have h0 : q 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  have h1 : -deriv (profile n) (q 1) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  exact deriv_profile_ne_zero hn (Or.inl (by rw [← hq.1, h0, zero_mul])) (neg_eq_zero.1 h1)

/-- The equation is smooth. -/
theorem contDiff_equation (n : ℕ) :
    ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 0 * q 2 - profile n (q 1) := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact ((h 0).mul (h 2)).sub ((contDiff_profile n).comp (h 1))

/-- Off the boundary the set is a smooth surface. -/
theorem isSurfaceAt_surface (hn : n ≠ 0) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ surface n \ edge n) : IsSurfaceAt (surface n) q := by
  have hU : IsOpen {q : EuclideanSpace ℝ (Fin 3) | q 0 ^ 2 + q 2 ^ 2 < 2} :=
    isOpen_lt (by fun_prop) continuous_const
  refine isSurfaceAt_of_levelSet hU (lt_of_le_of_ne hq.1.2 fun h => hq.2 ⟨hq.1.1, h⟩)
    (contDiff_equation n).contMDiff.contMDiffOn ?_ ?_
  · rw [mfderiv_eq_fderiv, (hasFDerivAt_equation n q).fderiv]
    intro h
    exact gradient_ne_zero hn hq.1 (inner_self_eq_zero (𝕜 := ℝ).1
      (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (gradient n q)) h))
  · ext p
    exact ⟨fun h => ⟨sub_eq_zero.2 h.1.1, h.2⟩, fun h => ⟨⟨sub_eq_zero.1 h.1, le_of_lt h.2⟩, h.2⟩⟩

/-- Along its boundary the set is a smooth surface with edge. -/
theorem isSurfaceWithEdgeAt_surface (hn : n ≠ 0) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ edge n) : IsSurfaceWithEdgeAt (surface n) (edge n) q := by
  have h : ∀ i : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hh : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => 2 - (q 0 * q 0 + q 2 * q 2) := by
    have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
    exact contDiff_const.sub (((h 0).mul (h 0)).add ((h 2).mul (h 2)))
  have hh' := (((h 0).fun_mul (h 0)).fun_add ((h 2).fun_mul (h 2))).const_sub 2
  have hg := gradient_ne_zero hn (edge_subset_surface hq)
  -- a vector along the surface that leaves the cylinder
  obtain ⟨w, hw, hw'⟩ : ∃ w : EuclideanSpace ℝ (Fin 3), inner ℝ (gradient n q) w = 0 ∧
      q 0 * w 0 + q 2 * w 2 ≠ 0 := by
    by_cases h0 : q 0 ^ 2 = q 2 ^ 2
    · have h1 : q 2 ^ 2 = 1 := by linarith [hq.2]
      have hd : deriv (profile n) (q 1) ≠ 0 := deriv_profile_ne_zero hn (Or.inr (by
        rw [← hq.1, abs_mul, ← sq_eq_sq₀ (by positivity) zero_le_one, mul_pow, sq_abs, sq_abs, h0,
          h1]
        norm_num))
      refine ⟨!₂[q 0, 2 * (q 0 * q 2) / deriv (profile n) (q 1), q 2], ?_, ?_⟩
      · simp [gradient, PiLp.inner_apply, Fin.sum_univ_three]
        field_simp
        ring
      · have : q 0 * q 0 + q 2 * q 2 = 2 := by linarith [hq.2, sq (q 0), sq (q 2)]
        simp [this]
    · refine ⟨!₂[q 0, 0, -q 2], ?_, ?_⟩
      · simp [gradient, PiLp.inner_apply, Fin.sum_univ_three]
        ring
      · simpa [← sq, sub_eq_zero, ← sub_eq_add_neg] using h0
  refine isSurfaceWithEdgeAt_of_levelSet (U := univ) isOpen_univ (mem_univ q)
    (contDiff_equation n).contMDiff.contMDiffOn hh.contMDiff.contMDiffOn (v := gradient n q)
    (w := w) ?_ ?_ ?_ ?_ ?_
  · rw [mfderiv_eq_fderiv, (hasFDerivAt_equation n q).fderiv]
    exact (real_inner_self_eq_norm_sq (gradient n q)).trans_ne
      (pow_ne_zero 2 (norm_ne_zero_iff.2 hg))
  · rw [mfderiv_eq_fderiv, (hasFDerivAt_equation n q).fderiv]
    exact hw
  · rw [mfderiv_eq_fderiv, hh'.fderiv]
    intro h0
    refine hw' ?_
    have h1 : -(q 0 * w 0 + q 0 * w 0 + (q 2 * w 2 + q 2 * w 2)) = 0 := h0
    linarith
  · ext p
    have h2 : 0 ≤ 2 - (p 0 * p 0 + p 2 * p 2) ↔ p 0 ^ 2 + p 2 ^ 2 ≤ 2 := by
      rw [sub_nonneg, sq, sq]
    exact and_congr_left fun _ => and_congr sub_eq_zero.symm h2.symm
  · ext p
    have h2 : 2 - (p 0 * p 0 + p 2 * p 2) = 0 ↔ p 0 ^ 2 + p 2 ^ 2 = 2 := by
      rw [sub_eq_zero, sq, sq, eq_comm]
    exact and_congr_left fun _ => and_congr sub_eq_zero.symm h2.symm

/-! ### The boundary -/

/-- The points of the boundary over a point of the second axis, one for every pair of signs. -/
def edgePoint (n : ℕ) (a b y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(a * √(2 + 2 * profile n y) + b * √(2 - 2 * profile n y)) / 2, y,
    (a * √(2 + 2 * profile n y) - b * √(2 - 2 * profile n y)) / 2]

/-- The points of the boundary form four arcs. -/
theorem continuous_edgePoint (n : ℕ) (a b : ℝ) : Continuous (edgePoint n a b) := by
  have := (contDiff_profile n).continuous
  unfold edgePoint
  fun_prop

/-- The arcs lie in the boundary. -/
theorem edgePoint_mem (hn : n ≠ 0) {a b y : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hy : y ∈ Icc (-1 : ℝ) n) : edgePoint n a b y ∈ edge n := by
  obtain ⟨h1, h2⟩ := abs_le.1 ((abs_profile_le_one_iff hn).2 hy)
  have hu := Real.sq_sqrt (show 0 ≤ 2 + 2 * profile n y by linarith)
  have hv := Real.sq_sqrt (show 0 ≤ 2 - 2 * profile n y by linarith)
  have ha2 : a ^ 2 = 1 := by rcases ha with rfl | rfl <;> norm_num
  have hb2 : b ^ 2 = 1 := by rcases hb with rfl | rfl <;> norm_num
  constructor
  · show (a * √(2 + 2 * profile n y) + b * √(2 - 2 * profile n y)) / 2 *
      ((a * √(2 + 2 * profile n y) - b * √(2 - 2 * profile n y)) / 2) = profile n y
    linear_combination (hu * a ^ 2 - hv * b ^ 2) / 4 + (2 + 2 * profile n y) / 4 * ha2 -
      (2 - 2 * profile n y) / 4 * hb2
  · show ((a * √(2 + 2 * profile n y) + b * √(2 - 2 * profile n y)) / 2) ^ 2 +
      ((a * √(2 + 2 * profile n y) - b * √(2 - 2 * profile n y)) / 2) ^ 2 = 2
    linear_combination (hu * a ^ 2 + hv * b ^ 2) / 2 + (2 + 2 * profile n y) / 2 * ha2 +
      (2 - 2 * profile n y) / 2 * hb2

/-- The arcs cover the boundary. -/
theorem exists_eq_edgePoint {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ edge n) :
    ∃ a b : ℝ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ q = edgePoint n a b (q 1) := by
  have hs : ∀ {u c : ℝ}, u ^ 2 = c → ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ u = a * √c := by
    rintro u _ rfl
    rw [Real.sqrt_sq_eq_abs]
    rcases abs_choice u with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  obtain ⟨a, ha, h1⟩ := hs (u := q 0 + q 2) (c := 2 + 2 * profile n (q 1)) (by
    linear_combination hq.2 + 2 * hq.1)
  obtain ⟨b, hb, h2⟩ := hs (u := q 0 - q 2) (c := 2 - 2 * profile n (q 1)) (by
    linear_combination hq.2 - 2 * hq.1)
  refine ⟨a, b, ha, hb, ?_⟩
  ext i
  fin_cases i
  · show q 0 = (a * √(2 + 2 * profile n (q 1)) + b * √(2 - 2 * profile n (q 1))) / 2
    rw [← h1, ← h2]
    ring
  · rfl
  · show q 2 = (a * √(2 + 2 * profile n (q 1)) - b * √(2 - 2 * profile n (q 1))) / 2
    rw [← h1, ← h2]
    ring

/-- For an odd number of strips the boundary is connected. -/
theorem isConnected_edge (hn : Odd n) : IsConnected (edge n) := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  have hle : (-1 : ℝ) ≤ n := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have harc : ∀ a b : ℝ, IsConnected (edgePoint n a b '' Icc (-1) n) := fun a b =>
    (isConnected_Icc hle).image _ (continuous_edgePoint n a b).continuousOn
  have hr : ∀ a b b', edgePoint n a b n = edgePoint n a b' n := fun a b b' => by
    simp [edgePoint, profile_self]
  have hl : ∀ a a' b, edgePoint n a b (-1) = edgePoint n a' b (-1) := fun a a' b => by
    simp [edgePoint, profile_neg_one, hn.neg_one_pow]
  have hab : ∀ a : ℝ,
      IsConnected (edgePoint n a 1 '' Icc (-1) n ∪ edgePoint n a (-1) '' Icc (-1) n) :=
    fun a => IsConnected.union ⟨edgePoint n a 1 n, mem_image_of_mem _ (right_mem_Icc.2 hle),
      hr a 1 (-1) ▸ mem_image_of_mem _ (right_mem_Icc.2 hle)⟩ (harc a 1) (harc a (-1))
  have h := IsConnected.union ⟨edgePoint n 1 1 (-1),
    Or.inl (mem_image_of_mem _ (left_mem_Icc.2 hle)),
    Or.inl (hl 1 (-1) 1 ▸ mem_image_of_mem _ (left_mem_Icc.2 hle))⟩ (hab 1) (hab (-1))
  convert h using 1
  refine Subset.antisymm (fun q hq => ?_) ?_
  · have hy := mem_Icc_of_mem_surface hn0 (edge_subset_surface hq)
    obtain ⟨a, b, ha, hb, hqe⟩ := exists_eq_edgePoint hq
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl (Or.inl ⟨_, hy, hqe.symm⟩)
    · exact Or.inl (Or.inr ⟨_, hy, hqe.symm⟩)
    · exact Or.inr (Or.inl ⟨_, hy, hqe.symm⟩)
    · exact Or.inr (Or.inr ⟨_, hy, hqe.symm⟩)
  · rintro _ ((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)) <;>
      exact edgePoint_mem hn0 (by norm_num) (by norm_num) hy

/-! ### The two sheets -/

/-- The difference of the first coordinate and the modulus of the third along the motion. -/
def slideParam (t : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 - t) * (q 0 - |q 2|) + t * √(2 - 2 * |q 0 * q 2|)

/-- The motion of the sheet `x ≥ 0` along the hyperbolas `x z = c` onto an arc of the boundary. -/
def slide (t : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let s := slideParam t q
  let r := √(s ^ 2 + 4 * |q 0 * q 2|)
  !₂[(r + s) / 2, q 1, max (-((r - s) / 2)) (min ((r - s) / 2) (q 2))]

/-- The motion is continuous. -/
theorem continuous_slide :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) => slide p.1 p.2 := by
  unfold slide slideParam
  fun_prop

/-- The motion does not change the second coordinate. -/
theorem slide_one (t : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : slide t q 1 = q 1 := rfl

/-- The motion does not leave the cylinder. -/
theorem abs_slideParam_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ surface n) (h0 : 0 ≤ q 0) : q 0 - |q 2| ≤ slideParam t q ∧
      |slideParam t q| ≤ √(2 - 2 * |q 0 * q 2|) := by
  obtain ⟨ht0, ht1⟩ := ht
  have hm : |(q 0 - |q 2|)| ≤ √(2 - 2 * |q 0 * q 2|) := by
    refine Real.abs_le_sqrt ?_
    rw [abs_mul, abs_of_nonneg h0]
    linarith [hq.2, sq_abs (q 2), sub_sq (q 0) |q 2|]
  obtain ⟨h1, h2⟩ := abs_le.1 hm
  rw [slideParam, abs_le]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- The third coordinate along the motion. -/
theorem slide_two {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ surface n) (h0 : 0 ≤ q 0) {σ : ℝ} (hσ : q 2 = σ * |q 2|) (hσ' : σ = 1 ∨ σ = -1) :
    slide t q 2 =
      σ * ((√(slideParam t q ^ 2 + 4 * |q 0 * q 2|) - slideParam t q) / 2) := by
  set s := slideParam t q
  set r := √(s ^ 2 + 4 * |q 0 * q 2|) with hr
  have h1 : q 0 - |q 2| ≤ s := (abs_slideParam_le ht hq h0).1
  have hs : s ≤ r := (le_abs_self s).trans (Real.abs_le_sqrt (by linarith [abs_nonneg (q 0 * q 2)]))
  have hr' : r ≤ s + 2 * |q 2| := by
    refine Real.sqrt_le_iff.2 ⟨by linarith [abs_nonneg (q 2)], ?_⟩
    rw [abs_mul, abs_of_nonneg h0]
    nlinarith [mul_nonneg (abs_nonneg (q 2)) (sub_nonneg.2 h1)]
  show max (-((r - s) / 2)) (min ((r - s) / 2) (q 2)) = σ * ((r - s) / 2)
  rw [hσ]
  rcases hσ' with rfl | rfl
  · rw [one_mul, one_mul, min_eq_left (by linarith), max_eq_right (by linarith)]
  · rw [neg_one_mul, neg_one_mul, min_eq_right (by linarith [abs_nonneg (q 2)]),
      max_eq_left (by linarith)]

/-- The sign of a real number. -/
theorem exists_sign (z : ℝ) : ∃ σ : ℝ, z = σ * |z| ∧ (σ = 1 ∨ σ = -1) := by
  rcases abs_choice z with h | h
  · exact ⟨1, by rw [h, one_mul], Or.inl rfl⟩
  · exact ⟨-1, by rw [h]; ring, Or.inr rfl⟩

/-- The motion stays on the sheet. -/
theorem slide_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ surface n) (h0 : 0 ≤ q 0) : slide t q ∈ surface n ∧ 0 ≤ slide t q 0 := by
  obtain ⟨σ, hσ, hσ'⟩ := exists_sign (q 2)
  have hσ2 : σ ^ 2 = 1 := by rcases hσ' with rfl | rfl <;> norm_num
  have h2 := slide_two ht hq h0 hσ hσ'
  have hc : |q 0 * q 2| ≤ 1 := hq.1 ▸ abs_profile_le_one hq
  have hs := (Real.le_sqrt (abs_nonneg _) (by linarith)).1 (abs_slideParam_le ht hq h0).2
  rw [sq_abs] at hs
  have hr := Real.sq_sqrt (show 0 ≤ slideParam t q ^ 2 + 4 * |q 0 * q 2| by positivity)
  have hle : |slideParam t q| ≤ √(slideParam t q ^ 2 + 4 * |q 0 * q 2|) :=
    Real.abs_le_sqrt (by linarith [abs_nonneg (q 0 * q 2)])
  have h1 : slide t q 0 =
    (√(slideParam t q ^ 2 + 4 * |q 0 * q 2|) + slideParam t q) / 2 := rfl
  have h3 : σ * |q 0 * q 2| = q 0 * q 2 := by
    rw [abs_mul, abs_of_nonneg h0, mul_left_comm, ← hσ]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [h1, h2, slide_one, ← hq.1]
    linear_combination σ / 4 * hr + h3
  · rw [h1, h2]
    refine le_of_eq_of_le (b := slideParam t q ^ 2 + 2 * |q 0 * q 2|) ?_ (by linarith)
    linear_combination hr / 2 +
      ((√(slideParam t q ^ 2 + 4 * |q 0 * q 2|) - slideParam t q) / 2) ^ 2 * hσ2
  · rw [h1]
    linarith [neg_abs_le (slideParam t q)]

/-- The motion starts at the point. -/
theorem slide_zero {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ surface n) (h0 : 0 ≤ q 0) :
    slide 0 q = q := by
  obtain ⟨σ, hσ, hσ'⟩ := exists_sign (q 2)
  have h2 := slide_two (left_mem_Icc.2 zero_le_one) hq h0 hσ hσ'
  have hs : slideParam 0 q = q 0 - |q 2| := by simp [slideParam]
  have hr : √(slideParam 0 q ^ 2 + 4 * |q 0 * q 2|) = q 0 + |q 2| := by
    rw [hs, abs_mul, abs_of_nonneg h0, ← Real.sqrt_sq (by positivity : 0 ≤ q 0 + |q 2|)]
    congr 1
    ring
  ext i
  fin_cases i
  · show (√(slideParam 0 q ^ 2 + 4 * |q 0 * q 2|) + slideParam 0 q) / 2 = q 0
    rw [hr, hs]
    ring
  · rfl
  · show slide 0 q 2 = q 2
    rw [h2, hr, hs]
    linear_combination -hσ

/-- The motion ends on an arc of the boundary. -/
theorem slide_end {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ surface n) (h0 : 0 ≤ q 0) :
    slide 1 q = edgePoint n 1 1 (q 1) := by
  obtain ⟨σ, hσ, hσ'⟩ := exists_sign (q 2)
  have h2 := slide_two (right_mem_Icc.2 zero_le_one) hq h0 hσ hσ'
  have hc : |q 0 * q 2| ≤ 1 := hq.1 ▸ abs_profile_le_one hq
  have h3 : σ * |q 0 * q 2| = profile n (q 1) := by
    rw [← hq.1, abs_mul, abs_of_nonneg h0, mul_left_comm, ← hσ]
  have hs : slideParam 1 q = √(2 - 2 * |q 0 * q 2|) := by simp [slideParam]
  have hr : √(slideParam 1 q ^ 2 + 4 * |q 0 * q 2|) = √(2 + 2 * |q 0 * q 2|) := by
    rw [hs, Real.sq_sqrt (by linarith)]
    congr 1
    ring
  ext i
  fin_cases i
  · show (√(slideParam 1 q ^ 2 + 4 * |q 0 * q 2|) + slideParam 1 q) / 2 =
      (1 * √(2 + 2 * profile n (q 1)) + 1 * √(2 - 2 * profile n (q 1))) / 2
    rw [hr, hs, ← h3]
    rcases hσ' with rfl | rfl
    · simp
    · rw [neg_one_mul, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
      ring
  · rfl
  · show slide 1 q 2 = (1 * √(2 + 2 * profile n (q 1)) - 1 * √(2 - 2 * profile n (q 1))) / 2
    rw [h2, hr, hs, ← h3]
    rcases hσ' with rfl | rfl
    · simp
    · rw [neg_one_mul |q 0 * q 2|, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
      ring

/-- The half turn about the second axis, which exchanges the two sheets. -/
def turn (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := !₂[-q 0, q 1, -q 2]

/-- The half turn is continuous. -/
theorem continuous_turn : Continuous turn := by
  unfold turn
  fun_prop

/-- The half turn is its own inverse. -/
theorem turn_turn (q : EuclideanSpace ℝ (Fin 3)) : turn (turn q) = q := by
  ext i
  fin_cases i <;> simp [turn]

/-- The half turn preserves the surface. -/
theorem turn_mem {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ surface n) : turn q ∈ surface n := by
  simpa [turn, surface] using hq

/-- The half turn preserves the boundary. -/
theorem turn_mem_edge {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ edge n) : turn q ∈ edge n := by
  simpa [turn, edge] using hq

/-- For an odd number of strips the surface is connected. -/
theorem isConnected_surface (hn : Odd n) : IsConnected (surface n) := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  have he := isConnected_edge hn
  obtain ⟨x, hx⟩ := he.nonempty
  -- a path to the boundary
  have key : ∀ q ∈ surface n, 0 ≤ q 0 → ∃ s ⊆ surface n, q ∈ s ∧ (s ∩ edge n).Nonempty ∧
      IsConnected s := fun q hq h0 => by
    refine ⟨(fun t => slide t q) '' Icc 0 1, ?_, ⟨0, left_mem_Icc.2 zero_le_one, slide_zero hq h0⟩,
      ⟨_, ⟨1, right_mem_Icc.2 zero_le_one, slide_end hq h0⟩, edgePoint_mem hn0 (Or.inl rfl)
        (Or.inl rfl) (mem_Icc_of_mem_surface hn0 hq)⟩,
      (isConnected_Icc zero_le_one).image _
        (continuous_slide.comp (by fun_prop : Continuous fun t : ℝ => (t, q))).continuousOn⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (slide_mem ht hq h0).1
  refine ⟨⟨x, edge_subset_surface hx⟩, isPreconnected_of_forall x fun q hq => ?_⟩
  obtain ⟨s, hs, hqs, hse, hc⟩ : ∃ s ⊆ surface n, q ∈ s ∧ (s ∩ edge n).Nonempty ∧
      IsConnected s := by
    rcases le_total 0 (q 0) with h0 | h0
    · exact key q hq h0
    · obtain ⟨s, hs, hqs, ⟨y, hy, hye⟩, hc⟩ := key (turn q) (turn_mem hq) (neg_nonneg.2 h0)
      exact ⟨turn '' s, image_subset_iff.2 fun p hp => turn_mem (hs hp),
        ⟨turn q, hqs, turn_turn q⟩, ⟨turn y, mem_image_of_mem _ hy, turn_mem_edge hye⟩,
        hc.image _ continuous_turn.continuousOn⟩
  exact ⟨s ∪ edge n, union_subset hs edge_subset_surface, Or.inr hx, Or.inl hqs,
    (IsConnected.union hse hc he).isPreconnected⟩

/-! ### The knot -/

/-- For an odd number of strips the boundary is a knot. -/
theorem exists_carrier_eq_edge (hn : Odd n) :
    ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, K.carrier = edge n := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  have hclosed : IsClosed (edge n) := by
    have hp := (contDiff_profile n).continuous
    have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 * q 2 := by fun_prop
    have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => profile n (q 1) := by fun_prop
    have h3 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 ^ 2 + q 2 ^ 2 := by fun_prop
    exact (isClosed_eq h1 h2).inter (isClosed_eq h3 continuous_const)
  obtain ⟨m, L, hL⟩ := GordonLitherland.exists_link_of_lineCharts
    ((isCompact_surface hn0).of_isClosed_subset hclosed edge_subset_surface) fun p hp => by
      obtain ⟨φ, hφ, hpφ, -, hC⟩ := isSurfaceWithEdgeAt_surface hn0 hp
      refine ⟨φ, hφ, hpφ, fun q hq => ⟨fun h => ?_, fun h => ?_⟩⟩
      · exact (hC.subset (mem_image_of_mem φ ⟨hq, h⟩)).2
      · obtain ⟨q', hq', he⟩ := hC.superset ⟨φ.map_source hq, h⟩
        exact φ.injOn hq'.1 hq he ▸ hq'.2
  have hconn : ConnectedSpace L.carrier :=
    isConnected_iff_connectedSpace.1 (hL ▸ isConnected_edge hn)
  obtain rfl : m = 1 := by
    rw [← L.card_connectedComponents_carrier]
    exact Nat.card_eq_one_iff_unique.2
      ⟨inferInstance, ⟨ConnectedComponents.mk (Classical.arbitrary _)⟩⟩
  exact ⟨L, hL⟩

/-- **The boundary is a knot with the surface as a two-sided spanning surface.** -/
theorem exists_isOrientedSpan (hn : Odd n) :
    ∃ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      K.carrier = edge n ∧ IsOrientedSpan K (surface n) ν := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  obtain ⟨K, hK⟩ := exists_carrier_eq_edge hn
  have hg : Continuous (gradient n) := by
    have := (contDiff_profile n).continuous_deriv (by simp)
    unfold gradient
    fun_prop
  refine ⟨K, fun q => ‖gradient n q‖⁻¹ • gradient n q, hK, isCompact_surface hn0,
    isConnected_surface hn, fun p hp => isSurfaceAt_surface hn0 (hK ▸ hp),
    fun p hp => hK ▸ isSurfaceWithEdgeAt_surface hn0 (hK ▸ hp), ?_, fun p hp => ?_,
    fun γ w hγ hw => ?_⟩
  · exact ContinuousOn.smul (hg.norm.continuousOn.inv₀ fun p hp =>
      norm_ne_zero_iff.2 (gradient_ne_zero hn0 hp)) hg.continuousOn
  · exact norm_smul_inv_norm (gradient_ne_zero hn0 hp)
  · have h1 := (hasFDerivAt_equation n (γ 0)).comp_hasDerivWithinAt 0 hw
    have h2 : HasDerivWithinAt
        ((fun q : EuclideanSpace ℝ (Fin 3) => q 0 * q 2 - profile n (q 1)) ∘ γ) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const _ _ (0 : ℝ)).congr
      (fun s hs => sub_eq_zero.2 (hγ s hs).1) (sub_eq_zero.2 (hγ 0 le_rfl).1)
    have h3 : inner ℝ (gradient n (γ 0)) w = 0 :=
      (uniqueDiffWithinAt_Ici 0).eq_deriv _ h1 h2
    rw [real_inner_smul_left, h3, mul_zero]

end Knot.SeifertRealisation
