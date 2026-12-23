/-
Rays of lattice points in the cones of the boundary plane that avoid the south.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.ExchangeLaws
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rays in cones

A ray from a lattice point in a direction that is neither north nor south is a graph over the
first coordinate, and its tube is the lattice points within distance two of it. Points near far
points of an inner direction of a cone lie in it. So every cone holds tubes, a column far out
between two rays of a cone lies in it, and so does a far segment across the north when the cone
holds that direction. Of two rays with disjoint tubes the parities of which side each start lies
on add up to the order of the directions.

## Main definitions

* `FurtherTheory.WalkerWangExchange.Ray`: a ray, and `Ray.InTube` its tube.
* `FurtherTheory.WalkerWangExchange.RayIn`: a ray whose tube and direction lie in a cone.

## Main results

* `FurtherTheory.WalkerWangExchange.inCone_of_near`
* `FurtherTheory.WalkerWangExchange.exists_of_inCone_push`
* `FurtherTheory.WalkerWangExchange.crossing_parity`
-/

open HigherFusion.WalkerWang Complex

namespace FurtherTheory.WalkerWangExchange

/-- The point of the boundary plane under a site. -/
def planePoint (s : Site) : ℤ × ℤ := ((basePoint s).1, (basePoint s).2.1)

/-- A lattice point as a complex number. -/
def toComplex (p : ℤ × ℤ) : ℂ := ⟨p.1, p.2⟩

/-- The unit vector of an angle. -/
noncomputable def dirVec (u : ℝ) : ℂ := Complex.exp (u * Complex.I)

section General

variable {θ₀ : ℝ}

/-- A lattice point lies in a cone. -/
def InCone (C : Cone θ₀) (p : ℤ × ℤ) : Prop :=
  ∃ t ∈ Set.Ioo C.start C.finish, ∃ r : ℝ, 0 < r ∧
    (p.1 : ℝ) = C.apex.1 + r * Real.cos t ∧ (p.2 : ℝ) = C.apex.2 + r * Real.sin t

/-- A site lies over a cone when its point lies in it. -/
theorem mem_sites_iff (C : Cone θ₀) (s : Site) : s ∈ C.sites ↔ InCone C (planePoint s) := Iff.rfl

/-- The apex as a complex number. -/
def apexComplex (C : Cone θ₀) : ℂ := ⟨C.apex.1, C.apex.2⟩

/-- The components of a multiple of a unit vector. -/
theorem re_im_smul_dirVec (r u : ℝ) :
    ((r : ℂ) * dirVec u).re = r * Real.cos u ∧ ((r : ℂ) * dirVec u).im = r * Real.sin u := by
  simp [dirVec, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Near far points of the inner directions of a cone the lattice points lie in it. -/
theorem inCone_of_near (C : Cone θ₀) {l h : ℝ} (hl : C.start < l) (hh : h < C.finish) (K : ℝ) :
    ∃ R : ℝ, ∀ (p : ℤ × ℤ) (u r : ℝ), l ≤ u → u ≤ h → R ≤ r →
      ‖toComplex p - (apexComplex C + (r : ℂ) * dirVec u)‖ ≤ K → InCone C p := by
  have he : 0 < min (l - C.start) (C.finish - h) := lt_min (by linarith) (by linarith)
  obtain ⟨δ, hδ, harg⟩ :=
    Metric.continuousAt_iff.1 (Complex.continuousAt_arg Complex.one_mem_slitPlane) _ he
  refine ⟨|K| / δ + |K| + 1, fun p u r hu₁ hu₂ hr hd => ?_⟩
  have h0 : 0 ≤ |K| / δ := by positivity
  have hr0 : 0 < r := by linarith [abs_nonneg K]
  set z : ℂ := toComplex p - apexComplex C with hz
  set e : ℂ := (r : ℂ) * dirVec u with he'
  have hne : e ≠ 0 := mul_ne_zero (by exact_mod_cast hr0.ne') (Complex.exp_ne_zero _)
  have hnorm : ‖e‖ = r := by
    rw [he', dirVec, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_of_nonneg hr0.le]
  set w : ℂ := z / e with hw
  have hw1 : ‖w - 1‖ ≤ |K| / r := by
    rw [hw, div_sub_one hne, norm_div, hnorm]
    refine div_le_div_of_nonneg_right (le_trans ?_ (le_abs_self K)) hr0.le
    rwa [hz, sub_sub]
  have hK1 : |K| / r < δ := by
    rw [div_lt_iff₀ hr0]
    have : δ * (|K| / δ + 1) ≤ δ * r :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg K]) hδ.le
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    linarith
  have ha := harg (x := w) (by rw [dist_eq_norm]; linarith)
  rw [dist_eq_norm, Complex.arg_one, sub_zero, Real.norm_eq_abs, abs_lt] at ha
  have hw0 : w ≠ 0 := fun h => by
    rw [h, zero_sub, norm_neg, norm_one, le_div_iff₀ hr0] at hw1
    linarith
  have hzu : z = ((r * ‖w‖ : ℝ) : ℂ) * dirVec (u + w.arg) := by
    rw [← div_mul_cancel₀ z hne, ← hw]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [he', dirVec, dirVec]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  refine ⟨u + w.arg, ⟨by linarith [ha.1, min_le_left (l - C.start) (C.finish - h)],
    by linarith [ha.2, min_le_right (l - C.start) (C.finish - h)]⟩, r * ‖w‖,
    mul_pos hr0 (norm_pos_iff.2 hw0), ?_, ?_⟩
  · have := congrArg Complex.re hzu
    rw [(re_im_smul_dirVec _ _).1, hz] at this
    simp [toComplex, apexComplex] at this
    linarith
  · have := congrArg Complex.im hzu
    rw [(re_im_smul_dirVec _ _).2, hz] at this
    simp [toComplex, apexComplex] at this
    linarith

/-- The points of a cone pushed far enough are far from its apex, in its own directions. -/
theorem exists_of_inCone_push (C : Cone θ₀) (R : ℝ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t, N ≤ t → ∀ p, InCone (C.push t) p →
      ∃ u ∈ Set.Ioo C.start C.finish, ∃ r : ℝ, R ≤ r ∧
        toComplex p = apexComplex C + (r : ℂ) * dirVec u := by
  set m : ℝ := (C.start + C.finish) / 2 with hm
  set al : ℝ := (C.finish - C.start) / 2 with hal
  have hal0 : 0 < al := by linarith [C.start_lt_finish]
  have halπ : al < Real.pi := by linarith [C.lt_start, C.finish_lt]
  have hs : 0 < Real.sin al := Real.sin_pos_of_pos_of_lt_pi hal0 halπ
  refine ⟨|R| / Real.sin al, by positivity, fun t ht p hp => ?_⟩
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have htR : |R| ≤ t * Real.sin al := by rwa [div_le_iff₀ hs] at ht
  obtain ⟨u', hu', r', hr', hx', hy'⟩ :=
    (mem_sites_iff C (Sum.inl (Sum.inl ((p.1, p.2, 0), 0)))).1 (C.sites_push_subset ht0 hp)
  simp only [planePoint, basePoint] at hx' hy'
  refine ⟨u', hu', r', ?_, Complex.ext ?_ ?_⟩
  rotate_left
  · rw [Complex.add_re, (re_im_smul_dirVec _ _).1]
    exact hx'
  · rw [Complex.add_im, (re_im_smul_dirVec _ _).2]
    exact hy'
  obtain ⟨v, ⟨hv₁, hv₂⟩, s, hs0, hx, hy⟩ := hp
  change C.start < v at hv₁
  change v < C.finish at hv₂
  simp only [Cone.push, ← hm] at hx hy
  have hc : Real.cos al ≤ Real.cos (v - m) := by
    rw [← Real.cos_abs (v - m)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) halπ.le
      (abs_le.2 ⟨by linarith, by linarith⟩)
  have h1 : r' ^ 2 = t ^ 2 + 2 * t * s * Real.cos (v - m) + s ^ 2 := by
    have ex : r' * Real.cos u' = t * Real.cos m + s * Real.cos v := by linarith
    have ey : r' * Real.sin u' = t * Real.sin m + s * Real.sin v := by linarith
    rw [Real.cos_sub]
    linear_combination (r' * Real.cos u' + t * Real.cos m + s * Real.cos v) * ex +
      (r' * Real.sin u' + t * Real.sin m + s * Real.sin v) * ey -
      r' ^ 2 * Real.sin_sq_add_cos_sq u' + t ^ 2 * Real.sin_sq_add_cos_sq m +
      s ^ 2 * Real.sin_sq_add_cos_sq v
  have h2 : (t * Real.sin al) ^ 2 ≤ r' ^ 2 := by
    have h3 : t * s * Real.cos al ≤ t * s * Real.cos (v - m) :=
      mul_le_mul_of_nonneg_left hc (mul_nonneg ht0 hs0.le)
    rw [mul_pow, Real.sin_sq]
    nlinarith [sq_nonneg (s + t * Real.cos al)]
  have h4 := (pow_le_pow_iff_left₀ (mul_nonneg ht0 hs.le) hr'.le two_ne_zero).1 h2
  linarith [le_abs_self R]

end General

/-- The forbidden direction: the south. -/
noncomputable abbrev south : ℝ := -(Real.pi / 2)

/-- A ray from a lattice point in a direction that is neither north nor south. -/
structure Ray where
  /-- The first point. -/
  start : ℤ × ℤ
  /-- The direction. -/
  angle : ℝ
  south_lt : south < angle
  lt_south : angle < south + 2 * Real.pi
  ne_north : angle ≠ Real.pi / 2

namespace Ray

variable (r : Ray)

/-- The ray runs eastwards. -/
def East : Prop := r.angle < Real.pi / 2

/-- The second coordinate of the line at a first coordinate. -/
noncomputable def height (X : ℝ) : ℝ := r.start.2 + Real.tan r.angle * (X - r.start.1)

/-- The lattice point below the line. -/
noncomputable def step (x : ℤ) : ℤ := ⌊r.height x⌋

/-- The first coordinates of the ray. -/
def Forward (X : ℝ) : Prop :=
  (r.East → (r.start.1 : ℝ) ≤ X) ∧ (¬r.East → X ≤ r.start.1)

/-- The lattice points near the ray. -/
def InTube (p : ℤ × ℤ) : Prop :=
  ∃ X : ℝ, r.Forward X ∧ |(p.1 : ℝ) - X| + |(p.2 : ℝ) - r.height X| ≤ 2

/-- The line passes through the first point. -/
theorem height_start : r.height r.start.1 = r.start.2 := by simp [height]

/-- The step at the first point is its second coordinate. -/
theorem step_start : r.step r.start.1 = r.start.2 := by simp [step, height_start]

/-- The ray starts where it is forward. -/
theorem forward_start : r.Forward r.start.1 := ⟨fun _ => le_rfl, fun _ => le_rfl⟩

/-- The first point is in the tube. -/
theorem inTube_start : r.InTube r.start :=
  ⟨r.start.1, r.forward_start, by simp [height_start]⟩

/-- The sign of the cosine of the direction. -/
theorem cos_sign : (r.East → 0 < Real.cos r.angle) ∧ (¬r.East → Real.cos r.angle < 0) := by
  have h₁ : -(Real.pi / 2) < r.angle := r.south_lt
  have h₂ : r.angle < -(Real.pi / 2) + 2 * Real.pi := r.lt_south
  refine ⟨fun h => Real.cos_pos_of_mem_Ioo ⟨h₁, h⟩, fun h => ?_⟩
  exact Real.cos_neg_of_pi_div_two_lt_of_lt (lt_of_le_of_ne (not_lt.1 h) r.ne_north.symm)
    (by linarith)

/-- A forward point of the line is a point of the ray. -/
theorem exists_eq_add {X : ℝ} (hX : r.Forward X) :
    ∃ s : ℝ, 0 ≤ s ∧ (⟨X, r.height X⟩ : ℂ) = toComplex r.start + (s : ℂ) * dirVec r.angle := by
  have hc : Real.cos r.angle ≠ 0 := fun h => by
    by_cases he : r.East
    · linarith [r.cos_sign.1 he]
    · linarith [r.cos_sign.2 he]
  refine ⟨(X - r.start.1) / Real.cos r.angle, ?_, Complex.ext ?_ ?_⟩
  · by_cases he : r.East
    · exact div_nonneg (by linarith [hX.1 he]) (r.cos_sign.1 he).le
    · exact div_nonneg_of_nonpos (by linarith [hX.2 he]) (r.cos_sign.2 he).le
  · rw [Complex.add_re, (re_im_smul_dirVec _ _).1, div_mul_cancel₀ _ hc]
    simp [toComplex]
  · rw [Complex.add_im, (re_im_smul_dirVec _ _).2]
    simp only [height, toComplex, Real.tan_eq_sin_div_cos]
    ring

end Ray

/-- The direction of the ray is inside the cone and its tube in the cone. -/
structure RayIn (C : Cone south) (r : Ray) : Prop where
  start_lt : C.start < r.angle
  lt_finish : r.angle < C.finish
  inCone : ∀ p, r.InTube p → InCone C p

/-- Rays from points near far points of their own, inner direction of a cone lie in it. -/
theorem rayIn_of_near (C : Cone south) {l h : ℝ} (hl : C.start < l) (hh : h < C.finish) (K : ℝ) :
    ∃ R : ℝ, ∀ (r : Ray) (ρ : ℝ), l ≤ r.angle → r.angle ≤ h → R ≤ ρ →
      ‖toComplex r.start - (apexComplex C + (ρ : ℂ) * dirVec r.angle)‖ ≤ K → RayIn C r := by
  obtain ⟨R, hR⟩ := inCone_of_near C hl hh (K + 2)
  refine ⟨R, fun r ρ h₁ h₂ hρ hd => ⟨by linarith, by linarith, fun p ⟨X, hX, hp⟩ => ?_⟩⟩
  obtain ⟨s, hs, hXs⟩ := r.exists_eq_add hX
  refine hR p r.angle (ρ + s) h₁ h₂ (by linarith) ?_
  have e : toComplex p - (apexComplex C + ((ρ + s : ℝ) : ℂ) * dirVec r.angle) =
      (toComplex p - ⟨X, r.height X⟩) +
        (toComplex r.start - (apexComplex C + (ρ : ℂ) * dirVec r.angle)) := by
    rw [hXs]
    push_cast
    ring
  have h1 : ‖toComplex p - ⟨X, r.height X⟩‖ ≤ 2 :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (by simpa [toComplex] using hp)
  rw [e]
  linarith [norm_add_le (toComplex p - ⟨X, r.height X⟩)
    (toComplex r.start - (apexComplex C + (ρ : ℂ) * dirVec r.angle))]

/-- A lattice point within distance one of a point of the plane. -/
theorem exists_round (z : ℂ) : ∃ p : ℤ × ℤ, ‖toComplex p - z‖ ≤ 1 := by
  refine ⟨(round z.re, round z.im), (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  have h1 := abs_sub_round z.re
  have h2 := abs_sub_round z.im
  rw [abs_sub_comm] at h1 h2
  simpa [toComplex] using le_trans (add_le_add h1 h2) (by norm_num)

/-- Every cone holds a ray in each of its inner directions but the north, starting arbitrarily
far out. -/
theorem exists_rayIn (C : Cone south) {φ : ℝ} (h₁ : C.start < φ) (h₂ : φ < C.finish)
    (hn : φ ≠ Real.pi / 2) :
    ∃ R : ℝ, ∀ ρ, R ≤ ρ → ∀ v : ℤ × ℤ, ‖toComplex v - (apexComplex C + (ρ : ℂ) * dirVec φ)‖ ≤ 1 →
      RayIn C ⟨v, φ, C.lt_start.trans h₁, h₂.trans C.finish_lt, hn⟩ := by
  obtain ⟨R, hR⟩ := rayIn_of_near C h₁ h₂ 1
  exact ⟨R, fun ρ hρ v hv =>
    hR ⟨v, φ, C.lt_start.trans h₁, h₂.trans C.finish_lt, hn⟩ ρ le_rfl le_rfl hρ hv⟩

/-- The slope of a direction between two on one side of the north. -/
theorem arctan_mem_of_sameSide {φ φ' : ℝ} (r r' : Ray) (hr : r.angle = φ) (hr' : r'.angle = φ')
    (hside : r.East ↔ r'.East) {a : ℝ} (ha : min (Real.tan φ) (Real.tan φ') ≤ a)
    (ha' : a ≤ max (Real.tan φ) (Real.tan φ')) :
    min φ φ' ≤ Real.arctan a + (if φ < Real.pi / 2 then 0 else Real.pi) ∧
      Real.arctan a + (if φ < Real.pi / 2 then 0 else Real.pi) ≤ max φ φ' := by
  subst hr hr'
  have key : ∀ q : Ray, (q.East ↔ r.East) →
      Real.arctan (Real.tan q.angle) + (if r.angle < Real.pi / 2 then 0 else Real.pi) =
        q.angle := by
    intro q hq
    by_cases he : r.East
    · rw [if_pos (show r.angle < Real.pi / 2 from he), add_zero]
      exact Real.arctan_tan q.south_lt (hq.2 he)
    · rw [if_neg (show ¬r.angle < Real.pi / 2 from he), ← Real.tan_sub_pi q.angle,
        Real.arctan_tan ?_ ?_, sub_add_cancel]
      · have := lt_of_le_of_ne (not_lt.1 fun h => he (hq.1 h)) q.ne_north.symm
        linarith
      · have : q.angle < -(Real.pi / 2) + 2 * Real.pi := q.lt_south
        linarith
  constructor
  · rcases min_le_iff.1 ha with h | h
    · have := Real.arctan_le_arctan_iff.2 h
      linarith [key r Iff.rfl, min_le_left r.angle r'.angle]
    · have := Real.arctan_le_arctan_iff.2 h
      linarith [key r' hside.symm, min_le_right r.angle r'.angle]
  · rcases le_max_iff.1 ha' with h | h
    · have := Real.arctan_le_arctan_iff.2 h
      linarith [key r Iff.rfl, le_max_left r.angle r'.angle]
    · have := Real.arctan_le_arctan_iff.2 h
      linarith [key r' hside.symm, le_max_right r.angle r'.angle]

/-- Far out, a column between two rays of one side of a cone lies in it. -/
theorem exists_column_mem (C : Cone south) {r r' : Ray} (hr : C.start < r.angle)
    (hr₂ : r.angle < C.finish) (hr' : C.start < r'.angle) (hr'₂ : r'.angle < C.finish)
    (hside : r.East ↔ r'.East) :
    ∃ M : ℤ, ∀ x y : ℤ, (r.East → M ≤ x) → (¬r.East → x ≤ -M) →
      min (r.height x) (r'.height x) - 1 ≤ y → (y : ℝ) ≤ max (r.height x) (r'.height x) + 1 →
      InCone C (x, y) := by
  set c : ℝ := |(r.start.2 : ℝ) - Real.tan r.angle * r.start.1| +
    |(r'.start.2 : ℝ) - Real.tan r'.angle * r'.start.1| + 1 with hc
  obtain ⟨R, hR⟩ := inCone_of_near C (lt_min hr hr') (max_lt hr₂ hr'₂)
    (c + (|C.apex.1| + |C.apex.2|))
  refine ⟨max 1 ⌈R⌉, fun x y hE hW hy hy' => ?_⟩
  set P := r.height x with hP
  set Q := r'.height x with hQ
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ |(y : ℝ) - ((1 - θ) * P + θ * Q)| ≤ 1 := by
    set y' := max (min P Q) (min (y : ℝ) (max P Q)) with hy'def
    have hin : min P Q ≤ y' ∧ y' ≤ max P Q :=
      ⟨le_max_left _ _, max_le min_le_max (min_le_right _ _)⟩
    have hclose : |(y : ℝ) - y'| ≤ 1 := by
      have h1 : y' ≤ (y : ℝ) + 1 := max_le (by linarith) ((min_le_left _ _).trans (by linarith))
      have h2 : (y : ℝ) - 1 ≤ y' := le_max_of_le_right (le_min (by linarith) (by linarith))
      rw [abs_le]
      constructor <;> linarith
    have hseg : y' ∈ segment ℝ P Q := by rw [segment_eq_uIcc]; exact hin
    rw [segment_eq_image] at hseg
    obtain ⟨θ, ⟨h₀, h₁⟩, e⟩ := hseg
    exact ⟨θ, h₀, h₁, by rw [show (1 - θ) * P + θ * Q = y' by simpa using e]; exact hclose⟩
  set a : ℝ := (1 - θ) * Real.tan r.angle + θ * Real.tan r'.angle with ha
  obtain ⟨hu₁, hu₂⟩ := arctan_mem_of_sameSide (a := a) r r' rfl rfl hside
    (by
      have h1 := mul_le_mul_of_nonneg_left (min_le_left (Real.tan r.angle) (Real.tan r'.angle))
        (sub_nonneg.2 hθ₁)
      have h2 := mul_le_mul_of_nonneg_left (min_le_right (Real.tan r.angle) (Real.tan r'.angle))
        hθ₀
      linarith)
    (by
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (Real.tan r.angle) (Real.tan r'.angle))
        (sub_nonneg.2 hθ₁)
      have h2 := mul_le_mul_of_nonneg_left (le_max_right (Real.tan r.angle) (Real.tan r'.angle))
        hθ₀
      linarith)
  have hcos := Real.cos_arctan_pos a
  have hsin : Real.sin (Real.arctan a) = a * Real.cos (Real.arctan a) := by
    rw [← Real.tan_mul_cos hcos.ne', Real.tan_arctan]
  have hMR : R ≤ ((max 1 ⌈R⌉ : ℤ) : ℝ) :=
    (Int.le_ceil R).trans (by exact_mod_cast le_max_right 1 ⌈R⌉)
  have hM1 : (1 : ℝ) ≤ ((max 1 ⌈R⌉ : ℤ) : ℝ) := by exact_mod_cast le_max_left 1 ⌈R⌉
  have hxabs : ((max 1 ⌈R⌉ : ℤ) : ℝ) ≤ |(x : ℝ)| := by
    by_cases he : r.East
    · exact le_trans (by exact_mod_cast hE he) (le_abs_self _)
    · refine le_trans ?_ (neg_le_abs _)
      have : ((x : ℤ) : ℝ) ≤ ((-(max 1 ⌈R⌉) : ℤ) : ℝ) := by exact_mod_cast hW he
      push_cast at this ⊢
      linarith
  have hρ : |(x : ℝ)| ≤ |(x : ℝ)| / Real.cos (Real.arctan a) := by
    rw [le_div_iff₀ hcos]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.cos_le_one _)
  refine hR (x, y) _ (|(x : ℝ)| / Real.cos (Real.arctan a)) hu₁ hu₂ (by linarith) ?_
  have hpt : ((|(x : ℝ)| / Real.cos (Real.arctan a) : ℝ) : ℂ) *
      dirVec (Real.arctan a + if r.angle < Real.pi / 2 then 0 else Real.pi) = ⟨x, a * x⟩ := by
    by_cases he : r.East
    · have hx0 : 0 ≤ (x : ℝ) := by
        have : ((max 1 ⌈R⌉ : ℤ) : ℝ) ≤ x := by exact_mod_cast hE he
        linarith
      rw [if_pos (show r.angle < Real.pi / 2 from he), add_zero, abs_of_nonneg hx0]
      refine Complex.ext ?_ ?_
      · rw [(re_im_smul_dirVec _ _).1, div_mul_cancel₀ _ hcos.ne']
      · rw [(re_im_smul_dirVec _ _).2, hsin]
        field_simp
    · have hx0 : (x : ℝ) ≤ 0 := by
        have : ((x : ℤ) : ℝ) ≤ ((-(max 1 ⌈R⌉) : ℤ) : ℝ) := by exact_mod_cast hW he
        rw [Int.cast_neg] at this
        linarith
      rw [if_neg (show ¬r.angle < Real.pi / 2 from he), abs_of_nonpos hx0]
      refine Complex.ext ?_ ?_
      · rw [(re_im_smul_dirVec _ _).1, Real.cos_add_pi, mul_neg, div_mul_cancel₀ _ hcos.ne',
          neg_neg]
      · rw [(re_im_smul_dirVec _ _).2, Real.sin_add_pi, hsin]
        field_simp
  rw [hpt]
  have e : toComplex (x, y) - (apexComplex C + ⟨(x : ℝ), a * x⟩) =
      ⟨-C.apex.1, ((y : ℝ) - ((1 - θ) * P + θ * Q)) +
        ((1 - θ) * (r.start.2 - Real.tan r.angle * r.start.1) +
          θ * (r'.start.2 - Real.tan r'.angle * r'.start.1)) - C.apex.2⟩ := by
    refine Complex.ext ?_ ?_ <;> simp [toComplex, apexComplex, hP, hQ, Ray.height, ha]
    ring
  rw [e]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [abs_neg, hc]
  set c₁ : ℝ := r.start.2 - Real.tan r.angle * r.start.1
  set c₂ : ℝ := r'.start.2 - Real.tan r'.angle * r'.start.1
  have h1 : |(1 - θ) * c₁ + θ * c₂| ≤ |c₁| + |c₂| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hθ₁), abs_of_nonneg hθ₀]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
      (mul_le_of_le_one_left (abs_nonneg _) hθ₁)
  have h2 := abs_sub ((y : ℝ) - ((1 - θ) * P + θ * Q) + ((1 - θ) * c₁ + θ * c₂)) C.apex.2
  have h3 := abs_add_le ((y : ℝ) - ((1 - θ) * P + θ * Q)) ((1 - θ) * c₁ + θ * c₂)
  linarith

/-- Far out, a segment across the north, high above, lies in a cone that holds the north. -/
theorem exists_top_mem (C : Cone south) (h₁ : C.start < Real.pi / 2)
    (h₂ : Real.pi / 2 < C.finish) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ M : ℤ, ∀ m : ℤ, M ≤ m → ∀ x : ℤ, -m ≤ x → x ≤ m →
      InCone C (x, L * m) := by
  set e := min (Real.pi / 2 - C.start) (C.finish - Real.pi / 2) / 2 with he
  have he0 : 0 < e := by rw [he]; exact div_pos (lt_min (by linarith) (by linarith)) two_pos
  have hl : C.start < Real.pi / 2 - e := by
    rw [he]; linarith [min_le_left (Real.pi / 2 - C.start) (C.finish - Real.pi / 2)]
  have hh : Real.pi / 2 + e < C.finish := by
    rw [he]; linarith [min_le_right (Real.pi / 2 - C.start) (C.finish - Real.pi / 2)]
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 (Real.continuous_arctan.continuousAt (x := 0))
    e he0
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  refine ⟨n + 1, fun L hL => ?_⟩
  obtain ⟨R, hR⟩ := inCone_of_near C hl hh (|C.apex.1| + |C.apex.2|)
  refine ⟨max 1 ⌈R⌉, fun m hm x hx hx' => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
  have hmR : R ≤ m := (Int.le_ceil R).trans (by exact_mod_cast (le_max_right _ _).trans hm)
  have hLn : (n : ℝ) + 1 ≤ L := by exact_mod_cast hL
  have hY : (m : ℝ) ≤ L * m := le_mul_of_one_le_left (by linarith)
      (by linarith [n.cast_nonneg (α := ℝ)])
  have hY0 : (0 : ℝ) < L * m := by linarith
  set q : ℝ := x / (L * m) with hq
  have hqδ : |q| < δ := by
    rw [hq, abs_div, abs_of_pos hY0, div_lt_iff₀ hY0]
    have hxm : |(x : ℝ)| ≤ m := abs_le.2 ⟨by exact_mod_cast hx, by exact_mod_cast hx'⟩
    have : 1 < δ * L := by
      have := mul_lt_mul_of_pos_left (lt_of_lt_of_le hn (by linarith : (n : ℝ) ≤ L)) hδ
      rwa [mul_div_cancel₀ _ hδ.ne'] at this
    nlinarith
  have ha := hcont (x := q) (by rw [dist_eq_norm]; simpa using hqδ)
  rw [Real.arctan_zero, dist_eq_norm, sub_zero, Real.norm_eq_abs, abs_lt] at ha
  have hcos := Real.cos_arctan_pos q
  have hρ : (L : ℝ) * m ≤ L * m / Real.cos (Real.arctan q) := by
    rw [le_div_iff₀ hcos]
    exact mul_le_of_le_one_right hY0.le (Real.cos_le_one _)
  refine hR (x, L * m) (Real.pi / 2 - Real.arctan q) (L * m / Real.cos (Real.arctan q))
    (by linarith [ha.2]) (by linarith [ha.1]) (by linarith) ?_
  have hpt : ((L * m / Real.cos (Real.arctan q) : ℝ) : ℂ) *
      dirVec (Real.pi / 2 - Real.arctan q) = toComplex (x, L * m) := by
    refine Complex.ext ?_ ?_
    · rw [(re_im_smul_dirVec _ _).1, Real.cos_pi_div_two_sub, ← Real.tan_mul_cos hcos.ne',
        Real.tan_arctan, hq]
      have hL0 : (L : ℝ) ≠ 0 := fun h0 => by rw [h0] at hLn; linarith [n.cast_nonneg (α := ℝ)]
      have hm0 : (m : ℝ) ≠ 0 := by linarith
      simp only [toComplex]
      field_simp
    · rw [(re_im_smul_dirVec _ _).2, Real.sin_pi_div_two_sub, div_mul_cancel₀ _ hcos.ne']
      simp [toComplex]
  rw [hpt]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp [apexComplex]

section Crossing

open scoped Classical

/-- The parity of the columns in which `x` lies on the first kind of side of a ray. -/
def inFirstColumns (r : Ray) (x : ℤ) : Prop :=
  (r.East ∧ r.start.1 ≤ x) ∨ (¬r.East ∧ x < r.start.1)

/-- The columns in which it lies on the second kind of side. -/
def inSecondColumns (r : Ray) (x : ℤ) : Prop :=
  (r.East ∧ r.start.1 < x) ∨ (¬r.East ∧ x ≤ r.start.1)

/-- The parity of a plaquette with respect to a string along the ray. -/
noncomputable def aboveParity (r : Ray) (p : ℤ × ℤ) : ZMod 2 :=
  if inFirstColumns r p.1 ∧ r.step p.1 ≤ p.2 then 1 else 0

/-- The parity of a vertex with respect to a dual string along the ray. -/
noncomputable def belowParity (r : Ray) (q : ℤ × ℤ) : ZMod 2 :=
  (if r.East then 0 else 1) + if inSecondColumns r q.1 ∧ q.2 ≤ r.step q.1 then 1 else 0

/-- An affine function without zero between two points has one sign there. -/
theorem affine_pos_iff {b c X Y : ℝ} (hXY : X ≤ Y)
    (h : ∀ Z, X ≤ Z → Z ≤ Y → b * Z + c ≠ 0) : 0 < b * X + c ↔ 0 < b * Y + c := by
  have hx := h X le_rfl hXY
  have hy := h Y hXY le_rfl
  by_contra hne
  rcases eq_or_ne b 0 with rfl | hb
  · simp at hne
  refine h (-c / b) ?_ ?_ (by field_simp; ring) <;>
    rcases lt_or_gt_of_ne hb with hb | hb <;> rcases lt_or_gt_of_ne hx with hx' | hx' <;>
    rcases lt_or_gt_of_ne hy with hy' | hy' <;>
    first
      | (exact absurd (iff_of_false (not_lt.2 hx'.le) (not_lt.2 hy'.le)) hne)
      | (exact absurd (iff_of_true hx' hy') hne)
      | (rw [le_div_iff_of_neg hb]; linarith)
      | (rw [div_le_iff_of_neg hb]; linarith)
      | (rw [le_div_iff₀ hb]; linarith)
      | (rw [div_le_iff₀ hb]; linarith)
      | nlinarith

/-- The slope grows with the direction on either side. -/
theorem tan_lt_tan (r d : Ray) (h : r.East ↔ d.East) (hlt : r.angle < d.angle) :
    Real.tan r.angle < Real.tan d.angle := by
  by_cases he : r.East
  · exact Real.strictMonoOn_tan ⟨r.south_lt, he⟩ ⟨d.south_lt, h.1 he⟩ hlt
  · rw [← Real.tan_sub_pi r.angle, ← Real.tan_sub_pi d.angle]
    have hw : ∀ q : Ray, ¬q.East → q.angle - Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      fun q hq => by
        have h₁ := lt_of_le_of_ne (not_lt.1 hq) q.ne_north.symm
        have h₂ : q.angle < -(Real.pi / 2) + 2 * Real.pi := q.lt_south
        exact ⟨by linarith, by linarith⟩
    exact Real.strictMonoOn_tan (hw r he) (hw d fun hd => he (h.2 hd)) (by linarith)

/-- **Crossing parity.** For two rays with disjoint tubes and different directions, the two
parities of the starts add up to the order of the directions. -/
theorem crossing_parity (r d : Ray) (hdis : ∀ p, r.InTube p → ¬d.InTube p)
    (hne : r.angle ≠ d.angle) :
    aboveParity r d.start + belowParity d r.start = if r.angle < d.angle then 1 else 0 := by
  set b : ℝ := Real.tan d.angle - Real.tan r.angle with hb
  set c : ℝ := d.height 0 - r.height 0 with hc
  have hD : ∀ X, b * X + c = d.height X - r.height X := fun X => by
    simp only [hb, hc, Ray.height]; ring
  have hmeet : ∀ X, r.Forward X → d.Forward X → b * X + c ≠ 0 := by
    intro X hr hd h0
    rw [hD, sub_eq_zero] at h0
    refine hdis (round X, round (r.height X)) ⟨X, hr, ?_⟩ ⟨X, hd, ?_⟩ <;>
      have h1 := abs_sub_round X <;> have h2 := abs_sub_round (r.height X) <;>
      rw [abs_sub_comm] at h1 h2 <;> push_cast
    · linarith
    · rw [h0]; linarith
  -- at the two starts the parities are signs of the difference of the lines
  have hp : r.Forward d.start.1 → (r.step d.start.1 ≤ d.start.2 ↔ 0 < b * d.start.1 + c) := by
    intro hf
    rw [hD, d.height_start, sub_pos, Ray.step, Int.floor_le_iff]
    refine ⟨fun h => ?_, fun h => by linarith⟩
    by_contra h'
    refine hdis d.start ⟨d.start.1, hf, ?_⟩ d.inTube_start
    rw [sub_self, abs_zero, zero_add, abs_le]
    constructor <;> linarith
  have hv : d.Forward r.start.1 → (r.start.2 ≤ d.step r.start.1 ↔ 0 < b * r.start.1 + c) := by
    intro hf
    rw [hD, r.height_start, sub_pos, Ray.step, Int.le_floor]
    refine ⟨fun h => lt_of_le_of_ne h fun e => ?_, le_of_lt⟩
    refine hmeet r.start.1 r.forward_start hf ?_
    rw [hD, r.height_start, ← e, sub_self]
  have hlt : r.start.1 ≤ d.start.1 ∨ d.start.1 < r.start.1 := le_or_gt _ _
  by_cases hre : r.East <;> by_cases hde : d.East
  · -- both eastwards
    have hf : ∀ X : ℝ, (r.start.1 : ℝ) ≤ X → (d.start.1 : ℝ) ≤ X → r.Forward X ∧ d.Forward X :=
      fun X h h' => ⟨⟨fun _ => h, fun e => absurd hre e⟩, ⟨fun _ => h', fun e => absurd hde e⟩⟩
    have hsign : ∀ X : ℝ, (r.start.1 : ℝ) ≤ X → (d.start.1 : ℝ) ≤ X →
        (0 < b * X + c ↔ r.angle < d.angle) := by
      intro X h h'
      rcases lt_or_gt_of_ne hne with hlt' | hlt'
      · refine iff_of_true ?_ hlt'
        have hbpos : 0 < b := sub_pos.2 (tan_lt_tan r d (iff_of_true hre hde) hlt')
        refine (affine_pos_iff (Y := max X ((1 - c) / b)) (le_max_left _ _) fun Z hZ _ =>
          hmeet Z (hf Z (h.trans hZ) (h'.trans hZ)).1 (hf Z (h.trans hZ) (h'.trans hZ)).2).2 ?_
        have : b * ((1 - c) / b) ≤ b * max X ((1 - c) / b) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hbpos.le
        rw [mul_div_cancel₀ _ hbpos.ne'] at this
        linarith
      · refine iff_of_false (fun hpos => ?_) hlt'.not_gt
        have hbneg : b < 0 := sub_neg.2 (tan_lt_tan d r (iff_of_true hde hre) hlt')
        have := (affine_pos_iff (Y := max X (-c / b)) (le_max_left _ _) fun Z hZ _ =>
          hmeet Z (hf Z (h.trans hZ) (h'.trans hZ)).1 (hf Z (h.trans hZ) (h'.trans hZ)).2).1 hpos
        have h2 : b * max X (-c / b) ≤ b * (-c / b) :=
          mul_le_mul_of_nonpos_left (le_max_right _ _) hbneg.le
        rw [mul_div_cancel₀ _ hbneg.ne] at h2
        linarith
    rcases hlt with hx | hx
    · rw [aboveParity, belowParity, if_pos hde, zero_add, if_neg (c := _ ∧ r.start.2 ≤ _),
        add_zero]
      · have hfr : r.Forward d.start.1 := (hf _ (by exact_mod_cast hx) le_rfl).1
        exact if_congr ⟨fun h => (hsign _ (by exact_mod_cast hx) le_rfl).1 ((hp hfr).1 h.2),
          fun h => ⟨Or.inl ⟨hre, hx⟩, (hp hfr).2 ((hsign _ (by exact_mod_cast hx) le_rfl).2 h)⟩⟩
          rfl rfl
      · rintro ⟨⟨-, h⟩ | ⟨h, -⟩, -⟩
        · exact absurd h (not_lt.2 hx)
        · exact h hde
    · rw [aboveParity, belowParity, if_pos hde, zero_add, if_neg, zero_add]
      · have hfd : d.Forward r.start.1 := (hf _ le_rfl (by exact_mod_cast hx.le)).2
        exact if_congr
          ⟨fun h => (hsign _ le_rfl (by exact_mod_cast hx.le)).1 ((hv hfd).1 h.2),
          fun h => ⟨Or.inl ⟨hde, hx⟩,
            (hv hfd).2 ((hsign _ le_rfl (by exact_mod_cast hx.le)).2 h)⟩⟩ rfl rfl
      · rintro ⟨⟨-, h⟩ | ⟨h, -⟩, -⟩
        · exact absurd h (not_le.2 hx)
        · exact h hre
  · -- `r` eastwards, `d` westwards
    have hrd : r.angle < d.angle :=
      lt_of_lt_of_le hre (not_lt.1 hde)
    rw [if_pos hrd, aboveParity, belowParity, if_neg hde]
    rcases hlt with hx | hx
    · have hfr : r.Forward d.start.1 :=
        ⟨fun _ => by exact_mod_cast hx, fun e => absurd hre e⟩
      have hfd : d.Forward r.start.1 :=
        ⟨fun e => absurd e hde, fun _ => by exact_mod_cast hx⟩
      have hiff : r.step d.start.1 ≤ d.start.2 ↔ r.start.2 ≤ d.step r.start.1 := by
        rw [hp hfr, hv hfd]
        exact (affine_pos_iff (by exact_mod_cast hx) fun Z h h' =>
          hmeet Z ⟨fun _ => h, fun e => absurd hre e⟩ ⟨fun e => absurd e hde, fun _ => h'⟩).symm
      simp only [inFirstColumns, inSecondColumns, hre, hde, hx, hiff]
      split_ifs <;> simp_all [show (1 : ZMod 2) + 1 = 0 from rfl]
    · have h1 : ¬inFirstColumns r d.start.1 := by
        rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact absurd h (not_le.2 hx)
        · exact h hre
      have h2 : ¬inSecondColumns d r.start.1 := by
        rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact hde h
        · exact absurd h (not_le.2 hx)
      simp [h1, h2]
  · -- `r` westwards, `d` eastwards
    have hdr : d.angle < r.angle := lt_of_lt_of_le hde (not_lt.1 hre)
    rw [if_neg hdr.not_gt, aboveParity, belowParity, if_pos hde, zero_add]
    rcases hlt with hx | hx
    · have h1 : ¬inFirstColumns r d.start.1 := by
        rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact hre h
        · exact absurd h (not_lt.2 hx)
      have h2 : ¬inSecondColumns d r.start.1 := by
        rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact absurd h (not_lt.2 hx)
        · exact h hde
      simp [h1, h2]
    · have hfr : r.Forward d.start.1 :=
        ⟨fun e => absurd e hre, fun _ => by exact_mod_cast hx.le⟩
      have hfd : d.Forward r.start.1 :=
        ⟨fun _ => by exact_mod_cast hx.le, fun e => absurd hde e⟩
      have hiff : r.step d.start.1 ≤ d.start.2 ↔ r.start.2 ≤ d.step r.start.1 := by
        rw [hp hfr, hv hfd]
        exact affine_pos_iff (by exact_mod_cast hx.le) fun Z h h' =>
          hmeet Z ⟨fun e => absurd e hre, fun _ => h'⟩ ⟨fun _ => h, fun e => absurd hde e⟩
      simp only [inFirstColumns, inSecondColumns, hre, hde, hx, hiff]
      split_ifs <;> simp_all [show (1 : ZMod 2) + 1 = 0 from rfl]
  · -- both westwards
    have hf : ∀ X : ℝ, X ≤ (r.start.1 : ℝ) → X ≤ (d.start.1 : ℝ) → r.Forward X ∧ d.Forward X :=
      fun X h h' => ⟨⟨fun e => absurd e hre, fun _ => h⟩, ⟨fun e => absurd e hde, fun _ => h'⟩⟩
    have hsign : ∀ X : ℝ, X ≤ (r.start.1 : ℝ) → X ≤ (d.start.1 : ℝ) →
        (0 < b * X + c ↔ ¬r.angle < d.angle) := by
      intro X h h'
      rcases lt_or_gt_of_ne hne with hlt' | hlt'
      · refine iff_of_false (fun hpos => ?_) (fun hh => hh hlt')
        have hbpos : 0 < b := sub_pos.2 (tan_lt_tan r d (iff_of_false hre hde) hlt')
        have := (affine_pos_iff (X := min X (-c / b)) (min_le_left _ _) fun Z _ hZ =>
          hmeet Z (hf Z (hZ.trans h) (hZ.trans h')).1 (hf Z (hZ.trans h) (hZ.trans h')).2).2 hpos
        have h2 : b * min X (-c / b) ≤ b * (-c / b) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hbpos.le
        rw [mul_div_cancel₀ _ hbpos.ne'] at h2
        linarith
      · refine iff_of_true ?_ hlt'.not_gt
        have hbneg : b < 0 := sub_neg.2 (tan_lt_tan d r (iff_of_false hde hre) hlt')
        refine (affine_pos_iff (X := min X ((1 - c) / b)) (min_le_left _ _) fun Z _ hZ =>
          hmeet Z (hf Z (hZ.trans h) (hZ.trans h')).1 (hf Z (hZ.trans h) (hZ.trans h')).2).1 ?_
        have : b * ((1 - c) / b) ≤ b * min X ((1 - c) / b) :=
          mul_le_mul_of_nonpos_left (min_le_right _ _) hbneg.le
        rw [mul_div_cancel₀ _ hbneg.ne] at this
        linarith
    rw [aboveParity, belowParity, if_neg hde]
    rcases hlt with hx | hx
    · have h1 : ¬inFirstColumns r d.start.1 := by
        rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact hre h
        · exact absurd h (not_lt.2 hx)
      have hfd : d.Forward r.start.1 := (hf _ le_rfl (by exact_mod_cast hx)).2
      have h3 : r.start.2 ≤ d.step r.start.1 ↔ ¬r.angle < d.angle :=
        (hv hfd).trans (hsign _ le_rfl (by exact_mod_cast hx))
      simp only [h1, inSecondColumns, hde, hx, h3]
      split_ifs <;> simp_all [show (1 : ZMod 2) + 1 = 0 from rfl]
    · have hfr : r.Forward d.start.1 := (hf _ (by exact_mod_cast hx.le) le_rfl).1
      have h3 : r.step d.start.1 ≤ d.start.2 ↔ ¬r.angle < d.angle :=
        (hp hfr).trans (hsign _ (by exact_mod_cast hx.le) le_rfl)
      have h2 : ¬inSecondColumns d r.start.1 := by
        rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact hde h
        · exact absurd h (not_le.2 hx)
      simp only [h2, inFirstColumns, hre, hx, h3]
      split_ifs <;> simp_all [show (1 : ZMod 2) + 1 = 0 from rfl]

end Crossing

end FurtherTheory.WalkerWangExchange
