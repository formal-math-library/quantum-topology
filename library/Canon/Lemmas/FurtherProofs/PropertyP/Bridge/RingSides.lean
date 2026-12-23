/-
The two sides of the coverings of the ring.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PuncturedPlane
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.StrandRing
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PairTwist
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.TorusCover

/-!
# The sides of the ring

The zeros of `smoothHole` and of `foldHole` are two arcs in the ball, on both sides of a plane.  So
the covering of the ring has two sides, and each of them is covered by a simply connected space with
two translations.

## Main definitions

* `FurtherProofs.PropertyP.IsStrandChart`: coordinates of the ball in which the arcs are straight.
* `FurtherProofs.PropertyP.IsRingSides`: the sides of the covering.

## Main results

* `FurtherProofs.PropertyP.exists_isRingSides_smooth`: the sides of the joined surfaces.
* `FurtherProofs.PropertyP.exists_isRingSides_fold`: the sides of the folded surfaces.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Complex Function Topology

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### The ball of radius three -/

/-- **A stretch of the ball** of radius two to the ball of radius three, along the rays. -/
theorem exists_ballStretch : ∃ e : ℝ × ℂ ≃ₜ ℝ × ℂ,
    (∀ v, ballHeight (e v) < 9 ↔ ballHeight v < 4) ∧ ∀ v, ∃ r : ℝ, 0 < r ∧ e v = r • v ∧
      (r = 1 ∨ 2 ≤ ballHeight v ∧ 2 ≤ ballHeight (e v)) := by
  let N (v : ℝ × ℂ) : ℝ := √(ballHeight v)
  let c (n : ℝ) : ℝ := max 1 (3 - 3 / max 1 n)
  let d (n : ℝ) : ℝ := min 1 (1 / 3 + 1 / max 1 n)
  have hN : Continuous N := Real.continuous_sqrt.comp (by unfold ballHeight; fun_prop)
  have hN1 v : N v ^ 2 = ballHeight v := Real.sq_sqrt (by unfold ballHeight; positivity)
  have hNs {r : ℝ} (hr : 0 ≤ r) v : N (r • v) = r * N v := by
    rw [← Real.sqrt_sq hr, ← Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
    simp only [N, ballHeight, Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, smul_eq_mul,
      Real.norm_eq_abs, sq_abs, mul_add]
  have hm (n : ℝ) : max 1 n ≠ 0 := (one_pos.trans_le (le_max_left 1 n)).ne'
  have hc : Continuous c := by fun_prop (disch := exact fun n => hm n)
  have hd : Continuous d := by fun_prop (disch := exact fun n => hm n)
  have h1 {n : ℝ} (hn : n ≤ 3 / 2) : c n = 1 ∧ d n = 1 := by
    have h3 : 2 / 3 ≤ 1 / max 1 n := by
      rw [le_div_iff₀ (by positivity)]
      have := max_le (by norm_num : (1 : ℝ) ≤ 3 / 2) hn
      linarith
    have h4 : 3 / max 1 n = 3 * (1 / max 1 n) := by ring
    exact ⟨max_eq_left (by linarith), min_eq_left (by linarith)⟩
  have h2 {n : ℝ} (hn : 3 / 2 ≤ n) : c n = 3 - 3 / n ∧ d n = 1 / 3 + 1 / n := by
    have h3 : 1 / n ≤ 2 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h4 : 3 / n = 3 * (1 / n) := by ring
    have h5 : max 1 n = n := max_eq_right (by linarith)
    simp only [c, d, h5]
    exact ⟨max_eq_right (by linarith), min_eq_right (by linarith)⟩
  have h3 n : 0 < c n ∧ 0 < d n := ⟨by positivity, by positivity⟩
  have h4 {n : ℝ} (hn : 3 / 2 ≤ n) : c n * n = 3 * (n - 1) ∧ d n * n = n / 3 + 1 := by
    have h5 : n ≠ 0 := by linarith
    rw [(h2 hn).1, (h2 hn).2]
    constructor <;> field_simp
  have h5 n : d (c n * n) * c n = 1 ∧ c (d n * n) * d n = 1 := by
    rcases le_total n (3 / 2) with hn | hn
    · rw [(h1 hn).1, (h1 hn).2, one_mul, (h1 hn).1, (h1 hn).2, one_mul]
      exact ⟨rfl, rfl⟩
    · have h5 : n ≠ 0 := by linarith
      have h6 : n - 1 ≠ 0 := by linarith
      have h7 : n / 3 + 1 ≠ 0 := by linarith
      rw [(h4 hn).1, (h4 hn).2, (h2 hn).1, (h2 hn).2, (h2 (by linarith : 3 / 2 ≤ n / 3 + 1)).1,
        (h2 (by linarith : 3 / 2 ≤ 3 * (n - 1))).2]
      constructor <;> field_simp <;> ring
  let e : ℝ × ℂ ≃ₜ ℝ × ℂ :=
    { toFun := fun v => c (N v) • v
      invFun := fun v => d (N v) • v
      left_inv := fun v => by simp only [hNs (h3 _).1.le, smul_smul, (h5 _).1, one_smul]
      right_inv := fun v => by simp only [hNs (h3 _).2.le, smul_smul, (h5 _).2, one_smul]
      continuous_toFun := (hc.comp hN).smul continuous_id
      continuous_invFun := (hd.comp hN).smul continuous_id }
  have h6 v : N (e v) = c (N v) * N v := hNs (h3 _).1.le v
  refine ⟨e, fun v => ?_, fun v => ⟨c (N v), (h3 _).1, rfl, ?_⟩⟩ <;> rw [← hN1, ← hN1, h6] <;>
    rcases le_total (N v) (3 / 2) with hv | hv
  · have h7 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2
    rw [(h1 hv).1, one_mul]
    exact iff_of_true (h7.trans_lt (by norm_num)) (h7.trans_lt (by norm_num))
  · rw [(h4 hv).1]
    constructor <;> intro h <;> nlinarith
  · exact .inl (h1 hv).1
  · rw [(h4 hv).1]
    exact .inr ⟨by nlinarith, by nlinarith⟩

/-- The map `F` carries the product of the line and the plane to the ball of radius three, and the
strands over `i` and `-i` to the zeros of `E`, which are on both sides of the zeros of `v`. -/
structure IsStrandChart (E : RingHole) (v w : ℂ × ℂ → ℝ) (F : ℝ × ℂ → ℝ × ℂ) : Prop where
  isOpenEmbedding : IsOpenEmbedding F
  range_eq : range F = {u | ballHeight u < 9}
  hole_eq_zero {p : Circle × (ℝ × ℂ)} : p.2.2 = I ∨ p.2.2 = -I → E (strandPoint F p) = 0
  hole_div_mem {p : Circle × (ℝ × ℂ)} : p.2.2 ≠ I → p.2.2 ≠ -I →
    E (strandPoint F p) / (p.2.2 ^ 2 + 1) ∈ slitPlane
  exists_pos (p : Circle × (ℝ × ℂ)) : ∃ r : ℝ, 0 < r ∧ v (strandPoint F p) = r * p.2.2.im
  exists_far (ε : ℤˣ) : ∃ p : Circle × (ℝ × ℂ), p.2.2.im = 0 ∧
    0 ≤ (ε : ℤ) * w (strandPoint F p) ∧ 4 < ringHeight (strandPoint F p)

/-- Coordinates for every function which is `smoothHole` after a turn of the ball. -/
theorem exists_isStrandChart {E : RingHole} {v w : ℂ × ℂ → ℝ} (e : ℝ × ℂ ≃ₜ ℝ × ℂ)
    (he : ∀ u, ballHeight (e u) = ballHeight u)
    (hE : ∀ z u, E (pointOver (z, e u)) = smoothHole (Real.exp u.1, u.2))
    (hv : ∀ z u, v (pointOver (z, e u)) = u.2.im) (hw : ∀ z u, w (pointOver (z, e u)) = u.1) :
    ∃ F, IsStrandChart E v w F := by
  obtain ⟨F, G, h⟩ := exists_isStrandMap
  obtain ⟨s, hs, hs'⟩ := exists_ballStretch
  have hF : IsOpenEmbedding F := h.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
    (LeftInverse.injective h.left_inv)
  have hpos p : ∃ r : ℝ, 0 < r ∧ v (strandPoint (e ∘ s ∘ F) p) = r * p.2.2.im := by
    obtain ⟨r, hr, h1⟩ := h.exists_pos p.2
    obtain ⟨t, ht, h2, -⟩ := hs' (F p.2)
    refine ⟨t * r, mul_pos ht hr, (hv _ _).trans ?_⟩
    rw [comp_apply, h2, Prod.smul_snd, h1]
    simp [mul_assoc]
  have hhole p : ∃ r : ℝ, 0 < r ∧ E (strandPoint (e ∘ s ∘ F) p) =
      r * smoothHole (Real.exp (F p.2).1, (F p.2).2) := by
    obtain ⟨t, ht, h2, h3⟩ := hs' (F p.2)
    have h4 : E (strandPoint (e ∘ s ∘ F) p) = smoothHole (Real.exp (s (F p.2)).1, (s (F p.2)).2) :=
      hE _ _
    rcases h3 with rfl | ⟨h3, h5⟩
    · exact ⟨1, one_pos, by rw [h4, h2, one_smul, ofReal_one, one_mul]⟩
    · have h6 (u : ℝ × ℂ) (hu : 2 ≤ ballHeight u) :
          smoothHole (Real.exp u.1, u.2) = u.2 ^ 2 + u.1 ^ 2 := by
        have h7 : ringBump (Real.exp u.1, u.2) = 0 := Real.smoothTransition.zero_of_nonpos (by
          rw [norm_real, Real.norm_eq_abs, Real.abs_exp, Real.log_exp, sub_sub, sub_nonpos]
          exact hu)
        rw [smoothHole, h7, norm_real, Real.norm_eq_abs, Real.abs_exp, Real.log_exp]
        simp
      refine ⟨t ^ 2, pow_pos ht 2, ?_⟩
      rw [h4, h6 _ h3, h6 _ h5, h2]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_smul]
      push_cast
      ring
  refine ⟨e ∘ s ∘ F, e.isOpenEmbedding.comp (s.isOpenEmbedding.comp hF), ?_, fun {p} hp => ?_,
    fun {p} hp hp' => ?_, hpos, fun ε => ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 fun p => ?_) fun u hu => ⟨G (s.symm (e.symm u)), ?_⟩
    · exact ((he _).trans_lt ((hs _).2 (h.lt_four p)))
    · rw [comp_apply, comp_apply, h.right_inv, s.apply_symm_apply, e.apply_symm_apply]
      exact (hs _).1 (by rwa [s.apply_symm_apply, ← he, e.apply_symm_apply])
  · obtain ⟨r, -, h1⟩ := hhole p
    rw [h1, h.hole_eq_zero p.2 hp, mul_zero]
  · obtain ⟨r, hr, h1⟩ := hhole p
    rw [h1, mul_div_assoc, mem_slitPlane_iff, re_ofReal_mul, im_ofReal_mul]
    exact (mem_slitPlane_iff.1 (h.hole_div_mem p.2 hp hp')).imp (mul_pos hr) (mul_ne_zero hr.ne')
  · let u : ℝ × ℂ := ((ε : ℤ) * (5 / 2), 0)
    have h0 : ((ε : ℤ) : ℝ) * (ε : ℤ) = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    have h1 : ballHeight u = 25 / 4 := by
      simp only [u, ballHeight, norm_zero]
      linear_combination 25 / 4 * h0
    have h2 : strandPoint (e ∘ s ∘ F) (1, G (s.symm u)) = pointOver (1, e u) := by
      rw [strandPoint, comp_apply, comp_apply, h.right_inv, s.apply_symm_apply]
      exact (hs _).1 (by rw [s.apply_symm_apply, h1]; norm_num)
    obtain ⟨r, hr, h3⟩ := hpos (1, G (s.symm u))
    refine ⟨(1, G (s.symm u)), (mul_eq_zero.1 (h3.symm.trans ?_)).resolve_left hr.ne', ?_, ?_⟩
    · rw [h2, hv]
      rfl
    · rw [h2, hw, ← mul_assoc, h0]
      norm_num
    · show 4 < ballHeight (ballPoint _)
      rw [h2, ballPoint_pointOver, he, h1]
      norm_num

/-! ### The sides -/

/-- Products of local homeomorphisms. -/
theorem _root_.IsLocalHomeomorphOn.prodMap {X X' Y Y' : Type*} [TopologicalSpace X]
    [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y'] {f : X → Y} {g : X' → Y'}
    {s : Set X} {t : Set X'} (hf : IsLocalHomeomorphOn f s) (hg : IsLocalHomeomorphOn g t) :
    IsLocalHomeomorphOn (Prod.map f g) (s ×ˢ t) := fun x hx => by
  obtain ⟨a, ha, rfl⟩ := hf x.1 hx.1
  obtain ⟨b, hb, rfl⟩ := hg x.2 hx.2
  exact ⟨a.prod b, ⟨ha, hb⟩, rfl⟩

/-- The place on one side of the line and the plane. -/
def sidePlace (ε : ℤˣ) (v : ℝ × ℝ × ℂ) : Circle × (ℝ × ℂ) :=
  (Circle.exp v.1, (v.2.1, (ε : ℤ) * puncturedPlaneMap v.2.2))

/-- The set on which the places are defined. -/
def sideDomain : Set (ℝ × ℝ × ℂ) := {v | v.2.2.re < 0}

theorem sidePlace_add (ε : ℤˣ) (v : ℝ × ℝ × ℂ) : sidePlace ε (v + (2 * Real.pi, 0, 0)) =
    sidePlace ε v ∧ sidePlace ε (v + (0, 0, 2 * Real.pi * I)) = sidePlace ε v := by
  constructor
  · simp [sidePlace, Circle.exp_add]
  · simp [sidePlace, puncturedPlaneMap_add]

theorem isLocalHomeomorphOn_sidePlace (ε : ℤˣ) :
    IsLocalHomeomorphOn (sidePlace ε) sideDomain := by
  have h1 : IsLocalHomeomorphOn puncturedPlaneMap {s | s.re < 0} := fun s hs => by
    have h2 := (hasStrictDerivAt_puncturedPlaneMap hs).hasStrictFDerivAt_equiv
      (div_ne_zero (mul_ne_zero (by simp) (exp_ne_zero s)) (pow_ne_zero 2 (one_sub_exp_ne_zero hs)))
    exact ⟨h2.toOpenPartialHomeomorph _, h2.mem_toOpenPartialHomeomorph_source, rfl⟩
  have h3 : ((ε : ℤ) : ℂ) ≠ 0 := by simp
  have h4 := ((Homeomorph.mulLeft₀ _ h3).isLocalHomeomorph.isLocalHomeomorphOn (s := univ)).comp h1
    (mapsTo_univ _ _)
  exact ((isLocalHomeomorph_circleExp.isLocalHomeomorphOn (s := univ)).prodMap
    (((Homeomorph.refl ℝ).isLocalHomeomorph.isLocalHomeomorphOn (s := univ)).prodMap h4)).mono
      fun v hv => ⟨mem_univ _, mem_univ _, hv⟩

theorem exists_eq_of_sidePlace_eq {ε : ℤˣ} {v w : ℝ × ℝ × ℂ} (hv : v ∈ sideDomain)
    (hw : w ∈ sideDomain) (h : sidePlace ε v = sidePlace ε w) : ∃ m n : ℤ,
      w = v + m • (2 * Real.pi, 0, 0) + n • ((0, 0, 2 * Real.pi * I) : ℝ × ℝ × ℂ) := by
  have h1 := Prod.ext_iff.1 h
  have h2 := Prod.ext_iff.1 h1.2
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1.1
  obtain ⟨n, hn⟩ := exists_eq_of_puncturedPlaneMap_eq hv hw
    (mul_left_cancel₀ (by simp : ((ε : ℤ) : ℂ) ≠ 0) h2.2)
  refine ⟨-m, n, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · simp [hm]
  · simpa using show w.2.1 = v.2.1 from h2.1.symm
  · simp [hn]

/-- One side of the circle, the line and the plane, without its strand. -/
def stripSide (ε : ℤˣ) : Set (Circle × (ℝ × ℂ)) :=
  {p | -1 / 2 < ((ε : ℤ) : ℝ) * p.2.2.im ∧ p.2.2 ≠ (ε : ℤ) * I}

theorem image_sidePlace (ε : ℤˣ) : sidePlace ε '' sideDomain = stripSide ε := by
  have h1 : ((ε : ℤ) : ℂ) * (ε : ℤ) = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have h2 (w : ℂ) : ((ε : ℤ) : ℝ) * w.im = ((ε : ℤ) * w).im := by simp
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨?_, fun h => puncturedPlaneMap_sq_add_one_ne_zero hv ?_⟩
    · rw [h2, sidePlace, ← mul_assoc, h1, one_mul]
      exact im_puncturedPlaneMap hv
    · rw [mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) h, I_sq, neg_add_cancel]
  · obtain ⟨s, hs, h3⟩ := exists_puncturedPlaneMap_eq (hp.1.trans_eq (h2 _)) fun h => hp.2 (by
      rw [← h, ← mul_assoc, h1, one_mul])
    refine ⟨(arg p.1, p.2.1, s), hs, Prod.ext (Circle.exp_arg p.1) (Prod.ext rfl ?_)⟩
    rw [sidePlace, h3, ← mul_assoc, h1, one_mul]

/-- The sets `O 1` and `O (-1)` are the sides of the covering of a ring on which the function `v` is
positive and negative.  Each point on both sides is joined to the boundary, on each side of the
zeros of `w`. -/
structure IsRingSides {E : RingHole} {m : ℕ} (v w : ℂ × ℂ → ℝ) (O : ℤˣ → Set (E.piece m)) :
    Prop where
  isOpen (ε : ℤˣ) : IsOpen (O ε)
  smul_mem (ε : ℤˣ) (g : Fin 2 → ℤˣ) {x : E.piece m} : x ∈ O ε → g • x ∈ O ε
  mem (ε : ℤˣ) {x : E.piece m} : 0 ≤ (ε : ℤ) * v (E.base m x) → x ∈ O ε
  hasTorusCover (ε : ℤˣ) : HasTorusCover pairTwist (O ε)
  exists_joinedIn (ε : ℤˣ) {x : E.piece m} : x ∈ O 1 → x ∈ O (-1) → ∃ y, v (E.base m y) = 0 ∧
    0 ≤ (ε : ℤ) * w (E.base m y) ∧ 4 < ringHeight (E.base m y) ∧ JoinedIn (O 1 ∩ O (-1)) x y

namespace IsStrandChart

variable {E : RingHole} {v w : ℂ × ℂ → ℝ} {F : ℝ × ℂ → ℝ × ℂ} (h : IsStrandChart E v w F)

include h

theorem isLocalHomeomorph_strandPoint : IsLocalHomeomorph (strandPoint F) :=
  isLocalDiffeomorph_pointOver.isLocalHomeomorph.comp
    (IsOpenEmbedding.id.prodMap h.isOpenEmbedding).isLocalHomeomorph

theorem injective_strandPoint : Injective (strandPoint F) := fun p q hpq => by
  have h1 := Prod.ext_iff.1 (injective_pointOver hpq)
  exact Prod.ext h1.1 (h.isOpenEmbedding.injective h1.2)

theorem strandPoint_mem {p : Circle × (ℝ × ℂ)} :
    strandPoint F p ∈ E.part ↔ p.2.2 ≠ I ∧ p.2.2 ≠ -I := by
  refine ⟨fun hp => not_or.1 fun h1 => hp.2 (h.hole_eq_zero h1), fun hp =>
    ⟨⟨pointOver_ne_zero _, ?_⟩, fun h0 => slitPlane_ne_zero (h.hole_div_mem hp.1 hp.2) (by
      rw [h0, zero_div])⟩⟩
  show ballHeight (ballPoint (strandPoint F p)) < 3 ^ 2
  rw [strandPoint, ballPoint_pointOver]
  exact (h.range_eq.subset (mem_range_self p.2)).trans_eq (by norm_num)

theorem exists_strandPoint_eq {q : ℂ × ℂ} (hq : q ∈ ring 3) : ∃ p, strandPoint F p = q := by
  obtain ⟨z, hz⟩ := exists_pointOver_eq hq.1
  obtain ⟨p, hp⟩ := h.range_eq.superset (show ballHeight (ballPoint q) < 9 from
    hq.2.trans_eq (by norm_num))
  exact ⟨(z, p), by rw [strandPoint, hp, hz]⟩

/-- **Each side has a torus cover.** -/
theorem hasTorusCover (ε : ℤˣ) (m : ℕ) :
    HasTorusCover pairTwist (E.base m ⁻¹' (strandPoint F '' stripSide ε)) := by
  let a (u : ℝ × ℝ × ℂ) : ℂ := exp (((F (sidePlace ε u).2).1 + u.1 * I) / 2)
  let ρ (u : ℝ × ℝ × ℂ) : ℂ := E (strandPoint F (sidePlace ε u)) / (puncturedPlaneMap u.2.2 ^ 2 + 1)
  let b (u : ℝ × ℝ × ℂ) : ℂ := exp (log (ρ u) / 2) * puncturedPlaneRoot u.2.2
  let t : Fin 2 → ℝ × ℝ × ℂ := ![(2 * Real.pi, 0, 0), (0, 0, 2 * Real.pi * I)]
  let g : Fin 2 → Fin 2 → ℤˣ := ![![(-1) ^ m, -1], ![-1, 1]]
  have hS : IsOpen sideDomain := isOpen_lt (by fun_prop) continuous_const
  have hb : IsLocalHomeomorphOn (strandPoint F ∘ sidePlace ε) sideDomain :=
    (h.isLocalHomeomorph_strandPoint.isLocalHomeomorphOn (s := univ)).comp
      (isLocalHomeomorphOn_sidePlace ε) (mapsTo_univ _ _)
  have ht0 u : sidePlace ε (u + t 0) = sidePlace ε u := (sidePlace_add ε u).1
  have ht1 u : sidePlace ε (u + t 1) = sidePlace ε u := (sidePlace_add ε u).2
  have hsq u : (sidePlace ε u).2.2 ^ 2 = puncturedPlaneMap u.2.2 ^ 2 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [sidePlace]
  have hne u : u ∈ sideDomain → (sidePlace ε u).2.2 ≠ I ∧ (sidePlace ε u).2.2 ≠ -I := fun hu => by
    have h1 := puncturedPlaneMap_sq_add_one_ne_zero hu
    rw [← hsq] at h1
    exact ⟨fun h => h1 (by simp [h]), fun h => h1 (by simp [h])⟩
  have hpu u : u ∈ sideDomain → strandPoint F (sidePlace ε u) ∈ E.part := fun hu =>
    h.strandPoint_mem.2 (hne u hu)
  have ha u : a u ^ 2 = (strandPoint F (sidePlace ε u)).1 := by
    rw [← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, exp_add]
    simp [strandPoint, pointOver, sidePlace, Circle.coe_exp]
  have hρ : ∀ u ∈ sideDomain, ρ u ∈ slitPlane := fun u hu => by
    simpa only [ρ, hsq] using h.hole_div_mem (hne u hu).1 (hne u hu).2
  have hb2 : ∀ u ∈ sideDomain, b u ^ 2 = E (strandPoint F (sidePlace ε u)) := fun u hu => by
    rw [mul_pow, puncturedPlaneRoot_sq hu, ← exp_nat_mul, Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero, exp_log (slitPlane_ne_zero (hρ u hu)),
      div_mul_cancel₀ _ (puncturedPlaneMap_sq_add_one_ne_zero hu)]
  have hg : pairTwist (g 0) * pairTwist (g 1) = -(pairTwist (g 1) * pairTwist (g 0)) := by
    rcases m.even_or_odd with hm | hm <;>
      simp [g, pairTwist, hm, unitJ_mul_unitI, mul_assoc]
  have hg' : Subgroup.closure (range g) = ⊤ := by
    refine (Subgroup.eq_top_iff' _).2 fun x => ?_
    have h0 := Subgroup.subset_closure (mem_range_self (f := g) 0)
    have h1 := Subgroup.subset_closure (mem_range_self (f := g) 1)
    rcases eq_of_pairTwist_mul hg x with rfl | rfl | rfl | rfl
    exacts [one_mem _, h0, h1, mul_mem h0 h1]
  have hac : ContinuousOn a sideDomain := by
    have h1 := (h.isOpenEmbedding.continuous.comp continuous_snd).comp_continuousOn
      (isLocalHomeomorphOn_sidePlace ε).continuousOn
    exact continuous_exp.comp_continuousOn (((continuous_ofReal.comp
      continuous_fst).comp_continuousOn h1 |>.add (by fun_prop)).div_const 2)
  have hbc : ContinuousOn b sideDomain := by
    have h1 : ContinuousOn (fun u : ℝ × ℝ × ℂ => puncturedPlaneMap u.2.2) sideDomain :=
      continuousOn_puncturedPlaneMap.comp (by fun_prop) fun _ hu => hu
    have h2 : ContinuousOn (fun u => E (strandPoint F (sidePlace ε u))) sideDomain :=
      E.contDiffOn.continuousOn.comp hb.continuousOn fun u hu => (hpu u hu).1
    have h3 : ContinuousOn ρ sideDomain := h2.div ((h1.pow 2).add continuousOn_const)
      fun u hu => puncturedPlaneMap_sq_add_one_ne_zero hu
    exact (continuous_exp.comp_continuousOn ((h3.clog hρ).div_const 2)).mul
      (continuousOn_puncturedPlaneRoot.comp (by fun_prop) fun u hu => hu)
  have hat u : a (u + t 0) = -a u ∧ a (u + t 1) = a u := by
    constructor
    · have h1 : ((u + t 0).1 : ℂ) = u.1 + 2 * Real.pi := by simp [t]
      simp only [a, ht0, h1]
      rw [← mul_neg_one, ← exp_pi_mul_I, ← exp_add]
      congr 1
      ring
    · simp only [a, ht1]
      simp [t]
  have hbt u : b (u + t 0) = b u ∧ b (u + t 1) = -b u := by
    have h1 : (u + t 0).2.2 = u.2.2 := add_zero _
    have h2 : (u + t 1).2.2 = u.2.2 + 2 * Real.pi * I := rfl
    constructor
    · simp only [b, ρ, ht0, h1]
    · simp only [b, ρ, ht1, h2, puncturedPlaneMap_add, puncturedPlaneRoot_add, mul_neg]
  have hr k i u : ![fun u => a u ^ m * b u, a] i (u + t k) =
      (g k i : ℤ) * ![fun u => a u ^ m * b u, a] i u := by
    fin_cases k <;> fin_cases i
    · show a (u + t 0) ^ m * b (u + t 0) = (((-1) ^ m : ℤˣ) : ℤ) * (a u ^ m * b u)
      rw [(hat u).1, (hbt u).1, neg_pow]
      push_cast
      ring
    · exact (hat u).1.trans (by simp [g])
    · show a (u + t 1) ^ m * b (u + t 1) = ((-1 : ℤˣ) : ℤ) * (a u ^ m * b u)
      rw [(hat u).2, (hbt u).2]
      simp
    · exact (hat u).2.trans (by simp [g])
  have : SimplyConnectedSpace sideDomain := by
    have h1 : Convex ℝ sideDomain := (convex_halfSpace_re_lt 0).is_linear_preimage
      ((LinearMap.snd ℝ ℝ ℂ).comp (LinearMap.snd ℝ ℝ (ℝ × ℂ))).isLinear
    have := h1.contractibleSpace ⟨(0, 0, -1), by simp [sideDomain]⟩
    infer_instance
  obtain ⟨f, -, hf⟩ := IsLabelling.exists_isTorusCover_of_add (hA := E.isLabelling m)
    (hE := RingHole.finrank_ring) (he := isLocalFrameOn_ringFrame) (S := sideDomain)
    (b := strandPoint F ∘ sidePlace ε) (v := t) (r := ![fun u => a u ^ m * b u, a]) (g := g)
    (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 (hb.comp
      hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn fun v _ => v.2))
    hpu
    (Fin.forall_fin_two.2 ⟨fun u => by simp [t, sideDomain], fun u => by simp [t, sideDomain]⟩)
    (Fin.forall_fin_two.2 ⟨fun u _ => congrArg (strandPoint F) (ht0 u),
      fun u _ => congrArg (strandPoint F) (ht1 u)⟩)
    (fun u hu v hv huv => exists_eq_of_sidePlace_eq hu hv (h.injective_strandPoint huv))
    (Fin.forall_fin_two.2 ⟨(hac.pow m).mul hbc, hac⟩)
    (Fin.forall_fin_two.2 ⟨fun u hu => (mul_pow _ _ 2).trans (congrArg₂ _
      (by rw [← pow_mul, mul_comm m, pow_mul, ha]; rfl) (hb2 u hu)), fun u _ => ha u⟩)
    (fun k i v _ => hr k i v) hg'
  rw [← image_sidePlace, ← image_comp]
  exact ⟨sideDomain, _, this, f, _, g, hf, hg', hg⟩

/-- **The two sides of the covering.** -/
theorem isRingSides (m : ℕ) :
    IsRingSides v w fun ε => E.base m ⁻¹' (strandPoint F '' stripSide ε) where
  isOpen ε := (h.isLocalHomeomorph_strandPoint.isOpenMap _ ((isOpen_lt (by fun_prop)
    (by fun_prop)).and (isOpen_ne_fun (by fun_prop) (by fun_prop)))).preimage
      RingHole.contMDiff_base.continuous
  smul_mem ε g x hx := by rwa [mem_preimage, RingHole.base_smul]
  mem ε x hx := by
    obtain ⟨p, hp⟩ := h.exists_strandPoint_eq (RingHole.base_mem x).1
    have h1 := h.strandPoint_mem.1 (hp ▸ RingHole.base_mem x)
    obtain ⟨r, hr, h2⟩ := h.exists_pos p
    rw [← hp, h2] at hx
    refine ⟨p, ⟨(by norm_num : (-1 / 2 : ℝ) < 0).trans_le
      ((mul_nonneg_iff_of_pos_left hr).1 (hx.trans_eq (mul_left_comm _ _ _))), ?_⟩, hp⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa using h1.1
    · simpa using h1.2
  hasTorusCover ε := h.hasTorusCover ε m
  exists_joinedIn ε {x} := by
    rintro ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩
    obtain rfl := h.injective_strandPoint (hax.trans hbx.symm)
    obtain ⟨p, hp, hpw, hp4⟩ := h.exists_far ε
    obtain ⟨r, -, hr⟩ := h.exists_pos p
    let S : Set (Circle × (ℝ × ℂ)) := univ ×ˢ {u | u.2.im ∈ Ioo (-1 / 2 : ℝ) (1 / 2)}
    have hS : IsPathConnected S := by
      have : PathConnectedSpace Circle := Circle.exp_surjective.pathConnectedSpace (by fun_prop)
      exact isPathConnected_univ.prod (((convex_Ioo (-1 / 2 : ℝ) (1 / 2)).is_linear_preimage
        (imLm.comp (LinearMap.snd ℝ ℝ ℂ)).isLinear).isPathConnected ⟨0, by norm_num⟩)
    have hS1 : ∀ u ∈ S, ∀ ε, u ∈ stripSide ε := fun u ⟨_, hu, hu'⟩ ε => by
      refine ⟨?_, fun h => ?_⟩ <;> rcases Int.units_eq_one_or ε with rfl | rfl
      · simpa using hu
      · simpa [lt_neg, neg_div] using hu'
      · norm_num [h] at hu'
      · norm_num [h] at hu
    have h1 : strandPoint F '' S ⊆ E.part := image_subset_iff.2 fun u hu =>
      h.strandPoint_mem.2 ⟨by simpa using (hS1 u hu 1).2, by simpa using (hS1 u hu (-1)).2⟩
    have haS : a ∈ S := ⟨mem_univ _, by simpa using ha.1, by simpa [lt_neg, neg_div] using hb.1⟩
    have h2 := (hS.image h.isLocalHomeomorph_strandPoint.continuous).joinedIn _
      (mem_image_of_mem _ haS) _
      (mem_image_of_mem _ (show p ∈ S from ⟨mem_univ _, by norm_num [hp]⟩))
    rw [hax] at h2
    obtain ⟨y, hy, h3⟩ : ∃ y, E.base m y = strandPoint F p ∧
      JoinedIn (E.base m ⁻¹' (strandPoint F '' S)) x y := IsLabelling.exists_joinedIn h1 h2
    rw [← hy] at hr hpw hp4
    exact ⟨y, by rw [hr, hp, mul_zero], hpw, hp4, h3.mono fun z ⟨u, hu, hz⟩ =>
      ⟨⟨u, hS1 u hu 1, hz⟩, u, hS1 u hu (-1), hz⟩⟩

end IsStrandChart

private theorem log_norm_pointOver (p : Circle × (ℝ × ℂ)) :
    Real.log ‖(pointOver p).1‖ = p.2.1 := by
  rw [norm_pointOver, Real.log_exp]

/-- **The sides of the joined surfaces.** -/
theorem exists_isRingSides_smooth (m : ℕ) : ∃ O : ℤˣ → Set (smoothRing.piece m),
    IsRingSides (fun q => q.2.im) (fun q => Real.log ‖q.1‖) O := by
  have ⟨_, h⟩ := exists_isStrandChart (E := smoothRing) (v := fun q => q.2.im)
    (w := fun q => Real.log ‖q.1‖) (.refl _) (fun _ => rfl)
    (fun z u => smoothHole_strandPoint id (z, u)) (fun _ _ => rfl) fun _ _ => log_norm_pointOver _
  exact ⟨_, h.isRingSides m⟩

/-- The turn of the ball which carries the zeros of `smoothHole` to those of `foldHole`. -/
private def ballExchange : ℝ × ℂ ≃ₜ ℝ × ℂ where
  toFun u := (u.2.im, ⟨-u.2.re, u.1⟩)
  invFun u := (u.2.im, ⟨-u.2.re, u.1⟩)
  left_inv u := Prod.ext rfl (Complex.ext (neg_neg u.2.re) rfl)
  right_inv u := Prod.ext rfl (Complex.ext (neg_neg u.2.re) rfl)
  continuous_toFun := (continuous_im.comp continuous_snd).prodMk
    (equivRealProdCLM.symm.continuous.comp ((continuous_re.comp continuous_snd).neg.prodMk
      continuous_fst))
  continuous_invFun := (continuous_im.comp continuous_snd).prodMk
    (equivRealProdCLM.symm.continuous.comp ((continuous_re.comp continuous_snd).neg.prodMk
      continuous_fst))

/-- **The sides of the folded surfaces.** -/
theorem exists_isRingSides_fold (m : ℕ) : ∃ O : ℤˣ → Set (foldRing.piece m),
    IsRingSides (fun q => Real.log ‖q.1‖) (fun q => q.2.im) O := by
  have h0 (u : ℝ × ℂ) : ballHeight (ballExchange u) = ballHeight u := by
    show u.2.im ^ 2 + ‖(⟨-u.2.re, u.1⟩ : ℂ)‖ ^ 2 = u.1 ^ 2 + ‖u.2‖ ^ 2
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    ring
  have h1 (z : Circle) (u : ℝ × ℂ) :
      foldHole (pointOver (z, ballExchange u)) = smoothHole (Real.exp u.1, u.2) := by
    have h2 : ringBump (pointOver (z, ballExchange u)) = ringBump (Real.exp u.1, u.2) := by
      have h3 := (congrArg ballHeight (ballPoint_pointOver (z, ballExchange u))).trans (h0 u)
      rw [ringBump, ringBump, sub_sub, sub_sub, norm_real, Real.norm_eq_abs, Real.abs_exp,
        Real.log_exp]
      exact congrArg (fun t => Real.smoothTransition (2 - t)) h3
    have h3 : u.2 ^ 2 = (u.2.re + u.2.im * I) ^ 2 := by rw [re_add_im]
    rw [foldHole, smoothHole, h2, log_norm_pointOver, ← ofReal_pow, ← normSq_eq_norm_sq,
      normSq_apply, norm_real, Real.norm_eq_abs, Real.abs_exp, Real.log_exp, h3]
    simp only [pointOver, show ballExchange u = (u.2.im, ⟨-u.2.re, u.1⟩) from rfl]
    push_cast
    linear_combination (-(u.2.im : ℂ) ^ 2) * I_sq
  have ⟨_, h⟩ := exists_isStrandChart (E := foldRing) (v := fun q => Real.log ‖q.1‖)
    (w := fun q => q.2.im) ballExchange h0 h1 (fun _ _ => log_norm_pointOver _) fun _ _ => rfl
  exact ⟨_, h.isRingSides m⟩

end FurtherProofs.PropertyP
