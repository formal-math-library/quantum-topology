/-
The curves of a family of link pictures: critical points of the height, and the pictures of the
components present the curves.
-/
import Canon.Lemmas.Kontsevich.Plat.Realize
import Canon.Lemmas.Kontsevich.Plat.PictureBlocks
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The curves of a family of link pictures are presented by the pictures

The curve `LinkPictureFamily.track` of a component of a family of link pictures runs through the
edges of the component, one edge for each unit interval of its coordinate `x`.  This file reads
the height along the curve: inside an edge it is the profile of the edge, with nonzero
derivative, and near an integer `m` it is a parabola with its vertex at `m`.  So the critical
points of the height are the integers and they are not degenerate.  Consequently a knot that
runs through the curve of a component at constant speed is presented by the picture of that
component (`LinkPictureFamily.IsRealData.block_presents`), and a link whose components run
through the curves is a Morse link (`LinkPictureFamily.IsRealData.isMorse_of_track`).

## Main statements

* `LinkPictureFamily.IsRealData.deriv_track_two_eq_zero_iff`: the critical points of the height
  along the curve are the integers.
* `LinkPictureFamily.IsRealData.deriv_deriv_track_two_intCast_ne_zero`: they are not degenerate.
* `LinkPictureFamily.IsRealData.block_presents`: the picture of a component presents a knot that
  runs through the curve of the component.
* `LinkPictureFamily.IsRealData.isMorse_of_track`: a link that runs through the curves is a
  Morse link.
-/

open scoped ContDiff

open Set Filter Topology

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance Plat

variable {k : ℕ}

namespace LinkPictureFamily

variable {F : LinkPictureFamily k} {f : Fin F.c → ℝ → ℝ → ℂ} {c : ℝ → ℝ} {i : Fin k}
  {b : Fin F.c} {u : ℝ}

/-- The height near the critical point number `e` is at the distance `w ^ 2` from its level,
below a maximum and above a minimum. -/
theorem tipHeight_eq_tipLevel_add (F : LinkPictureFamily k) (e : Fin F.c) (u w : ℝ) :
    (F.pic u).tipHeight e w =
      (F.pic u).tipLevel e + (if F.up e then -1 else 1) * w ^ 2 := by
  show (if F.up e then F.hi e u - w ^ 2 else F.lo e u + w ^ 2) =
    (if F.up e then F.hi e u else F.lo e u) + (if F.up e then -1 else 1) * w ^ 2
  split <;> ring

/-- The height of the curve inside an edge is the height of the edge. -/
theorem track_two_of_mem {m : ℤ} {x : ℝ} (h1 : (m : ℝ) < x) (h2 : x < m + 1) :
    F.track f c i b u x 2 = F.edgeHeight c (F.edgeAt i b m) u (x - m) := by
  rw [track_eq_edgePoint h1 h2]
  rfl

/-- The height of the curve at an integer is the level of the critical point. -/
theorem track_two_intCast (m : ℤ) :
    F.track f c i b u (m : ℝ) 2 = (F.pic u).tipLevel (F.edgeAt i b (m - 1)) := by
  rw [track_intCast]
  show (F.pic u).tipHeight _ 0 = _
  rw [tipHeight_eq_tipLevel_add]
  simp

namespace IsRealData

variable {Λ : Set ℝ} {δ : ℝ}

/-- The level of the critical point at which an edge begins is the lower end of the edge if the
edge is ascending and its upper end otherwise. -/
theorem tipLevel_edgeAt_sub_one (h : F.IsRealData Λ f δ c) (hb : (F.order i).head? = some b)
    (hu : u ∈ Λ) (m : ℤ) :
    (F.pic u).tipLevel (F.edgeAt i b (m - 1)) =
      if F.up (F.edgeAt i b m) then F.lo (F.edgeAt i b m) u else F.hi (F.edgeAt i b m) u := by
  have hsucc : F.edgeAt i b m = F.succ (F.edgeAt i b (m - 1)) := by
    rw [h.succ_edgeAt hb, sub_add_cancel]
  have hup := h.morse.up_succ (F.edgeAt i b (m - 1))
  rw [hsucc, hup]
  show (if F.up (F.edgeAt i b (m - 1)) then F.hi (F.edgeAt i b (m - 1)) u
    else F.lo (F.edgeAt i b (m - 1)) u) = _
  cases hup' : F.up (F.edgeAt i b (m - 1))
  · simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true]
    rw [h.morse.lo_succ u hu _ hup']
  · simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false]
    rw [h.morse.hi_succ u hu _ hup']

/-- Near an integer the height of the curve is a parabola with its vertex at the integer. -/
theorem eventually_track_two (h : F.IsRealData Λ f δ c) (hb : (F.order i).head? = some b)
    (hu : u ∈ Λ) (m : ℤ) :
    (fun x => F.track f c i b u x 2) =ᶠ[𝓝 (m : ℝ)] fun x =>
      (F.pic u).tipLevel (F.edgeAt i b (m - 1)) +
        (if F.up (F.edgeAt i b (m - 1)) then -1 else 1) * c u ^ 2 * (x - m) ^ 2 := by
  have habs : ContinuousAt (fun x : ℝ => |x - (m : ℝ)|) (m : ℝ) :=
    (continuousAt_id.sub continuousAt_const).abs
  have h0 : |(m : ℝ) - (m : ℝ)| = 0 := by rw [sub_self, abs_zero]
  have e1 : ∀ᶠ x : ℝ in 𝓝 (m : ℝ), |x - (m : ℝ)| < 1 / 3 :=
    habs.eventually_lt continuousAt_const (by rw [h0]; norm_num)
  have e2 : ∀ᶠ x : ℝ in 𝓝 (m : ℝ), c u * |x - (m : ℝ)| < δ :=
    (continuousAt_const.mul habs).eventually_lt continuousAt_const (by
      show c u * |(m : ℝ) - (m : ℝ)| < δ
      rw [h0, mul_zero]
      exact h.tips.1)
  filter_upwards [e1, e2] with x hx1 hx2
  rw [h.track_eq_tipPoint hb hu m hx1 hx2]
  show (F.pic u).tipHeight _ (c u * (x - m)) = _
  rw [tipHeight_eq_tipLevel_add]
  ring

/-- The derivative of a parabola. -/
private theorem hasDerivAt_parabola (A κ m x : ℝ) :
    HasDerivAt (fun x : ℝ => A + κ * (x - m) ^ 2) (2 * κ * (x - m)) x := by
  have h1 : HasDerivAt (fun x : ℝ => x - m) 1 x := by
    simpa using (hasDerivAt_id x).sub_const m
  have h2 : HasDerivAt (fun x : ℝ => (x - m) ^ 2) (2 * (x - m) * 1) x := by
    simpa using HasDerivAt.fun_pow h1 2
  exact ((h2.const_mul κ).const_add A).congr_deriv (by ring)

/-- The integers are critical points of the height along the curve. -/
theorem deriv_track_two_intCast (h : F.IsRealData Λ f δ c) (hb : (F.order i).head? = some b)
    (hu : u ∈ Λ) (m : ℤ) : deriv (fun x => F.track f c i b u x 2) (m : ℝ) = 0 := by
  rw [(h.eventually_track_two hb hu m).deriv_eq, (hasDerivAt_parabola _ _ _ _).deriv]
  ring

/-- The second derivative of the height along the curve at an integer. -/
theorem deriv_deriv_track_two_intCast (h : F.IsRealData Λ f δ c)
    (hb : (F.order i).head? = some b) (hu : u ∈ Λ) (m : ℤ) :
    deriv (deriv fun x => F.track f c i b u x 2) (m : ℝ) =
      2 * ((if F.up (F.edgeAt i b (m - 1)) then -1 else 1) * c u ^ 2) := by
  have h1 := (h.eventually_track_two hb hu m).deriv
  rw [h1.deriv_eq]
  have h2 : (deriv fun x : ℝ => (F.pic u).tipLevel (F.edgeAt i b (m - 1)) +
      (if F.up (F.edgeAt i b (m - 1)) then -1 else 1) * c u ^ 2 * (x - m) ^ 2) =
      fun x : ℝ => 0 + 2 * ((if F.up (F.edgeAt i b (m - 1)) then -1 else 1) * c u ^ 2) *
        (x - m) ^ 1 := by
    funext x
    rw [(hasDerivAt_parabola _ _ _ _).deriv]
    ring
  rw [h2]
  have h3 : HasDerivAt (fun x : ℝ => x - (m : ℝ)) 1 (m : ℝ) := by
    simpa using (hasDerivAt_id (m : ℝ)).sub_const (m : ℝ)
  have h4 : HasDerivAt (fun x : ℝ => (x - (m : ℝ)) ^ 1) 1 (m : ℝ) := by
    simpa using h3
  have h5 := ((h4.const_mul
    (2 * ((if F.up (F.edgeAt i b (m - 1)) then (-1 : ℝ) else 1) * c u ^ 2))).const_add 0)
  rw [h5.deriv, mul_one]

/-- The critical points of the height along the curve at the integers are not degenerate. -/
theorem deriv_deriv_track_two_intCast_ne_zero (h : F.IsRealData Λ f δ c)
    (hb : (F.order i).head? = some b) (hu : u ∈ Λ) (m : ℤ) :
    deriv (deriv fun x => F.track f c i b u x 2) (m : ℝ) ≠ 0 := by
  rw [h.deriv_deriv_track_two_intCast hb hu m]
  have hc : c u ^ 2 ≠ 0 := pow_ne_zero 2 (h.c_pos u hu).ne'
  split <;> simpa using hc

/-- Inside an edge the height along the curve is not critical. -/
theorem deriv_track_two_ne_zero (h : F.IsRealData Λ f δ c) (hu : u ∈ Λ) {m : ℤ} {x : ℝ}
    (h1 : (m : ℝ) < x) (h2 : x < m + 1) : deriv (fun x => F.track f c i b u x 2) x ≠ 0 := by
  have hev : (fun x => F.track f c i b u x 2) =ᶠ[𝓝 x]
      fun y => F.edgeHeight c (F.edgeAt i b m) u (y - m) := by
    filter_upwards [Ioo_mem_nhds h1 h2] with y hy
    exact track_two_of_mem hy.1 hy.2
  rw [hev.deriv_eq, deriv_comp_sub_const (f := F.edgeHeight c (F.edgeAt i b m) u)]
  exact deriv_edgeHeight_ne_zero (h.c_pos u hu) (h.c_le u hu _) (by linarith) (by linarith)

/-- The critical points of the height along the curve are the integers. -/
theorem deriv_track_two_eq_zero_iff (h : F.IsRealData Λ f δ c)
    (hb : (F.order i).head? = some b) (hu : u ∈ Λ) (x : ℝ) :
    deriv (fun x => F.track f c i b u x 2) x = 0 ↔ ∃ m : ℤ, x = m := by
  constructor
  · intro hx
    by_contra hne
    have h1 : (⌊x⌋ : ℝ) < x :=
      lt_of_le_of_ne (Int.floor_le x) fun heq => hne ⟨⌊x⌋, heq.symm⟩
    exact h.deriv_track_two_ne_zero hu h1 (Int.lt_floor_add_one x) hx
  · rintro ⟨m, rfl⟩
    exact h.deriv_track_two_intCast hb hu m

/-- The derivative of a function run through at constant speed. -/
private theorem deriv_comp_speed (H : ℝ → ℝ) (ℓ s : ℝ) :
    deriv (fun s => H (ℓ * s / (2 * Real.pi))) s =
      ℓ / (2 * Real.pi) * deriv H (ℓ * s / (2 * Real.pi)) := by
  have h1 : (fun s => H (ℓ * s / (2 * Real.pi))) = fun s => H (ℓ / (2 * Real.pi) * s) := by
    funext s
    congr 1
    ring
  rw [h1, deriv_comp_mul_left, smul_eq_mul]
  congr 2
  ring

/-- The picture of a component presents a knot that runs through the curve of the component at
constant speed. -/
theorem block_presents (h : F.IsRealData Λ f δ c) (hb : (F.order i).head? = some b)
    (hu : u ∈ Λ) (K : Link3 1)
    (hK : ∀ s, K 0 s = F.track f c i b u (((F.order i).length : ℝ) * s / (2 * Real.pi))) :
    ((F.pic u).block i).Presents K := by
  have hnd := h.morse.nodup_order i
  have hℓ : 0 < (F.order i).length := length_order_pos_of_head hb
  have hℓR : (0 : ℝ) < ((F.order i).length : ℝ) := by exact_mod_cast hℓ
  have hpi := Real.pi_pos
  have hheight : K.height 0 =
      fun s => F.track f c i b u (((F.order i).length : ℝ) * s / (2 * Real.pi)) 2 := by
    funext s
    show K 0 s 2 = _
    rw [hK]
  refine ⟨fun j => 2 * Real.pi * ((j : ℕ) : ℝ) / ((F.order i).length : ℝ), ?_, ?_, ?_, ?_⟩
  · -- the parameters increase
    intro j j' hjj'
    have h1 : ((j : ℕ) : ℝ) < ((j' : ℕ) : ℝ) := by exact_mod_cast hjj'
    show 2 * Real.pi * ((j : ℕ) : ℝ) / ((F.order i).length : ℝ) <
      2 * Real.pi * ((j' : ℕ) : ℝ) / ((F.order i).length : ℝ)
    have h2 : 2 * Real.pi * ((j : ℕ) : ℝ) < 2 * Real.pi * ((j' : ℕ) : ℝ) :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    exact div_lt_div_of_pos_right h2 hℓR
  · -- the last parameter is one period after the first
    show 2 * Real.pi * (((F.order i).length : ℕ) : ℝ) / ((F.order i).length : ℝ) =
      2 * Real.pi * ((0 : ℕ) : ℝ) / ((F.order i).length : ℝ) + 2 * Real.pi
    rw [Nat.cast_zero, mul_zero, zero_div, zero_add, mul_div_assoc, div_self hℓR.ne', mul_one]
  · -- the critical points
    intro x
    rw [hheight, deriv_comp_speed (fun x => F.track f c i b u x 2), mul_eq_zero,
      or_iff_right (div_pos hℓR (by positivity)).ne', h.deriv_track_two_eq_zero_iff hb hu]
    constructor
    · rintro ⟨m, hm⟩
      have hN : (0 : ℤ) < ((F.order i).length : ℤ) := by exact_mod_cast hℓ
      have h1 : 0 ≤ m % ((F.order i).length : ℤ) := Int.emod_nonneg _ hN.ne'
      have h2 : m % ((F.order i).length : ℤ) < ((F.order i).length : ℤ) :=
        Int.emod_lt_of_pos _ hN
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h1
      have hn' : n < (F.order i).length := by
        rw [hn] at h2
        exact_mod_cast h2
      refine ⟨⟨n, hn'⟩, m / ((F.order i).length : ℤ), ?_⟩
      have h3 : (m : ℝ) = (n : ℝ) +
          ((F.order i).length : ℝ) * ((m / ((F.order i).length : ℤ) : ℤ) : ℝ) := by
        have := Int.emod_add_mul_ediv m ((F.order i).length : ℤ)
        rw [hn] at this
        exact_mod_cast this.symm
      have h4 : x = 2 * Real.pi * (m : ℝ) / ((F.order i).length : ℝ) := by
        rw [← hm]
        field_simp
      show x = 2 * Real.pi * (n : ℝ) / ((F.order i).length : ℝ) + _
      rw [h4, h3]
      field_simp
    · rintro ⟨e, q, rfl⟩
      refine ⟨((e : ℕ) : ℤ) + q * ((F.order i).length : ℤ), ?_⟩
      show ((F.order i).length : ℝ) *
        (2 * Real.pi * ((e : ℕ) : ℝ) / ((F.order i).length : ℝ) + q * (2 * Real.pi)) /
          (2 * Real.pi) = _
      push_cast
      field_simp
  · -- the edges
    intro e
    have he : (e : ℕ) < (F.order i).length := e.isLt
    have hE : F.edgeAt i b ((e : ℕ) : ℤ) = (F.order i).get e :=
      edgeAt_natCast hnd hb e he
    have harg0 : ((F.order i).length : ℝ) *
        (2 * Real.pi * ((e : ℕ) : ℝ) / ((F.order i).length : ℝ)) / (2 * Real.pi) =
          (((e : ℕ) : ℤ) : ℝ) := by
      push_cast
      field_simp
    have harg1 : ((F.order i).length : ℝ) *
        (2 * Real.pi * (((e : ℕ) + 1 : ℕ) : ℝ) / ((F.order i).length : ℝ)) / (2 * Real.pi) =
          ((((e : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast
      field_simp
    have hbot : K.height 0 (2 * Real.pi * ((e : ℕ) : ℝ) / ((F.order i).length : ℝ)) =
        if F.up ((F.order i).get e) then F.lo ((F.order i).get e) u
          else F.hi ((F.order i).get e) u := by
      rw [hheight]
      show F.track f c i b u _ 2 = _
      rw [harg0, track_two_intCast, h.tipLevel_edgeAt_sub_one hb hu, hE]
    have htop : K.height 0 (2 * Real.pi * (((e : ℕ) + 1 : ℕ) : ℝ) / ((F.order i).length : ℝ)) =
        if F.up ((F.order i).get e) then F.hi ((F.order i).get e) u
          else F.lo ((F.order i).get e) u := by
      rw [hheight]
      show F.track f c i b u _ 2 = _
      rw [harg1, track_two_intCast, add_sub_cancel_right, hE]
      rfl
    have hlt := h.morse.lo_lt_hi u hu ((F.order i).get e)
    show (F.up ((F.order i).get e) = true ↔
        K.height 0 (2 * Real.pi * ((e : ℕ) : ℝ) / ((F.order i).length : ℝ)) <
          K.height 0 (2 * Real.pi * (((e : ℕ) + 1 : ℕ) : ℝ) / ((F.order i).length : ℝ))) ∧
      F.lo ((F.order i).get e) u =
        min (K.height 0 (2 * Real.pi * ((e : ℕ) : ℝ) / ((F.order i).length : ℝ)))
          (K.height 0 (2 * Real.pi * (((e : ℕ) + 1 : ℕ) : ℝ) / ((F.order i).length : ℝ))) ∧
      F.hi ((F.order i).get e) u =
        max (K.height 0 (2 * Real.pi * ((e : ℕ) : ℝ) / ((F.order i).length : ℝ)))
          (K.height 0 (2 * Real.pi * (((e : ℕ) + 1 : ℕ) : ℝ) / ((F.order i).length : ℝ))) ∧
      ∀ x ∈ Ioo (2 * Real.pi * ((e : ℕ) : ℝ) / ((F.order i).length : ℝ))
          (2 * Real.pi * (((e : ℕ) + 1 : ℕ) : ℝ) / ((F.order i).length : ℝ)),
        F.pos ((F.order i).get e) u (K.height 0 x) = integral.planar K 0 x
    rw [hbot, htop]
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases hup : F.up ((F.order i).get e)
      · simp only [Bool.false_eq_true, if_false, false_iff, not_lt]
        exact hlt.le
      · simp only [if_true, true_iff]
        exact hlt
    · cases hup : F.up ((F.order i).get e)
      · simp only [Bool.false_eq_true, if_false]
        rw [min_eq_right hlt.le]
      · simp only [if_true]
        rw [min_eq_left hlt.le]
    · cases hup : F.up ((F.order i).get e)
      · simp only [Bool.false_eq_true, if_false]
        rw [max_eq_left hlt.le]
      · simp only [if_true]
        rw [max_eq_right hlt.le]
    · intro x hx
      have h1 : (((e : ℕ) : ℤ) : ℝ) < ((F.order i).length : ℝ) * x / (2 * Real.pi) := by
        rw [← harg0]
        have := hx.1
        gcongr
      have h2 : ((F.order i).length : ℝ) * x / (2 * Real.pi) < (((e : ℕ) : ℤ) : ℝ) + 1 := by
        have h3 : (((e : ℕ) : ℤ) : ℝ) + 1 = ((((e : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by push_cast; ring
        rw [h3, ← harg1]
        have := hx.2
        gcongr
      have hpt : K 0 x = F.edgePoint c ((F.order i).get e) u
          (((F.order i).length : ℝ) * x / (2 * Real.pi) - (((e : ℕ) : ℤ) : ℝ)) := by
        rw [hK, track_eq_edgePoint h1 h2, hE]
      show F.pos ((F.order i).get e) u (K 0 x 2) = (⟨K 0 x 0, K 0 x 1⟩ : ℂ)
      rw [hpt]
      rfl

/-- A link whose components run through the curves of a family of link pictures at constant
speed is a Morse link. -/
theorem isMorse_of_track (h : F.IsRealData Λ f δ c) (hu : u ∈ Λ) (L : Link3 k)
    (b : Fin k → Fin F.c) (hb : ∀ i, (F.order i).head? = some (b i))
    (hL : ∀ i s, L i s =
      F.track f c i (b i) u (((F.order i).length : ℝ) * s / (2 * Real.pi))) :
    L.IsMorse := by
  intro i t ht
  have hℓ : 0 < (F.order i).length := length_order_pos_of_head (hb i)
  have hℓR : (0 : ℝ) < ((F.order i).length : ℝ) := by exact_mod_cast hℓ
  have ha : ((F.order i).length : ℝ) / (2 * Real.pi) ≠ 0 :=
    (div_pos hℓR (by positivity)).ne'
  have hheight : L.height i =
      fun s => F.track f c i (b i) u (((F.order i).length : ℝ) * s / (2 * Real.pi)) 2 := by
    funext s
    show L i s 2 = _
    rw [hL]
  have hderiv : deriv (L.height i) = fun s => ((F.order i).length : ℝ) / (2 * Real.pi) *
      deriv (fun x => F.track f c i (b i) u x 2)
        (((F.order i).length : ℝ) * s / (2 * Real.pi)) := by
    rw [hheight]
    funext s
    exact deriv_comp_speed (fun x => F.track f c i (b i) u x 2) _ _
  rw [hderiv] at ht ⊢
  obtain ⟨m, hm⟩ := (h.deriv_track_two_eq_zero_iff (hb i) hu _).1
    ((mul_eq_zero.1 ht).resolve_left ha)
  rw [deriv_const_mul_field, deriv_comp_speed (deriv fun x => F.track f c i (b i) u x 2), hm]
  exact mul_ne_zero ha (mul_ne_zero ha (h.deriv_deriv_track_two_intCast_ne_zero (hb i) hu m))

end IsRealData

end LinkPictureFamily

end LinkInvariance

end Kontsevich

end
