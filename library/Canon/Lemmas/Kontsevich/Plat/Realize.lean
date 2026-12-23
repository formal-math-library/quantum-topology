/-
The closed curves drawn by a family of link pictures.
-/
import Canon.Lemmas.Kontsevich.Link.Family
import Canon.Lemmas.Kontsevich.Plat.Profile
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The curves of a family of link pictures

A link picture records, for each edge of a Morse link, the position of the edge as a function of
the height.  This file draws the picture: each component becomes a closed curve in `ℝ³ = ℂ × ℝ`
that runs through the edges of the component in their cyclic order.  The curve is written in a
coordinate `x` in which every edge has length one: on the edge number `⌊x⌋`, at the place
`v = x - ⌊x⌋`, the height is a fixed monotone profile of `v` between the two ends of the edge
(`Kontsevich.Plat.rise`), equal to `lo + (c v) ^ 2` near a minimum and to `hi - (c (1 - v)) ^ 2`
near a maximum, and the position is the position of the edge at that height; at the integers
the curve passes through the critical points.  Near an integer `m` the curve is the tip chart of
the picture in the variable `c (x - m)`, so it is smooth there.  Everything is done for families
of pictures, with the constant `c` a function of the time.

## Main definitions

* `Kontsevich.LinkInvariance.spacePoint`: the point of `ℝ³` with given position and height.
* `LinkPictureFamily.IsTipData`: the clauses of `LinkPictureFamily.IsMorseLikeOn` on the charts
  at the critical points, for given charts.
* `LinkPictureFamily.edgeAt`: the edges of a component, counted from a base edge.
* `LinkPictureFamily.track`: the curve of a component in the coordinate `x`.

## Main results

* `LinkPictureFamily.track_eq_edgePoint`, `LinkPictureFamily.IsRealData.track_eq_tipPoint`: the
  curve inside an edge and near a critical point.
* `LinkPictureFamily.IsRealData.contDiffAt_track`: the curve is smooth in the time and `x`.
-/

open scoped ContDiff

open Set Filter Topology

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance Plat

variable {k : ℕ}

/-- The point of `ℝ³ = ℂ × ℝ` with position `z` and height `t`. -/
def spacePoint (z : ℂ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[z.re, z.im, t]

/-- A point of `ℝ³` determines its position and its height. -/
theorem spacePoint_inj {z z' : ℂ} {t t' : ℝ} (h : spacePoint z t = spacePoint z' t') :
    z = z' ∧ t = t' := by
  have h0 : z.re = z'.re := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : z.im = z'.im := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : t = t' := congrFun (congrArg WithLp.ofLp h) 2
  exact ⟨Complex.ext h0 h1, h2⟩

/-- The point with smooth position and height is smooth. -/
theorem contDiffAt_spacePoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E → ℂ}
    {t : E → ℝ} {x : E} {n : WithTop ℕ∞} (hz : ContDiffAt ℝ n z x) (ht : ContDiffAt ℝ n t x) :
    ContDiffAt ℝ n (fun y => spacePoint (z y) (t y)) x := by
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp x hz
  · exact Complex.imCLM.contDiff.contDiffAt.comp x hz
  · exact ht

namespace LinkPictureFamily

variable (F : LinkPictureFamily k)

/-- The clauses of `LinkPictureFamily.IsMorseLikeOn` on the charts at the critical points, for
given charts `f` and a given size `δ` of their domains. -/
def IsTipData (Λ : Set ℝ) (f : Fin F.c → ℝ → ℝ → ℂ) (δ : ℝ) : Prop :=
  0 < δ ∧
    (∀ e, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f e p.1 p.2) (Λ ×ˢ Set.univ) ∧
      ∀ u ∈ Λ, deriv (f e u) 0 ≠ 0 ∧ δ ^ 2 < F.hi e u - F.lo e u ∧
        ∀ v ∈ Set.Ioo (0 : ℝ) δ, F.pos e u ((F.pic u).tipHeight e v) = f e u (-v) ∧
          F.pos (F.succ e) u ((F.pic u).tipHeight e v) = f e u v) ∧
    (∀ u ∈ Λ, ∀ e g, g ≠ e → g ≠ F.succ e → (F.pic u).Alive g ((F.pic u).tipLevel e) →
      F.pos g u ((F.pic u).tipLevel e) ≠ f e u 0) ∧
    ∀ u ∈ Λ, ∀ e e', e ≠ e' → (F.pic u).tipLevel e = (F.pic u).tipLevel e' → f e u 0 ≠ f e' u 0

variable {F} in
/-- A family with the properties of a family of Morse links has charts at its critical points. -/
theorem IsMorseLikeOn.exists_isTipData {Λ : Set ℝ} (h : F.IsMorseLikeOn Λ) :
    ∃ (f : Fin F.c → ℝ → ℝ → ℂ) (δ : ℝ), F.IsTipData Λ f δ :=
  h.tips

/-- The height on the edge `e` at the time `u` and the place `v` of the edge: the profile from
the lower to the upper end, run through backwards on a descending edge. -/
def edgeHeight (c : ℝ → ℝ) (e : Fin F.c) (u v : ℝ) : ℝ :=
  if F.up e then rise (c u) (F.lo e u) (F.hi e u) v else rise (c u) (F.lo e u) (F.hi e u) (1 - v)

/-- The point of the edge `e` at the time `u` and the place `v` of the edge. -/
def edgePoint (c : ℝ → ℝ) (e : Fin F.c) (u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint (F.pos e u (F.edgeHeight c e u v)) (F.edgeHeight c e u v)

/-- The point of the chart `f` at the critical point number `e`, at the time `u` and the chart
variable `w`: its height is at the distance `w ^ 2` from the critical level. -/
def tipPoint (f : Fin F.c → ℝ → ℝ → ℂ) (e : Fin F.c) (u w : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint (f e u w) ((F.pic u).tipHeight e w)

/-- The edge of the component `i` that comes `m` steps after the edge `b` in the cyclic order of
the component. -/
def edgeAt (i : Fin k) (b : Fin F.c) (m : ℤ) : Fin F.c := ((F.order i).formPerm ^ m) b

/-- The curve of the component `i` at the time `u`, in the coordinate `x` in which every edge has
length one and the edge `b` occupies the interval from `0` to `1`: at an integer the critical
point before the edge that begins there, elsewhere the point of the edge number `⌊x⌋` at the
place `x - ⌊x⌋`. -/
def track (f : Fin F.c → ℝ → ℝ → ℂ) (c : ℝ → ℝ) (i : Fin k) (b : Fin F.c) (u x : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  if Int.fract x = 0 then F.tipPoint f (F.edgeAt i b (⌊x⌋ - 1)) u 0
  else F.edgePoint c (F.edgeAt i b ⌊x⌋) u (Int.fract x)

section EdgeAt

variable {F} {i : Fin k} {b : Fin F.c}

/-- One step further is the next edge of the list. -/
theorem edgeAt_add_one (m : ℤ) :
    F.edgeAt i b (m + 1) = (F.order i).formPerm (F.edgeAt i b m) := by
  unfold edgeAt
  rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]

variable (hnd : (F.order i).Nodup) (hb : (F.order i).head? = some b)
include hnd hb

omit hnd in
/-- The list of the component is not empty. -/
theorem length_order_pos_of_head : 0 < (F.order i).length := by
  cases hl : F.order i with
  | nil => rw [hl] at hb; simp at hb
  | cons a l => simp

omit hnd in
/-- The base edge is the first edge of the list. -/
theorem getElem_zero_of_head (h0 : 0 < (F.order i).length) : (F.order i)[0] = b := by
  have h := hb
  rw [List.head?_eq_getElem?] at h
  obtain ⟨_, h'⟩ := List.getElem?_eq_some_iff.1 h
  exact h'

/-- The edge `n` steps after the base edge is the edge number `n` of the list. -/
theorem edgeAt_natCast (n : ℕ) (hn : n < (F.order i).length) :
    F.edgeAt i b (n : ℤ) = (F.order i)[n] := by
  have h0 : 0 < (F.order i).length := length_order_pos_of_head hb
  have h := List.formPerm_pow_apply_getElem (F.order i) hnd n 0 h0
  rw [getElem_zero_of_head hb h0] at h
  unfold edgeAt
  rw [zpow_natCast, h]
  congr 1
  rw [zero_add, Nat.mod_eq_of_lt hn]

omit hb in
/-- After as many steps as the component has edges one is back at the same edge. -/
theorem edgeAt_add_mul_length (m q : ℤ) :
    F.edgeAt i b (m + q * ((F.order i).length : ℤ)) = F.edgeAt i b m := by
  unfold edgeAt
  rw [zpow_add, mul_comm q, zpow_mul, zpow_natCast,
    List.formPerm_pow_length_eq_one_of_nodup _ hnd, one_zpow, mul_one]

omit hb in
/-- The edge `m` steps after the base edge depends on `m` modulo the number of edges. -/
theorem edgeAt_emod (m : ℤ) :
    F.edgeAt i b m = F.edgeAt i b (m % ((F.order i).length : ℤ)) := by
  conv_lhs => rw [← Int.emod_add_mul_ediv m ((F.order i).length : ℤ)]
  rw [mul_comm, edgeAt_add_mul_length hnd]

/-- The edge `m` steps after the base edge, as an entry of the list. -/
theorem edgeAt_eq_getElem (m : ℤ) :
    ∃ (n : ℕ) (hn : n < (F.order i).length), (n : ℤ) = m % ((F.order i).length : ℤ) ∧
      F.edgeAt i b m = (F.order i)[n] := by
  have h0 : 0 < (F.order i).length := length_order_pos_of_head hb
  have hℓ : (0 : ℤ) < ((F.order i).length : ℤ) := by exact_mod_cast h0
  have h1 : 0 ≤ m % ((F.order i).length : ℤ) := Int.emod_nonneg _ hℓ.ne'
  have h2 : m % ((F.order i).length : ℤ) < ((F.order i).length : ℤ) := Int.emod_lt_of_pos _ hℓ
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h1
  have hn' : n < (F.order i).length := by
    rw [hn] at h2
    exact_mod_cast h2
  refine ⟨n, hn', hn.symm, ?_⟩
  rw [edgeAt_emod hnd, hn, edgeAt_natCast hnd hb n hn']

/-- The edges counted from the base edge lie in the list of the component. -/
theorem edgeAt_mem (m : ℤ) : F.edgeAt i b m ∈ F.order i := by
  obtain ⟨n, hn, -, h⟩ := edgeAt_eq_getElem hnd hb m
  rw [h]
  exact List.getElem_mem hn

/-- Two numbers of steps that lead to the same edge differ by a multiple of the number of
edges. -/
theorem dvd_sub_of_edgeAt_eq {m m' : ℤ} (h : F.edgeAt i b m = F.edgeAt i b m') :
    ((F.order i).length : ℤ) ∣ m - m' := by
  obtain ⟨n, hn, hnm, h1⟩ := edgeAt_eq_getElem hnd hb m
  obtain ⟨n', hn', hnm', h2⟩ := edgeAt_eq_getElem hnd hb m'
  rw [h1, h2] at h
  have hnn : n = n' := (List.Nodup.getElem_inj_iff hnd).1 h
  have : m % ((F.order i).length : ℤ) = m' % ((F.order i).length : ℤ) := by
    rw [← hnm, ← hnm', hnn]
  exact Int.ModEq.dvd this.symm

end EdgeAt

section Height

variable {F} {c : ℝ → ℝ} {e : Fin F.c} {u v : ℝ}

/-- Near the beginning of an edge the height is at the distance `(c v) ^ 2` from the level at
which the edge begins. -/
theorem edgeHeight_of_le (hv : v ≤ 1 / 3) :
    F.edgeHeight c e u v =
      if F.up e then F.lo e u + (c u * v) ^ 2 else F.hi e u - (c u * v) ^ 2 := by
  unfold edgeHeight
  split
  · exact rise_of_le _ _ _ hv
  · rw [rise_of_ge _ _ _ (by linarith)]
    ring

/-- Near the end of an edge the height is at the distance `(c (1 - v)) ^ 2` from the level at
which the edge ends. -/
theorem edgeHeight_of_ge (hv : 2 / 3 ≤ v) :
    F.edgeHeight c e u v =
      if F.up e then F.hi e u - (c u * (1 - v)) ^ 2 else F.lo e u + (c u * (1 - v)) ^ 2 := by
  unfold edgeHeight
  split
  · exact rise_of_ge _ _ _ hv
  · exact rise_of_le _ _ _ (by linarith)

/-- Inside an edge the height lies strictly between the two ends of the edge. -/
theorem edgeHeight_mem_Ioo (hc : 0 < c u) (hle : c u ^ 2 ≤ F.hi e u - F.lo e u) (h0 : 0 < v)
    (h1 : v < 1) : F.edgeHeight c e u v ∈ Ioo (F.lo e u) (F.hi e u) := by
  unfold edgeHeight
  split
  · exact rise_mem_Ioo hc hle h0 h1
  · exact rise_mem_Ioo hc hle (by linarith) (by linarith)

/-- The derivative of the height along an edge. -/
theorem hasDerivAt_edgeHeight (c : ℝ → ℝ) (e : Fin F.c) (u v : ℝ) :
    HasDerivAt (F.edgeHeight c e u)
      (if F.up e then deriv (rise (c u) (F.lo e u) (F.hi e u)) v
        else -deriv (rise (c u) (F.lo e u) (F.hi e u)) (1 - v)) v := by
  by_cases hup : F.up e
  · have h : F.edgeHeight c e u = rise (c u) (F.lo e u) (F.hi e u) := by
      funext w
      simp [edgeHeight, hup]
    rw [h, if_pos hup]
    exact (differentiable_rise _ _ _ v).hasDerivAt
  · have h : F.edgeHeight c e u = fun w => rise (c u) (F.lo e u) (F.hi e u) (1 - w) := by
      funext w
      simp [edgeHeight, hup]
    rw [h, if_neg hup]
    have h1 : HasDerivAt (fun w : ℝ => 1 - w) (-1) v := by
      simpa using HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id v)
    have h2 := (differentiable_rise (c u) (F.lo e u) (F.hi e u) (1 - v)).hasDerivAt
    have h3 := HasDerivAt.comp v h2 h1
    simpa [Function.comp_def] using h3

/-- Inside an ascending edge the height increases. -/
theorem deriv_edgeHeight_pos (hup : F.up e = true) (hc : 0 < c u)
    (hle : c u ^ 2 ≤ F.hi e u - F.lo e u) (h0 : 0 < v) (h1 : v < 1) :
    0 < deriv (F.edgeHeight c e u) v := by
  rw [(hasDerivAt_edgeHeight c e u v).deriv, if_pos hup]
  exact deriv_rise_pos hc hle h0 h1

/-- Inside a descending edge the height decreases. -/
theorem deriv_edgeHeight_neg (hup : F.up e = false) (hc : 0 < c u)
    (hle : c u ^ 2 ≤ F.hi e u - F.lo e u) (h0 : 0 < v) (h1 : v < 1) :
    deriv (F.edgeHeight c e u) v < 0 := by
  rw [(hasDerivAt_edgeHeight c e u v).deriv, if_neg (by simp [hup])]
  have := deriv_rise_pos hc hle (v := 1 - v) (by linarith) (by linarith)
  linarith

/-- Inside an edge the height is not critical. -/
theorem deriv_edgeHeight_ne_zero (hc : 0 < c u) (hle : c u ^ 2 ≤ F.hi e u - F.lo e u)
    (h0 : 0 < v) (h1 : v < 1) : deriv (F.edgeHeight c e u) v ≠ 0 := by
  cases hup : F.up e
  · exact (deriv_edgeHeight_neg hup hc hle h0 h1).ne
  · exact (deriv_edgeHeight_pos hup hc hle h0 h1).ne'

/-- The height takes each value at most once inside an edge. -/
theorem edgeHeight_injOn (hc : 0 < c u) (hle : c u ^ 2 ≤ F.hi e u - F.lo e u) :
    InjOn (F.edgeHeight c e u) (Ioo 0 1) := by
  intro v hv v' hv' h
  unfold edgeHeight at h
  have hinj := rise_injOn hc hle
  split at h
  · exact hinj ⟨hv.1.le, hv.2.le⟩ ⟨hv'.1.le, hv'.2.le⟩ h
  · have := hinj (x₁ := 1 - v) (x₂ := 1 - v') ⟨by linarith [hv.2], by linarith [hv.1]⟩
      ⟨by linarith [hv'.2], by linarith [hv'.1]⟩ h
    linarith

end Height

section Track

variable {F} {f : Fin F.c → ℝ → ℝ → ℂ} {c : ℝ → ℝ} {i : Fin k} {b : Fin F.c} {u : ℝ}

/-- The curve between two consecutive integers is an edge. -/
theorem track_eq_edgePoint {m : ℤ} {x : ℝ} (h1 : (m : ℝ) < x) (h2 : x < m + 1) :
    F.track f c i b u x = F.edgePoint c (F.edgeAt i b m) u (x - m) := by
  have hfl : ⌊x⌋ = m := Int.floor_eq_iff.2 ⟨h1.le, h2⟩
  have hfr : Int.fract x = x - m := by rw [Int.fract, hfl]
  unfold track
  rw [hfr, hfl, if_neg (by linarith)]

/-- The curve at an integer is a critical point. -/
theorem track_intCast (m : ℤ) :
    F.track f c i b u (m : ℝ) = F.tipPoint f (F.edgeAt i b (m - 1)) u 0 := by
  unfold track
  rw [Int.fract_intCast, if_pos rfl, Int.floor_intCast]

end Track

/-- The data from which the curves of a family of link pictures are drawn over the open set `Λ`
of times: the family has the properties of a family of Morse links, `f` and `δ` are charts at its
critical points, and `c` is a smooth positive function of the time whose square is at most the
height of every edge. -/
structure IsRealData (Λ : Set ℝ) (f : Fin F.c → ℝ → ℝ → ℂ) (δ : ℝ) (c : ℝ → ℝ) : Prop where
  /-- The set of times is open. -/
  isOpen : IsOpen Λ
  /-- The family has the properties of a family of Morse links. -/
  morse : F.IsMorseLikeOn Λ
  /-- The charts at the critical points. -/
  tips : F.IsTipData Λ f δ
  /-- The constant of the profile is a smooth function of the time. -/
  smooth_c : ContDiffOn ℝ ∞ c Λ
  /-- The constant of the profile is positive. -/
  c_pos : ∀ u ∈ Λ, 0 < c u
  /-- The square of the constant is at most the height of every edge. -/
  c_le : ∀ u ∈ Λ, ∀ e, c u ^ 2 ≤ F.hi e u - F.lo e u

namespace IsRealData

variable {F} {Λ : Set ℝ} {f : Fin F.c → ℝ → ℝ → ℂ} {δ : ℝ} {c : ℝ → ℝ} {i : Fin k}
  {b : Fin F.c}

/-- The next edge of the component, counted from the base edge. -/
theorem succ_edgeAt (h : F.IsRealData Λ f δ c) (hb : (F.order i).head? = some b) (m : ℤ) :
    F.succ (F.edgeAt i b m) = F.edgeAt i b (m + 1) := by
  have hmem := edgeAt_mem (h.morse.nodup_order i) hb m
  have hcomp : F.comp (F.edgeAt i b m) = i := (h.morse.mem_order _ _).1 hmem
  rw [edgeAt_add_one]
  unfold LinkPictureFamily.succ
  rw [hcomp]

/-- Near an integer the curve is the chart at the critical point, in the variable
`c (x - m)`. -/
theorem track_eq_tipPoint (h : F.IsRealData Λ f δ c) (hb : (F.order i).head? = some b)
    {u : ℝ} (hu : u ∈ Λ) (m : ℤ) {x : ℝ} (hx : |x - m| < 1 / 3) (hδ : c u * |x - m| < δ) :
    F.track f c i b u x = F.tipPoint f (F.edgeAt i b (m - 1)) u (c u * (x - m)) := by
  have hc := h.c_pos u hu
  obtain ⟨-, hchart, -, -⟩ := h.tips
  have hch := ((hchart (F.edgeAt i b (m - 1))).2 u hu).2.2
  rcases lt_trichotomy x (m : ℝ) with hlt | heq | hgt
  · -- on the edge before the critical point
    have habs : |x - m| = m - x := by rw [abs_of_neg (by linarith)]; ring
    rw [habs] at hx hδ
    have h1 : ((m - 1 : ℤ) : ℝ) < x := by push_cast; linarith
    have h2 : x < ((m - 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
    rw [track_eq_edgePoint h1 h2]
    have hw : c u * (m - x) ∈ Ioo (0 : ℝ) δ := ⟨mul_pos hc (by linarith), hδ⟩
    have hv : (2 : ℝ) / 3 ≤ x - ((m - 1 : ℤ) : ℝ) := by push_cast; linarith
    have hheight : F.edgeHeight c (F.edgeAt i b (m - 1)) u (x - ((m - 1 : ℤ) : ℝ)) =
        (F.pic u).tipHeight (F.edgeAt i b (m - 1)) (c u * (m - x)) := by
      rw [edgeHeight_of_ge hv]
      have : (1 : ℝ) - (x - ((m - 1 : ℤ) : ℝ)) = m - x := by push_cast; ring
      rw [this]
      rfl
    unfold edgePoint tipPoint
    rw [hheight, (hch _ hw).1]
    have hneg : -(c u * (m - x)) = c u * (x - m) := by ring
    rw [hneg]
    congr 1
    show (F.pic u).tipHeight _ (c u * (m - x)) = (F.pic u).tipHeight _ (c u * (x - m))
    unfold LinkPicture.tipHeight
    have : (c u * (m - x)) ^ 2 = (c u * (x - m)) ^ 2 := by ring
    rw [this]
  · -- at the critical point
    rw [heq, track_intCast]
    simp
  · -- on the edge after the critical point
    have habs : |x - m| = x - m := abs_of_pos (by linarith)
    rw [habs] at hx hδ
    have h2 : x < (m : ℝ) + 1 := by linarith
    rw [track_eq_edgePoint hgt h2]
    have hw : c u * (x - m) ∈ Ioo (0 : ℝ) δ := ⟨mul_pos hc (by linarith), hδ⟩
    have hv : x - (m : ℝ) ≤ 1 / 3 := hx.le
    have hsucc : F.edgeAt i b m = F.succ (F.edgeAt i b (m - 1)) := by
      rw [h.succ_edgeAt hb, sub_add_cancel]
    have hupsucc := h.morse.up_succ (F.edgeAt i b (m - 1))
    have hheight : F.edgeHeight c (F.edgeAt i b m) u (x - m) =
        (F.pic u).tipHeight (F.edgeAt i b (m - 1)) (c u * (x - m)) := by
      rw [edgeHeight_of_le hv, hsucc, hupsucc]
      show _ = if F.up (F.edgeAt i b (m - 1)) then F.hi (F.edgeAt i b (m - 1)) u -
        (c u * (x - m)) ^ 2 else F.lo (F.edgeAt i b (m - 1)) u + (c u * (x - m)) ^ 2
      cases hup : F.up (F.edgeAt i b (m - 1))
      · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
        rw [h.morse.lo_succ u hu _ hup]
      · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
        rw [h.morse.hi_succ u hu _ hup]
    unfold edgePoint tipPoint
    rw [hheight, hsucc, (hch _ hw).2]

/-- The height on an edge is smooth in the time and the place on the edge. -/
theorem contDiffAt_edgeHeight (h : F.IsRealData Λ f δ c) (e : Fin F.c) {u₀ : ℝ} (hu : u₀ ∈ Λ)
    (v₀ : ℝ) : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => F.edgeHeight c e p.1 p.2) (u₀, v₀) := by
  have hΛ : Λ ∈ 𝓝 u₀ := h.isOpen.mem_nhds hu
  have hfst : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.1) (u₀, v₀) := contDiffAt_fst
  have hv : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.2) (u₀, v₀) := contDiffAt_snd
  have hc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => c p.1) (u₀, v₀) :=
    ContDiffAt.comp (u₀, v₀) (h.smooth_c.contDiffAt hΛ) hfst
  have hlo : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => F.lo e p.1) (u₀, v₀) :=
    ContDiffAt.comp (u₀, v₀) ((h.morse.smooth_lo e).contDiffAt hΛ) hfst
  have hhi : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => F.hi e p.1) (u₀, v₀) :=
    ContDiffAt.comp (u₀, v₀) ((h.morse.smooth_hi e).contDiffAt hΛ) hfst
  by_cases hup : F.up e
  · have heq : (fun p : ℝ × ℝ => F.edgeHeight c e p.1 p.2) =
        fun p => rise (c p.1) (F.lo e p.1) (F.hi e p.1) p.2 := by
      funext p
      simp [edgeHeight, hup]
    rw [heq]
    exact ContDiffAt.comp (u₀, v₀) contDiff_rise.contDiffAt
      (hc.prodMk (hlo.prodMk (hhi.prodMk hv)))
  · have heq : (fun p : ℝ × ℝ => F.edgeHeight c e p.1 p.2) =
        fun p => rise (c p.1) (F.lo e p.1) (F.hi e p.1) (1 - p.2) := by
      funext p
      simp [edgeHeight, hup]
    rw [heq]
    have h1v : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => 1 - p.2) (u₀, v₀) := contDiffAt_const.sub hv
    exact ContDiffAt.comp (u₀, v₀)
      (g := fun q : ℝ × ℝ × ℝ × ℝ => rise q.1 q.2.1 q.2.2.1 q.2.2.2)
      (f := fun p : ℝ × ℝ => (c p.1, F.lo e p.1, F.hi e p.1, 1 - p.2))
      contDiff_rise.contDiffAt (hc.prodMk (hlo.prodMk (hhi.prodMk h1v)))

/-- The point of an edge is smooth in the time and the place, inside the edge. -/
theorem contDiffAt_edgePoint (h : F.IsRealData Λ f δ c) (e : Fin F.c) {u₀ : ℝ} (hu : u₀ ∈ Λ)
    {v₀ : ℝ} (h0 : 0 < v₀) (h1 : v₀ < 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => F.edgePoint c e p.1 p.2) (u₀, v₀) := by
  have hT := h.contDiffAt_edgeHeight e hu v₀
  have hmem := edgeHeight_mem_Ioo (e := e) (h.c_pos u₀ hu) (h.c_le u₀ hu e) h0 h1
  have hΛ : Λ ∈ 𝓝 u₀ := h.isOpen.mem_nhds hu
  have hnhds : {p : ℝ × ℝ | p.1 ∈ Λ ∧ F.lo e p.1 < p.2 ∧ p.2 < F.hi e p.1} ∈
      𝓝 (u₀, F.edgeHeight c e u₀ v₀) := by
    have hfst : ContinuousAt (fun p : ℝ × ℝ => p.1) (u₀, F.edgeHeight c e u₀ v₀) :=
      continuousAt_fst
    have hsnd : ContinuousAt (fun p : ℝ × ℝ => p.2) (u₀, F.edgeHeight c e u₀ v₀) :=
      continuousAt_snd
    have e1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, F.edgeHeight c e u₀ v₀), p.1 ∈ Λ := hfst.eventually hΛ
    have hlo : ContinuousAt (fun p : ℝ × ℝ => F.lo e p.1) (u₀, F.edgeHeight c e u₀ v₀) :=
      ContinuousAt.comp (f := fun p : ℝ × ℝ => p.1) (g := F.lo e)
        ((h.morse.smooth_lo e).continuousOn.continuousAt hΛ) hfst
    have hhi : ContinuousAt (fun p : ℝ × ℝ => F.hi e p.1) (u₀, F.edgeHeight c e u₀ v₀) :=
      ContinuousAt.comp (f := fun p : ℝ × ℝ => p.1) (g := F.hi e)
        ((h.morse.smooth_hi e).continuousOn.continuousAt hΛ) hfst
    have e2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, F.edgeHeight c e u₀ v₀), F.lo e p.1 < p.2 :=
      hlo.eventually_lt hsnd hmem.1
    have e3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, F.edgeHeight c e u₀ v₀), p.2 < F.hi e p.1 :=
      hsnd.eventually_lt hhi hmem.2
    filter_upwards [e1, e2, e3] with p a b c using ⟨a, b, c⟩
  have hpos : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => F.pos e p.1 p.2)
      (u₀, F.edgeHeight c e u₀ v₀) := (h.morse.smooth e).contDiffAt hnhds
  have hmap : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p.1, F.edgeHeight c e p.1 p.2)) (u₀, v₀) :=
    contDiffAt_fst.prodMk hT
  have hz : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => F.pos e p.1 (F.edgeHeight c e p.1 p.2))
      (u₀, v₀) :=
    ContDiffAt.comp (u₀, v₀) (g := fun p : ℝ × ℝ => F.pos e p.1 p.2) hpos hmap
  exact contDiffAt_spacePoint hz hT

/-- The chart at a critical point, in the variable `c (x - m)`, is smooth in the time and
`x`. -/
theorem contDiffAt_tipPoint (h : F.IsRealData Λ f δ c) (e : Fin F.c) {u₀ : ℝ} (hu : u₀ ∈ Λ)
    (m x₀ : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => F.tipPoint f e p.1 (c p.1 * (p.2 - m))) (u₀, x₀) := by
  have hΛ : Λ ∈ 𝓝 u₀ := h.isOpen.mem_nhds hu
  have hfst : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.1) (u₀, x₀) := contDiffAt_fst
  have hc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => c p.1) (u₀, x₀) :=
    ContDiffAt.comp (u₀, x₀) (h.smooth_c.contDiffAt hΛ) hfst
  have hw : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => c p.1 * (p.2 - m)) (u₀, x₀) :=
    hc.mul (contDiffAt_snd.sub contDiffAt_const)
  have hlo : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => F.lo e p.1) (u₀, x₀) :=
    ContDiffAt.comp (u₀, x₀) ((h.morse.smooth_lo e).contDiffAt hΛ) hfst
  have hhi : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => F.hi e p.1) (u₀, x₀) :=
    ContDiffAt.comp (u₀, x₀) ((h.morse.smooth_hi e).contDiffAt hΛ) hfst
  obtain ⟨-, hchart, -, -⟩ := h.tips
  have hnhds : Λ ×ˢ (Set.univ : Set ℝ) ∈ 𝓝 (u₀, c u₀ * (x₀ - m)) :=
    prod_mem_nhds hΛ univ_mem
  have hf : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => f e p.1 p.2) (u₀, c u₀ * (x₀ - m)) :=
    (hchart e).1.contDiffAt hnhds
  have hz : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => f e p.1 (c p.1 * (p.2 - m))) (u₀, x₀) :=
    ContDiffAt.comp (u₀, x₀) (g := fun p : ℝ × ℝ => f e p.1 p.2) hf (hfst.prodMk hw)
  have ht : ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ => (F.pic p.1).tipHeight e (c p.1 * (p.2 - m))) (u₀, x₀) := by
    by_cases hup : F.up e
    · have heq : (fun p : ℝ × ℝ => (F.pic p.1).tipHeight e (c p.1 * (p.2 - m))) =
          fun p => F.hi e p.1 - (c p.1 * (p.2 - m)) ^ 2 := by
        funext p
        show (if F.up e then _ else _) = _
        rw [if_pos hup]
        rfl
      rw [heq]
      exact hhi.sub (hw.pow 2)
    · have heq : (fun p : ℝ × ℝ => (F.pic p.1).tipHeight e (c p.1 * (p.2 - m))) =
          fun p => F.lo e p.1 + (c p.1 * (p.2 - m)) ^ 2 := by
        funext p
        show (if F.up e then _ else _) = _
        rw [if_neg hup]
        rfl
      rw [heq]
      exact hlo.add (hw.pow 2)
  exact contDiffAt_spacePoint hz ht

/-- The curve of a component is smooth in the time and the coordinate. -/
theorem contDiffAt_track (h : F.IsRealData Λ f δ c) (hb : (F.order i).head? = some b)
    {u₀ : ℝ} (hu : u₀ ∈ Λ) (x₀ : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => F.track f c i b p.1 p.2) (u₀, x₀) := by
  have hΛ : Λ ∈ 𝓝 u₀ := h.isOpen.mem_nhds hu
  have hfst : ContinuousAt (fun p : ℝ × ℝ => p.1) (u₀, x₀) := continuousAt_fst
  have hsnd : ContinuousAt (fun p : ℝ × ℝ => p.2) (u₀, x₀) := continuousAt_snd
  by_cases hx : Int.fract x₀ = 0
  · -- at a critical point
    have hxm : x₀ = (⌊x₀⌋ : ℝ) := by
      have := Int.self_sub_floor x₀
      linarith
    have e1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, x₀), p.1 ∈ Λ := hfst.eventually hΛ
    have habs : ContinuousAt (fun p : ℝ × ℝ => |p.2 - (⌊x₀⌋ : ℝ)|) (u₀, x₀) :=
      (hsnd.sub continuousAt_const).abs
    have h0 : |x₀ - (⌊x₀⌋ : ℝ)| = 0 := by rw [← hxm, sub_self, abs_zero]
    have e2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, x₀), |p.2 - (⌊x₀⌋ : ℝ)| < 1 / 3 :=
      habs.eventually_lt continuousAt_const (by rw [h0]; norm_num)
    have hcc : ContinuousAt (fun p : ℝ × ℝ => c p.1) (u₀, x₀) :=
      ContinuousAt.comp (f := fun p : ℝ × ℝ => p.1) (g := c)
        (h.smooth_c.continuousOn.continuousAt hΛ) hfst
    have e3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, x₀), c p.1 * |p.2 - (⌊x₀⌋ : ℝ)| < δ :=
      (hcc.mul habs).eventually_lt continuousAt_const (by
        show c u₀ * |x₀ - (⌊x₀⌋ : ℝ)| < δ
        rw [h0, mul_zero]
        exact h.tips.1)
    have hev : (fun p : ℝ × ℝ => F.track f c i b p.1 p.2) =ᶠ[𝓝 (u₀, x₀)]
        fun p => F.tipPoint f (F.edgeAt i b (⌊x₀⌋ - 1)) p.1 (c p.1 * (p.2 - (⌊x₀⌋ : ℝ))) := by
      filter_upwards [e1, e2, e3] with p a b' c'
      exact h.track_eq_tipPoint hb a ⌊x₀⌋ b' c'
    exact (h.contDiffAt_tipPoint _ hu _ x₀).congr_of_eventuallyEq hev
  · -- inside an edge
    have h1 : (⌊x₀⌋ : ℝ) < x₀ := by
      have hpos : 0 < Int.fract x₀ := lt_of_le_of_ne (Int.fract_nonneg x₀) (Ne.symm hx)
      have := Int.self_sub_floor x₀
      linarith
    have h2 : x₀ < (⌊x₀⌋ : ℝ) + 1 := Int.lt_floor_add_one x₀
    have hev : (fun p : ℝ × ℝ => F.track f c i b p.1 p.2) =ᶠ[𝓝 (u₀, x₀)]
        fun p => F.edgePoint c (F.edgeAt i b ⌊x₀⌋) p.1 (p.2 - (⌊x₀⌋ : ℝ)) := by
      have : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, x₀), p.2 ∈ Ioo (⌊x₀⌋ : ℝ) ((⌊x₀⌋ : ℝ) + 1) :=
        hsnd.eventually (Ioo_mem_nhds h1 h2)
      filter_upwards [this] with p hp
      exact track_eq_edgePoint hp.1 hp.2
    have hedge := h.contDiffAt_edgePoint (F.edgeAt i b ⌊x₀⌋) hu
      (v₀ := x₀ - (⌊x₀⌋ : ℝ)) (by linarith) (by linarith)
    have hmap : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p.1, p.2 - (⌊x₀⌋ : ℝ))) (u₀, x₀) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const)
    have hcomp : ContDiffAt ℝ ∞
        (fun p : ℝ × ℝ => F.edgePoint c (F.edgeAt i b ⌊x₀⌋) p.1 (p.2 - (⌊x₀⌋ : ℝ))) (u₀, x₀) :=
      ContDiffAt.comp (u₀, x₀)
        (g := fun p : ℝ × ℝ => F.edgePoint c (F.edgeAt i b ⌊x₀⌋) p.1 p.2) hedge hmap
    exact hcomp.congr_of_eventuallyEq hev

end IsRealData

end LinkPictureFamily

end LinkInvariance

end Kontsevich

end
