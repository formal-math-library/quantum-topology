/-
Local cocycles which jump across the arcs of crossing curves.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realisable.Sides
import Canon.Lemmas.FloerAnalysis.MOV.CocycleKilled
import Mathlib.Algebra.Order.Ring.Rat

/-!
# Cocycles with given jumps

Rational numbers on the sides of the arcs, on the radii and in the quarters at the crossings, which
agree where these meet, give at each point of the curves a function of the nearby points.  These
functions differ by constants, so their differences are a local cocycle.  It is trivial off the
curves, and a potential of it jumps by the numbers given.

## Main definitions

* `FloerTheory.BorderedUniqueness.Jump`: the numbers.
* `FloerTheory.BorderedUniqueness.Jump.germ`, `FloerTheory.BorderedUniqueness.Jump.cocycle`.

## Main results

* `FloerTheory.BorderedUniqueness.Jump.isLocalCocycle_cocycle`: the local cocycle.
* `FloerTheory.BorderedUniqueness.Jump.killed_range`: potentials on a curve.
-/

noncomputable section

open Set Filter Topology Function Metric HeegaardFloer

namespace FloerTheory.BorderedUniqueness

/-- Numbers on the sides of arcs, in quarters and on radii at crossings, and on the two sides of
the points of the curves without crossings. -/
structure Jump (m : ℕ) (S : Type*) where
  /-- The number on the side of the strip of an end. -/
  arc : Fin m × ZMod 4 → ℚ
  /-- The number in a quarter. -/
  corner : Fin m × ZMod 4 → ℚ
  /-- The number on a radius. -/
  ray : Fin m × ZMod 4 → ℚ
  /-- The number on the upper side at a point off the arcs. -/
  upper : S → ℚ
  /-- The number on the lower side at a point off the arcs. -/
  lower : S → ℚ

variable {m : ℕ} {S : Type*} [TopologicalSpace S] {κ : Type*} {K : κ → Circle → S}
  {own : Fin m × ZMod 4 → κ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {pt : Fin m → S}
  {c : Fin m → OpenPartialHomeomorph S ℂ} {strip : Fin m × ZMod 4 → ℝ → ℝ → S}
  {side : S → OpenPartialHomeomorph S ℂ}

open Classical in
/-- A number for each quarter and for each radius as a function on the plane. -/
def quarterValue (q r : ZMod 4 → ℚ) (z : ℂ) : ℚ :=
  if h : ∃ j, z ∈ sector j then q h.choose
  else if h' : ∃ j : ZMod 4, z ≠ 0 ∧ z = (‖z‖ : ℂ) * Complex.I ^ j.val then r h'.choose
  else 0

/-- In a quarter it is the number of the quarter. -/
theorem quarterValue_of_mem (q r : ZMod 4 → ℚ) {z : ℂ} {j : ZMod 4} (h : z ∈ sector j) :
    quarterValue q r z = q j := by
  have hex : ∃ j, z ∈ sector j := ⟨j, h⟩
  rw [quarterValue, dif_pos hex, Manifold3.sector_eq_of_mem hex.choose_spec h]

/-- On a radius it is the number of the radius. -/
theorem quarterValue_ray (q r : ZMod 4 → ℚ) {t : ℝ} (ht : 0 < t) (j : ZMod 4) :
    quarterValue q r ((t : ℂ) * Complex.I ^ j.val) = r j := by
  set z := (t : ℂ) * Complex.I ^ j.val
  have hnorm : ‖z‖ = t := by simp [z, abs_of_pos ht]
  have hsec : ¬∃ i, z ∈ sector i := by
    rintro ⟨i, -, hre, him⟩
    have him' : ((t : ℂ) * Complex.I ^ j.val * (-Complex.I) ^ i.val).im ≠ 0 := him.ne'
    exact him' ((ray_turned ht j i).1.2 (.inl ((ray_turned ht j i).2.1 hre)))
  have hex : ∃ i : ZMod 4, z ≠ 0 ∧ z = (‖z‖ : ℂ) * Complex.I ^ i.val :=
    ⟨j, by simp [z, ht.ne'], by rw [hnorm]⟩
  rw [quarterValue, dif_neg hsec, dif_pos hex]
  have hi := hex.choose_spec.2
  generalize hex.choose = i at hi ⊢
  rw [hnorm] at hi
  have h2 := (ray_turned ht j i).2
  rw [show (t : ℂ) * Complex.I ^ j.val = _ from hi, (ray_turned ht i i).2] at h2
  exact congrArg r (h2.1 rfl).symm

/-- At the centre it vanishes. -/
theorem quarterValue_zero (q r : ZMod 4 → ℚ) : quarterValue q r 0 = 0 := by
  have hsec : ¬∃ i, (0 : ℂ) ∈ sector i := fun ⟨i, hi⟩ =>
    Manifold3.re_ne_zero_of_mem_sector hi rfl
  rw [quarterValue, dif_neg hsec, dif_neg (by simp)]

namespace IsCodePicture

variable [T2Space S] [Finite κ] (h : IsCodePicture K own edge pt c strip side)
include h

/-- The curves form a closed set. -/
theorem isClosed_curvePoints : IsClosed (curvePoints K) :=
  isClosed_iUnion_of_finite fun k => (isCompact_range (h.isEmbedding k).continuous).isClosed

omit [T2Space S] [Finite κ] in
/-- The crossings are on the curves. -/
theorem pt_mem_curvePoints (p : Fin m) : pt p ∈ curvePoints K :=
  mem_iUnion.2 ⟨_, h.pt_mem_range (p, 0)⟩

/-- Near an inner point of an arc the curves are that arc. -/
theorem eventually_arcSet {d : Fin m × ZMod 4} {y : S} (hy : y ∈ arcSet strip d) :
    ∀ᶠ x in 𝓝 y, x ∈ curvePoints K → x ∈ arcSet strip d := by
  obtain ⟨hk, hnp⟩ := h.arcSet_subset d hy
  have hR : IsClosed (⋃ k' ∈ {k' | k' ≠ own d}, range (K k')) :=
    (toFinite _).isClosed_biUnion fun k _ =>
      (isCompact_range (h.isEmbedding k).continuous).isClosed
  have hout : y ∉ ⋃ k' ∈ {k' | k' ≠ own d}, range (K k') := fun hm => by
    obtain ⟨k', hne, hk'⟩ := mem_iUnion₂.1 hm
    exact hnp (h.inter_subset k' _ hne ⟨hk', hk⟩)
  filter_upwards [eventually_nhdsWithin_iff.1 (h.arcSet_mem_nhdsWithin hy),
    hR.isOpen_compl.mem_nhds hout] with x hx hxo hxΓ
  obtain ⟨k', hk'⟩ := mem_iUnion.1 hxΓ
  refine hx (by_contra fun hne => hxo (mem_iUnion₂.2 ⟨k', fun e => hne (e ▸ hk'), hk'⟩))

omit [T2Space S] [Finite κ] in
/-- Near a crossing are its quarters and its radii. -/
theorem eventually_cases (p : Fin m) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ x in 𝓝 (pt p), x ∈ (c p).source ∧ (x = pt p ∨
      (x ∉ curvePoints K ∧ ∃ j, c p x ∈ sector j) ∨
      ∃ j : ZMod 4, ∃ r : ℝ, r ∈ Ioo 0 ρ ∧ r < 1 ∧ c p x = r * Complex.I ^ j.val ∧
        x = (c p).symm (r * Complex.I ^ j.val)) := by
  obtain ⟨hs, h0⟩ := h.pt_mem_source p
  have hc : Tendsto (c p) (𝓝 (pt p)) (𝓝 0) := h0 ▸ (c p).continuousAt hs
  filter_upwards [(c p).open_source.mem_nhds hs,
    hc.eventually (ball_mem_nhds (0 : ℂ) (lt_min hρ one_pos))] with x hx hlt
  replace hlt : ‖c p x‖ < ρ ∧ ‖c p x‖ < 1 := lt_min_iff.1 (mem_ball_zero_iff.1 hlt)
  refine ⟨hx, ?_⟩
  set z := c p x
  by_cases hz : z = 0
  · exact .inl (by rw [← (c p).left_inv hx, ← h.centre, ← hz])
  have hax := h.axis p z (mem_ball_zero_iff.2 hlt.2)
  rw [(c p).left_inv hx] at hax
  by_cases hA : z.im = 0 ∨ z.re = 0
  · obtain ⟨j, hj⟩ := exists_ray hA
    exact .inr (.inr ⟨j, ‖z‖, ⟨norm_pos_iff.2 hz, hlt.1⟩, hlt.2, hj,
      by rw [← hj, (c p).left_inv hx]⟩)
  · rw [not_or] at hA
    exact .inr (.inl ⟨fun hm => (hax.1 hm).elim hA.1 hA.2,
      Manifold3.exists_mem_sector hlt.2 hA.2 hA.1⟩)

end IsCodePicture

namespace Jump

variable (J : Jump m S)

/-- The numbers agree where they meet. -/
structure IsConsistent (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (pt : Fin m → S)
    (K : κ → Circle → S) : Prop where
  /-- The jumps from a radius into its two quarters are the numbers of the sides of its arc. -/
  corner_sub : ∀ d, J.corner d - J.ray d = J.arc d ∧
    J.corner (d.1, d.2 - 1) - J.ray d = J.arc (edge d)
  /-- The numbers off the arcs are locally constant. -/
  eventually_eq : ∀ y ∈ curvePoints K \ range pt,
    ∀ᶠ x in 𝓝[curvePoints K] y, J.upper x = J.upper y ∧ J.lower x = J.lower y

open Classical in
/-- The number on the upper side, or on the lower one, of a point of the curves. -/
def sideValue (J : Jump m S) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (strip : Fin m × ZMod 4 → ℝ → ℝ → S) (side : S → OpenPartialHomeomorph S ℂ) (up : Prop)
    (x : S) : ℚ :=
  if h : ∃ d, x ∈ arcSet strip d then
    if (IsUpperStrip strip side h.choose ↔ up) then J.arc h.choose else J.arc (edge h.choose)
  else if up then J.upper x else J.lower x

open Classical in
/-- The function of the points near `x`. -/
def germ (J : Jump m S) (K : κ → Circle → S) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (pt : Fin m → S) (c : Fin m → OpenPartialHomeomorph S ℂ)
    (strip : Fin m × ZMod 4 → ℝ → ℝ → S) (side : S → OpenPartialHomeomorph S ℂ) (x y : S) : ℚ :=
  if h : ∃ p, pt p = x then
    quarterValue (fun j => J.corner (h.choose, j)) (fun j => J.ray (h.choose, j)) (c h.choose y)
  else if x ∈ curvePoints K ∧ y ∉ curvePoints K then
    J.sideValue edge strip side (0 < (side x y).im) x
  else 0

/-- The cocycle of the differences of the functions. -/
def cocycle (J : Jump m S) (K : κ → Circle → S) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (pt : Fin m → S) (c : Fin m → OpenPartialHomeomorph S ℂ)
    (strip : Fin m × ZMod 4 → ℝ → ℝ → S) (side : S → OpenPartialHomeomorph S ℂ) (x y : S) :
    Multiplicative ℚ :=
  .ofAdd (J.germ K edge pt c strip side x y)

/-- The function of a point off the curves vanishes. -/
theorem germ_of_notMem (h : IsCodePicture K own edge pt c strip side) {x : S}
    (hx : x ∉ curvePoints K) (y : S) : J.germ K edge pt c strip side x y = 0 := by
  rw [germ, dif_neg fun ⟨p, hp⟩ => hx (hp ▸ h.pt_mem_curvePoints p), if_neg fun h' => hx h'.1]

/-- The function of a crossing is given by the quarters and the radii. -/
theorem germ_pt (hinj : Injective pt) (p : Fin m) (y : S) :
    J.germ K edge pt c strip side (pt p) y =
      quarterValue (fun j => J.corner (p, j)) (fun j => J.ray (p, j)) (c p y) := by
  have hex : ∃ q, pt q = pt p := ⟨p, rfl⟩
  rw [germ, dif_pos hex, hinj hex.choose_spec]

/-- The function of a point which is no crossing vanishes on the curves. -/
theorem germ_of_mem {x y : S} (hx : x ∉ range pt) (hy : y ∈ curvePoints K) :
    J.germ K edge pt c strip side x y = 0 := by
  rw [germ, dif_neg (show ¬∃ p, pt p = x from hx), if_neg fun h' => h'.2 hy]

/-- Off the curves it is given by the side. -/
theorem germ_of_side {x y : S} (hx : x ∈ curvePoints K \ range pt) (hy : y ∉ curvePoints K) :
    J.germ K edge pt c strip side x y =
      J.sideValue edge strip side (0 < (side x y).im) x := by
  rw [germ, dif_neg (show ¬∃ p, pt p = x from hx.2), if_pos ⟨hx.1, hy⟩]

variable [T2Space S] [Finite κ] (h : IsCodePicture K own edge pt c strip side)
include h

omit [T2Space S] [Finite κ] in
/-- The function of a point vanishes there. -/
theorem germ_self (x : S) : J.germ K edge pt c strip side x x = 0 := by
  by_cases hp : x ∈ range pt
  · obtain ⟨p, rfl⟩ := hp
    rw [J.germ_pt h.pt_injective, (h.pt_mem_source p).2, quarterValue_zero]
  by_cases hx : x ∈ curvePoints K
  · exact J.germ_of_mem hp hx
  · exact J.germ_of_notMem h hx x

/-- The number on a side of an inner point of an arc. -/
theorem sideValue_of_mem {d : Fin m × ZMod 4} {x : S} (hx : x ∈ arcSet strip d) (up : Prop) :
    ((IsUpperStrip strip side d ↔ up) → J.sideValue edge strip side up x = J.arc d) ∧
      (¬(IsUpperStrip strip side d ↔ up) →
        J.sideValue edge strip side up x = J.arc (edge d)) := by
  classical
  have hex : ∃ e, x ∈ arcSet strip e := ⟨d, hx⟩
  have hopp := h.isUpperStrip_edge d
  rw [sideValue, dif_pos hex]
  rcases h.eq_or_eq_edge hx hex.choose_spec with e | e
  · rw [e]
    exact ⟨fun hh => if_pos hh, fun hh => if_neg hh⟩
  · rw [e, h.edge_edge]
    exact ⟨fun hh => if_neg (by tauto), fun hh => if_pos (by tauto)⟩

/-- Near a point of the curves which is no crossing the numbers on its sides stay the same. -/
theorem eventually_sideValue (hJ : J.IsConsistent edge pt K) {y : S}
    (hy : y ∈ curvePoints K \ range pt) :
    ∀ᶠ x in 𝓝[curvePoints K] y, x ∉ range pt ∧
      ∀ up, J.sideValue edge strip side up x = J.sideValue edge strip side up y := by
  classical
  have hout : ∀ᶠ x in 𝓝[curvePoints K] y, x ∉ range pt := nhdsWithin_le_nhds
    ((finite_range pt).isClosed.isOpen_compl.mem_nhds hy.2)
  by_cases hex : ∃ d, y ∈ arcSet strip d
  · obtain ⟨d, hd⟩ := hex
    filter_upwards [hout, nhdsWithin_le_nhds (h.eventually_arcSet hd), self_mem_nhdsWithin]
      with x hx hx' hxΓ
    refine ⟨hx, fun up => ?_⟩
    by_cases hu : (IsUpperStrip strip side d ↔ up)
    · rw [(J.sideValue_of_mem h (hx' hxΓ) up).1 hu, (J.sideValue_of_mem h hd up).1 hu]
    · rw [(J.sideValue_of_mem h (hx' hxΓ) up).2 hu, (J.sideValue_of_mem h hd up).2 hu]
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hy.1
    have hnone : ∀ d, own d ≠ k := fun d e => by
      subst e
      exact hex ((h.exists_arcSet d hk hy.2).imp fun _ => And.right)
    have hR : IsClosed (⋃ k' ∈ {k' | k' ≠ k}, range (K k')) :=
      (toFinite _).isClosed_biUnion fun k' _ =>
        (isCompact_range (h.isEmbedding k').continuous).isClosed
    have hko : y ∉ ⋃ k' ∈ {k' | k' ≠ k}, range (K k') := fun hm => by
      obtain ⟨k', hne, hk'⟩ := mem_iUnion₂.1 hm
      exact hy.2 (h.inter_subset k' _ hne ⟨hk', hk⟩)
    filter_upwards [hout, hJ.eventually_eq y hy,
      nhdsWithin_le_nhds (hR.isOpen_compl.mem_nhds hko)] with x hx he hxo
    refine ⟨hx, fun up => ?_⟩
    have hxa : ¬∃ d, x ∈ arcSet strip d := fun ⟨d, hd⟩ =>
      hxo (mem_iUnion₂.2 ⟨own d, hnone d, (h.arcSet_subset d hd).1⟩)
    simp only [sideValue, dif_neg hxa, dif_neg hex]
    split_ifs
    exacts [he.1, he.2]

/-- Near an inner point of an arc the function is the number of the side of the region. -/
theorem germ_arc {d : Fin m × ZMod 4} {x y : S} (hx : x ∈ arcSet strip d)
    (hy : y ∉ curvePoints K) :
    ((0 < (side x y).im ↔ IsUpperStrip strip side d) →
        J.germ K edge pt c strip side x y = J.arc d) ∧
      (¬(0 < (side x y).im ↔ IsUpperStrip strip side d) →
        J.germ K edge pt c strip side x y = J.arc (edge d)) := by
  obtain ⟨hk, hnp⟩ := h.arcSet_subset d hx
  rw [J.germ_of_side ⟨mem_iUnion.2 ⟨_, hk⟩, hnp⟩ hy]
  exact ⟨fun hh => (J.sideValue_of_mem h hx _).1 hh.symm,
    fun hh => (J.sideValue_of_mem h hx _).2 fun e => hh e.symm⟩

/-- **The differences form a local cocycle.** -/
theorem isLocalCocycle_cocycle (hJ : J.IsConsistent edge pt K) :
    IsLocalCocycle (J.cocycle K edge pt c strip side) := by
  have hΓ := h.isClosed_curvePoints
  set F := J.germ K edge pt c strip side
  suffices key : ∀ x, ∀ᶠ y in 𝓝 x, ∃ a, ∀ᶠ z in 𝓝 y, F x z = F y z + a by
    refine ⟨fun x => by simp [cocycle, J.germ_self h], fun x => (key x).mono fun y ⟨a, ha⟩ => ?_⟩
    have hself := ha.self_of_nhds
    rw [show F y y = 0 from J.germ_self h y, zero_add] at hself
    filter_upwards [ha] with z hz
    show Multiplicative.ofAdd (F x z) = Multiplicative.ofAdd (F x y) * Multiplicative.ofAdd (F y z)
    rw [← ofAdd_add, hz, hself, add_comm]
  intro x
  by_cases hx : x ∈ curvePoints K
  swap
  · filter_upwards [hΓ.isOpen_compl.mem_nhds hx] with y hy
    exact ⟨0, Eventually.of_forall fun z => by
      simp only [F, J.germ_of_notMem h hx, J.germ_of_notMem h hy, add_zero]⟩
  by_cases hp : x ∈ range pt
  · obtain ⟨p, rfl⟩ := hp
    obtain ⟨ρ, hρ, hray⟩ : ∃ ρ > 0, ∀ (j : ZMod 4) (r : ℝ), r ∈ Ioo 0 ρ → r < 1 ∧
        (c p).symm (r * Complex.I ^ j.val) ∈ arcSet strip (p, j) ∧
        ∀ᶠ z in 𝓝 ((c p).symm (r * Complex.I ^ j.val)), z ∉ curvePoints K →
          z ∈ (c p).source ∧
          ((0 < (side ((c p).symm (r * Complex.I ^ j.val)) z).im ↔
              IsUpperStrip strip side (p, j)) → c p z ∈ sector j) ∧
          (¬(0 < (side ((c p).symm (r * Complex.I ^ j.val)) z).im ↔
              IsUpperStrip strip side (p, j)) → c p z ∈ sector (j - 1)) := by
      have := fun j : ZMod 4 =>
        mem_nhdsGT_iff_exists_Ioo_subset.1 (h.eventually_ray (p, j))
      choose ρ hρ hsub using this
      exact ⟨min (min (ρ 0) (ρ 1)) (min (ρ 2) (ρ 3)), lt_min (lt_min (hρ 0) (hρ 1))
        (lt_min (hρ 2) (hρ 3)), fun j r hr => hsub j ⟨hr.1, hr.2.trans_le (by
          rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;> simp)⟩⟩
    filter_upwards [h.eventually_cases p hρ] with y ⟨hys, hy⟩
    rcases hy with rfl | ⟨hyΓ, j, hj⟩ | ⟨j, r, hr, hr1, hcy, rfl⟩
    · exact ⟨0, Eventually.of_forall fun z => (add_zero _).symm⟩
    · refine ⟨J.corner (p, j), ?_⟩
      have hm : Continuous fun z : ℂ => z * (-Complex.I) ^ j.val := continuous_mul_const _
      have hso : IsOpen (sector j) := (isOpen_lt continuous_norm continuous_const).inter
        ((isOpen_lt continuous_const (Complex.continuous_re.comp hm)).inter
          (isOpen_lt continuous_const (Complex.continuous_im.comp hm)))
      filter_upwards [hΓ.isOpen_compl.mem_nhds hyΓ, ((c p).continuousAt hys).eventually
        (hso.mem_nhds hj)] with z hz hzj
      simp only [F, J.germ_pt h.pt_injective, quarterValue_of_mem _ _ hzj,
        J.germ_of_notMem h hyΓ, zero_add]
    · obtain ⟨-, hmem, hev⟩ := hray j r hr
      set y := (c p).symm (r * Complex.I ^ j.val)
      obtain ⟨hk, hnp⟩ := h.arcSet_subset _ hmem
      refine ⟨J.ray (p, j), ?_⟩
      have hpos : ∀ᶠ z in 𝓝 y, 0 < (c p z * (-Complex.I) ^ j.val).re := by
        have hc := ((c p).continuousAt hys).mul (continuousAt_const (y := (-Complex.I) ^ j.val))
        refine hc.eventually ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds ?_)
        show 0 < (c p y * (-Complex.I) ^ j.val).re
        rw [hcy]
        exact (ray_turned hr.1 j j).2.2 rfl
      filter_upwards [hev, hpos, (c p).open_source.eventually_mem hys,
        ((c p).continuousAt hys).eventually (isOpen_ball.mem_nhds
          (h.target p ▸ (c p).map_source hys))] with z hz hzpos hzs hzb
      by_cases hzΓ : z ∈ curvePoints K
      · have hz' := (h.axis p _ hzb).1 (by rwa [(c p).left_inv hzs])
        obtain ⟨i, hi⟩ := exists_ray hz'
        have hn : 0 < ‖c p z‖ := norm_pos_iff.2 fun e => by simp [e] at hzpos
        rw [hi] at hzpos
        obtain rfl := (ray_turned hn i j).2.1 hzpos
        simp only [F, J.germ_pt h.pt_injective, J.germ_of_mem hnp hzΓ, zero_add]
        rw [hi, quarterValue_ray _ _ hn]
      · obtain ⟨-, hin, hout⟩ := hz hzΓ
        simp only [F, J.germ_pt h.pt_injective]
        have hg := J.germ_arc h hmem hzΓ
        obtain ⟨e1, e2⟩ := hJ.corner_sub (p, j)
        by_cases hh : (0 < (side y z).im ↔ IsUpperStrip strip side (p, j))
        · rw [quarterValue_of_mem _ _ (hin hh), hg.1 hh]
          linarith
        · rw [quarterValue_of_mem _ _ (hout hh), hg.2 hh]
          linarith
  · obtain ⟨hxs, -, -⟩ := h.side_centre x ⟨hx, hp⟩
    filter_upwards [(side x).open_source.eventually_mem hxs,
      eventually_nhdsWithin_iff.1 (J.eventually_sideValue h hJ ⟨hx, hp⟩)] with y hys hy
    by_cases hyΓ : y ∈ curvePoints K
    · obtain ⟨hyp, hval⟩ := hy hyΓ
      refine ⟨0, ?_⟩
      filter_upwards [h.side_coherent x ⟨hx, hp⟩ y ⟨hys, hyΓ⟩] with z hz
      by_cases hzΓ : z ∈ curvePoints K
      · simp only [F, J.germ_of_mem hp hzΓ, J.germ_of_mem hyp hzΓ, add_zero]
      · simp only [F, J.germ_of_side ⟨hx, hp⟩ hzΓ, J.germ_of_side ⟨hyΓ, hyp⟩ hzΓ, hval,
          propext hz, add_zero]
    · refine ⟨J.germ K edge pt c strip side x y, ?_⟩
      have hne : (side x y).im ≠ 0 := fun e => hyΓ ((h.side_axis x ⟨hx, hp⟩ y hys).2.2 e)
      have hsign : ∀ᶠ z in 𝓝 y, (0 < (side x z).im ↔ 0 < (side x y).im) := by
        have hc := Complex.continuous_im.continuousAt.comp ((side x).continuousAt hys)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hc.eventually (eventually_lt_nhds hlt)).mono fun z hz =>
            iff_of_false hz.not_gt hlt.not_gt
        · exact (hc.eventually (eventually_gt_nhds hgt)).mono fun z hz => iff_of_true hz hgt
      filter_upwards [hsign, hΓ.isOpen_compl.mem_nhds hyΓ] with z hz hzΓ
      simp only [F, J.germ_of_side ⟨hx, hp⟩ hzΓ, J.germ_of_side ⟨hx, hp⟩ hyΓ,
        J.germ_of_notMem h hyΓ, propext hz, zero_add]

/-- **A symmetric choice on the arcs of a curve makes a potential on it.** -/
theorem killed_range {k : κ} (M : Fin m → ℚ)
    (W : Fin m × ZMod 4 → ℚ)
    (hW : ∀ d, own d = k → W (edge d) = W d ∧ M d.1 - J.ray d = W d) :
    FloerAnalysis.Killed (J.cocycle K edge pt c strip side) (range (K k)) := by
  classical
  set u : S → ℚ := fun y =>
    if hy : ∃ p, pt p = y then M hy.choose
    else if hy' : ∃ d, y ∈ arcSet strip d then W hy'.choose else 0
  have hown : ∀ {d y}, y ∈ arcSet strip d → y ∈ range (K k) → own d = k := fun {d y} hd hy =>
    by_contra fun hne => (h.arcSet_subset d hd).2
      (h.inter_subset _ _ hne ⟨(h.arcSet_subset d hd).1, hy⟩)
  have hupt : ∀ p, u (pt p) = M p := fun p => by
    have hex : ∃ q, pt q = pt p := ⟨p, rfl⟩
    simp only [u, dif_pos hex, h.pt_injective hex.choose_spec]
  have huarc : ∀ {d y}, y ∈ arcSet strip d → y ∈ range (K k) → u y = W d := fun {d y} hd hy => by
    have hp : ¬∃ p, pt p = y := (h.arcSet_subset d hd).2
    have hex : ∃ e, y ∈ arcSet strip e := ⟨d, hd⟩
    simp only [u, dif_neg hp, dif_pos hex]
    rcases h.eq_or_eq_edge hd hex.choose_spec with e | e
    · rw [e]
    · rw [e, (hW d (hown hd hy)).1]
  refine ⟨fun y => .ofAdd (u y), fun x hx => ?_⟩
  suffices hkey : ∀ᶠ y in 𝓝[range (K k)] x, u x = J.germ K edge pt c strip side x y + u y from
    hkey.mono fun y hy => by
      show Multiplicative.ofAdd (u x) = _
      rw [hy, ofAdd_add]
      rfl
  have hxΓ : x ∈ curvePoints K := mem_iUnion.2 ⟨k, hx⟩
  by_cases hp : x ∈ range pt
  · obtain ⟨p, rfl⟩ := hp
    have hρ := fun j : ZMod 4 => mem_nhdsGT_iff_exists_Ioo_subset.1 (h.eventually_ray (p, j))
    choose ρ hρ hsub using hρ
    filter_upwards [nhdsWithin_le_nhds (h.eventually_cases p (lt_min (lt_min (hρ 0) (hρ 1))
      (lt_min (hρ 2) (hρ 3)))), self_mem_nhdsWithin] with y ⟨_, hy⟩ hyk
    rcases hy with rfl | ⟨hyΓ, -⟩ | ⟨j, r, hr, -, hcy, hys⟩
    · rw [J.germ_self h, zero_add]
    · exact absurd (mem_iUnion.2 ⟨k, hyk⟩) hyΓ
    · obtain ⟨-, hmem, -⟩ := hsub j ⟨hr.1, hr.2.trans_le (by
        rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;> simp)⟩
      rw [← hys] at hmem
      rw [hupt, huarc hmem hyk, J.germ_pt h.pt_injective, hcy, quarterValue_ray _ _ hr.1]
      linarith [(hW _ (hown hmem hyk)).2]
  · by_cases hex : ∃ d, x ∈ arcSet strip d
    · obtain ⟨d, hd⟩ := hex
      filter_upwards [nhdsWithin_le_nhds (h.eventually_arcSet hd), self_mem_nhdsWithin]
        with y hy hyk
      have hyΓ : y ∈ curvePoints K := mem_iUnion.2 ⟨k, hyk⟩
      rw [huarc hd hx, huarc (hy hyΓ) hyk, J.germ_of_mem hp hyΓ, zero_add]
    · have hnone : ∀ d, own d ≠ k := fun d e => by
        subst e
        exact hex ((h.exists_arcSet d hx hp).imp fun _ => And.right)
      have hz : ∀ y ∈ range (K k), u y = 0 := fun y hy => by
        have hyp : ¬∃ p, pt p = y := fun ⟨p, e⟩ =>
          (h.exists_own p k (e.symm ▸ hy)).elim fun j hj => hnone (p, j) hj
        have hya : ¬∃ d, y ∈ arcSet strip d := fun ⟨d, hd⟩ => hnone d (hown hd hy)
        simp only [u, dif_neg hyp, dif_neg hya]
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [hz x hx, hz y hy, J.germ_of_mem hp (mem_iUnion.2 ⟨k, hy⟩), zero_add]

end Jump

end FloerTheory.BorderedUniqueness

end
