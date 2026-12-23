/-
The time on the part between two links of a cube.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ClockCube

/-!
# The time between two links

Let the links of a cube be the walls of one clock.  For given times of the changes between two links
the part between their walls has a metric and a time.  The time is that of the clock, near the walls
it is the place, and on the ends of the part it is the time of the ends.

## Main definition

* `FurtherProofs.Orbifold.passageTime t g f q r v u l`: the time between the links `v` and `u`.

## Main results

* `FurtherProofs.Orbifold.IsClockCube.contMDiff_passageTime`: it depends smoothly on the times of
  the changes and on the point.
* `FurtherProofs.Orbifold.IsClockCube.passageTime_inl`,
  `FurtherProofs.Orbifold.IsClockCube.passageTime_inr`: it is the time of the ends.
-/

open scoped ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace SingularCube
open InstantonKnot (Slab)

section endDelay

variable {r : ℝ} (hr : 0 ≤ r)

/-- How much later the time of an end is than the place `a`, near infinity. -/
private def endDelay (r a : ℝ) : ℝ :=
  open Classical in if a ≤ r + 1 then 0 else (endPlace r).symm a - (a + (r + 3))

private theorem endDelay_of_le {r a : ℝ} (h : a ≤ r + 1) : endDelay r a = 0 := if_pos h

include hr

private theorem endDelay_endPlace {s : ℝ} (hs : 0 < s) :
    endDelay r (endPlace r s) = s - (endPlace r s + (r + 3)) := by
  rw [endDelay, (endPlace r).left_inv ((endPlace_source hr).superset (by
    linarith : (-1 : ℝ) < s)), ite_eq_right_iff]
  intro h1
  rcases le_or_gt s (2 * r + 4) with h2 | h2
  · rw [endPlace_of_le hr h2]
    ring
  · have h3 := strictMonoOn_endPlace hr (show (-1 : ℝ) < 2 * r + 4 by linarith)
      (show -1 < s by linarith) h2
    rw [endPlace_of_le hr le_rfl] at h3
    linarith

private theorem strictMonoOn_add_endDelay :
    StrictMonoOn (fun a => a + endDelay r a) (Ioo (-(r + 3)) (r + 3)) := by
  intro a ha b hb hab
  obtain ⟨s, hs, rfl⟩ := exists_endPlace_eq hr ha.1 ha.2
  obtain ⟨s', hs', rfl⟩ := exists_endPlace_eq hr hb.1 hb.2
  have h1 := ((strictMonoOn_endPlace hr).lt_iff_lt (show -1 < s by linarith)
    (show -1 < s' by linarith)).1 hab
  simp only [endDelay_endPlace hr hs, endDelay_endPlace hr hs']
  linarith

private theorem contDiffOn_endDelay : ContDiffOn ℝ ∞ (endDelay r) (Iio (r + 3)) := by
  intro a ha
  refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_or_ge a (r + 1) with h1 | h1
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h1] with b hb using endDelay_of_le (le_of_lt hb)
  · have h2 : ContDiffAt ℝ ∞ (fun a => (endPlace r).symm a - (a + (r + 3))) a :=
      ((contDiffOn_endPlace_symm hr).contDiffAt ((endPlace r).open_target.mem_nhds
        ((endPlace_target hr).superset ⟨by linarith, ha⟩))).sub (by fun_prop)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show -(r + 3) < a by linarith) ha] with b hb
    obtain ⟨s, hs, rfl⟩ := exists_endPlace_eq hr hb.1 hb.2
    rw [endDelay_endPlace hr hs, (endPlace r).left_inv ((endPlace_source hr).superset (by
      linarith : (-1 : ℝ) < s))]

end endDelay

variable {n m : ℕ} {M : Type}

/-- The time between the links `v` and `u` in the metrics of their walls. -/
def wallTime (t : M → ℝ) (g : ℝ × ℝ → ℝ) (q : (Fin n → Fin (m + 1)) → M → ℝ) (r : ℝ)
    (v u : Fin n → Fin (m + 1)) (x : M) : ℝ :=
  t x + (g (t x, q v x) - (2 * (r + 4) + 5 / 4)) + g (t x, q u x)

/-- **The time on the part between the walls** of the links `v` and `u`, for given times of the
changes.  On the ends it is the time of the ends. -/
def passageTime (t : M → ℝ) (g : ℝ × ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ)
    (q : (Fin n → Fin (m + 1)) → M → ℝ) (r : ℝ) (v u : Fin n → Fin (m + 1))
    (l : Times (changes v u)) (x : M) : ℝ :=
  wallTime t g q r v u x + (cubeClock t f q v u l x - t x) - endDelay r (-q v x) +
    endDelay r (q u x)

variable {t : M → ℝ} {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {q : (Fin n → Fin (m + 1)) → M → ℝ}
  {r : ℝ}

/-- Off the ends the time is that of the walls and of the clock. -/
theorem passageTime_eq {v u : Fin n → Fin (m + 1)} {l : Times (changes v u)} {x : M}
    (hv : -(r + 1) ≤ q v x) (hu : q u x ≤ r + 1) : passageTime t g f q r v u l x =
      wallTime t g q r v u x + (cubeClock t f q v u l x - t x) := by
  rw [passageTime, endDelay_of_le (by linarith), endDelay_of_le hu, sub_zero, add_zero]

/-- The time depends on the old time and on the places. -/
theorem passageTime_congr {v u : Fin n → Fin (m + 1)} (huv : u ≤ v) (l : Times (changes v u))
    {x y : M} (ht : t x = t y) (hq : ∀ w, u ≤ w → w ≤ v → q w x = q w y) :
    passageTime t g f q r v u l x = passageTime t g f q r v u l y := by
  rw [passageTime, passageTime, wallTime, wallTime, cubeClock, cubeClock, ht, hq v huv le_rfl,
    hq u le_rfl huv, Finset.sum_congr rfl fun w hw => by
      rw [hq w (Finset.mem_Ioo.1 hw).1.le (Finset.mem_Ioo.1 hw).2.le]]

variable [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T}
  {S : (Fin n → Fin (m + 1)) → FloerSlice} {B : Set (Fin n → Fin (m + 1))}
  {K : ∀ v : B, Wall F (S v).datum r} {v u : B} {L : Slab r} {l : Times (changes v.1 u.1)} {x : M}

namespace IsClockCube

variable (h : IsClockCube t g q K)
include h

theorem isSmoothFunction_wallTime :
    IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) (wallTime t g q r v u) := by
  have h1 (w : B) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun y : Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) M => g (t (proj y), q w (proj y)) :=
    h.isWallClock.contDiff.contMDiff.comp
      (h.isSmoothFunction.prodMk_space (h.isSmoothFunction_place w.2))
  exact (ContMDiff.add h.isSmoothFunction ((h1 v).sub contMDiff_const)).add (h1 u)

/-- At a wall the later links are far away, -/
theorem lt_of_mem_core (hr : 0 ≤ r) {w w' : B} (hw : w' < w) (hx : x ∈ (K w).core) :
    q w' x < -(r + 4 + 1 / 20) := by
  have h1 := (h.areApart hw).place_le_of_mem_core hx
  have h2 := disjoint_left.1 (h.areApart hw).disjoint_core hx
  rw [h.core_eq, mem_ofPred_eq, not_le] at h2
  rw [h.place_eq, one_mul] at h1
  rw [abs_of_nonpos (by linarith)] at h2
  linarith

/-- and the earlier ones, too. -/
theorem lt_of_mem_core_left (hr : 0 ≤ r) {w w' : B} (hw : w' < w) (hx : x ∈ (K w').core) :
    r + 4 + 1 / 20 < q w x := by
  have h1 := (h.areApart hw).le_place_of_mem_core hx
  have h2 := disjoint_right.1 (h.areApart hw).disjoint_core hx
  rw [h.core_eq, mem_ofPred_eq, not_le] at h2
  rw [h.place_eq, one_mul] at h1
  rw [abs_of_nonneg (by linarith)] at h2
  linarith

/-- Between the walls the time is that of the clock. -/
theorem passageTime_eq_cubeClock (hr : 0 ≤ r) (hv : r + 4 + 1 / 20 ≤ q v x)
    (hu : q u x ≤ -(r + 4 + 1 / 20)) :
    passageTime t g f q r v u l x = cubeClock t f q v u l x := by
  rw [passageTime_eq (by linarith) (by linarith), wallTime, h.isWallClock.eq_length hv,
    h.isWallClock.eq_zero hu]
  ring

variable (hr : 0 ≤ r) (hf : L.IsNeckClock g f) (huv : u < v)
include hr hf huv

private theorem passageTime_left (hx : |q v x| ≤ r + 4) :
    passageTime t g f q r v u l x = q v x - (r + 33 / 8) - endDelay r (-q v x) := by
  have h1 : x ∈ (K v).core := by
    rw [h.core_eq]
    exact hx.trans (by linarith)
  have h2 := h.lt_of_mem_core hr huv h1
  have h3 : cubeClock t f q v u l x = t x := by
    refine (congrArg (t x + ·) (Finset.sum_eq_zero fun w hw => ?_)).trans (add_zero _)
    exact hf.eq_zero (h.lt_of_mem_core hr (w' := ⟨w, h.mem_of_mem_Ioo hw⟩)
      (Finset.mem_Ioo.1 hw).2 h1).le
  rw [passageTime, wallTime, h3, h.isWallClock.eq_zero h2.le, endDelay_of_le (a := q u x) (by
    linarith)]
  linarith [h.isWallClock.add_eq (s := t x) hx]

private theorem passageTime_right (hx : |q u x| ≤ r + 4) :
    passageTime t g f q r v u l x = q u x + (r + 41 / 8) +
      ∑ w ∈ Finset.Ioo u.1 v.1, cutLength (changes v.1 w) (changes w u.1) l.1 +
        endDelay r (q u x) := by
  have h1 : x ∈ (K u).core := by
    rw [h.core_eq]
    exact hx.trans (by linarith)
  have h2 := h.lt_of_mem_core_left hr huv h1
  have h3 : cubeClock t f q v u l x =
      t x + ∑ w ∈ Finset.Ioo u.1 v.1, cutLength (changes v.1 w) (changes w u.1) l.1 := by
    refine congrArg (t x + ·) (Finset.sum_congr rfl fun w hw => ?_)
    exact hf.eq_length (h.lt_of_mem_core_left hr (w := ⟨w, h.mem_of_mem_Ioo hw⟩)
      (Finset.mem_Ioo.1 hw).1 h1).le
  rw [passageTime, wallTime, h3, h.isWallClock.eq_length h2.le, endDelay_of_le (a := -q v x) (by
    linarith)]
  linarith [h.isWallClock.add_eq (s := t x) hx]

/-- Near the first wall the time depends on the place alone, -/
theorem exists_passageTime_eq_left : ∃ φ : ℝ → ℝ, ∀ x, |q v x| ≤ r + 4 →
    passageTime t g f q r v u l x = φ (q v x) :=
  ⟨fun a => a - (r + 33 / 8) - endDelay r (-a), fun _ hx => h.passageTime_left hr hf huv hx⟩

/-- and near the last one, too. -/
theorem exists_passageTime_eq_right : ∃ φ : ℝ → ℝ, ∀ x, |q u x| ≤ r + 4 →
    passageTime t g f q r v u l x = φ (q u x) :=
  ⟨fun a => a + (r + 41 / 8) + ∑ w ∈ Finset.Ioo u.1 v.1,
    cutLength (changes v.1 w) (changes w u.1) l.1 + endDelay r a,
    fun _ hx => h.passageTime_right hr hf huv hx⟩

/-- **Near the first wall** the time is the place, up to a constant, -/
theorem passageTime_eq_left (hx : q v x ∈ Icc (-(r + 1)) (r + 4)) :
    passageTime t g f q r v u l x = q v x - (r + 33 / 8) := by
  rw [h.passageTime_left hr hf huv (abs_le.2 ⟨by linarith [hx.1], hx.2⟩),
    endDelay_of_le (by linarith [hx.1]), sub_zero]

/-- and near the last one, too. -/
theorem passageTime_eq_right (hx : q u x ∈ Icc (-(r + 4)) (r + 1)) :
    passageTime t g f q r v u l x = q u x + (r + 41 / 8) +
      ∑ w ∈ Finset.Ioo u.1 v.1, cutLength (changes v.1 w) (changes w u.1) l.1 := by
  rw [h.passageTime_right hr hf huv (abs_le.2 ⟨hx.1, by linarith [hx.2]⟩), endDelay_of_le hx.2,
    add_zero]

/-- Near the first wall the time grows with the place, -/
theorem passageTime_lt_left {y : M} (hx : -(r + 3) < q v x) (hxy : q v x < q v y)
    (hy : q v y < r + 3) : passageTime t g f q r v u l x < passageTime t g f q r v u l y := by
  rw [h.passageTime_left hr hf huv (abs_le.2 ⟨by linarith, by linarith⟩),
    h.passageTime_left hr hf huv (abs_le.2 ⟨by linarith, by linarith⟩)]
  have h1 := strictMonoOn_add_endDelay hr (show -q v y ∈ Ioo _ _ from ⟨by linarith, by linarith⟩)
    (show -q v x ∈ Ioo _ _ from ⟨by linarith, by linarith⟩) (by linarith)
  simp only at h1
  linarith

/-- and near the last one, too. -/
theorem passageTime_lt_right {y : M} (hx : -(r + 3) < q u x) (hxy : q u x < q u y)
    (hy : q u y < r + 3) : passageTime t g f q r v u l x < passageTime t g f q r v u l y := by
  rw [h.passageTime_right hr hf huv (abs_le.2 ⟨by linarith, by linarith⟩),
    h.passageTime_right hr hf huv (abs_le.2 ⟨by linarith, by linarith⟩)]
  have h1 := strictMonoOn_add_endDelay hr (show q u x ∈ Ioo _ _ from ⟨by linarith, by linarith⟩)
    (show q u y ∈ Ioo _ _ from ⟨by linarith, by linarith⟩) (by linarith)
  simp only at h1
  linarith

end IsClockCube

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] (h : IsClockCube t g q K)
  (p : Passage (K v) (K u))
include h

namespace IsClockCube

/-- The places of the points between both walls. -/
theorem mem_part_iff : x ∈ p.part ↔ -q v x < r + 3 ∧ q u x < r + 3 := by
  refine p.isPiece.mem_iff.trans ⟨fun hx => ?_, fun hx => Sum.rec (fun _ => ?_) fun _ => ?_⟩
  · have h1 : -1 * (K v).place x < r + 3 := hx (.inl ())
    have h2 : 1 * (K u).place x < r + 3 := hx (.inr ())
    rw [h.place_eq] at h1 h2
    constructor <;> linarith
  · show -1 * (K v).place x < r + 3
    rw [h.place_eq]
    linarith [hx.1]
  · show 1 * (K u).place x < r + 3
    rw [h.place_eq]
    linarith [hx.2]

variable (hr : 0 ≤ r) (hf : L.IsNeckClock g f)
include hr hf

/-- **The time is a smooth function** of the times of the changes and of the point. -/
theorem contMDiff_passageTime :
    ContMDiff (𝓘(ℝ, Times (changes v.1 u.1)).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ) ∞
      fun z : Times (changes v.1 u.1) × Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) p.part =>
        passageTime t g f q r v u z.1 (proj z.2 : p.part) := by
  have h0 {θ : M → ℝ} (hθ : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) θ) :
      ContMDiff (𝓘(ℝ, Times (changes v.1 u.1)).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ) ∞
        fun z : Times (changes v.1 u.1) × Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) p.part =>
          θ (proj z.2 : p.part) :=
    (show ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ (θ ∘ proj) from hθ).comp
      ((contMDiff_subtype_val (U := coverOver (𝓘(ℝ, ℝ).prod (𝓡 3)) p.part)).comp contMDiff_snd)
  have h2 := (h.contMDiff_cubeClock hf (v := v) (u := u)).comp (contMDiff_fst.prodMk
    ((contMDiff_subtype_val (U := coverOver (𝓘(ℝ, ℝ).prod (𝓡 3)) p.part)).comp contMDiff_snd))
  have h3 {θ : M → ℝ} (hθ : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) θ)
      (hθr : ∀ x : p.part, θ x < r + 3) :
      ContMDiff (𝓘(ℝ, Times (changes v.1 u.1)).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ) ∞
        fun z : Times (changes v.1 u.1) × Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) p.part =>
          endDelay r (θ (proj z.2 : p.part)) := fun z =>
    ((contDiffOn_endDelay hr).contDiffAt (Iio_mem_nhds (hθr (proj z.2)))).contMDiffAt.comp z
      (h0 hθ z)
  exact ((((h0 h.isSmoothFunction_wallTime).add (h2.sub (h0 h.isSmoothFunction)))).sub
    (h3 (θ := fun x => -q v x) (ContMDiff.neg (h.isSmoothFunction_place v.2))
      fun x => ((h.mem_part_iff p).1 x.2).1)).add
        (h3 (h.isSmoothFunction_place u.2) fun x => ((h.mem_part_iff p).1 x.2).2)

variable (l) in
theorem isSmoothFunction_passageTime :
    IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) fun x : p.part => passageTime t g f q r v u l x :=
  (h.contMDiff_passageTime p hr hf).comp ((contMDiff_const (c := l)).prodMk contMDiff_id)

variable (huv : u < v)
include huv

/-- **The time on the first end** is that of the end. -/
theorem passageTime_inl {z : ℝ × (S v).Space} (hz : z.1 < 0) :
    passageTime t g f q r v u l ((p.ends.endAt (.inl ())).map z) = z.1 - 9 / 8 := by
  have h1 : -q v ((p.ends.endAt (.inl ())).map z) = endPlace r (-z.1) := by
    have h1 : -1 * (K v).place ((p.ends.endAt (.inl ())).map (-1 * -z.1, z.2)) =
      endPlace r (-z.1) := p.isPiece.place_map (.inl ()) hr (neg_pos.2 hz) z.2
    rwa [neg_one_mul, neg_one_mul, neg_neg, h.place_eq] at h1
  have h2 := endPlace_mem hr (show -1 < -z.1 by linarith)
  rw [h.passageTime_left hr hf huv (abs_le.2 (by constructor <;> linarith [h2.1, h2.2])), h1,
    endDelay_endPlace hr (neg_pos.2 hz)]
  linarith

/-- **The time on the last end** is that of the end. -/
theorem passageTime_inr {z : ℝ × (S u).Space} (hz : 0 < z.1) :
    passageTime t g f q r v u l ((p.ends.endAt (.inr ())).map z) = z.1 + 17 / 8 +
      ∑ w ∈ Finset.Ioo u.1 v.1, cutLength (changes v.1 w) (changes w u.1) l.1 := by
  have h1 : q u ((p.ends.endAt (.inr ())).map z) = endPlace r z.1 := by
    have h1 : 1 * (K u).place ((p.ends.endAt (.inr ())).map (1 * z.1, z.2)) = endPlace r z.1 :=
      p.isPiece.place_map (.inr ()) hr hz z.2
    rwa [one_mul, one_mul, h.place_eq] at h1
  have h2 := endPlace_mem hr (show -1 < z.1 by linarith)
  rw [h.passageTime_right hr hf huv (abs_le.2 (by constructor <;> linarith [h2.1, h2.2])), h1,
    endDelay_endPlace hr hz]
  ring

end IsClockCube

end FurtherProofs.Orbifold
