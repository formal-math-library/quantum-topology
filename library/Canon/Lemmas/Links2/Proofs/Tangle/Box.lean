/-
The tangles of the proofs, in a slab, drawn in a box.
-/
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.Points
import Canon.Tangle.Diagram

/-!
# Tangles in a slab and tangles in a box

A tangle of the proofs lies in the slab `ℝ² × [0, 1]`, and officially a tangle lies in a box.  As a
tangle is compact, it lies in a box of the slab, which becomes an official one by a translation and
a change of the depth.

## Main definitions and results

* `Published2.Links.TangleBox.Fits T s w b`: the tangle lies in the box with left side at `-s`,
  width `w` and depth `2 b`.
* `Published2.Links.TangleBox.exists_fits`: every tangle lies in all large boxes.
* `Published2.Links.TangleBox.box`: the official tangle.
* `Published2.Links.TangleBox.hasGenericProjection_box`: the tangle of the proofs is generic exactly
  when the official one is.
-/

open Canon Set
open scoped ContDiff

noncomputable section

namespace Published2.Links.TangleBox

variable {n m : ℕ}

/-- The change of coordinates from the slab to a box: a translation by `s` to the right, while the
depth is divided by `b`. -/
def toBox (s b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ :=
  (p 0 + s, p 1 / b, p 2)

theorem toBox_injective {s b : ℝ} (hb : 0 < b) : Function.Injective (toBox s b) := by
  intro p q h
  simp only [toBox, Prod.mk.injEq, add_left_inj, div_left_inj' hb.ne'] at h
  ext i
  fin_cases i
  exacts [h.1, h.2.1, h.2.2]

/-- The velocity of a curve in the coordinates of the box. -/
theorem hasDerivAt_toBox {s b : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun t => toBox s b (γ t)) (v 0, v 1 / b, v 2) t := by
  have hi (i : Fin 3) : HasDerivAt (fun t => γ t i) (v i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h
  exact ((hi 0).add_const s).prodMk (((hi 1).div_const b).prodMk (hi 2))

/-- The tangle lies in the box of width `w` and depth `2 b` whose left side is at `-s`. -/
structure Fits (T : Tangle n m) (s w b : ℝ) : Prop where
  width_pos : 0 < w
  depth_pos : 0 < b
  mem_Ioo : ∀ p ∈ T.image, p 0 + s ∈ Ioo 0 w
  abs_lt : ∀ p ∈ T.image, |p 1| < b

/-- Every tangle lies in all sufficiently large boxes. -/
theorem exists_fits (T : Tangle n m) : ∃ R₀, ∀ R > R₀, Fits T R (2 * R) R := by
  obtain ⟨R₀, hR₀⟩ := T.isCompact_image.isBounded.exists_norm_le
  refine ⟨max R₀ 0, fun R hR => ?_⟩
  have h₀ : 0 < R := (le_max_right _ _).trans_lt hR
  have hp {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ T.image) (i : Fin 3) : |p i| < R :=
    ((PiLp.norm_apply_le p i).trans (hR₀ p hp)).trans_lt ((le_max_left _ _).trans_lt hR)
  refine ⟨by linarith, h₀, fun p h => ?_, fun p h => hp h 1⟩
  have := abs_lt.1 (hp h 0)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

variable {T : Tangle n m} {s w b : ℝ}

theorem curve_mem_image (c : T.Component) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    T.curve c t ∈ T.image := by
  rw [Tangle.image_eq_iUnion_Icc]
  exact mem_iUnion.2 ⟨c, t, ht, rfl⟩

theorem circle_fract (i : Fin T.numCircles) (t : ℝ) : T.circle i (Int.fract t) = T.circle i t := by
  have := T.curve_add_period (c := .inr i) (k := -⌊t⌋) trivial t
  rwa [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor] at this

theorem circle_mem_image (i : Fin T.numCircles) (t : ℝ) : T.circle i t ∈ T.image := by
  rw [← circle_fract]
  exact curve_mem_image (.inr i) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

theorem contDiff_toBox (c : T.Component) : ContDiff ℝ ∞ fun t => toBox s b (T.curve c t) := by
  have h (i : Fin 3) : ContDiff ℝ ∞ fun t => T.curve c t i :=
    contDiff_euclidean.1 (T.contDiff_curve c) i
  exact ((h 0).add contDiff_const).prodMk (((h 1).div_const b).prodMk (h 2))

theorem deriv_toBox (c : T.Component) (t : ℝ) : deriv (fun t => toBox s b (T.curve c t)) t =
    (deriv (T.curve c) t 0, deriv (T.curve c) t 1 / b, deriv (T.curve c) t 2) :=
  (hasDerivAt_toBox ((T.contDiff_curve c).differentiable (by simp) t).hasDerivAt).deriv

theorem deriv_toBox_ne_zero (hb : 0 < b) {c : T.Component} {t : ℝ} (h : deriv (T.curve c) t ≠ 0) :
    deriv (fun t => toBox s b (T.curve c t)) t ≠ 0 := by
  rw [deriv_toBox]
  contrapose! h
  simp only [Prod.mk_eq_zero, div_eq_zero_iff, hb.ne', or_false] at h
  ext i
  fin_cases i
  exacts [h.1, h.2.1, h.2.2]

theorem toBox_mem_openBox (h : Fits T s w b) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ T.image)
    (hz : p 2 ∈ Ioo (0 : ℝ) 1) : toBox s b p ∈ TangleB.openBox w 1 := by
  have hb := abs_lt.1 (h.abs_lt p hp)
  refine ⟨(h.mem_Ioo p hp).1, (h.mem_Ioo p hp).2, ?_, ?_, hz.1, hz.2⟩
  · exact (lt_div_iff₀ h.depth_pos).2 (by linarith [hb.1])
  · exact (div_lt_one h.depth_pos).2 hb.2

theorem toBox_mem_endLines (h : Fits T s w b) (i : Fin T.numArcs) (e : Fin 2) :
    toBox s b (T.arc i ((e : ℕ) : ℝ)) ∈ TangleB.endLines w 1 := by
  have hp : T.arc i ((e : ℕ) : ℝ) ∈ T.image := curve_mem_image (.inl i) (by fin_cases e <;> simp)
  refine ⟨(h.mem_Ioo _ hp).1, (h.mem_Ioo _ hp).2, ?_⟩
  rw [toBox, T.arc_endpoint]
  rcases T.endpoint (i, e) with j | j <;> simp [tangleBoundaryPoint]

/-- A tangle of the proofs in the coordinates of a box, as an official tangle. -/
def box (T : Tangle n m) {s w b : ℝ} (h : Fits T s w b) : TangleB T.numArcs T.numCircles where
  width := w
  height := 1
  width_pos := h.width_pos
  height_pos := one_pos
  arc i t := toBox s b (T.arc i t)
  circle i t := toBox s b (T.circle i t)
  arc_contDiff i := contDiff_toBox (.inl i)
  circle_contDiff i := contDiff_toBox (.inr i)
  circle_periodic i t := congrArg (toBox s b) (T.periodic_circle i t)
  arc_deriv_ne_zero i t ht :=
    deriv_toBox_ne_zero h.depth_pos (c := .inl i) (T.deriv_arc_ne_zero i t ht)
  circle_deriv_ne_zero i t :=
    deriv_toBox_ne_zero h.depth_pos (c := .inr i) (T.deriv_circle_ne_zero i t)
  arc_injective i i' t ht t' ht' e := by
    have := T.injOn (x₁ := (.inl i, t)) (x₂ := (.inl i', t')) ht ht' (toBox_injective h.depth_pos e)
    simpa using this
  circle_injective i i' t ht t' ht' e := by
    have := T.injOn (x₁ := (.inr i, t)) (x₂ := (.inr i', t')) ht ht' (toBox_injective h.depth_pos e)
    simpa using this
  arc_ne_circle i j t ht t' e := by
    have := T.injOn (x₁ := (.inl i, t)) (x₂ := (.inr j, Int.fract t')) ht
      ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩
      ((toBox_injective h.depth_pos e).trans (circle_fract j t').symm)
    simp at this
  arc_mem_openBox i t ht := toBox_mem_openBox h (curve_mem_image (.inl i) (Ioo_subset_Icc_self ht))
    (T.arc_mem_slab i t ht)
  circle_mem_openBox i t := toBox_mem_openBox h (circle_mem_image i t) (T.circle_mem_slab i t)
  arc_zero_mem i := by simpa using toBox_mem_endLines h i 0
  arc_one_mem i := by simpa using toBox_mem_endLines h i 1

/-- The official tangle covers the same points. -/
theorem carrier_box (h : Fits T s w b) : (box T h).carrier = toBox s b '' T.image := by
  rw [Tangle.image_eq_iUnion_Icc, image_iUnion]
  ext p
  constructor
  · rintro (hp | hp)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact mem_iUnion.2 ⟨.inl i, _, ⟨t, ht, rfl⟩, rfl⟩
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
      exact mem_iUnion.2 ⟨.inr i, _, ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        rfl⟩, congrArg (toBox s b) (circle_fract i t)⟩
  · intro hp
    obtain ⟨i | i, _, ⟨t, ht, rfl⟩, rfl⟩ := mem_iUnion.1 hp
    · exact Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
    · exact Or.inr (mem_iUnion.2 ⟨i, t, rfl⟩)

/-- The points of the official tangle with their velocities. -/
theorem mem_jets_box (h : Fits T s w b) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ (box T h).jets ↔ ∃ c, ∃ t ∈ T.domain c,
      j = (toBox s b (T.curve c t), deriv (fun t => toBox s b (T.curve c t)) t) := by
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨i, t, rfl⟩)
    · exact ⟨.inl i, t, ht, rfl⟩
    · refine ⟨.inr i, Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, Prod.ext
        (congrArg (toBox s b) (circle_fract i t).symm) ?_⟩
      have e : (fun u => toBox s b (T.circle i u)) =
          fun u => toBox s b (T.circle i (u + ((-⌊t⌋ : ℤ) : ℝ))) := funext fun u =>
        congrArg (toBox s b) (T.curve_add_period (c := .inr i) (k := -⌊t⌋) trivial u).symm
      change deriv (fun u => toBox s b (T.circle i u)) t = _
      rw [e, deriv_comp_add_const (fun u => toBox s b (T.circle i u)), Int.cast_neg,
        ← sub_eq_add_neg, Int.self_sub_floor]
      rfl
  · rintro ⟨i | i, t, ht, rfl⟩
    · exact Or.inl ⟨i, t, ht, rfl⟩
    · exact Or.inr ⟨i, t, rfl⟩

theorem proj_toBox_eq_iff {p q : EuclideanSpace ℝ (Fin 3)} :
    TangleB.proj (toBox s b p) = TangleB.proj (toBox s b q) ↔ (p 0, p 2) = (q 0, q 2) := by
  simp [TangleB.proj, toBox]

/-- The projected velocities are the same. -/
theorem proj_deriv_toBox (c : T.Component) (t : ℝ) :
    TangleB.proj (deriv (fun t => toBox s b (T.curve c t)) t) = deriv (T.shadow c) t := by
  rw [deriv_toBox, Tangle.deriv_shadow_eq]
  rfl

/-- A tangle of the proofs is generic exactly when its official form has a generic projection. -/
theorem hasGenericProjection_box (h : Fits T s w b) :
    (box T h).HasGenericProjection ↔ T.IsGeneric := by
  have hinj {p q : T.Component × ℝ} (hp : p.2 ∈ T.domain p.1) (hq : q.2 ∈ T.domain q.1) :
      toBox s b (T.curve p.1 p.2) = toBox s b (T.curve q.1 q.2) ↔ p = q :=
    ⟨fun e => T.injOn hp hq (toBox_injective h.depth_pos e), fun e => by rw [e]⟩
  have hmem {p : T.Component × ℝ} (hp : p.2 ∈ T.domain p.1) :
      toBox s b (T.curve p.1 p.2) ∈ (box T h).carrier := by
    rw [carrier_box]
    exact mem_image_of_mem _ (mem_iUnion.2 ⟨p.1, p.2, hp, rfl⟩)
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun c t ht => ?_, fun p q r hp hq hr hpq hpr => ?_, fun p q hp hq hpq hm => ?_⟩
    · rw [← proj_deriv_toBox]
      exact h₁ _ ((mem_jets_box h).2 ⟨c, t, ht, rfl⟩)
    · have := h₃ _ (hmem hp) _ (hmem hq) _ (hmem hr) (proj_toBox_eq_iff.2 hpq)
        (proj_toBox_eq_iff.2 (hpq.symm.trans hpr))
      rw [hinj hp hq, hinj hq hr, hinj hp hr] at this
      tauto
    · have := h₂ _ ((mem_jets_box h).2 ⟨p.1, p.2, hp, rfl⟩) _ ((mem_jets_box h).2
        ⟨q.1, q.2, hq, rfl⟩) (fun e => hpq ((hinj hp hq).1 e)) (proj_toBox_eq_iff.2 hm)
      rwa [proj_deriv_toBox, proj_deriv_toBox] at this
  · rintro ⟨h₁, h₃, h₂⟩
    refine ⟨fun j hj => ?_, fun j hj j' hj' hne hm => ?_, fun p hp q hq r hr hpq hqr => ?_⟩
    · obtain ⟨c, t, ht, rfl⟩ := (mem_jets_box h).1 hj
      rw [proj_deriv_toBox]
      exact h₁ c t ht
    · obtain ⟨c, t, ht, rfl⟩ := (mem_jets_box h).1 hj
      obtain ⟨c', t', ht', rfl⟩ := (mem_jets_box h).1 hj'
      rw [proj_deriv_toBox, proj_deriv_toBox]
      exact h₂ (c, t) (c', t') ht ht' (fun e => hne (by rw [← (hinj ht ht').2 e]))
        (proj_toBox_eq_iff.1 hm)
    · rw [carrier_box] at hp hq hr
      obtain ⟨_, hp, rfl⟩ := hp
      obtain ⟨_, hq, rfl⟩ := hq
      obtain ⟨_, hr, rfl⟩ := hr
      obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨c', t', ht', rfl⟩ := mem_iUnion.1 hq
      obtain ⟨c'', t'', ht'', rfl⟩ := mem_iUnion.1 hr
      have := h₃ (c, t) (c', t') (c'', t'') ht ht' ht'' (proj_toBox_eq_iff.1 hpq)
        ((proj_toBox_eq_iff.1 hpq).trans (proj_toBox_eq_iff.1 hqr))
      rw [← hinj ht ht', ← hinj ht ht'', ← hinj ht' ht''] at this
      tauto

end Published2.Links.TangleBox
