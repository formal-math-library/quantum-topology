/-
Every straight family of bands has a picture.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.OuterLegs
import Canon.Lemmas.FurtherNotions.KirbyValue.Pieces
import Canon.Lemmas.FurtherNotions.KirbyValue.Strands

/-!
# The picture of a straight family of bands

When all 1-handles are upright, the picture of a straight family of bands is a ribbon graph in the
cube.  Its ribbons are the arcs of the cut and the legs of the coupons on the floor and on the
ceiling.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OuterLeg`: the legs that run to the bottom and to the top of the
  cube.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.ArcSystem.pieces`: the curves and squares of the
  picture.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsStraight.exists_isDrawn`: the picture is a ribbon
  graph.
-/

open Set Function Metric Topology TopologicalSpace Skein RibbonGraphB CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The legs that run to the bottom and to the top of the cube: the side, the number of the handle
and its foot. -/
abbrev OuterLeg (s t : ℕ) : Type :=
  {l : Bool × ℕ × Bool // l.2.1 < if l.1 then t else s}

instance (s t : ℕ) : Finite (OuterLeg s t) := by
  refine Finite.of_injective (β := Bool × Fin (s + t + 1) × Bool)
    (fun l => (l.1.1, ⟨l.1.2.1, ?_⟩, l.1.2.2)) ?_
  · have := l.2
    split_ifs at this <;> omega
  · rintro ⟨⟨a, i, d⟩, h⟩ ⟨⟨a', i', d'⟩, h'⟩ e
    simpa using e

/-- The feet of an upright handle are upright. -/
theorem IsUpright.exists_isUprightFoot {φ : AttachingMap} (h : IsUpright φ) (d : Bool) :
    ∃ r, IsUprightFoot φ d r :=
  h.imp fun _ hr => ⟨hr.1, hr.2 d⟩

/-- The standard feet are upright. -/
theorem isUpright_standardFoot (i : ℕ) (z : ℝ) : IsUpright (standardFoot i z) :=
  ⟨1 / 8, by norm_num, fun d => (isUprightFoot_standardFoot i z d).2⟩

namespace OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {ρ : AttachingMap → Bool → ℝ} {n : ℕ}
  {g : Fin n → ℝ × ℝ → V.region.Front}

/-- All feet are upright when those of the 1-handles are. -/
theorem isUpright_of_mem_feet (hup : ∀ φ ∈ V.handles, IsUpright φ) :
    ∀ φ ∈ V.region.feet, IsUpright φ := by
  rintro φ ((⟨i, -, rfl⟩ | h) | ⟨i, -, rfl⟩)
  exacts [isUpright_standardFoot i _, hup φ h, isUpright_standardFoot i _]

variable (V) in
/-- The foot at which an outer leg is attached. -/
def legFoot (l : OuterLeg s t) : V.region.feet × Bool :=
  (⟨standardFoot l.1.2.1 (if l.1.1 then V.height else 0), by
    obtain ⟨⟨a, i, d⟩, h⟩ := l
    cases a
    exacts [Or.inl (Or.inl ⟨i, h, rfl⟩), Or.inr ⟨i, h, rfl⟩]⟩, l.1.2.2)

/-- An outer leg is determined by its foot and its side. -/
theorem eq_of_legFoot_eq {l l' : OuterLeg s t} (h : V.legFoot l = V.legFoot l')
    (h' : l.1.1 = l'.1.1) : l = l' := by
  obtain ⟨⟨a, i, d⟩, hi⟩ := l
  obtain ⟨⟨a', i', d'⟩, hi'⟩ := l'
  obtain rfl : a = a' := h'
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain rfl : d = d' := h2
  have h3 := congrArg (fun φ : V.region.feet => φ.1 d 0 0) h1
  obtain ⟨rfl, -⟩ := eq_of_standardFoot_apply_zero (by simp) (by simp) h3
  rfl

variable (V) in
/-- The coordinates of the cube determine the point of space. -/
theorem injective_toCube : Function.Injective (toCube V.height) :=
  LeftInverse.injective (fromCube_toCube V.height_pos)

/-- The balls of the feet are drawn in the open cube. -/
theorem toCube_mem_openCube_of_mem_feet {φ : AttachingMap} (hφ : φ ∈ V.region.feet) (d : Bool)
    {v : Space} (hv : v ∈ closedBall (0 : Space) 2) : toCube V.height (φ d v) ∈ openCube := by
  have h1 := abs_le.1 (abs_apply_le hv 2)
  rw [toCube_mem_openCube_iff V.height_pos]
  obtain (⟨i, -, rfl⟩ | h) | ⟨i, -, rfl⟩ := hφ
  · rw [standardFoot_apply_two]
    exact ⟨by linarith, by linarith [V.height_pos]⟩
  · have h2 : 0 < φ d v 2 ∧ φ d v 2 < V.height := V.mem_slab φ h d v hv
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  · rw [standardFoot_apply_two]
    exact ⟨by linarith [V.height_pos], by linarith⟩

variable (V ρ) in
/-- The point of an outer leg at the height `z` over or below its foot. -/
def outerPoint (l : OuterLeg s t) (z : ℝ) : Space :=
  raise z ((V.legFoot l).1.1 (V.legFoot l).2 0)

variable (V ρ g) in
/-- The points of the outer legs, as points of the picture. -/
theorem isPicturePoint_outerPoint (l : OuterLeg s t) {z : ℝ}
    (hz : outward l.1.1 * z ∈ Icc (ρ (V.legFoot l).1 (V.legFoot l).2 / 8) 1) :
    V.IsPicturePoint ρ g (V.outerPoint l z) (EuclideanSpace.single 2 1)
      (EuclideanSpace.single 1 (-1)) := by
  obtain ⟨⟨top, i, d⟩, hi⟩ := l
  cases top
  · simp [outward, legFoot] at hz
    exact .floor hi (by linarith [hz.2]) (le_neg.1 hz.1)
  · simp [outward, legFoot] at hz
    exact .ceiling hi hz.1 hz.2

/-- The vectors of a picture at a point of an outer leg. -/
theorem outerLeg_vectors (l : OuterLeg s t) {r : ℝ} (σ a b k : ℝ) :
    (outerLeg V.height l.1.1 l.1.2.1 l.1.2.2 r σ,
      a • deriv (outerLeg V.height l.1.1 l.1.2.1 l.1.2.2 r) σ,
      b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + k • deriv (outerLeg V.height l.1.1 l.1.2.1 l.1.2.2 r) σ) =
    (toCube V.height (V.outerPoint l (legHeight l.1.1 r σ)),
      (a * (1 - r / 8)) • fderiv ℝ (toCube V.height) (V.outerPoint l (legHeight l.1.1 r σ))
        (EuclideanSpace.single 2 1),
      (b * Real.pi) • fderiv ℝ (toCube V.height) (V.outerPoint l (legHeight l.1.1 r σ))
        (EuclideanSpace.single 1 (-1)) + (k * (1 - r / 8)) • fderiv ℝ (toCube V.height)
          (V.outerPoint l (legHeight l.1.1 r σ)) (EuclideanSpace.single 2 1)) := by
  have h1 : V.outerPoint l (legHeight l.1.1 r σ) 1 = 0 := by
    obtain ⟨⟨top, i, d⟩, hi⟩ := l
    cases d <;> simp [outerPoint, legFoot, standardFoot, raise]
  have h2 := Real.pi_ne_zero
  rw [(hasDerivAt_outerLeg _ _ _ _ _ _).deriv, fderiv_toCube, fderiv_toCube, h1]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp
    ring
  · simp [h2]
    ring

namespace ArcSystem

variable (S : V.ArcSystem ρ g) {r r' : S.ι} {y y' : ℝ}

/-- The points of an arc lie between the floor and the ceiling. -/
theorem mem_carrier (hy : y ∈ Icc (S.stop r false) (S.stop r true)) :
    0 < S.curve r y 2 ∧ S.curve r y 2 < V.height :=
  V.mem_region_carrier.1 (S.mem_trace hy).1.1

/-- The arcs do not end at the places of the outer legs. -/
theorem place_ne (hρ : V.IsCut ρ) (b : S.ι × Bool) (l : OuterLeg s t) (x : ℝ) :
    S.place b ≠ some (V.legFoot l, l.1.1, x) := by
  intro h
  obtain ⟨hx, h1, -⟩ := S.place_spec _ _ _ _ h
  have h2 := S.mem_carrier (S.stop_mem b.1 b.2)
  have hr := hρ.mem _ (V.legFoot l).1.2 (V.legFoot l).2
  have h3 := mul_pos (show 0 < ρ (V.legFoot l).1 (V.legFoot l).2 by linarith [hr.1])
    (cos_angle_pos (Ioo_subset_Icc_self hx))
  rw [h1] at h2
  obtain ⟨⟨top, i, d⟩, hi⟩ := l
  simp only [legFoot] at h2 h3
  rw [standardFoot_apply_two] at h2
  cases top
  · simp [couponSquare, mirror, level] at h2 h3
    linarith [h2.1]
  · simp [couponSquare, mirror, level] at h2 h3
    linarith [h2.2]

/-- The outer legs are disjoint from the arcs. -/
theorem strand_ne_outerLeg (hρ : V.IsCut ρ) {l : OuterLeg s t} {σ σ' : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hσ' : σ' ∈ Icc (0 : ℝ) 1) : S.strand r σ ≠
      outerLeg V.height l.1.1 l.1.2.1 l.1.2.2 (ρ (V.legFoot l).1 (V.legFoot l).2) σ' := by
  intro h
  have hr := hρ.mem _ (V.legFoot l).1.2 (V.legFoot l).2
  have h1 := S.mem_carrier (S.param_mem (r := r) hσ)
  have h2 := apply_two_outerLeg (by linarith [hr.1]) hr.2 V.height l.1.2.1 l.1.2.2
    (top := l.1.1) hσ'
  rw [V.injective_toCube h] at h1
  obtain ⟨⟨top, i, d⟩, hi⟩ := l
  cases top
  exacts [h1.1.not_gt h2, h1.2.not_gt h2]

variable {C : Type*} (X : C)

open Classical in
/-- The curves and squares of the picture. -/
def pieces (hg : V.IsStraight ρ g) (hup : ∀ φ ∈ V.region.feet, IsUpright φ) :
    KirbyValue.Pieces X (footBoundary X s) (footBoundary X t) (S.ι ⊕ OuterLeg s t)
      (V.region.feet × Bool) where
  annular := Sum.elim (fun r => decide (V.hidden ρ g (S.core r) = ∅)) fun _ => false
  strand := Sum.elim S.strand fun l =>
    outerLeg V.height l.1.1 l.1.2.1 l.1.2.2 (ρ (V.legFoot l).1 (V.legFoot l).2)
  framing := Sum.elim S.strandNormal fun _ _ => (1, 0, 0)
  plaque c q := toCube V.height (c.1.1 c.2 (couponSquare (ρ c.1 c.2) c.2 q))
  place b := b.1.elim (fun r => S.place (r, b.2)) fun l =>
    if b.2 = l.1.1 then none else some (V.legFoot l, l.1.1, 1 / 2)
  place_injective := by
    rintro ⟨r | l, e⟩ ⟨r' | l', e'⟩ z h h'
    · simpa using S.place_injective h h'
    · simp only [Sum.elim_inl, Sum.elim_inr] at h h'
      split_ifs at h'
      rw [← h'] at h
      exact absurd h (S.place_ne hg.isCut _ _ _)
    · simp only [Sum.elim_inl, Sum.elim_inr] at h h'
      split_ifs at h
      rw [← h] at h'
      exact absurd h' (S.place_ne hg.isCut _ _ _)
    · simp only [Sum.elim_inr] at h h'
      split_ifs at h h' with h1 h2
      have h3 := Option.some.inj (h.trans h'.symm)
      obtain rfl := eq_of_legFoot_eq (congrArg Prod.fst h3) (congrArg (fun z => z.2.1) h3)
      rw [Bool.eq_not_of_ne h1, Bool.eq_not_of_ne h2]
  place_mem := by
    rintro ⟨r | l, e⟩ c top x h
    · exact (S.place_spec _ _ _ _ h).1
    · simp only [Sum.elim_inr] at h
      split_ifs at h
      obtain ⟨-, -, rfl⟩ : V.legFoot l = c ∧ l.1.1 = top ∧ 1 / 2 = x := by simpa using h
      norm_num
  annular_eq_false := by
    rintro ⟨r | l, e⟩ z h
    · have h1 := mt (S.place_eq_none_iff (r, e)).2 (by
        simp only [Sum.elim_inl] at h
        simp [h])
      simpa using h1
    · rfl
  isLegAt := by
    rintro ⟨r | l, e⟩ c top x h
    · obtain ⟨hx, h1, ⟨a, ha, h2⟩, h3⟩ := S.place_spec _ _ _ _ h
      obtain ⟨r₀, hr₀⟩ := (hup _ c.1.2).exists_isUprightFoot c.2
      have hr := hg.isCut.mem _ c.1.2 c.2
      refine isLegAt_couponSquare hr₀ V.height_pos (by linarith [hr.1]) hr.2 hx h1 ?_
        ⟨(S.stop r true - S.stop r false) * a, mul_pos (sub_pos.2 (S.lt r)) ha, ?_⟩ ?_
      · show S.strand r (level e) = _
        rw [strand, param_level]
      · show -outward e • deriv (S.strand r) (level e) = _
        rw [deriv_strand, param_level, smul_comm, ← map_smul, h2, map_smul, smul_smul]
      · show 0 < (S.strandNormal r (level e)).1
        rw [strandNormal, param_level, fderiv_toCube]
        have := Real.pi_pos
        have h4 : 0 < 1 / (1 + S.curve r (S.stop r e) 1 ^ 2) / Real.pi := by positivity
        exact neg_pos.2 (mul_neg_of_pos_of_neg h4 h3)
    · simp only [Sum.elim_inr] at h
      split_ifs at h with he
      obtain ⟨rfl, rfl, rfl⟩ : V.legFoot l = c ∧ l.1.1 = top ∧ 1 / 2 = x := by simpa using h
      have hr := hg.isCut.mem _ (V.legFoot l).1.2 (V.legFoot l).2
      rw [Bool.eq_not_of_ne he]
      exact isLegAt_outerLeg V.height_pos (by linarith [hr.1]) hr.2 _ _ _
  strand_contDiff := by
    rintro (r | l)
    exacts [S.contDiff_strand r, contDiff_outerLeg _ _ _ _ _]
  framing_contDiff := by
    rintro (r | l)
    exacts [S.contDiff_strandNormal r, contDiff_const]
  plaque_contDiff c := (contDiff_toCube _).comp ((V.region.isFeet.contDiff _ c.1.2 c.2).comp
    (contDiff_couponSquare _ _))
  framing_independent := by
    rintro (r | l) σ hσ
    · exact S.linearIndependent_strand hg hσ
    · have hr := (hg.isCut.mem _ (V.legFoot l).1.2 (V.legFoot l).2).2
      have hh := V.height_pos
      simp only [Sum.elim_inr]
      rw [(hasDerivAt_outerLeg _ _ _ _ _ _).deriv, LinearIndependent.pair_iff]
      intro a b hab
      have h1 : b = 0 := by simpa using congrArg (fun q : ℝ × ℝ × ℝ => q.1) hab
      have h2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hab
      have h3 : 0 < (1 - ρ (V.legFoot l).1 (V.legFoot l).2 / 8) / (V.height + 2) :=
        div_pos (by linarith) (by linarith)
      exact ⟨(mul_eq_zero.1 (by simpa using h2)).resolve_right h3.ne', h1⟩
  plaque_immersion c q hq := by
    obtain ⟨r₀, hr₀⟩ := (hup _ c.1.2).exists_isUprightFoot c.2
    have hr := hg.isCut.mem _ c.1.2 c.2
    exact injective_fderiv_toCube_couponSquare hr₀ V.height_pos (by linarith [hr.1]) hr.2 hq
  plaque_upward c q hq := by
    obtain ⟨r₀, hr₀⟩ := (hup _ c.1.2).exists_isUprightFoot c.2
    have hr := hg.isCut.mem _ c.1.2 c.2
    exact fderiv_toCube_couponSquare_pos hr₀ V.height_pos (by linarith [hr.1]) hr.2 hq
  annular_periodic := by
    rintro (r | l) h
    · obtain ⟨h0, h1, h2, h3⟩ := (S.isArc r).periodic (of_decide_eq_true h)
      have h4 : S.param r = id := funext fun σ => by simp [param, h0, h1]
      refine ⟨fun σ => ?_, fun σ => ?_⟩
      · simp only [Sum.elim_inl, strand, h4, id, h2 σ]
      · simp only [Sum.elim_inl, strandNormal, h4, id, h2 σ, h3 σ]
    · simp at h
  strand_injective := by
    rintro (r | l) (r' | l') σ hσ σ' hσ' h
    · obtain ⟨rfl, h1 | ⟨h1, h2⟩⟩ := S.eq_of_eq r r' _ (S.param_mem hσ) _ (S.param_mem hσ')
        (V.injective_toCube h)
      · exact ⟨rfl, Or.inl (S.param_injective r h1)⟩
      · obtain ⟨h3, h4, -⟩ := (S.isArc r).periodic h1
        refine ⟨rfl, Or.inr ⟨decide_eq_true h1, ?_⟩⟩
        simpa [param, h3, h4] using h2
    · exact absurd h (S.strand_ne_outerLeg hg.isCut hσ hσ')
    · exact absurd h.symm (S.strand_ne_outerLeg hg.isCut hσ' hσ)
    · have hr := hg.isCut.mem _ (V.legFoot l).1.2 (V.legFoot l).2
      have hr' := hg.isCut.mem _ (V.legFoot l').1.2 (V.legFoot l').2
      obtain ⟨h1, h2, h3, h4⟩ := eq_of_outerLeg_eq V.height_pos (by linarith [hr.1]) hr.2
        (by linarith [hr'.1]) hr'.2 hσ hσ' h
      obtain rfl : l = l' := Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))
      exact ⟨rfl, Or.inl (h4 rfl)⟩
  plaque_injective := by
    rintro ⟨⟨φ, hφ⟩, d⟩ ⟨⟨φ', hφ'⟩, d'⟩ q hq q' hq' h
    have hr := hg.isCut.mem _ hφ d
    have hr' := hg.isCut.mem _ hφ' d'
    obtain ⟨rfl, rfl, h1⟩ := V.region.isFeet.injective φ hφ φ' hφ' d d' _
      (mem_closedBall_zero_iff.2 ((norm_couponSquare_le (by linarith [hr.1]) d hq).trans hr.2.le)) _
      (mem_closedBall_zero_iff.2 ((norm_couponSquare_le (by linarith [hr'.1]) d' hq').trans
        hr'.2.le)) (V.injective_toCube h)
    exact ⟨rfl, injOn_couponSquare (by linarith [hr.1]) d hq hq' h1⟩
  strand_plaque := by
    rintro (r | l) c σ hσ q hq h
    · obtain ⟨e, top, x, h1, h2, rfl⟩ := S.exists_place_eq hg (S.param_mem hσ) c hq
        (V.injective_toCube h)
      exact ⟨e, top, x, h1, S.param_injective r (h2.trans (S.param_level r e).symm), rfl⟩
    · obtain ⟨⟨φ, hφ⟩, d⟩ := c
      obtain ⟨rfl, rfl, rfl, rfl⟩ := V.eq_of_outerLeg_eq_coupon hg.isCut l.2 hσ hφ hq h
      exact ⟨!l.1.1, l.1.1, 1 / 2, by simp [legFoot], rfl, rfl⟩
  strand_mem_openCube := by
    rintro (r | l) σ hσ h
    · have h1 := S.mem_carrier (S.param_mem (r := r) hσ)
      exact (toCube_mem_openCube_iff V.height_pos).2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · have hr := hg.isCut.mem _ (V.legFoot l).1.2 (V.legFoot l).2
      exact outerLeg_mem_openCube V.height_pos (by linarith [hr.1]) hr.2 hσ
        (h l.1.1 rfl (by simp))
  plaque_mem_openCube := by
    rintro ⟨⟨φ, hφ⟩, d⟩ q hq
    have hr := hg.isCut.mem _ hφ d
    exact toCube_mem_openCube_of_mem_feet hφ d (mem_closedBall_zero_iff.2
      ((norm_couponSquare_le (by linarith [hr.1]) d hq).trans hr.2.le))
  free_end := by
    rintro ⟨r | l, e⟩ h h'
    · exact absurd ((S.place_eq_none_iff (r, e)).1 h') (of_decide_eq_false h)
    · obtain ⟨⟨top, i, d⟩, hi⟩ := l
      obtain rfl : e = top := by
        by_contra he
        simp [he] at h'
      refine ⟨e, ((1 / 2, toUnitInterval (standardFoot i 0 d 0 0)), (1, 0), X, true), ?_, rfl,
        by simp, isVerticalEnd_outerLeg V.height_pos e i d _⟩
      cases e
      exacts [⟨i, hi, d, rfl⟩, ⟨i, hi, d, rfl⟩]
  boundary_covered := by
    intro top a ha
    obtain ⟨i, hi, d, rfl⟩ : ∃ i < if top then t else s, ∃ d,
        a = ((1 / 2, toUnitInterval (standardFoot i 0 d 0 0)), (1, 0), X, true) := by
      cases top
      exacts [ha, ha]
    exact ⟨(Sum.inr ⟨(top, i, d), hi⟩, top), rfl, by simp,
      (isVerticalEnd_outerLeg V.height_pos top i d _).1⟩

/-- The points of an arc, as points of the picture. -/
theorem isPicturePoint (hg : V.IsStraight ρ g) (hy : y ∈ Icc (S.stop r false) (S.stop r true)) :
    V.IsPicturePoint ρ g (S.curve r y) (deriv (S.curve r) y) (S.normal r y) := by
  obtain ⟨e, k, hk, h1, h2, h3⟩ := S.exists_isArcPoint hy
  refine .outside ⟨S.core r, y, k, hk.eventually_lift.self_of_nhds.1,
    hk.eventually_lift.mono fun _ h => h.2, h1, h2, h3⟩ fun φ hφ d => ?_
  rintro ⟨v, hv, hvp⟩
  rw [mem_ball_zero_iff] at hv
  obtain h4 | ⟨ψ, hψ, b, w, hw, h4⟩ := S.isOuter hg hy
  · exact hv.not_gt ((mem_cut.1 h4).2 φ hφ d v hvp)
  · obtain ⟨rfl, rfl, rfl⟩ := V.region.isFeet.injective φ hφ ψ hψ d b v
      (mem_closedBall_zero_iff.2 (hv.le.trans (hg.isCut.mem φ hφ d).2.le)) w
      (mem_closedBall_zero_iff.2 (hw.le.trans (hg.isCut.mem ψ hψ b).2.le)) (hvp.trans h4)
    exact hv.ne hw

/-- Every point of the picture outside the spheres of the cut lies on an arc. -/
theorem exists_eq_of_isFrame (hg : V.IsStraight ρ g) {p τ ν : Space}
    (h : V.region.IsFrame id g p τ ν) (hp : ∀ φ ∈ V.region.feet, ∀ d, p ∉ φ d '' ball 0 (ρ φ d)) :
    ∃ r, ∃ y ∈ Icc (S.stop r false) (S.stop r true),
      S.curve r y = p ∧ deriv (S.curve r) y = τ ∧ S.normal r y = ν := by
  obtain ⟨j, x, k, hk, h1, rfl, rfl, rfl⟩ := h
  have h2 : k (x, 0) ∈ V.region.trace {g j (x, 0)} := h1.self_of_nhds
  obtain ⟨k', h3, h4⟩ := Region.exists_lift (hg.isBandGerm.1 j) h2
  have h5 : V.IsOuter ρ (k (x, 0)) := by
    by_cases h : k (x, 0) ∈ V.cut ρ
    · exact Or.inl h
    · simp only [mem_cut, not_and, not_forall, not_lt] at h
      obtain ⟨φ, hφ, d, v, hv, h6⟩ := h h2.1.1
      exact Or.inr ⟨φ, hφ, d, v, h6.antisymm (not_lt.1 fun h7 =>
        hp φ hφ d ⟨v, mem_ball_zero_iff.2 h7, hv⟩), hv.symm⟩
  rw [← h3] at h5
  obtain ⟨e, h6⟩ := hg.exists_isOuterLift_of_isOuter h4 h5
  have h7 : k' =ᶠ[𝓝 (x, 0)] k := Region.eventuallyEq_of_lift
    (h3 ▸ h4.self_of_nhds.1.continuousAt.tendsto) hk.continuousAt.tendsto
    (h4.mono fun _ h => h.2) h1
  rw [← h7.eq_of_nhds, ← h7.fderiv_eq]
  exact S.exists_eq j x e _ _ _ ⟨k', h6, rfl, rfl, rfl⟩

/-- The coupons have the right numbers of legs. -/
theorem ncard_legSet_pieces (hg : V.IsStraight ρ g) (hup : ∀ φ ∈ V.region.feet, IsUpright φ)
    (c : V.region.feet × Bool) (top : Bool) :
    ((S.pieces X hg hup).legSet c top).ncard = V.legCount ρ g c.1 c.2 top := by
  have := S.finite
  let f : S.ι × Bool → (S.ι ⊕ OuterLeg s t) × Bool := fun b => (Sum.inl b.1, b.2)
  have hf : Function.Injective f := fun b b' h =>
    Prod.ext (Sum.inl_injective (congrArg Prod.fst h)) (congrArg Prod.snd h :)
  set A : Set (S.ι × Bool) := {b | ∃ x, S.place b = some (c, top, x)} with hA
  have hl : ∀ b, b ∈ (S.pieces X hg hup).legSet c top ↔
      b ∈ f '' A ∨ ∃ l, V.legFoot l = c ∧ l.1.1 = top ∧ b = (Sum.inr l, !top) := by
    rintro ⟨r | l, e⟩
    · simp [KirbyValue.Pieces.legSet, pieces, f, A]
    · have h1 : (Sum.inr l, e) ∈ (S.pieces X hg hup).legSet c top ↔
          e ≠ l.1.1 ∧ V.legFoot l = c ∧ l.1.1 = top := by
        simp [KirbyValue.Pieces.legSet, pieces]
      rw [h1]
      constructor
      · rintro ⟨h2, h3, rfl⟩
        exact Or.inr ⟨l, h3, rfl, by rw [Bool.eq_not_of_ne h2]⟩
      · rintro (⟨b, -, h2⟩ | ⟨l', h2, h3, h4⟩)
        · exact absurd (congrArg Prod.fst h2) (by simp [f])
        · obtain ⟨h5, rfl⟩ := Prod.ext_iff.1 h4
          obtain rfl : l = l' := Sum.inr_injective h5
          exact ⟨by simp [h3], h2, h3⟩
  rw [legCount, ← S.ncard_place hg c top, ← ncard_image_of_injective A hf]
  by_cases h : c.1.1 ∈ if top then standardFeet t V.height else standardFeet s 0
  · rw [if_pos h]
    obtain ⟨i, hi, hc⟩ : ∃ i < if top then t else s,
        c.1.1 = standardFoot i (if top then V.height else 0) := by
      cases top
      exacts [h, h]
    let l : OuterLeg s t := ⟨(top, i, c.2), hi⟩
    have hlc : V.legFoot l = c := Prod.ext (Subtype.ext hc.symm) rfl
    have h1 : (S.pieces X hg hup).legSet c top = insert (Sum.inr l, !top) (f '' A) := by
      ext b
      rw [hl, mem_insert_iff, or_comm]
      refine or_congr_left ⟨?_, fun h => ⟨l, hlc, rfl, h⟩⟩
      rintro ⟨l', h2, h3, rfl⟩
      rw [eq_of_legFoot_eq (h2.trans hlc.symm) h3]
    rw [h1, ncard_insert_of_notMem (by simp [f]) (toFinite _)]
  · rw [if_neg h, add_zero]
    congr 1
    ext b
    rw [hl, or_iff_left]
    rintro ⟨l, h1, rfl, -⟩
    refine h ?_
    rw [← h1]
    obtain ⟨⟨top, i, d⟩, hi⟩ := l
    cases top
    exacts [⟨i, hi, rfl⟩, ⟨i, hi, rfl⟩]

end ArcSystem

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {X : C}
  {u : AttachingMap → Bool → Arrow C}

/-- **Existence of pictures.**  When all 1-handles are upright, the picture of a straight family of
bands is a ribbon graph. -/
theorem IsStraight.exists_isDrawn (hg : V.IsStraight ρ g) (hup : ∀ φ ∈ V.handles, IsUpright φ)
    (hX : Xᘁ = X) (hu : V.IsColouring ρ g X u) : ∃ D, V.IsDrawn ρ g X u D := by
  have hup' := V.isUpright_of_mem_feet hup
  obtain ⟨S⟩ := hg.nonempty_arcSystem hup'
  have h1 := S.finite
  have h2 : Finite V.region.feet := V.region.isFeet.finite
  obtain ⟨D, hD⟩ := (S.pieces X hg hup').exists_diagram hX (fun c => u c.1 c.2)
    (fun c => by rw [S.ncard_legSet_pieces]; exact hu.left_eq _ c.1.2 c.2)
    (fun c => by rw [S.ncard_legSet_pieces]; exact hu.right_eq _ c.1.2 c.2)
  refine ⟨D, hD.trans (Prod.ext ?_ ?_)⟩
  · ext z
    constructor
    · rintro ⟨r | l, σ, hσ, a, ha, b, hb, k, rfl⟩
      · refine ⟨_, _, _, S.isPicturePoint hg (S.param_mem (r := r) hσ),
          a * (S.stop r true - S.stop r false), mul_pos ha (sub_pos.2 (S.lt r)), b, hb,
          k * (S.stop r true - S.stop r false), ?_⟩
        show (S.strand r σ, a • deriv (S.strand r) σ,
          b • S.strandNormal r σ + k • deriv (S.strand r) σ, X) = _
        rw [S.deriv_strand, smul_smul, smul_smul]
        rfl
      · have hr := hg.isCut.mem _ (V.legFoot l).1.2 (V.legFoot l).2
        refine ⟨_, _, _, V.isPicturePoint_outerPoint ρ g l (legHeight_mem hr.2 _ hσ), _,
          mul_pos ha (by linarith [hr.2] : 0 < 1 - ρ (V.legFoot l).1 (V.legFoot l).2 / 8), _,
          mul_pos hb Real.pi_pos, _, congrArg (fun z => (z.1, z.2.1, z.2.2, X))
            (outerLeg_vectors l σ a b k)⟩
    · rintro ⟨p, τ, ν, hp, a, ha, b, hb, k, rfl⟩
      have key : ∀ (l : OuterLeg s t) (z : ℝ),
          outward l.1.1 * z ∈ Icc (ρ (V.legFoot l).1 (V.legFoot l).2 / 8) 1 → p = V.outerPoint l z →
          τ = EuclideanSpace.single 2 1 → ν = EuclideanSpace.single 1 (-1) →
          ∃ σ ∈ Icc (0 : ℝ) 1, ∃ a' > (0 : ℝ), ∃ b' > (0 : ℝ), ∃ k' : ℝ,
            (toCube V.height p, a • fderiv ℝ (toCube V.height) p τ,
              b • fderiv ℝ (toCube V.height) p ν + k • fderiv ℝ (toCube V.height) p τ, X) =
            ((S.pieces X hg hup').strand (Sum.inr l) σ,
              a' • deriv ((S.pieces X hg hup').strand (Sum.inr l)) σ,
              b' • (S.pieces X hg hup').framing (Sum.inr l) σ +
                k' • deriv ((S.pieces X hg hup').strand (Sum.inr l)) σ, X) := by
        rintro l z hz rfl rfl rfl
        have hr := hg.isCut.mem _ (V.legFoot l).1.2 (V.legFoot l).2
        obtain ⟨σ, hσ, rfl⟩ := exists_legHeight_eq hr.2 l.1.1 hz
        have h1 : 0 < 1 - ρ (V.legFoot l).1 (V.legFoot l).2 / 8 := by linarith [hr.2]
        refine ⟨σ, hσ, a / (1 - ρ (V.legFoot l).1 (V.legFoot l).2 / 8), div_pos ha h1, b / Real.pi,
          div_pos hb Real.pi_pos, k / (1 - ρ (V.legFoot l).1 (V.legFoot l).2 / 8), ?_⟩
        refine .trans ?_ (congrArg (fun z => (z.1, z.2.1, z.2.2, X)) (outerLeg_vectors l σ
          (a / (1 - ρ (V.legFoot l).1 (V.legFoot l).2 / 8)) (b / Real.pi)
          (k / (1 - ρ (V.legFoot l).1 (V.legFoot l).2 / 8)))).symm
        rw [div_mul_cancel₀ _ h1.ne', div_mul_cancel₀ _ h1.ne', div_mul_cancel₀ _ Real.pi_ne_zero]
      cases hp with
      | outside h hp =>
        obtain ⟨r, y, hy, rfl, rfl, rfl⟩ := S.exists_eq_of_isFrame hg h hp
        have h1 := sub_pos.2 (S.lt r)
        have h2 : S.param r ((y - S.stop r false) / (S.stop r true - S.stop r false)) = y := by
          rw [ArcSystem.param, div_mul_cancel₀ _ h1.ne', add_sub_cancel]
        refine ⟨Sum.inl r, (y - S.stop r false) / (S.stop r true - S.stop r false),
          ⟨div_nonneg (sub_nonneg.2 hy.1) h1.le, (div_le_one h1).2 (by linarith [hy.2])⟩,
          a / (S.stop r true - S.stop r false), div_pos ha h1, b, hb,
          k / (S.stop r true - S.stop r false), ?_⟩
        show _ = (S.strand r _, _ • deriv (S.strand r) _,
          b • S.strandNormal r _ + _ • deriv (S.strand r) _, X)
        rw [S.deriv_strand, smul_smul, smul_smul, div_mul_cancel₀ _ h1.ne',
          div_mul_cancel₀ _ h1.ne', ArcSystem.strand, ArcSystem.strandNormal, h2]
      | @floor i hi d z hz hz' =>
        exact ⟨_, key ⟨(false, i, d), hi⟩ z ⟨by simpa [outward, legFoot] using le_neg.1 hz',
          by simpa [outward] using neg_le.1 hz⟩ rfl rfl rfl⟩
      | @ceiling i hi d z hz hz' =>
        exact ⟨_, key ⟨(true, i, d), hi⟩ z ⟨by simpa [outward, legFoot] using hz,
          by simpa [outward] using hz'⟩ rfl rfl rfl⟩
  · ext w
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c.1.1, c.1.2, c.2, rfl⟩
    · rintro ⟨φ, hφ, d, rfl⟩
      exact ⟨(⟨φ, hφ⟩, d), rfl⟩

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
