/-
Cylinders in which some vertical ribbons begin or end at coupons.
-/
import Canon.Lemmas.DGGPR.Operations.Cylinder

/-!
# Marked points that begin and end

In the cylinder over a decorated surface some of the vertical ribbons over the marked points are
cut at half height: they begin, or end, at a small vertical coupon.  So marked points may be added
to a surface and taken away from it.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.partSurface`: a decorated surface with some of its marked
  points.
* `FurtherTheorems.GeneralisedOrbifolds.CutTubes`: marked points whose ribbons are cut.
* `FurtherTheorems.GeneralisedOrbifolds.CutTubes.diagram`: the vertical ribbons, some of them cut.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_beginning`: new marked points begin at coupons.
* `FurtherTheorems.GeneralisedOrbifolds.exists_ending`: marked points end at coupons.
-/

open CategoryTheory DGGPR MonoidalCategory RibbonGraphB Set
open CGP (cylinderPoint tube tubeCentre)
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {B : Type u}

/-- A decorated surface with some of its marked points. -/
abbrev partSurface (S : DecoratedSurface B) (A : Set (MarkedPoint B S.surface))
    (hA : A ⊆ S.marks) : DecoratedSurface B where
  toExtendedSurface := S.toExtendedSurface
  marks := A
  finite_marks := S.finite_marks.subset hA
  injOn_pt := S.injOn_pt.mono hA

variable {S : DecoratedSurface B} {n : ℕ}

/-- Marked points whose ribbons are cut at half height.  The parts over the cuts are left if
`top = true`, and those under the cuts otherwise. -/
structure CutTubes (D : MarkTubes S n) (m : ℕ) where
  /-- The side of the parts that are left. -/
  top : Bool
  /-- The marked points. -/
  cut : Fin m → Fin n
  injective_cut : Function.Injective cut
  /-- Half of the horizontal side of the coupon at a cut. -/
  side : Fin m → ℝ × ℝ
  side_pos : ∀ c, 0 < (side c).2 * (D.frame (cut c)).1 - (side c).1 * (D.frame (cut c)).2
  mem_tube : ∀ c, ∀ x ∈ Icc (-1 : ℝ) 1,
    tubeCentre n (cut c) + x • side c ∈ tube n (cut c) ∩ openSquare

/-- Any marked points may be cut. -/
theorem exists_cutTubes (D : MarkTubes S n) {m : ℕ} (top : Bool) {σ : Fin m → Fin n}
    (hσ : Function.Injective σ) : ∃ L : CutTubes D m, L.top = top ∧ L.cut = σ := by
  have h : ∀ c, ∃ w > (0 : ℝ), ∀ x ∈ Icc (-1 : ℝ) 1,
      tubeCentre n (σ c) + x • w • (-(D.frame (σ c)).2, (D.frame (σ c)).1) ∈
        tube n (σ c) ∩ openSquare := by
    intro c
    have ho : IsOpen (tube n (σ c) ∩ openSquare) :=
      (CGP.isOpen_tube n (σ c)).inter (isOpen_Ioo.prod isOpen_Ioo)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho _
      ⟨CGP.tubeCentre_mem_tube n (σ c), CGP.tubeCentre_mem_openSquare n (σ c)⟩
    have hv : 0 < 1 + ‖(-(D.frame (σ c)).2, (D.frame (σ c)).1)‖ := by positivity
    refine ⟨ε / (1 + ‖(-(D.frame (σ c)).2, (D.frame (σ c)).1)‖), by positivity, fun x hx => hb ?_⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (div_pos hε hv)]
    have h1 : |x| ≤ 1 := abs_le.2 hx
    calc |x| * (ε / (1 + ‖(-(D.frame (σ c)).2, (D.frame (σ c)).1)‖) *
          ‖(-(D.frame (σ c)).2, (D.frame (σ c)).1)‖) ≤
        1 * (ε / (1 + ‖(-(D.frame (σ c)).2, (D.frame (σ c)).1)‖) *
          ‖(-(D.frame (σ c)).2, (D.frame (σ c)).1)‖) := by gcongr
      _ < ε := by
        rw [one_mul, div_mul_eq_mul_div, div_lt_iff₀ hv]
        nlinarith
  choose w hw hw' using h
  refine ⟨⟨top, σ, hσ, fun c => w c • (-(D.frame (σ c)).2, (D.frame (σ c)).1), fun c => ?_,
    hw'⟩, rfl, rfl⟩
  have h0 : 0 < (D.frame (σ c)).1 ^ 2 + (D.frame (σ c)).2 ^ 2 := by
    by_contra hc
    have h1 := sq_nonneg (D.frame (σ c)).1
    have h2 := sq_nonneg (D.frame (σ c)).2
    exact D.frame_ne_zero (σ c) (Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
      (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)))
  have := mul_pos (hw c) h0
  simp only [Prod.smul_mk, smul_eq_mul]
  linarith

namespace CutTubes

variable {D : MarkTubes S n} {m : ℕ} (L : CutTubes D m)

open Classical in
/-- The height at which a ribbon begins. -/
def base (i : Fin n) : ℝ :=
  if i ∈ range L.cut ∧ L.top then 1 / 2 else 0

open Classical in
/-- The height of a ribbon. -/
def speed (i : Fin n) : ℝ :=
  if i ∈ range L.cut then 1 / 2 else 1

/-- The ribbons run upwards. -/
theorem speed_pos (i : Fin n) : 0 < L.speed i := by
  unfold speed
  split_ifs <;> norm_num

/-- A ribbon ends on every face of the side on which it is not cut. -/
theorem base_add_level {i : Fin n} {e : Bool} (h : i ∈ range L.cut → L.top = e) :
    L.base i + L.speed i * level e = level e := by
  unfold base speed
  by_cases hi : i ∈ range L.cut
  · obtain rfl := h hi
    cases L.top <;> norm_num [hi, level]
  · simp [hi]

/-- A ribbon that is cut is cut at half height. -/
theorem base_add_level_not (c : Fin m) :
    L.base (L.cut c) + L.speed (L.cut c) * level (!L.top) = 1 / 2 := by
  cases h : L.top <;> simp [base, speed, level, h]

/-- The curve of a ribbon. -/
def strand (i : Fin n) (s : ℝ) : ℝ × ℝ × ℝ :=
  ((tubeCentre n i).1, (tubeCentre n i).2, L.base i + L.speed i * s)

/-- A ribbon that is not cut is parametrised by its height. -/
theorem strand_of_notMem {i : Fin n} (hi : i ∉ range L.cut) (s : ℝ) :
    L.strand i s = ((tubeCentre n i).1, (tubeCentre n i).2, s) := by
  simp [strand, base, speed, hi]

/-- The velocity of a ribbon. -/
theorem hasDerivAt_strand (i : Fin n) (s : ℝ) :
    HasDerivAt (L.strand i) (0, 0, L.speed i) s :=
  (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
    (by simpa using ((hasDerivAt_id s).const_mul (L.speed i)).const_add (L.base i)))

/-- The differential of a coupon. -/
def plaqueMap (c : Fin m) : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (2 * (L.side c).1, 2 * (L.side c).2, 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (0, 0, 1 / 4)

/-- The differential of a coupon in coordinates. -/
theorem plaqueMap_apply (c : Fin m) (q : ℝ × ℝ) :
    L.plaqueMap c q = (q.1 * (2 * (L.side c).1), q.1 * (2 * (L.side c).2), q.2 / 4) := by
  simp [plaqueMap, div_eq_mul_inv]

/-- The coupon at a cut. -/
def plaque (c : Fin m) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((tubeCentre n (L.cut c)).1 - (L.side c).1, (tubeCentre n (L.cut c)).2 - (L.side c).2,
    if L.top then 1 / 4 else 1 / 2) + L.plaqueMap c q

/-- The derivative of a coupon. -/
theorem fderiv_plaque (c : Fin m) (q : ℝ × ℝ) : fderiv ℝ (L.plaque c) q = L.plaqueMap c := by
  unfold plaque
  rw [fderiv_const_add]
  exact (L.plaqueMap c).fderiv

/-- The coupons stand upright. -/
theorem fderiv_plaque_upward (c : Fin m) (q : ℝ × ℝ) :
    0 < (fderiv ℝ (L.plaque c) q (0, 1)).2.2 := by
  rw [fderiv_plaque, plaqueMap_apply]
  norm_num

/-- The points of a coupon seen from above. -/
theorem plaque_fst (c : Fin m) (q : ℝ × ℝ) :
    ((L.plaque c q).1, (L.plaque c q).2.1) =
      tubeCentre n (L.cut c) + (2 * q.1 - 1) • L.side c := by
  refine Prod.ext ?_ ?_ <;> simp [plaque, plaqueMap_apply] <;> ring

/-- The heights of the points of a coupon. -/
theorem plaque_snd (c : Fin m) (q : ℝ × ℝ) :
    (L.plaque c q).2.2 = (if L.top then 1 / 4 else 1 / 2) + q.2 / 4 := by
  simp [plaque, plaqueMap_apply]

/-- A coupon lies over the square around its marked point. -/
theorem plaque_mem (c : Fin m) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ((L.plaque c q).1, (L.plaque c q).2.1) ∈ tube n (L.cut c) ∩ openSquare := by
  rw [plaque_fst]
  exact L.mem_tube c _ ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩

/-- The differential of a coupon is injective. -/
theorem injective_plaqueMap (c : Fin m) : Function.Injective (L.plaqueMap c) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
  rw [plaqueMap_apply] at hq
  have h1 := congrArg Prod.fst hq
  have h2 := congrArg (fun z => z.2.1) hq
  have h3 := congrArg (fun z => z.2.2) hq
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2 h3
  have h := L.side_pos c
  refine Prod.ext ?_ (by simpa using h3)
  by_contra hq1
  have e1 : (L.side c).1 = 0 := by simpa [show q.1 ≠ 0 from hq1] using h1
  have e2 : (L.side c).2 = 0 := by simpa [show q.1 ≠ 0 from hq1] using h2
  simp [e1, e2] at h

/-- Two points of ribbons and coupons are over the same marked point. -/
theorem eq_of_fst_eq {i j : Fin n} {p q : ℝ × ℝ × ℝ} (hp : (p.1, p.2.1) ∈ tube n i)
    (hq : (q.1, q.2.1) ∈ tube n j) (h : p = q) : i = j :=
  CGP.eq_of_mem_tube hp (h ▸ hq)

/-- The ends of the ribbons on a face of the cube. -/
def boundary (e : Bool) : Boundary B where
  pts := D.endPoint '' {i | i ∈ range L.cut → L.top = e}
  finite := (toFinite _).image _
  mem_openSquare := by
    rintro _ ⟨i, -, rfl⟩
    exact CGP.tubeCentre_mem_openSquare n i
  framing_ne_zero := by
    rintro _ ⟨i, -, rfl⟩
    exact D.frame_ne_zero i
  position_injective := by
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ (h : tubeCentre n i = tubeCentre n j)
    rw [CGP.eq_of_mem_tube (CGP.tubeCentre_mem_tube n i) (h ▸ CGP.tubeCentre_mem_tube n j)]

/-- The ribbons and the coupons at the cuts, as an abstract graph. -/
def graph : RibbonGraphB where
  ribbons := n
  coupons := m
  dir i := (D.mark i).positive
  annular _ := false
  legs c e := if e = L.top then [(L.cut c, !L.top)] else []
  legs_nodup c e := by
    split_ifs
    exacts [List.nodup_singleton _, List.nodup_nil]
  legs_disjoint c e c' e' h := by
    split_ifs with h1 h2
    · rw [List.disjoint_singleton, List.mem_singleton]
      intro h3
      exact h (Prod.ext (L.injective_cut (congrArg Prod.fst h3).symm) (h1.trans h2.symm))
    all_goals simp
  annular_not_leg := by simp

/-- The only leg of a coupon is the ribbon that is cut there. -/
theorem mem_legs_iff (c : Fin m) (e : Bool) (b : Fin n × Bool) :
    b ∈ L.graph.legs c e ↔ e = L.top ∧ b = (L.cut c, !L.top) := by
  change b ∈ (if e = L.top then [(L.cut c, !L.top)] else []) ↔ _
  split_ifs with h <;> simp [h]

/-- The free ends are those at which a ribbon is not cut. -/
theorem isFree_iff (i : Fin n) (e : Bool) :
    L.graph.IsFree (i, e) ↔ (i ∈ range L.cut → L.top = e) := by
  constructor
  · rintro ⟨-, h⟩ ⟨c, rfl⟩
    by_contra he
    refine h c L.top ((L.mem_legs_iff _ _ _).2 ⟨rfl, Prod.ext rfl ?_⟩)
    revert he
    cases L.top <;> cases e <;> simp
  · refine fun h => ⟨rfl, fun c e' hc => ?_⟩
    obtain ⟨-, h2⟩ := (L.mem_legs_iff _ _ _).1 hc
    have h3 := h ⟨c, (congrArg Prod.fst h2).symm⟩
    have h4 : e = !L.top := congrArg Prod.snd h2
    revert h3 h4
    cases L.top <;> cases e <;> simp

/-- The framing is not tangent to the ribbon. -/
theorem linearIndependent_strand (i : Fin n) (s : ℝ) :
    LinearIndependent ℝ ![deriv (L.strand i) s, ((D.frame i).1, (D.frame i).2, (0 : ℝ))] := by
  rw [(L.hasDerivAt_strand i s).deriv, LinearIndependent.pair_iff]
  intro a b h
  have h1 : b * (D.frame i).1 = 0 := by simpa using congrArg Prod.fst h
  have h2 : b * (D.frame i).2 = 0 := by simpa using congrArg (fun z => z.2.1) h
  have h3 : a * L.speed i = 0 := by simpa using congrArg (fun z => z.2.2) h
  refine ⟨(mul_eq_zero.1 h3).resolve_right (L.speed_pos i).ne', ?_⟩
  by_contra hb
  exact D.frame_ne_zero i (Prod.ext ((mul_eq_zero.1 h1).resolve_left hb)
    ((mul_eq_zero.1 h2).resolve_left hb))

/-- The ribbons are disjoint and have no double points. -/
theorem strand_injective {i j : Fin n} {s s' : ℝ} (h : L.strand i s = L.strand j s') :
    i = j ∧ s = s' := by
  obtain rfl := eq_of_fst_eq (CGP.tubeCentre_mem_tube n i) (CGP.tubeCentre_mem_tube n j) h
  have h3 : L.base i + L.speed i * s = L.base i + L.speed i * s' := congrArg (fun z => z.2.2) h
  exact ⟨rfl, mul_left_cancel₀ (L.speed_pos i).ne' (add_left_cancel h3)⟩

/-- The coupons are disjoint and have no double points. -/
theorem plaque_injective {c c' : Fin m} {q q' : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) (h : L.plaque c q = L.plaque c' q') : c = c' ∧ q = q' := by
  obtain rfl := L.injective_cut (eq_of_fst_eq (L.plaque_mem c hq).1 (L.plaque_mem c' hq').1 h)
  exact ⟨rfl, L.injective_plaqueMap c (add_left_cancel h)⟩

/-- A ribbon meets only the coupon at its cut, there. -/
theorem eq_of_strand_eq_plaque {i : Fin n} {c : Fin m} {s : ℝ} {q : ℝ × ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare) (h : L.strand i s = L.plaque c q) :
    i = L.cut c ∧ s = level (!L.top) ∧ q.2 = level L.top := by
  obtain rfl := eq_of_fst_eq (CGP.tubeCentre_mem_tube n i) (L.plaque_mem c hq).1 h
  have h3 : L.base (L.cut c) + L.speed (L.cut c) * s = _ :=
    (congrArg (fun z => z.2.2) h).trans (L.plaque_snd c q)
  have h0 := hq.2.1
  have h1 := hq.2.2
  refine ⟨rfl, ?_⟩
  cases ht : L.top <;> simp only [base, speed, mem_range_self, ht, level] at h3 ⊢ <;>
    norm_num at h3 ⊢ <;> constructor <;> linarith [hs.1, hs.2]

/-- A ribbon lies in the open cube but for its free ends. -/
theorem strand_mem {i : Fin n} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ e, (i ∈ range L.cut → L.top = e) → s ≠ level e) : L.strand i s ∈ openCube := by
  refine ⟨CGP.tubeCentre_mem_openSquare n i, ?_⟩
  change L.base i + L.speed i * s ∈ Ioo (0 : ℝ) 1
  by_cases hi : i ∈ range L.cut
  · have h1 := h L.top fun _ => rfl
    have h0 := hs.1
    have h2 := hs.2
    cases ht : L.top <;> simp only [base, speed, hi, ht, level] at h1 ⊢ <;>
      norm_num at h1 ⊢
    · exact ⟨lt_of_le_of_ne h0 (Ne.symm h1), by linarith⟩
    · exact ⟨by linarith, by linarith [lt_of_le_of_ne h2 h1]⟩
  · have h1 := h false fun hi' => absurd hi' hi
    have h2 := h true fun hi' => absurd hi' hi
    simp only [base, speed, hi, level] at h1 h2 ⊢
    norm_num at h1 h2 ⊢
    exact ⟨lt_of_le_of_ne hs.1 (Ne.symm h1), lt_of_le_of_ne hs.2 h2⟩

/-- The coupons lie in the open cube. -/
theorem plaque_mem_openCube (c : Fin m) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    L.plaque c q ∈ openCube := by
  refine ⟨(L.plaque_mem c hq).2, ?_⟩
  have h0 := hq.2.1
  have h1 := hq.2.2
  rw [L.plaque_snd]
  split_ifs <;> constructor <;> linarith

/-- A ribbon that is cut is attached to the coupon there. -/
theorem isLegAt (c : Fin m) :
    IsLegAt (L.strand (L.cut c)) (fun _ => ((D.frame (L.cut c)).1, (D.frame (L.cut c)).2, 0))
      (L.plaque c) (!L.top) L.top (1 / 2) := by
  refine ⟨?_, ⟨0, 2, two_pos, ?_⟩, ?_⟩
  · have h1 := L.plaque_fst c (1 / 2, level L.top)
    have h2 := L.plaque_snd c (1 / 2, level L.top)
    norm_num at h1
    refine Prod.ext (congrArg Prod.fst h1).symm (Prod.ext (congrArg Prod.snd h1).symm ?_)
    refine (L.base_add_level_not c).trans (Eq.trans ?_ h2.symm)
    cases L.top <;> norm_num [level]
  · rw [L.fderiv_plaque, (L.hasDerivAt_strand _ _).deriv, plaqueMap_apply, plaqueMap_apply]
    cases L.top <;> simp [speed, outward] <;> norm_num
  · rw [L.fderiv_plaque, plaqueMap_apply, plaqueMap_apply]
    have := L.side_pos c
    simp only [det3]
    norm_num
    linarith

/-- At a free end a ribbon is vertical. -/
theorem isVerticalEnd {i : Fin n} {e : Bool} (h : i ∈ range L.cut → L.top = e) :
    IsVerticalEnd (L.strand i) (fun _ => ((D.frame i).1, (D.frame i).2, 0)) e e (tubeCentre n i)
      (D.frame i) :=
  ⟨Prod.ext rfl (Prod.ext rfl (L.base_add_level h)), rfl, Filter.Eventually.of_forall fun _ =>
    ⟨rfl, rfl, rfl⟩⟩

variable [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B]

/-- The vertical ribbons, some of which end at coupons with given colours. -/
def diagram (e : ∀ c, L.graph.baseColour (fun i => (D.mark i).colour) c false ⟶
    L.graph.baseColour (fun i => (D.mark i).colour) c true) :
    Diagram (L.boundary false) (L.boundary true) where
  graph := L.graph
  colouring := ⟨fun i => (D.mark i).colour, e⟩
  strand := L.strand
  framing i _ := ((D.frame i).1, (D.frame i).2, 0)
  plaque := L.plaque
  boundary_covered f a ha := by
    obtain ⟨i, hi, rfl⟩ : a ∈ (L.boundary f).pts := by cases f <;> exact ha
    exact ⟨(i, f), (L.isFree_iff i f).2 hi, (L.isVerticalEnd hi).1⟩
  plaque_upward c q _ := L.fderiv_plaque_upward c q
  strand_contDiff i := by
    unfold strand
    fun_prop
  framing_contDiff _ := contDiff_const
  plaque_contDiff c := contDiff_const.add (L.plaqueMap c).contDiff
  framing_independent i s _ := L.linearIndependent_strand i s
  plaque_immersion c q _ := (congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ => Function.Injective A)
    (L.fderiv_plaque c q)).mpr (L.injective_plaqueMap c)
  annular_periodic _ h := absurd h (by simp [graph])
  strand_injective i j s s' _ _ h := (L.strand_injective h).imp id Or.inl
  plaque_injective c c' q q' hq hq' h := L.plaque_injective hq hq' h
  strand_plaque i c s q hs hq h := by
    obtain ⟨rfl, h1, h2⟩ := L.eq_of_strand_eq_plaque hs hq h
    exact ⟨_, _, (L.mem_legs_iff _ _ _).2 ⟨rfl, rfl⟩, h1, h2⟩
  legs_attached c e := by
    by_cases he : e = L.top
    · refine ⟨[1 / 2], (List.pairwise_singleton _ _).sortedLT, by norm_num, ?_⟩
      subst he
      have h : L.graph.legs c L.top = [(L.cut c, !L.top)] := if_pos rfl
      rw [h]
      exact .cons (L.isLegAt c) .nil
    · have h : L.graph.legs c e = [] := if_neg he
      rw [h]
      exact ⟨[], List.Pairwise.nil.sortedLT, by simp, .nil⟩
  strand_mem_openCube i s hs h := L.strand_mem hs fun e he => h e ((L.isFree_iff i e).2 he)
  plaque_mem_openCube c q hq := L.plaque_mem_openCube c hq
  free_end b hb := by
    have h := (L.isFree_iff b.1 b.2).1 hb
    refine ⟨b.2, D.endPoint b.1, ?_, rfl, ?_, L.isVerticalEnd h⟩
    · cases hb2 : b.2 <;> exact ⟨b.1, hb2 ▸ h, rfl⟩
    · change (D.mark b.1).positive = ((b.2 == (D.mark b.1).positive) == b.2)
      cases b.2 <;> cases (D.mark b.1).positive <;> rfl

section Cylinder

variable {A₀ A₁ : Set (MarkedPoint B S.surface)} (h₀ : A₀ ⊆ S.marks) (h₁ : A₁ ⊆ S.marks)
  (hA₀ : ∀ i, D.mark i ∈ A₀ ↔ (i ∈ range L.cut → L.top = false))
  (hA₁ : ∀ i, D.mark i ∈ A₁ ↔ (i ∈ range L.cut → L.top = true))
  (e : ∀ c, L.graph.baseColour (fun i => (D.mark i).colour) c false ⟶
    L.graph.baseColour (fun i => (D.mark i).colour) c true)

/-- The vertical ribbons, some of them cut, as a graph in the cylinder. -/
def cobordismGraph :
    CobordismGraph (S := partSurface S A₀ h₀) (S' := partSurface S A₁ h₁)
      (BordismB.cylinder S.surface) where
  bottom := L.boundary false
  top := L.boundary true
  diagram := L.diagram e
  nhd := D.nhd
  chart := D.chart
  isOpen_nhd := D.graph.isOpen_nhd
  support_subset_nhd := by
    rintro p ⟨hp | hp, hcube⟩
    · obtain ⟨_, ⟨i, rfl⟩, s, -, rfl⟩ := hp
      exact ⟨⟨i, CGP.tubeCentre_mem_tube n i⟩, hcube.2⟩
    · obtain ⟨_, ⟨c, rfl⟩, q, hq, rfl⟩ := hp
      exact ⟨⟨L.cut c, (L.plaque_mem c hq).1⟩, hcube.2⟩
  contMDiffOn_chart := D.graph.contMDiffOn_chart
  injOn_chart := D.graph.injOn_chart
  preservesAt_chart := D.graph.preservesAt_chart
  bottom_end := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨D.mark i, (hA₀ i).2 hi, _, D.isProductEnd_bottom i⟩
  marks_bottom p hp := by
    obtain ⟨i, rfl⟩ := D.exists_mark p (h₀ hp)
    exact ⟨_, ⟨i, (hA₀ i).1 hp, rfl⟩, _, D.isProductEnd_bottom i⟩
  top_end := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨D.mark i, (hA₁ i).2 hi, _, D.isProductEnd_top i⟩
  marks_top p hp := by
    obtain ⟨i, rfl⟩ := D.exists_mark p (h₁ hp)
    exact ⟨_, ⟨i, (hA₁ i).1 hp, rfl⟩, _, D.isProductEnd_top i⟩

/-- The colours of the coupons of the graph. -/
theorem exists_eq_of_mem_figure_snd
    {w : (unitSquare → (BordismB.cylinder S.surface).carrier) × Arrow B}
    (hw : w ∈ (L.cobordismGraph h₀ h₁ hA₀ hA₁ e).figure.2) : ∃ c, w.2 = Arrow.mk (e c) := by
  obtain ⟨-, w₀, ⟨c, rfl⟩, h, -⟩ :=
    ((L.cobordismGraph h₀ h₁ hA₀ hA₁ e).mem_figure_snd_iff w).1 hw
  exact ⟨c, h⟩

/-- At a ribbon that is not cut the drawing is the drawing of all vertical ribbons. -/
theorem figure_fst_eq {i : Fin n} (hi : i ∉ range L.cut) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    {z ∈ (L.diagram e).figure.1 | z.1 = ((tubeCentre n i).1, (tubeCentre n i).2, t)} =
      {z ∈ D.points.diagram.figure.1 | z.1 = ((tubeCentre n i).1, (tubeCentre n i).2, t)} := by
  have h : D.points.curve i t = L.strand i t := (L.strand_of_notMem hi t).symm
  have h' : D.points.velocity i t = deriv (L.strand i) t := by
    rw [(L.hasDerivAt_strand i t).deriv]
    simp [MovingPoints.velocity, MarkTubes.points, speed, hi]
  have hx : L.strand i t = ((tubeCentre n i).1, (tubeCentre n i).2, t) := h ▸ rfl
  rw [← hx, Diagram.figure_fst_at _ (τ := (1 * outward (D.mark i).positive) • deriv (L.strand i) t)
      (n := (1 : ℝ) • (((D.frame i).1, (D.frame i).2, 0) : ℝ × ℝ × ℝ) +
        (0 : ℝ) • deriv (L.strand i) t) (X := (D.mark i).colour)
      ⟨i, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩,
    Diagram.figure_fst_at]
  rw [MovingPoints.figure_diagram, ← h, ← h']
  exact ⟨i, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩

/-- **The ribbons of the graph** are the vertical ribbons that are not cut and the others, over
marked points of the same colours. -/
theorem exists_figure_fst_eq {A : Set (MarkedPoint B S.surface)} (h : A ⊆ S.marks)
    (hA : ∀ i, D.mark i ∈ A ↔ i ∉ range L.cut) :
    ∃ E, (L.cobordismGraph h₀ h₁ hA₀ hA₁ e).figure.1 =
        (verticalFigure (partSurface S A h) (cylinderPoint S.surface)).1 ∪ E ∧
      ∀ z ∈ E, ∃ p ∈ S.marks \ A, z.2.2.2 = p.colour := by
  set G := L.cobordismGraph h₀ h₁ hA₀ hA₁ e
  refine ⟨{z ∈ G.figure.1 | ∃ p ∈ S.marks \ A, z.2.2.2 = p.colour}, subset_antisymm ?_
    (union_subset ?_ fun z hz => hz.1), fun z hz => hz.2⟩
  · intro z hz
    obtain ⟨hn, w, hw, hc, rfl⟩ := (G.mem_figure_fst_iff z).1 hz
    obtain ⟨i, s, hs, a, ha, b, hb, c, e₀⟩ := id hw
    by_cases hi : i ∈ range L.cut
    · exact Or.inr ⟨hz, D.mark i, ⟨D.mark_mem i, fun h' => (hA i).1 h' hi⟩,
        congrArg (fun x => x.2.2.2) e₀⟩
    · have hs' : w.1 = ((tubeCentre n i).1, (tubeCentre n i).2, s) :=
        (congrArg Prod.fst e₀).trans (L.strand_of_notMem hi s)
      have hs1 : s ∈ Ioo (0 : ℝ) 1 := by
        rw [hs'] at hc
        exact hc.2
      have hm : pushPoint (D.chart hn) w ∈ pushPoint (D.chart hn) ''
          {v ∈ (L.diagram e).figure.1 | v.1 = ((tubeCentre n i).1, (tubeCentre n i).2, s)} :=
        mem_image_of_mem _ ⟨hw, hs'⟩
      rw [L.figure_fst_eq e hi hs, D.image_strand hn i hs1] at hm
      obtain ⟨α, hα, β, hβ, γ, e₁⟩ := hm
      exact Or.inl ⟨D.mark i, (hA i).2 hi, s, hs1, α, hα, β, hβ, γ, e₁⟩
  · rintro _ ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
    obtain ⟨i, rfl⟩ := D.exists_mark p (h hp)
    obtain ⟨w, hw, e₁⟩ := (D.image_strand (D.nhd_nonempty i) i ht).ge ⟨a, ha, b, hb, c, rfl⟩
    rw [← L.figure_fst_eq e ((hA i).1 hp) (Ioo_subset_Icc_self ht)] at hw
    exact (G.mem_figure_fst_iff _).2 ⟨D.nhd_nonempty i, w, hw.1,
      hw.2 ▸ ⟨CGP.tubeCentre_mem_openSquare n i, ht⟩, e₁⟩

end Cylinder

end CutTubes

/-- The marked points outside a set can be cut. -/
theorem exists_cutTubes_of_subset (S : DecoratedSurface B) (top : Bool)
    (A : Set (MarkedPoint B S.surface)) :
    ∃ (n : ℕ) (D : MarkTubes S n) (m : ℕ) (L : CutTubes D m), L.top = top ∧
      ∀ i, D.mark i ∈ A ↔ i ∉ range L.cut := by
  obtain ⟨n, ⟨D⟩⟩ := exists_markTubes S
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {i // D.mark i ∉ A}
  obtain ⟨L, hL, hc⟩ := exists_cutTubes D top
    (Subtype.val_injective.comp e.symm.injective)
  refine ⟨n, D, m, L, hL, fun i => ?_⟩
  rw [hc, range_comp, e.symm.range_eq_univ, image_univ, Subtype.range_coe_subtype]
  exact not_not.symm

variable [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B]

/-- The object of a marked point, the dual of its colour if the point is negative. -/
abbrev markObj {F : BordismB.ClosedOrientedManifold 2} (p : MarkedPoint B F) : B :=
  if p.positive then p.colour else (p.colour)ᘁ

namespace CutTubes

variable {D : MarkTubes S n} {m : ℕ} (L : CutTubes D m)

/-- The object at the base of a coupon to which the ribbon is attached. -/
theorem baseColour_top (c : Fin m) :
    L.graph.baseColour (fun i => (D.mark i).colour) c L.top = markObj (D.mark (L.cut c)) := by
  have h : L.graph.legs c L.top = [(L.cut c, !L.top)] := if_pos rfl
  have hu : L.graph.upward (L.cut c, !L.top) (!L.top) = (D.mark (L.cut c)).positive := by
    change (((!L.top) == (D.mark (L.cut c)).positive) == !L.top) = _
    cases L.top <;> cases (D.mark (L.cut c)).positive <;> rfl
  change tensorList ((L.graph.legs c L.top).map (L.graph.legColour _ !L.top)) = _
  rw [h]
  change (if L.graph.upward (L.cut c, !L.top) !L.top then (D.mark (L.cut c)).colour
    else ((D.mark (L.cut c)).colour)ᘁ) = _
  rw [hu]

/-- The object at the other base of a coupon. -/
theorem baseColour_not_top (c : Fin m) :
    L.graph.baseColour (fun i => (D.mark i).colour) c (!L.top) = 𝟙_ B := by
  have h : L.graph.legs c (!L.top) = [] := if_neg (by simp)
  change tensorList ((L.graph.legs c !L.top).map (L.graph.legColour _ !(!L.top))) = _
  rw [h]
  rfl

end CutTubes

variable (S : DecoratedSurface B) {A : Set (MarkedPoint B S.surface)} (hA : A ⊆ S.marks)

/-- **New marked points.**  In the cylinder over `S` there are vertical ribbons over the points of
`A`, and over every other point a ribbon that begins at a coupon, with any colours of these
coupons. -/
theorem exists_beginning (e : ∀ p ∈ S.marks \ A, 𝟙_ B ⟶ markObj p) :
    ∃ G : CobordismGraph (S := partSurface S A hA) (S' := S) (BordismB.cylinder S.surface),
      (∃ E, G.figure.1 =
          (verticalFigure (partSurface S A hA) (CGP.cylinderPoint S.surface)).1 ∪ E ∧
        ∀ z ∈ E, ∃ p ∈ S.marks \ A, z.2.2.2 = p.colour) ∧
      ∀ w ∈ G.figure.2, ∃ p, ∃ hp : p ∈ S.marks \ A, w.2 = Arrow.mk (e p hp) := by
  obtain ⟨n, D, m, L, hL, hA'⟩ := exists_cutTubes_of_subset S true A
  have hc : ∀ c, D.mark (L.cut c) ∈ S.marks \ A := fun c =>
    ⟨D.mark_mem _, fun h => (hA' _).1 h (mem_range_self c)⟩
  let f : ∀ c, L.graph.baseColour (fun i => (D.mark i).colour) c false ⟶
      L.graph.baseColour (fun i => (D.mark i).colour) c true := fun c =>
    eqToHom (by simpa [hL] using L.baseColour_not_top c) ≫ e _ (hc c) ≫
      eqToHom (by simpa [hL] using (L.baseColour_top c).symm)
  refine ⟨L.cobordismGraph hA subset_rfl (fun i => by simp [hA', hL])
    (fun i => by simp [D.mark_mem i, hL]) f, L.exists_figure_fst_eq _ _ _ _ f hA hA',
    fun w hw => ?_⟩
  obtain ⟨c, h⟩ := L.exists_eq_of_mem_figure_snd _ _ _ _ f hw
  exact ⟨_, hc c, h.trans (by simp [f])⟩

/-- **Marked points end.**  In the cylinder over `S` there are vertical ribbons over the points of
`A`, and over every other point a ribbon that ends at a coupon, with any colours of these
coupons. -/
theorem exists_ending (e : ∀ p ∈ S.marks \ A, markObj p ⟶ 𝟙_ B) :
    ∃ G : CobordismGraph (S := S) (S' := partSurface S A hA) (BordismB.cylinder S.surface),
      (∃ E, G.figure.1 =
          (verticalFigure (partSurface S A hA) (CGP.cylinderPoint S.surface)).1 ∪ E ∧
        ∀ z ∈ E, ∃ p ∈ S.marks \ A, z.2.2.2 = p.colour) ∧
      ∀ w ∈ G.figure.2, ∃ p, ∃ hp : p ∈ S.marks \ A, w.2 = Arrow.mk (e p hp) := by
  obtain ⟨n, D, m, L, hL, hA'⟩ := exists_cutTubes_of_subset S false A
  have hc : ∀ c, D.mark (L.cut c) ∈ S.marks \ A := fun c =>
    ⟨D.mark_mem _, fun h => (hA' _).1 h (mem_range_self c)⟩
  let f : ∀ c, L.graph.baseColour (fun i => (D.mark i).colour) c false ⟶
      L.graph.baseColour (fun i => (D.mark i).colour) c true := fun c =>
    eqToHom (by simpa [hL] using L.baseColour_top c) ≫ e _ (hc c) ≫
      eqToHom (by simpa [hL] using (L.baseColour_not_top c).symm)
  refine ⟨L.cobordismGraph subset_rfl hA (fun i => by simp [D.mark_mem i, hL])
    (fun i => by simp [hA', hL]) f, L.exists_figure_fst_eq _ _ _ _ f hA hA', fun w hw => ?_⟩
  obtain ⟨c, h⟩ := L.exists_eq_of_mem_figure_snd _ _ _ _ f hw
  exact ⟨_, hc c, h.trans (by simp [f])⟩

end FurtherTheorems.GeneralisedOrbifolds

end
