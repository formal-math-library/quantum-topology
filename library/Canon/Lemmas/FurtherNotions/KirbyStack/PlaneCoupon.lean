/-
A coupon between two graphs in the plane of the centres.
-/
import Canon.Lemmas.RibbonGraph.Eval.Drawing.CouponDrawing
import Canon.Lemmas.RibbonGraph.PlanarDrawing

/-!
# A coupon between two graphs

A coupon is drawn in the plane of the centres of the cube: its bases are graphs over its width, its
sides are vertical, and its legs run up from the bottom of the cube to the lower base and from the
upper base to the top of the cube.

## Main definitions

* `FurtherNotions.KirbyStack.PlaneCoupon`: the square and the curves.
* `FurtherNotions.KirbyStack.PlaneCoupon.IsGood`: they form a ribbon diagram.

## Main results

* `FurtherNotions.KirbyStack.PlaneCoupon.IsGood.exists_diagram`: the diagram.
* `FurtherNotions.KirbyStack.PlaneCoupon.presentedVal_eq_of_family`: its value does not change along
  smooth families.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace FurtherNotions.KirbyStack

variable {C : Type u}

/-- The side of the coupon on which a leg lies, `true` above it. -/
abbrev side {X Y : FreeMonoidalCategory (C × Bool)} (p : Leg X Y) : Bool := p.isRight

/-- A square between two graphs over its width and the curves of its legs, in the plane of the
centres. -/
structure PlaneCoupon (X Y : FreeMonoidalCategory (C × Bool)) where
  /-- The horizontal coordinates of the legs. -/
  place : Leg X Y → ℝ → ℝ
  /-- The heights of the legs. -/
  height : Leg X Y → ℝ → ℝ
  /-- The horizontal coordinate of the square. -/
  across : ℝ → ℝ
  /-- Half the height of the square over a point of its width. -/
  half : ℝ → ℝ
  /-- The height of the middle of the square. -/
  middle : ℝ

namespace PlaneCoupon

variable {X Y : FreeMonoidalCategory (C × Bool)} (P : PlaneCoupon X Y)

/-- The square. -/
def square (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, P.across q.1, P.middle + (2 * q.2 - 1) * P.half q.1)

/-- The curve of a leg. -/
def curve (p : Leg X Y) (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, P.place p s, P.height p s)

/-- The square and the curves form a ribbon diagram, with the free ends of the legs over the points
`yA` at the bottom and `yB` at the top. -/
structure IsGood (yA : Fin (ends X).length → ℝ) (yB : Fin (ends Y).length → ℝ) : Prop where
  contDiff_place : ∀ p, ContDiff ℝ ∞ (P.place p)
  contDiff_height : ∀ p, ContDiff ℝ ∞ (P.height p)
  contDiff_across : ContDiff ℝ ∞ P.across
  contDiff_half : ContDiff ℝ ∞ P.half
  deriv_across_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv P.across x
  half_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P.half x
  across_mem : ∀ x ∈ Icc (0 : ℝ) 1, P.across x ∈ Ioo (0 : ℝ) 1
  half_lt : ∀ x ∈ Icc (0 : ℝ) 1, P.half x < P.middle ∧ P.middle + P.half x < 1
  deriv_height_pos : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (P.height p) s
  place_mem : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, P.place p s ∈ Ioo (0 : ℝ) 1
  height_free : ∀ p, P.height p (level (side p)) = level (side p)
  height_side : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, 0 < outward (side p) * (P.height p s - P.middle)
  eq_of_curve_eq : ∀ p p', side p = side p' → ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    P.place p s = P.place p' s' → P.height p s = P.height p' s' → p = p'
  exists_attached : ∃ x : Leg X Y → ℝ, (∀ p, x p ∈ Ioo (0 : ℝ) 1) ∧
    StrictMono (fun j => x (Sum.inl j)) ∧ StrictMono (fun j => x (Sum.inr j)) ∧
    ∀ p, P.place p (level !(side p)) = P.across (x p) ∧
      P.height p (level !(side p)) = P.middle + outward (side p) * P.half (x p) ∧
      outward (side p) * (deriv (P.place p) (level !(side p)) * deriv P.half (x p)) <
        deriv (P.height p) (level !(side p)) * deriv P.across (x p)
  eq_level : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, P.place p s = P.across x →
    |P.height p s - P.middle| ≤ P.half x → s = level !(side p)
  place_free : ∀ p, ∀ᶠ s in 𝓝[Icc 0 1] (level (side p)), P.place p s = Sum.elim yA yB p

variable {P} in
/-- The derivative of the curve of a leg. -/
theorem deriv_curve (p : Leg X Y) (hp : ContDiff ℝ ∞ (P.place p)) (hh : ContDiff ℝ ∞ (P.height p))
    (s : ℝ) : deriv (P.curve p) s = (0, deriv (P.place p) s, deriv (P.height p) s) :=
  ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk (((hp.differentiable (by simp)) s).hasDerivAt.prodMk
    ((hh.differentiable (by simp)) s).hasDerivAt)).deriv

variable {P} in
/-- The differential of the square. -/
theorem fderiv_square (ha : ContDiff ℝ ∞ P.across) (hh : ContDiff ℝ ∞ P.half) (q w : ℝ × ℝ) :
    fderiv ℝ P.square q w = (0, deriv P.across q.1 * w.1,
      (2 * q.2 - 1) * (deriv P.half q.1 * w.1) + 2 * w.2 * P.half q.1) := by
  have h1 := ((ha.differentiable (by simp)) q.1).hasDerivAt.comp_hasFDerivAt q
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have h2 := ((hh.differentiable (by simp)) q.1).hasDerivAt.comp_hasFDerivAt q
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have h3 : HasFDerivAt (fun q : ℝ × ℝ => 2 * q.2 - 1) ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      q := (hasFDerivAt_snd.const_mul 2).sub_const 1
  have h : HasFDerivAt P.square _ q :=
    (hasFDerivAt_const (1 / 2 : ℝ) q).prodMk (h1.prodMk ((h3.mul h2).const_add P.middle))
  rw [h.fderiv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp
  · simp
    ring

section

variable {yA : Fin (ends X).length → ℝ} {yB : Fin (ends Y).length → ℝ}

variable {P} in
/-- The height increases along every leg. -/
theorem IsGood.strictMonoOn_height (h : P.IsGood yA yB) (p : Leg X Y) :
    StrictMonoOn (P.height p) (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) (h.contDiff_height p).continuous.continuousOn
    fun s hs => h.deriv_height_pos p s (interior_subset hs)

variable {P} in
/-- The horizontal coordinate increases along the width of the square. -/
theorem IsGood.strictMonoOn_across (h : P.IsGood yA yB) : StrictMonoOn P.across (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) h.contDiff_across.continuous.continuousOn
    fun s hs => h.deriv_across_pos s (interior_subset hs)

variable {P} in
/-- The heights of a leg, but for its free end, lie strictly between those of the faces. -/
theorem IsGood.height_mem (h : P.IsGood yA yB) (p : Leg X Y) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hne : s ≠ level (side p)) : P.height p s ∈ Ioo (0 : ℝ) 1 := by
  have h0 := h.half_lt 0 (by simp)
  have h1 := h.half_pos 0 (by simp)
  have h2 := h.height_free p
  have h3 := h.height_side p s hs
  rcases p with j | j
  · simp only [side, Sum.isRight_inl, level, outward, Bool.false_eq_true, if_false] at *
    have h4 := h.strictMonoOn_height (Sum.inl j) (by simp) hs (lt_of_le_of_ne hs.1 hne.symm)
    constructor <;> linarith
  · simp only [side, Sum.isRight_inr, level, outward, if_true] at *
    have h4 := h.strictMonoOn_height (Sum.inr j) hs (by simp) (lt_of_le_of_ne hs.2 hne)
    constructor <;> linarith

/-- The end of a leg on the side where the leg lies is free. -/
theorem isFree_side (p : Leg X Y) :
    (RibbonDiagramB.couponGraph X Y).IsFree (legEquivFin X Y p, side p) :=
  ⟨rfl, fun c top hm => by
    have := (mem_couponGraph_legs X Y).1 hm
    rw [mem_legList_iff] at this
    rcases p with j | j <;> simp [side] at this⟩

/-- The other end of a leg is attached to the coupon. -/
theorem mem_legs_not_side (p : Leg X Y) (c : Fin (RibbonDiagramB.couponGraph X Y).coupons) :
    (legEquivFin X Y p, !(side p)) ∈ (RibbonDiagramB.couponGraph X Y).legs c (side p) := by
  refine (mem_couponGraph_legs X Y).2 (mem_legList_iff.2 ?_)
  rcases p with j | j <;> simp [side]

/-- If an end of a leg is free, it is the one on the side where the leg lies. -/
theorem eq_side_of_isFree {p : Leg X Y} {e : Bool}
    (h : (RibbonDiagramB.couponGraph X Y).IsFree (legEquivFin X Y p, e)) : e = side p := by
  by_contra he
  obtain rfl : e = !(side p) := by
    revert he
    cases e <;> cases side p <;> simp
  exact h.2 (0 : Fin 1) _ (mem_legs_not_side p _)

end

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The data of the drawing, with the coupon coloured by `g`. -/
def shape (g : obj X ⟶ obj Y) : Shape C :=
  Shape.mk (RibbonDiagramB.couponGraph X Y) (couponDrawing g).colouring
    (fun i => P.curve ((legEquivFin X Y).symm i)) (fun _ _ => (1, 0, 0)) (fun _ => P.square)

variable {P} {A B : Boundary C} {yA : Fin (ends X).length → ℝ} {yB : Fin (ends Y).length → ℝ}

/-- **The square and the curves form a ribbon diagram.** -/
theorem IsGood.exists_diagram (h : P.IsGood yA yB) (g : obj X ⟶ obj Y)
    (hA : A.pts = range fun j => (((1 : ℝ) / 2, yA j), ((1 : ℝ), (0 : ℝ)), rowEnd X j))
    (hB : B.pts = range fun j => (((1 : ℝ) / 2, yB j), ((1 : ℝ), (0 : ℝ)), rowEnd Y j)) :
    ∃ D : Diagram A B, D.shape = P.shape g := by
  have hc := fun p => deriv_curve p (h.contDiff_place p) (h.contDiff_height p)
  have hsq := fderiv_square h.contDiff_across h.contDiff_half
  have hq0 : ∀ top : Bool, 2 * level top - 1 = outward top := fun top => by
    cases top <;> norm_num [level, outward]
  have hcontsq : ContDiff ℝ ∞ P.square :=
    contDiff_const.prodMk ((h.contDiff_across.comp contDiff_fst).prodMk (contDiff_const.add
      (((contDiff_const.mul contDiff_snd).sub contDiff_const).mul
        (h.contDiff_half.comp contDiff_fst))))
  have hcontc : ∀ p, ContDiff ℝ ∞ (P.curve p) := fun p =>
    contDiff_const.prodMk ((h.contDiff_place p).prodMk (h.contDiff_height p))
  obtain ⟨x, hx, hxA, hxB, hatt⟩ := h.exists_attached
  have hfreeEnd : ∀ p : Leg X Y, P.curve p (level (side p)) =
      (1 / 2, Sum.elim yA yB p, level (side p)) := fun p => by
    have h1 := (h.place_free p).self_of_nhdsWithin (level_mem_Icc _)
    rw [curve, h1, h.height_free]
  have hpt : ∀ p : Leg X Y, ∃ a ∈ (if side p then B else A).pts,
      a = (((1 : ℝ) / 2, Sum.elim yA yB p), ((1 : ℝ), (0 : ℝ)), legCol p, legDir p) := fun p => by
    rcases p with j | j
    · exact ⟨_, hA ▸ mem_range_self j, rfl⟩
    · exact ⟨_, hB ▸ mem_range_self j, rfl⟩
  refine ⟨{
    graph := RibbonDiagramB.couponGraph X Y
    colouring := (couponDrawing g).colouring
    strand := fun i => P.curve ((legEquivFin X Y).symm i)
    framing := fun _ _ => (1, 0, 0)
    plaque := fun _ => P.square
    boundary_covered := ?_
    plaque_upward := ?_
    strand_contDiff := fun i => hcontc _
    framing_contDiff := fun _ => contDiff_const
    plaque_contDiff := fun _ => hcontsq
    framing_independent := ?_
    plaque_immersion := ?_
    annular_periodic := fun _ hr => by simp [RibbonDiagramB.couponGraph] at hr
    strand_injective := ?_
    plaque_injective := ?_
    strand_plaque := ?_
    legs_attached := ?_
    strand_mem_openCube := ?_
    plaque_mem_openCube := ?_
    free_end := ?_ }, rfl⟩
  · intro top a ha
    obtain ⟨p, hp, rfl⟩ : ∃ p : Leg X Y, side p = top ∧
        a = (((1 : ℝ) / 2, Sum.elim yA yB p), ((1 : ℝ), (0 : ℝ)), legCol p, legDir p) := by
      cases top
      · obtain ⟨j, rfl⟩ : a ∈ range _ := hA ▸ ha
        exact ⟨Sum.inl j, rfl, rfl⟩
      · obtain ⟨j, rfl⟩ : a ∈ range _ := hB ▸ ha
        exact ⟨Sum.inr j, rfl, rfl⟩
    refine ⟨_, isFree_side p, ?_⟩
    show P.curve ((legEquivFin X Y).symm (legEquivFin X Y p)) _ = _
    rw [Equiv.symm_apply_apply, hfreeEnd, hp]
  · intro c q hq
    rw [hsq]
    have := h.half_pos q.1 hq.1
    simpa using this
  · intro i s hs
    rw [hc]
    refine PlanarCurves.linearIndependent_inPlane fun h0 => ?_
    exact (h.deriv_height_pos _ s hs).ne' (congrArg Prod.snd h0)
  · intro c q hq
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    rw [hsq] at hw
    obtain ⟨-, hw'⟩ := Prod.mk.inj hw
    obtain ⟨h1, h2⟩ := Prod.mk.inj hw'
    have h3 : w.1 = 0 := (mul_eq_zero.1 h1).resolve_left (h.deriv_across_pos q.1 hq.1).ne'
    rw [h3, mul_zero, mul_zero, zero_add] at h2
    have h4 : 2 * w.2 = 0 := (mul_eq_zero.1 h2).resolve_right (h.half_pos q.1 hq.1).ne'
    exact Prod.ext h3 (by simpa using h4)
  · intro i i' s s' hs hs' e
    obtain ⟨p, rfl⟩ := (legEquivFin X Y).surjective i
    obtain ⟨p', rfl⟩ := (legEquivFin X Y).surjective i'
    simp only [Equiv.symm_apply_apply] at e
    obtain ⟨-, e'⟩ := Prod.mk.inj e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e'
    have h1 := h.height_side p s hs
    have h2 := h.height_side p' s' hs'
    rw [← e2] at h2
    have hpp : side p = side p' := by
      by_contra hne
      revert h1 h2 hne
      cases side p <;> cases side p' <;> simp [outward] <;> intros <;> linarith
    obtain rfl := h.eq_of_curve_eq p p' hpp s hs s' hs' e1 e2
    exact ⟨rfl, Or.inl ((h.strictMonoOn_height p).injOn hs hs' e2)⟩
  · intro c c' q q' hq hq' e
    obtain ⟨-, e'⟩ := Prod.mk.inj e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e'
    have h1 := h.strictMonoOn_across.injOn hq.1 hq'.1 e1
    rw [h1] at e2
    have h2 := mul_right_cancel₀ (h.half_pos q'.1 hq'.1).ne' (add_left_cancel e2)
    exact ⟨Subsingleton.elim (α := Fin 1) c c', Prod.ext h1 (by linarith)⟩
  · intro i c s q hs hq e
    obtain ⟨p, rfl⟩ := (legEquivFin X Y).surjective i
    rw [Equiv.symm_apply_apply] at e
    obtain ⟨-, e'⟩ := Prod.mk.inj e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e'
    have hpos := h.half_pos q.1 hq.1
    have h1 : |P.height p s - P.middle| ≤ P.half q.1 := by
      rw [e2, add_sub_cancel_left, abs_mul, abs_of_pos hpos]
      refine mul_le_of_le_one_left hpos.le (abs_le.2 ⟨?_, ?_⟩) <;> linarith [hq.2.1, hq.2.2]
    have h2 := h.eq_level p s hs q.1 hq.1 e1 h1
    refine ⟨!(side p), side p, mem_legs_not_side p c, h2, ?_⟩
    obtain ⟨h3, h4, -⟩ := hatt p
    rw [h2, h3] at e1
    have h5 := h.strictMonoOn_across.injOn (Ioo_subset_Icc_self (hx p)) hq.1 e1
    rw [h2, h4, h5] at e2
    have h6 := mul_right_cancel₀ hpos.ne' (add_left_cancel e2)
    rw [← hq0] at h6
    linarith
  · intro c top
    have key : ∀ {n : ℕ} (F : Fin n → Leg X Y), (∀ j, side (F j) = top) →
        StrictMono (fun j => x (F j)) →
        ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧ List.Forall₂
          (fun b y => IsLegAt (P.curve ((legEquivFin X Y).symm b.1)) (fun _ => (1, 0, 0)) P.square
            b.2 top y) ((List.ofFn fun j => (F j, !top)).map fun z => (legEquivFin X Y z.1, z.2))
              xs := by
      intro n F hF hmono
      refine ⟨List.ofFn fun j => x (F j), List.sortedLT_ofFn_iff.2 hmono, fun y hy => ?_, ?_⟩
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
        exact hx _
      · rw [List.map_ofFn]
        refine forall₂_ofFn fun j => ?_
        show IsLegAt (P.curve ((legEquivFin X Y).symm (legEquivFin X Y (F j))))
          (fun _ => (1, 0, 0)) P.square (!top) top (x (F j))
        rw [Equiv.symm_apply_apply]
        obtain ⟨h1, h2, h3⟩ := hatt (F j)
        rw [hF j] at h1 h2 h3
        have hxj := Ioo_subset_Icc_self (hx (F j))
        have ha := h.deriv_across_pos _ hxj
        have hh := h.half_pos _ hxj
        have ho : outward top * outward top = 1 := by cases top <;> simp [outward]
        have ho' : -outward (!top) = outward top := by cases top <;> simp [outward]
        refine ⟨?_, ⟨outward top * deriv (P.place (F j)) (level !top) / deriv P.across (x (F j)),
          (deriv (P.height (F j)) (level !top) - outward top * (deriv (P.place (F j)) (level !top) *
            deriv P.half (x (F j))) / deriv P.across (x (F j))) / (2 * P.half (x (F j))),
          ?_, ?_⟩, ?_⟩
        · rw [curve, h1, h2, square, hq0]
        · refine div_pos (sub_pos.2 ?_) (by linarith)
          rw [div_lt_iff₀ ha]
          exact h3
        · rw [hc, hsq, hsq, ho', hq0]
          refine Prod.ext (by simp) (Prod.ext ?_ ?_)
          · simp
            field_simp
          · simp
            field_simp
            linear_combination (outward top * 0) * ho
        · rw [hsq, hsq]
          simpa [det3] using mul_pos ha (mul_pos two_pos hh)
    have hlegs : (RibbonDiagramB.couponGraph X Y).legs c top =
        (legList X Y top).map fun z => (legEquivFin X Y z.1, z.2) := rfl
    rw [hlegs]
    cases top
    · exact key Sum.inl (fun _ => rfl) hxA
    · exact key Sum.inr (fun _ => rfl) hxB
  · intro i s hs hf
    obtain ⟨p, rfl⟩ := (legEquivFin X Y).surjective i
    rw [Equiv.symm_apply_apply]
    exact PlanarCurves.mk_mem_openCube
      ⟨h.place_mem p s hs, h.height_mem p hs (hf _ (isFree_side p))⟩
  · intro c q hq
    obtain ⟨h1, h2⟩ := h.half_lt q.1 hq.1
    have h3 := h.half_pos q.1 hq.1
    refine PlanarCurves.mk_mem_openCube ⟨h.across_mem q.1 hq.1, ?_⟩
    obtain ⟨h4, h5⟩ := hq.2
    show P.middle + (2 * q.2 - 1) * P.half q.1 ∈ Ioo (0 : ℝ) 1
    constructor <;> nlinarith
  · rintro ⟨i, e⟩ he
    obtain ⟨p, rfl⟩ := (legEquivFin X Y).surjective i
    obtain rfl := eq_side_of_isFree he
    obtain ⟨a, ha, rfl⟩ := hpt p
    refine ⟨side p, _, ha, ?_, ?_, ?_⟩
    · show legCol ((legEquivFin X Y).symm (legEquivFin X Y p)) = _
      rw [Equiv.symm_apply_apply]
    · show _ = ((side p == legDir ((legEquivFin X Y).symm (legEquivFin X Y p))) == side p)
      rw [Equiv.symm_apply_apply]
      cases side p <;> cases legDir p <;> rfl
    · show IsVerticalEnd (P.curve ((legEquivFin X Y).symm (legEquivFin X Y p))) _ _ _ _ _
      rw [Equiv.symm_apply_apply]
      refine ⟨hfreeEnd p, rfl, ?_⟩
      filter_upwards [h.place_free p] with s hs using ⟨rfl, hs, rfl⟩

/-- The figure of the drawing. -/
theorem figure_of_shape (g : obj X ⟶ obj Y) {D : Diagram A B} (hD : D.shape = P.shape g) :
    D.figure = (⨆ p, curveFigure (P.curve p) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
        (outward (legDir p)) (legCol p)) ⊔
      (∅, {(unitSquare.domRestrict P.square, Arrow.mk ((rowIso X).hom ≫ g ≫ (rowIso Y).inv))}) := by
  rw [← D.ofShape_eq _ hD]
  refine Prod.ext ?_ ?_
  · ext z
    simp only [Prod.fst_sup, Prod.fst_iSup, Set.sup_eq_union, Set.iSup_eq_iUnion, union_empty,
      mem_iUnion]
    exact (legEquivFin X Y).symm.exists_congr_left.trans (by
      simp only [Equiv.symm_symm]
      exact exists_congr fun p => by
        have key : ∀ p' : Leg X Y, p' = p →
            (z ∈ (curveFigure (P.curve p') (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
              (outward (legDir p')) (legCol p')).1 ↔
            z ∈ (curveFigure (P.curve p) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
              (outward (legDir p)) (legCol p)).1) :=
          fun p' e => by subst e; exact Iff.rfl
        exact key _ (Equiv.symm_apply_apply _ p))
  · simp only [Prod.snd_sup, Prod.snd_iSup, curveFigure, curveFigureOn_snd, Set.sup_eq_union,
      Set.iSup_eq_iUnion, iUnion_empty, empty_union]
    have : Nonempty (Fin 1) := ⟨0⟩
    refine (congrArg range ?_).trans (range_const (ι := Fin 1))
    funext c
    exact Prod.ext rfl (Assembly.arrow_mk_eqToHom _ _ _)

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The value is constant along smooth families of drawings.** -/
theorem presentedVal_eq_of_family (hθ : TensorCat.IsRibbon θ) (P : ℝ → PlaneCoupon X Y)
    (hplace : ∀ p, ContDiff ℝ ∞ fun z : ℝ × ℝ => (P z.1).place p z.2)
    (hheight : ∀ p, ContDiff ℝ ∞ fun z : ℝ × ℝ => (P z.1).height p z.2)
    (hacross : ContDiff ℝ ∞ fun z : ℝ × ℝ => (P z.1).across z.2)
    (hhalf : ContDiff ℝ ∞ fun z : ℝ × ℝ => (P z.1).half z.2)
    (hmiddle : ContDiff ℝ ∞ fun u => (P u).middle)
    (hP : ∀ u ∈ Icc (0 : ℝ) 1, (P u).IsGood yA yB) (g : obj X ⟶ obj Y)
    (hA : A.pts = range fun j => (((1 : ℝ) / 2, yA j), ((1 : ℝ), (0 : ℝ)), rowEnd X j))
    (hB : B.pts = range fun j => (((1 : ℝ) / 2, yB j), ((1 : ℝ), (0 : ℝ)), rowEnd Y j))
    (hA' : A.IsCentred) (hB' : B.IsCentred) {D D' : Diagram A B} (hD : D.shape = (P 0).shape g)
    (hD' : D'.shape = (P 1).shape g) :
    D.presentedVal hθ hA' hB' = D'.presentedVal hθ hA' hB' := by
  set c : ℝ → ℝ := smoothStep 0 1
  have hc : ∀ u, c u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  have hc0 : c 0 = 0 := smoothStep_of_le zero_lt_one le_rfl
  have hc1 : c 1 = 1 := smoothStep_of_ge zero_lt_one le_rfl
  have hcc : ContDiff ℝ ∞ c := contDiff_smoothStep 0 1
  have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ => (c z.1, z.2) :=
    (hcc.comp contDiff_fst).prodMk contDiff_snd
  have h3 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => (c z.1, z.2.1) :=
    (hcc.comp contDiff_fst).prodMk contDiff_snd.fst
  let F : Diagram.Family A B univ :=
    { graph := RibbonDiagramB.couponGraph X Y
      colouring := (couponDrawing g).colouring
      strand := fun i z => (P (c z.1)).curve ((legEquivFin X Y).symm i) z.2
      framing := fun _ _ => (1, 0, 0)
      plaque := fun _ z => (P (c z.1)).square z.2
      strand_contDiffOn := fun i =>
        (contDiff_const.prodMk (((hplace _).comp h2).prodMk ((hheight _).comp h2))).contDiffOn
      framing_contDiffOn := fun _ => contDiffOn_const
      plaque_contDiffOn := fun _ => (contDiff_const.prodMk ((hacross.comp h3).prodMk
        ((hmiddle.comp (hcc.comp contDiff_fst)).add (((contDiff_const.mul contDiff_snd.snd).sub
          contDiff_const).mul (hhalf.comp h3))))).contDiffOn
      exists_diagram := fun u _ => (hP _ (hc u)).exists_diagram g hA hB }
  have e0 : D = F.diagram 0 (mem_univ _) := F.eq_diagram _ (hD.trans (by
    simp only [F, Diagram.Family.shapeAt, shape, hc0]))
  have e1 : D' = F.diagram 1 (mem_univ _) := F.eq_diagram _ (hD'.trans (by
    simp only [F, Diagram.Family.shapeAt, shape, hc1]))
  rw [e0, e1]
  exact Diagram.Family.presentedVal_eq hθ hA' hB' univ F isOpen_univ ordConnected_univ
    (fun _ => rfl) 0 1 (mem_univ _) (mem_univ _)

end PlaneCoupon

end FurtherNotions.KirbyStack

end
