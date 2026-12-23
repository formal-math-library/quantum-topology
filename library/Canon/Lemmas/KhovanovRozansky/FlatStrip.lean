import Canon.Topology.Knot.Khovanov.Cobordism
import Canon.Topology.Knot.Khovanov.Cobordism.Corners
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Straight arcs in the ball and flat strips over them

The simplest tangle in a ball is a straight arc, and the simplest surface in the product of the
ball with an interval is a flat strip over a straight arc.  This file collects what is needed to
show that these are a tangle and a tangle cobordism: straight paths, maps on the space of a
one-manifold that are given on its arcs, the interior of the unit ball, and, for the part
`KhovanovRozansky.FlatStrip.rect A T` of the plane `y = z = 0` of `ℝ³ × ℝ` over a set `A` of
abscissae and a set `T` of times, its charts, its orientation and the tangent cone of a straight
arc at one of its points.
-/

open Set Topology

namespace KhovanovRozansky.FlatStrip

/-! ### Intervals -/

/-- An open interval of the real line is homeomorphic to the real line. -/
theorem nonempty_homeomorph_Ioo {a b : ℝ} (hab : a < b) : Nonempty (Ioo a b ≃ₜ ℝ) := by
  have h2 : (2 / (b - a) : ℝ) ≠ 0 := div_ne_zero two_ne_zero (sub_pos.2 hab).ne'
  have hba : 0 < b - a := sub_pos.2 hab
  refine ⟨(Homeomorph.subtype (affineHomeomorph (2 / (b - a)) (-(a + b) / (b - a)) h2)
    (q := fun y => y ∈ Metric.ball (0 : ℝ) 1) fun x => ?_).trans Homeomorph.unitBall.symm⟩
  rw [Real.ball_eq_Ioo]
  show x ∈ Ioo a b ↔ 2 / (b - a) * x + -(a + b) / (b - a) ∈ Ioo (0 - 1 : ℝ) (0 + 1)
  have e : 2 / (b - a) * x + -(a + b) / (b - a) = (2 * x - a - b) / (b - a) := by
    field_simp
    ring
  rw [e, mem_Ioo, mem_Ioo, lt_div_iff₀ hba, div_lt_iff₀ hba]
  constructor
  · rintro ⟨h, h'⟩
    constructor <;> linarith
  · rintro ⟨h, h'⟩
    constructor <;> linarith

/-- A half-open interval of the real line, in the coordinate `k (x - x₀)` the interval `[0, 1)`,
is homeomorphic to the closed half line, the end `x₀` going to `0`. -/
noncomputable def halfOpenHomeomorph (k x₀ : ℝ) (hk : k ≠ 0) :
    {x : ℝ | 0 ≤ k * (x - x₀) ∧ k * (x - x₀) < 1} ≃ₜ Ici (0 : ℝ) where
  toFun x := ⟨k * (x.1 - x₀) / (1 - k * (x.1 - x₀)), div_nonneg x.2.1 (by linarith [x.2.2])⟩
  invFun r := ⟨x₀ + r.1 / (1 + r.1) / k, by
    have hr : (0 : ℝ) ≤ r.1 := r.2
    have e : k * (x₀ + r.1 / (1 + r.1) / k - x₀) = r.1 / (1 + r.1) := by
      field_simp
      ring
    show 0 ≤ k * (x₀ + r.1 / (1 + r.1) / k - x₀) ∧ k * (x₀ + r.1 / (1 + r.1) / k - x₀) < 1
    rw [e]
    exact ⟨div_nonneg hr (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩⟩
  left_inv x := by
    have h1 : (1 : ℝ) - k * (x.1 - x₀) ≠ 0 := by linarith [x.2.2]
    refine Subtype.ext ?_
    show x₀ + k * (x.1 - x₀) / (1 - k * (x.1 - x₀)) / (1 + k * (x.1 - x₀) / (1 - k * (x.1 - x₀)))
      / k = x.1
    have e : 1 + k * (x.1 - x₀) / (1 - k * (x.1 - x₀)) = 1 / (1 - k * (x.1 - x₀)) := by
      field_simp
      ring
    rw [e]
    field_simp
    ring
  right_inv r := by
    have hr : (0 : ℝ) ≤ r.1 := r.2
    have h1 : (1 : ℝ) + r.1 ≠ 0 := by linarith
    refine Subtype.ext ?_
    show k * (x₀ + r.1 / (1 + r.1) / k - x₀) / (1 - k * (x₀ + r.1 / (1 + r.1) / k - x₀)) = r.1
    have e : k * (x₀ + r.1 / (1 + r.1) / k - x₀) = r.1 / (1 + r.1) := by
      field_simp
      ring
    rw [e]
    field_simp
    ring
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun x => ?_) _
    linarith [x.2.2]
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.add continuous_const (Continuous.div_const
      (Continuous.div (by fun_prop) (by fun_prop) fun r => ?_) _)) _
    have hr : (0 : ℝ) ≤ r.1 := r.2
    linarith

/-- The homeomorphism of a half-open interval with the closed half line takes its end to `0`. -/
theorem halfOpenHomeomorph_apply_of_eq (k x₀ : ℝ) (hk : k ≠ 0)
    (x : {x : ℝ | 0 ≤ k * (x - x₀) ∧ k * (x - x₀) < 1}) (hx : x.1 = x₀) :
    ((halfOpenHomeomorph k x₀ hk x : Ici (0 : ℝ)) : ℝ) = 0 := by
  show k * (x.1 - x₀) / (1 - k * (x.1 - x₀)) = 0
  rw [hx, sub_self, mul_zero, zero_div]

/-! ### Flat strips -/

/-- The part of the plane `y = z = 0` of `ℝ³ × ℝ` over a set `A` of abscissae and a set `T` of
times. -/
def rect (A T : Set ℝ) : Set (((ℝ × ℝ) × ℝ) × ℝ) :=
  {q | q.1.1.2 = 0 ∧ q.1.2 = 0 ∧ q.1.1.1 ∈ A ∧ q.2 ∈ T}

/-- The point of the plane `y = z = 0` with the abscissa `x` at the time `t`. -/
def pt (x t : ℝ) : ((ℝ × ℝ) × ℝ) × ℝ := (((x, 0), 0), t)

/-- The point `pt x t` lies in `rect A T` if and only if `x ∈ A` and `t ∈ T`. -/
theorem pt_mem_rect {A T : Set ℝ} {x t : ℝ} : pt x t ∈ rect A T ↔ x ∈ A ∧ t ∈ T :=
  ⟨fun h => h.2.2, fun h => ⟨rfl, rfl, h⟩⟩

/-- A point of `rect A T` is the point `pt` of its abscissa and its time. -/
theorem eq_pt_of_mem_rect {A T : Set ℝ} {q : ((ℝ × ℝ) × ℝ) × ℝ} (hq : q ∈ rect A T) :
    q = pt q.1.1.1 q.2 :=
  Prod.ext (Prod.ext (Prod.ext rfl hq.1) hq.2.1) rfl

/-- The map `(x, t) ↦ pt x t` is continuous. -/
theorem continuous_pt : Continuous fun v : ℝ × ℝ => pt v.1 v.2 := by
  unfold pt
  fun_prop

/-- A flat strip is the product of its abscissae and its times. -/
def rectHomeomorph (A T : Set ℝ) : rect A T ≃ₜ A × T where
  toFun q := (⟨q.1.1.1.1, q.2.2.2.1⟩, ⟨q.1.2, q.2.2.2.2⟩)
  invFun v := ⟨pt v.1.1 v.2.1, pt_mem_rect.2 ⟨v.1.2, v.2.2⟩⟩
  left_inv q := Subtype.ext (eq_pt_of_mem_rect q.2).symm
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    unfold pt
    fun_prop

/-- The set `rect A T` is the image of `A ×ˢ T` under the map `(x, t) ↦ pt x t`. -/
theorem rect_eq_image (A T : Set ℝ) : rect A T = (fun v : ℝ × ℝ => pt v.1 v.2) '' A ×ˢ T := by
  ext q
  constructor
  · intro hq
    exact ⟨(q.1.1.1, q.2), ⟨hq.2.2.1, hq.2.2.2⟩, (eq_pt_of_mem_rect hq).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact pt_mem_rect.2 hv

/-- A flat strip over compact sets is compact. -/
theorem isCompact_rect {A T : Set ℝ} (hA : IsCompact A) (hT : IsCompact T) :
    IsCompact (rect A T) := by
  rw [rect_eq_image]
  exact (hA.prod hT).image continuous_pt

/-- A flat strip over open intervals is not closed. -/
theorem not_isClosed_rect_Ioo {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ¬ IsClosed (rect (Ioo a b) (Ioo c d)) := by
  intro h
  have h1 : IsClosed ((fun x : ℝ => pt x ((c + d) / 2)) ⁻¹' rect (Ioo a b) (Ioo c d)) :=
    h.preimage (by unfold pt; fun_prop)
  have h2 : (fun x : ℝ => pt x ((c + d) / 2)) ⁻¹' rect (Ioo a b) (Ioo c d) = Ioo a b := by
    ext x
    rw [mem_preimage, pt_mem_rect]
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, by constructor <;> linarith⟩⟩
  rw [h2] at h1
  have h3 := h1.closure_eq
  rw [closure_Ioo hab.ne] at h3
  exact (h3 ▸ left_mem_Icc.2 hab.le : a ∈ Ioo a b).1.false

/-- A flat strip over open intervals is homeomorphic to the plane. -/
theorem nonempty_homeomorph_rect_Ioo {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    Nonempty (rect (Ioo a b) (Ioo c d) ≃ₜ ℝ × ℝ) := by
  obtain ⟨e⟩ := nonempty_homeomorph_Ioo hab
  obtain ⟨e'⟩ := nonempty_homeomorph_Ioo hcd
  exact ⟨(rectHomeomorph _ _).trans (e.prodCongr e')⟩

/-- A flat strip over a half-open interval of abscissae and an open interval of times is
homeomorphic to a closed half plane, the points over the end `x₀` of the interval going to the
boundary. -/
theorem exists_homeomorph_rect_halfOpen (k x₀ : ℝ) (hk : k ≠ 0) {c d : ℝ} (hcd : c < d) :
    ∃ e : rect {x : ℝ | 0 ≤ k * (x - x₀) ∧ k * (x - x₀) < 1} (Ioo c d) ≃ₜ ℝ × Ici (0 : ℝ),
      ∀ q, q.1.1.1.1 = x₀ → ((e q).2 : ℝ) = 0 := by
  obtain ⟨e'⟩ := nonempty_homeomorph_Ioo hcd
  refine ⟨(rectHomeomorph _ _).trans (((halfOpenHomeomorph k x₀ hk).prodCongr e').trans
    (Homeomorph.prodComm _ _)), fun q hq => ?_⟩
  exact halfOpenHomeomorph_apply_of_eq k x₀ hk _ hq

/-- The slab of `ℝ³ × ℝ` over a set of abscissae and a set of times. -/
def slab (A T : Set ℝ) : Set (((ℝ × ℝ) × ℝ) × ℝ) :=
  {q | q.1.1.1 ∈ A ∧ q.2 ∈ T}

/-- The slab over two open sets is open. -/
theorem isOpen_slab {A T : Set ℝ} (hA : IsOpen A) (hT : IsOpen T) : IsOpen (slab A T) :=
  (hA.preimage (by fun_prop)).inter (hT.preimage continuous_snd)

/-- The intersection of `rect A T` with `slab A' T'` is `rect (A ∩ A') (T ∩ T')`. -/
theorem rect_inter_slab (A T A' T' : Set ℝ) :
    rect A T ∩ slab A' T' = rect (A ∩ A') (T ∩ T') := by
  ext q
  simp only [rect, slab, mem_inter_iff, mem_ofPred_eq]
  tauto

/-- A point of a flat strip whose abscissa and time lie in open intervals contained in the
abscissae and the times of the strip has a neighbourhood in the strip that is homeomorphic to
the plane. -/
theorem exists_chart_rect {A T : Set ℝ} {a b c d : ℝ} (hA : Ioo a b ⊆ A) (hT : Ioo c d ⊆ T)
    {q : ((ℝ × ℝ) × ℝ) × ℝ} (hx : q.1.1.1 ∈ Ioo a b) (ht : q.2 ∈ Ioo c d) :
    ∃ V, IsOpen V ∧ q ∈ V ∧ Nonempty ((rect A T ∩ V : Set _) ≃ₜ ℝ × ℝ) := by
  refine ⟨slab (Ioo a b) (Ioo c d), isOpen_slab isOpen_Ioo isOpen_Ioo, ⟨hx, ht⟩, ?_⟩
  obtain ⟨e⟩ := nonempty_homeomorph_rect_Ioo (hx.1.trans hx.2) (ht.1.trans ht.2)
  have h : rect A T ∩ slab (Ioo a b) (Ioo c d) = rect (Ioo a b) (Ioo c d) := by
    rw [rect_inter_slab, inter_eq_right.2 hA, inter_eq_right.2 hT]
  exact ⟨(Homeomorph.setCongr h).trans e⟩

/-- A point of a flat strip over an end `x₀` of its abscissae, at a time in an open interval
contained in the times of the strip, has a neighbourhood in the strip that is homeomorphic to
a closed half plane, the point going to the boundary.  The coordinate `k (x - x₀)` is
non-negative on the strip near the end. -/
theorem exists_sideChart_rect {A T : Set ℝ} (k x₀ : ℝ) (hk : k ≠ 0) {c d : ℝ}
    (hT : Ioo c d ⊆ T)
    (hA : A ∩ {x | k * (x - x₀) < 1} = {x | 0 ≤ k * (x - x₀) ∧ k * (x - x₀) < 1})
    {q : ((ℝ × ℝ) × ℝ) × ℝ} (hx : q.1.1.1 = x₀) (ht : q.2 ∈ Ioo c d) :
    ∃ V, IsOpen V ∧ q ∈ V ∧ ∃ e : (rect A T ∩ V : Set _) ≃ₜ ℝ × Ici (0 : ℝ),
      ∀ x : (rect A T ∩ V : Set _), x.1 = q → ((e x).2 : ℝ) = 0 := by
  have hV : IsOpen (slab {x | k * (x - x₀) < 1} (Ioo c d)) :=
    isOpen_slab (isOpen_lt (by fun_prop) continuous_const) isOpen_Ioo
  have hq : q ∈ slab {x | k * (x - x₀) < 1} (Ioo c d) := by
    refine ⟨?_, ht⟩
    show k * (q.1.1.1 - x₀) < 1
    rw [hx, sub_self, mul_zero]
    exact one_pos
  obtain ⟨e, he⟩ := exists_homeomorph_rect_halfOpen k x₀ hk (ht.1.trans ht.2)
  have h : rect A T ∩ slab {x | k * (x - x₀) < 1} (Ioo c d)
      = rect {x | 0 ≤ k * (x - x₀) ∧ k * (x - x₀) < 1} (Ioo c d) := by
    rw [rect_inter_slab, hA, inter_eq_right.2 hT]
  refine ⟨_, hV, hq, (Homeomorph.setCongr h).trans e, fun x hxq => ?_⟩
  refine he _ ?_
  show x.1.1.1.1 = x₀
  rw [hxq, hx]

/-! ### The orientation of a flat strip -/

/-- The direction of the abscissae. -/
def xVec : ((ℝ × ℝ) × ℝ) × ℝ := (((1, 0), 0), 0)

/-- The direction of the time. -/
def tVec : ((ℝ × ℝ) × ℝ) × ℝ := (((0, 0), 0), 1)

/-- The bivector `∂ₓ ∧ ∂ₜ` in the four coordinates of `ℝ³ × ℝ`. -/
def frame : Fin 4 → Fin 4 → ℝ := fun i j =>
  ![xVec.1.1.1, xVec.1.1.2, xVec.1.2, xVec.2] i * ![tVec.1.1.1, tVec.1.1.2, tVec.1.2, tVec.2] j -
    ![xVec.1.1.1, xVec.1.1.2, xVec.1.2, xVec.2] j * ![tVec.1.1.1, tVec.1.1.2, tVec.1.2, tVec.2] i

/-- The entry of `frame` at the indices `0` and `3` is `1`. -/
theorem frame_zero_three : frame 0 3 = 1 := by
  simp [frame, xVec, tVec]

/-- The bivector `∂ₓ ∧ ∂ₜ` is `c (w ∧ ∂ₜ)` for every positive multiple `w` of `∂ₓ`, with
`c > 0`. -/
theorem exists_frame_eq {w : (ℝ × ℝ) × ℝ} (h1 : 0 < w.1.1) (h2 : w.1.2 = 0) (h3 : w.2 = 0) :
    ∃ c > 0, frame = fun a b => c * ((![w.1.1, w.1.2, w.2, 0] : Fin 4 → ℝ) a *
      (if b = 3 then 1 else 0) - (![w.1.1, w.1.2, w.2, 0] : Fin 4 → ℝ) b *
        (if a = 3 then 1 else 0)) := by
  refine ⟨w.1.1⁻¹, inv_pos.2 h1, ?_⟩
  funext a b
  fin_cases a <;> fin_cases b <;> simp [frame, xVec, tVec, h2, h3, h1.ne']

/-- A flat strip over convex sets is convex. -/
theorem convex_rect {A T : Set ℝ} (hA : Convex ℝ A) (hT : Convex ℝ T) : Convex ℝ (rect A T) := by
  intro q hq q' hq' a b ha hb hab
  refine ⟨?_, ?_, hA hq.2.2.1 hq'.2.2.1 ha hb hab, hT hq.2.2.2 hq'.2.2.2 ha hb hab⟩
  · show a * q.1.1.2 + b * q'.1.1.2 = 0
    rw [hq.1, hq'.1, mul_zero, mul_zero, add_zero]
  · show a * q.1.2 + b * q'.1.2 = 0
    rw [hq.2.1, hq'.2.1, mul_zero, mul_zero, add_zero]

/-- A continuous linear form that is constant on a set vanishes on its tangent cones. -/
theorem apply_eq_zero_of_mem_tangentConeAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →L[ℝ] ℝ) {S : Set E} {p w : E} (hc : ∀ q ∈ S, f q = f p)
    (hw : w ∈ tangentConeAt ℝ S p) : f w = 0 := by
  have h1 := (f.hasFDerivAt (x := p)).hasFDerivWithinAt (s := S) |>.mapsTo_tangent_cone hw
  have h2 : f '' S ⊆ {f p} := image_subset_iff.2 fun q hq => hc q hq
  have h4 : ¬ AccPt (f p) (Filter.principal {f p}) := by
    rw [accPt_iff_nhds]
    push Not
    exact ⟨univ, Filter.univ_mem, fun y hy => hy.2⟩
  exact tangentConeAt_subset_zero h4 (tangentConeAt_mono h2 h1)

/-- The tangent cones of a flat strip over convex sets with more than one point span the plane
of the strip. -/
theorem span_tangentConeAt_rect {A T : Set ℝ} (hA : Convex ℝ A) (hT : Convex ℝ T)
    (hA2 : ∀ x ∈ A, ∃ x' ∈ A, x' ≠ x) (hT2 : ∀ t ∈ T, ∃ t' ∈ T, t' ≠ t)
    {p : ((ℝ × ℝ) × ℝ) × ℝ} (hp : p ∈ rect A T) :
    Submodule.span ℝ {xVec, tVec} = Submodule.span ℝ (tangentConeAt ℝ (rect A T) p) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · obtain ⟨x', hx', hne⟩ := hA2 _ hp.2.2.1
      have hp' : pt x' p.2 ∈ rect A T := pt_mem_rect.2 ⟨hx', hp.2.2.2⟩
      have h := mem_tangentConeAt_of_segment_subset ((convex_rect hA hT).segment_subset hp hp')
      have e : xVec = (x' - p.1.1.1)⁻¹ • (pt x' p.2 - p) := by
        have hne' : x' - p.1.1.1 ≠ 0 := sub_ne_zero.2 hne
        ext <;> simp [xVec, pt, hp.1, hp.2.1, hne']
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span h)
    · obtain ⟨t', ht', hne⟩ := hT2 _ hp.2.2.2
      have hp' : pt p.1.1.1 t' ∈ rect A T := pt_mem_rect.2 ⟨hp.2.2.1, ht'⟩
      have h := mem_tangentConeAt_of_segment_subset ((convex_rect hA hT).segment_subset hp hp')
      have e : tVec = (t' - p.2)⁻¹ • (pt p.1.1.1 t' - p) := by
        have hne' : t' - p.2 ≠ 0 := sub_ne_zero.2 hne
        ext <;> simp [tVec, pt, hp.1, hp.2.1, hne']
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span h)
  · rw [Submodule.span_le]
    intro w hw
    have hy : w.1.1.2 = 0 :=
      apply_eq_zero_of_mem_tangentConeAt ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) ℝ)))
        (fun q hq => hq.1.trans hp.1.symm) hw
    have hz : w.1.2 = 0 :=
      apply_eq_zero_of_mem_tangentConeAt ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp
        (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) ℝ)) (fun q hq => hq.2.1.trans hp.2.1.symm) hw
    have e : w = w.1.1.1 • xVec + w.2 • tVec := by
      ext <;> simp [xVec, tVec, hy, hz]
    rw [SetLike.mem_coe, e]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert_of_mem _ rfl)))

/-- The orientation `∂ₓ ∧ ∂ₜ` of a flat strip over convex sets with more than one point. -/
def orientation {A T : Set ℝ} (hA : Convex ℝ A) (hT : Convex ℝ T)
    (hA2 : ∀ x ∈ A, ∃ x' ∈ A, x' ≠ x) (hT2 : ∀ t ∈ T, ∃ t' ∈ T, t' ≠ t) :
    Khovanov.SurfaceOrientation (rect A T) where
  toFun _ := frame
  continuous_toFun := continuous_const
  exists_frame p := by
    refine ⟨xVec, tVec, span_tangentConeAt_rect hA hT hA2 hT2 p.2, rfl, ?_⟩
    simp [Fin.sum_univ_four, frame, xVec, tVec]
    norm_num
  locally_graph p := by
    refine Filter.Eventually.of_forall fun q h => ?_
    have h0 := h 0
    have h3 := h 3
    simp [Fin.sum_univ_four, frame, xVec, tVec] at h0 h3
    refine Subtype.ext ?_
    rw [eq_pt_of_mem_rect q.1.2, eq_pt_of_mem_rect q.2.2]
    rw [sub_eq_zero.1 h0, sub_eq_zero.1 h3]

/-! ### The unit ball -/

/-- The interior of the closed unit ball of `ℝ³` is the open unit ball. -/
theorem interior_ball :
    interior {v : (ℝ × ℝ) × ℝ | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 ≤ 1}
      = {v | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 < 1} := by
  apply Subset.antisymm
  · intro v hv
    by_contra hlt
    have hge : 1 ≤ v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 := not_lt.1 hlt
    have hc : ContinuousAt (fun ε : ℝ => (1 + ε) • v) 0 := by fun_prop
    have hv' : {v : (ℝ × ℝ) × ℝ | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 ≤ 1}
        ∈ 𝓝 ((fun ε : ℝ => (1 + ε) • v) 0) := by
      simpa using mem_interior_iff_mem_nhds.1 hv
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), (1 + ε) • v ∈
        {v : (ℝ × ℝ) × ℝ | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 ≤ 1} := hc hv'
    obtain ⟨ε, hε, hpos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    have hε' : ((1 + ε) * v.1.1) ^ 2 + ((1 + ε) * v.1.2) ^ 2 + ((1 + ε) * v.2) ^ 2 ≤ 1 := hε
    have hpos' : (0 : ℝ) < ε := hpos
    nlinarith [mul_pos hpos' hpos']
  · refine interior_maximal (fun v hv => ?_) ?_
    · exact le_of_lt (show v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 < 1 from hv)
    exact isOpen_lt (by fun_prop) continuous_const

/-! ### Straight arcs -/

/-- The straight path through the point `P` with the velocity `D`. -/
def line (P D : (ℝ × ℝ) × ℝ) (u : ℝ) : (ℝ × ℝ) × ℝ := P + u • D

/-- A straight path is continuously differentiable. -/
theorem contDiff_line (P D : (ℝ × ℝ) × ℝ) : ContDiff ℝ 1 (line P D) := by
  unfold line
  fun_prop

/-- The derivative of the straight path `line P D` is `D` at every time. -/
theorem deriv_line (P D : (ℝ × ℝ) × ℝ) (u : ℝ) : deriv (line P D) u = D := by
  have h : HasDerivAt (fun y : ℝ => P + y • D) ((1 : ℝ) • D) u :=
    ((hasDerivAt_id u).smul_const D).const_add P
  rw [one_smul] at h
  exact h.deriv

/-- A straight path with non-zero velocity is injective. -/
theorem line_injective (P : (ℝ × ℝ) × ℝ) {D : (ℝ × ℝ) × ℝ} (hD : D ≠ 0) :
    Function.Injective (line P D) := by
  intro u u' h
  have h' : u • D = u' • D := add_left_cancel h
  exact smul_left_injective ℝ hD h'

/-- A straight path in the direction of the first axis, in the plane `z = 0`. -/
theorem line_horizontal (a b d u : ℝ) :
    line ((a, b), 0) ((d, 0), 0) u = ((a + u * d, b), 0) := by
  simp [line]

/-- A straight path along the first axis. -/
theorem line_axis (a d u : ℝ) : line ((a, 0), 0) ((d, 0), 0) u = ((a + u * d, 0), 0) :=
  line_horizontal a 0 d u

/-- The part of a straight path along the first axis with the parameters in `[0, 1]`. -/
theorem range_line_axis (a : ℝ) {d : ℝ} (hd : 0 < d) :
    range (fun u : unitInterval => line ((a, 0), 0) ((d, 0), 0) u)
      = {v | v.1.2 = 0 ∧ v.2 = 0 ∧ v.1.1 ∈ Icc a (a + d)} := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    show line ((a, 0), 0) ((d, 0), 0) u ∈ _
    rw [line_axis]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · show a ≤ a + u * d
      nlinarith [u.2.1]
    · show a + u * d ≤ a + d
      nlinarith [u.2.2]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨(v.1.1 - a) / d, div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, ?_⟩
    show line ((a, 0), 0) ((d, 0), 0) ((v.1.1 - a) / d) = v
    rw [line_axis]
    refine Prod.ext (Prod.ext ?_ h1.symm) h2.symm
    show a + (v.1.1 - a) / d * d = v.1.1
    field_simp
    ring

/-- A continuous linear form that has a minimum on a set at a point is non-negative on the
positive tangent cone of the set at this point. -/
theorem apply_nonneg_of_mem_posTangentConeAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E →L[ℝ] ℝ) {S : Set E} {p w : E} (h : ∀ v ∈ S, f p ≤ f v)
    (hw : w ∈ posTangentConeAt S p) : 0 ≤ f w :=
  IsLocalMinOn.hasFDerivWithinAt_nonneg (f := f) (a := p)
    (Filter.eventually_of_mem self_mem_nhdsWithin h) f.hasFDerivAt.hasFDerivWithinAt hw

/-- A tangent direction, at the point `(x₀, 0, 0)`, of a subset of the half line `x₀ ≤ x` of the
first axis is a non-negative multiple of the first coordinate vector. -/
theorem of_mem_posTangentConeAt {S : Set ((ℝ × ℝ) × ℝ)} {x₀ : ℝ}
    (hS : ∀ v ∈ S, x₀ ≤ v.1.1 ∧ v.1.2 = 0 ∧ v.2 = 0) {w : (ℝ × ℝ) × ℝ}
    (hw : w ∈ posTangentConeAt S ((x₀, 0), 0)) : 0 ≤ w.1.1 ∧ w.1.2 = 0 ∧ w.2 = 0 := by
  have hx := apply_nonneg_of_mem_posTangentConeAt
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
    (fun v hv => (hS v hv).1) hw
  have hy := apply_nonneg_of_mem_posTangentConeAt
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
    (fun v hv => le_of_eq (hS v hv).2.1.symm) hw
  have hy' := apply_nonneg_of_mem_posTangentConeAt
    (-(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
    (fun v hv => le_of_eq (congrArg Neg.neg (hS v hv).2.1.symm)) hw
  have hz := apply_nonneg_of_mem_posTangentConeAt (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
    (fun v hv => le_of_eq (hS v hv).2.2.symm) hw
  have hz' := apply_nonneg_of_mem_posTangentConeAt (-ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
    (fun v hv => le_of_eq (congrArg Neg.neg (hS v hv).2.2.symm)) hw
  refine ⟨hx, le_antisymm ?_ hy, le_antisymm ?_ hz⟩
  · exact neg_nonneg.1 hy'
  · exact neg_nonneg.1 hz'

/-! ### Maps on the space of a one-manifold -/

section arcMap

variable {M N : OrientedZeroManifold} {E : Type*}

/-- The map on the space of a one-manifold that is `g t` on the arc that starts at `t` and takes
the circles to the point `z`. -/
def arcMap (c : OneCobordism M N) (g : OneCobordism.Tail M N → unitInterval → E) (z : E) :
    c.space → E :=
  Sum.elim (fun x => g x.1 x.2) fun _ => z

/-- The map `arcMap c g z` sends the point `u` of the arc that starts at `t` to `g t u`. -/
@[simp]
theorem arcMap_inl (c : OneCobordism M N) (g : OneCobordism.Tail M N → unitInterval → E) (z : E)
    (t : OneCobordism.Tail M N) (u : unitInterval) : arcMap c g z (.inl ⟨t, u⟩) = g t u :=
  rfl

/-- A map on the space of a one-manifold without circles that is continuous on every arc and
takes different points to different points is an embedding. -/
theorem isEmbedding_arcMap [TopologicalSpace E] [T2Space E] (c : OneCobordism M N)
    (hc : c.circles = 0) (g : OneCobordism.Tail M N → unitInterval → E) (z : E)
    (hg : ∀ t, Continuous (g t))
    (hinj : ∀ t t' u u', g t u = g t' u' → t = t' ∧ u = u') :
    IsEmbedding (arcMap c g z) := by
  have hE : IsEmpty (Fin c.circles) := by
    rw [hc]
    infer_instance
  have hcont : Continuous (arcMap c g z) :=
    Continuous.sumElim (continuous_sigma fun t => hg t) continuous_const
  have hi : Function.Injective (arcMap c g z) := by
    rintro (⟨t, u⟩ | ⟨j, -⟩) (⟨t', u'⟩ | ⟨j', -⟩) h
    · obtain ⟨rfl, rfl⟩ := hinj t t' u u' h
      rfl
    · exact isEmptyElim j'
    · exact isEmptyElim j
    · exact isEmptyElim j
  exact (hcont.isClosedEmbedding hi).isEmbedding

/-- The image of a one-manifold with arcs and without circles under a map that is the same on
every arc is the image of one arc. -/
theorem range_arcMap_const (c : OneCobordism M N) (hc : c.circles = 0)
    [Nonempty (OneCobordism.Tail M N)] (g : unitInterval → E) (z : E) :
    range (arcMap c (fun _ => g) z) = range g := by
  have hE : IsEmpty (Fin c.circles) := by
    rw [hc]
    infer_instance
  ext v
  constructor
  · rintro ⟨⟨t, u⟩ | ⟨j, -⟩, rfl⟩
    · exact ⟨u, rfl⟩
    · exact isEmptyElim j
  · rintro ⟨u, rfl⟩
    exact ⟨.inl ⟨Classical.arbitrary _, u⟩, rfl⟩

/-- The end of an arc at a plus point of the target. -/
theorem boundary_inr_of_isPlus (c : OneCobordism M N) {y : N.Pt} (h : N.isPlus y = true) :
    c.boundary (.inr y) = .inl ⟨c.arc.symm (.inr ⟨y, h⟩), 1⟩ :=
  dif_pos h

/-- The start of an arc at a minus point of the target. -/
theorem boundary_inr_of_not_isPlus (c : OneCobordism M N) {y : N.Pt} (h : N.isPlus y = false) :
    c.boundary (.inr y) = .inl ⟨.inr ⟨y, h⟩, 0⟩ :=
  dif_neg (by rw [h]; exact Bool.false_ne_true)

/-- The start of every arc is a boundary point. -/
theorem inl_zero_mem_range_boundary (c : OneCobordism M N) (t : OneCobordism.Tail M N) :
    (.inl ⟨t, 0⟩ : c.space) ∈ range c.boundary := by
  rcases t with ⟨x, h⟩ | ⟨y, h⟩
  · exact ⟨.inl x, dif_pos h⟩
  · exact ⟨.inr y, boundary_inr_of_not_isPlus c h⟩

/-- The end of every arc is a boundary point. -/
theorem inl_one_mem_range_boundary (c : OneCobordism M N) (t : OneCobordism.Tail M N) :
    (.inl ⟨t, 1⟩ : c.space) ∈ range c.boundary := by
  obtain ⟨h', rfl⟩ : ∃ h', t = c.arc.symm h' := ⟨c.arc t, (c.arc.symm_apply_apply t).symm⟩
  rcases h' with ⟨x, h⟩ | ⟨y, h⟩
  · exact ⟨.inl x, dif_neg (by rw [h]; exact Bool.false_ne_true)⟩
  · exact ⟨.inr y, boundary_inr_of_isPlus c h⟩

/-- A point of a one-manifold without circles that is not a boundary point lies in the interior
of an arc. -/
theorem exists_of_notMem_range_boundary (c : OneCobordism M N) (hc : c.circles = 0)
    {x : c.space} (hx : x ∉ range c.boundary) :
    ∃ (t : OneCobordism.Tail M N) (u : unitInterval),
      x = .inl ⟨t, u⟩ ∧ 0 < (u : ℝ) ∧ (u : ℝ) < 1 := by
  have hE : IsEmpty (Fin c.circles) := by
    rw [hc]
    infer_instance
  rcases x with ⟨t, u⟩ | ⟨j, -⟩
  · refine ⟨t, u, rfl, lt_of_le_of_ne u.2.1 fun h => hx ?_, lt_of_le_of_ne u.2.2 fun h => hx ?_⟩
    · obtain rfl : u = 0 := Subtype.ext h.symm
      exact inl_zero_mem_range_boundary c t
    · obtain rfl : u = 1 := Subtype.ext h
      exact inl_one_mem_range_boundary c t
  · exact isEmptyElim j

end arcMap

end KhovanovRozansky.FlatStrip
