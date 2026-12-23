import Canon.Lemmas.Links2.Proofs.RibbonSlices.Place
import Canon.Lemmas.Links2.RibbonSlices.Curves
import Canon.Lemmas.Links2.RibbonSlices.Strands
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnFamily

/-!
# Layers of families of ribbons

The proofs cut a family of ribbon graphs, at a fixed time, into layers, whose ribbons are strands
that run monotonically from a lower to an upper height.  Officially horizontal planes cut the figure
of a graph in rows.  Both say the same of every ribbon graph with its framing on the left, in every
region in which the parts of its ribbons are closed, when no ribbon is tangent to the planes at both
ends.

## Main statements

* `Published2.Links.RibbonLayers.isVertical_iff`: vertical layers agree.
* `Published2.Links.RibbonLayers.isPiece_crossing_iff`: crossings agree when the ribbons do not
  touch in the projection.
* `Published2.Links.RibbonLayers.isPiece_cup_iff`, `Published2.Links.RibbonLayers.isPiece_cap_iff`:
  minima and maxima agree.
* `Published2.Links.RibbonLayers.isElementaryLayer_coupon_iff`: the coupons of a family are points,
  so a layer with a coupon has the two rows of this coupon below and above one height instead of
  two.
-/

noncomputable section

open CategoryTheory Set Topology
open Canon (TangleEnd)
open Canon.Skein.RibbonLevel (Strands Point)
open Published2.RibbonSlices (IsPiece IsRegularCurve IsRowAt IsStrands IsTransverse
  IsTransverseLevel IsVertical exists_chord_le exists_nhds_chord_le exists_nhds_param)

universe w v u

namespace Published2.Links.RibbonLayers

variable {C : Type u} [Category.{v} C] {Coupon : List (TangleEnd C) → List (TangleEnd C) → Type w}
  {K : Strands C Coupon}

/-- The part in the region `U` of a family of ribbons at the time `s`, as an official figure. -/
def familyFigure (F : K.Family) (s : ℝ) (U : Set Point) : RibbonGraphB.Figure C :=
  ({z | ∃ q, ∃ t ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, ∃ n : Point, (F.curve q s t).1 ∈ U ∧ 0 < r ∧
    0 < Matrix.det (Matrix.of ![(F.velocity q s t).ofLp, (F.curve q s t).2.ofLp, n.ofLp]) ∧
    z = (place (F.curve q s t).1, r • place (F.velocity q s t), place n,
      Sum.elim K.loopColour K.edgeColour q)}, ∅)

section Curves

variable {F : K.Family} {s : ℝ}

omit [Category.{v} C]

theorem curve_add_int (i : Fin K.numLoops) (t : ℝ) (n : ℤ) :
    F.curve (.inl i) s (t + n) = F.curve (.inl i) s t := by
  have h : Function.Periodic (fun t => F.curve (.inl i) s t) 1 := F.periodic i s
  simpa using h.int_mul n t

theorem velocity_add_int (i : Fin K.numLoops) (t : ℝ) (n : ℤ) :
    F.velocity (.inl i) s (t + n) = F.velocity (.inl i) s t := by
  show deriv (fun u => (F.loop i (s, u)).1) (t + n) = deriv (fun u => (F.loop i (s, u)).1) t
  rw [← deriv_comp_add_const]
  congr 1
  funext u
  exact congrArg Prod.fst (curve_add_int i u n)

theorem continuousOn_curve (q : Fin K.numLoops ⊕ Fin K.numEdges) :
    ContinuousOn (fun t => (F.curve q s t).1) (Icc 0 1) := by
  rcases q with i | i
  · exact (continuous_fst.comp ((F.continuous_loop i).comp (by fun_prop))).continuousOn
  · exact (F.differentiable_edge i s).continuousOn

/-- Curves of a ribbon graph that meet away from its coupons are the same, run through at the same
time or, for a circle, after some turns. -/
theorem eq_of_curve_eq (hF : F.IsRibbon s) {q q' : Fin K.numLoops ⊕ Fin K.numEdges} {t t' : ℝ}
    (ht : q.isRight → t ∈ Icc (0 : ℝ) 1) (ht' : q'.isRight → t' ∈ Icc (0 : ℝ) 1)
    (h : (F.curve q s t).1 = (F.curve q' s t').1) (hc : ∀ c, (F.curve q s t).1 ≠ F.coupon c s) :
    q = q' ∧ ∃ n : ℤ, t = t' + n ∧ (q.isRight → n = 0) := by
  have key : ∀ (q : Fin K.numLoops ⊕ Fin K.numEdges) (t : ℝ), (q.isRight → t ∈ Icc (0 : ℝ) 1) →
      ∃ n : ℤ, (q.isRight → n = 0) ∧ t + n ∈ Strands.Family.paramSet q ∧
        F.curve q s (t + n) = F.curve q s t := by
    rintro (i | i) t ht
    · refine ⟨-⌊t⌋, by simp, ?_, curve_add_int i t _⟩
      show t + ((-⌊t⌋ : ℤ) : ℝ) ∈ Ico (0 : ℝ) 1
      rw [Int.cast_neg, ← sub_eq_add_neg]
      exact ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    · refine ⟨0, fun _ => rfl, ?_, by simp⟩
      show t + ((0 : ℤ) : ℝ) ∈ Icc (0 : ℝ) 1
      simpa using ht rfl
  obtain ⟨n, hn0, hn, hnc⟩ := key q t ht
  obtain ⟨m, hm0, hm, hmc⟩ := key q' t' ht'
  rcases hF.embedded q q' _ hn _ hm (by rw [hnc, hmc, h]) with ⟨rfl, h'⟩ | ⟨-, -, c, h', -⟩
  · refine ⟨rfl, m - n, ?_, fun hq => by rw [hn0 hq, hm0 hq, sub_self]⟩
    push_cast
    linarith
  · exact absurd (hnc ▸ h') (hc c)

/-- Parameters that run through every curve once, a circle being opened opposite to `t₀`. -/
def window (t₀ : ℝ) : Fin K.numLoops ⊕ Fin K.numEdges → Set ℝ :=
  Sum.elim (fun _ => Icc (t₀ - 1 / 2) (t₀ + 1 / 2)) fun _ => Icc 0 1

theorem isCompact_window (t₀ : ℝ) (q : Fin K.numLoops ⊕ Fin K.numEdges) :
    IsCompact (window t₀ q) := by
  rcases q with i | i
  exacts [isCompact_Icc, isCompact_Icc]

theorem convex_window (t₀ : ℝ) (q : Fin K.numLoops ⊕ Fin K.numEdges) : Convex ℝ (window t₀ q) := by
  rcases q with i | i
  exacts [convex_Icc _ _, convex_Icc _ _]

/-- The derivatives of the curves in the official coordinates. -/
theorem hasDerivWithinAt_window {t₀ t : ℝ} (q : Fin K.numLoops ⊕ Fin K.numEdges)
    (ht : t ∈ window t₀ q) : HasDerivWithinAt (fun t => place (F.curve q s t).1)
      (place (F.velocity q s t)) (window t₀ q) t := by
  rcases q with i | i
  · exact place.hasFDerivAt.comp_hasDerivWithinAt t
      ((F.differentiable_loop i s).differentiableAt.hasDerivAt.hasDerivWithinAt)
  · exact place.hasFDerivAt.comp_hasDerivWithinAt t
      (F.differentiable_edge i s t ht).hasDerivWithinAt

/-- The velocities are continuous. -/
theorem continuousOn_velocity (t₀ : ℝ) (q : Fin K.numLoops ⊕ Fin K.numEdges) :
    ContinuousOn (fun t => place (F.velocity q s t)) (window t₀ q) := by
  rcases q with i | i
  · exact (place.continuous.comp ((F.continuous_deriv_loop i).comp
      (by fun_prop : Continuous fun t : ℝ => (s, t)))).continuousOn
  · have h : ContinuousOn (fun t : ℝ => (s, t)) (Icc 0 1) := by fun_prop
    exact place.continuous.comp_continuousOn
      ((F.continuous_deriv_edge i).comp h fun t ht => ⟨trivial, ht⟩)

/-- Every point of a curve has a parameter in the window. -/
theorem exists_mem_window (t₀ : ℝ) (q : Fin K.numLoops ⊕ Fin K.numEdges) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ u ∈ window t₀ q, F.curve q s u = F.curve q s t ∧ F.velocity q s u = F.velocity q s t := by
  rcases q with i | i
  · refine ⟨t + ((-⌊t - t₀ + 1 / 2⌋ : ℤ) : ℝ), ?_, curve_add_int i t _, velocity_add_int i t _⟩
    have h1 := Int.floor_le (t - t₀ + 1 / 2)
    have h2 := Int.lt_floor_add_one (t - t₀ + 1 / 2)
    push_cast
    exact ⟨by linarith, by linarith⟩
  · exact ⟨t, ht, rfl, rfl⟩

/-- A point of a ribbon graph that is not a coupon has one parameter in its window. -/
theorem eq_of_mem_window (hF : F.IsRibbon s) {q₀ : Fin K.numLoops ⊕ Fin K.numEdges} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hc : ∀ c, (F.curve q₀ s t₀).1 ≠ F.coupon c s)
    (q : Fin K.numLoops ⊕ Fin K.numEdges) (t : ℝ) (ht : t ∈ window t₀ q)
    (h : place (F.curve q s t).1 = place (F.curve q₀ s t₀).1) : q = q₀ ∧ t = t₀ := by
  have h' := place.injective h
  obtain ⟨rfl, k, hk, hk0⟩ := eq_of_curve_eq hF (q := q) (t := t) (t' := t₀)
    (by rcases q with i | i; exacts [by simp, fun _ => ht]) (fun _ => ht₀) h'
    (by rw [h']; exact hc)
  refine ⟨rfl, ?_⟩
  rcases q with i | i
  · have h1 : |(k : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    simpa using hk
  · simpa [hk0 rfl] using hk

end Curves

variable {F : K.Family} {s : ℝ} {U : Set Point}

/-- The framing vectors of the ribbons in the region point to the left of their directions, seen
from the viewer. -/
def IsFramedLeft (F : K.Family) (s : ℝ) (U : Set Point) : Prop :=
  ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, (F.curve q s t).1 ∈ U →
    0 < F.velocity q s t 0 * (F.curve q s t).2 1 - F.velocity q s t 1 * (F.curve q s t).2 0

/-- Ribbons with their framing on the left are flat in the figure. -/
theorem IsFramedLeft.mem_familyFigure (hl : IsFramedLeft F s U)
    {q : Fin K.numLoops ⊕ Fin K.numEdges} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hU : (F.curve q s t).1 ∈ U) {r : ℝ} (hr : 0 < r) :
    (place (F.curve q s t).1, r • place (F.velocity q s t), ((1, 0, 0) : ℝ × ℝ × ℝ),
      Sum.elim K.loopColour K.edgeColour q) ∈ (familyFigure F s U).1 := by
  refine ⟨q, t, ht, r, EuclideanSpace.single 2 1, hU, hr, ?_, ?_⟩
  · have := hl q t ht hU
    simp [Matrix.det_fin_three]
    linarith
  · simp [place_apply]

/-- The points of the figure are the points of the family in the region. -/
theorem IsFramedLeft.image_fst (hl : IsFramedLeft F s U) : Prod.fst '' (familyFigure F s U).1 =
    ⋃ q, (fun t => place (F.curve q s t).1) '' {t | t ∈ Icc (0 : ℝ) 1 ∧ (F.curve q s t).1 ∈ U} := by
  ext p
  simp only [mem_iUnion]
  constructor
  · rintro ⟨_, ⟨q, t, ht, r, n, hU, -, -, rfl⟩, rfl⟩
    exact ⟨q, t, ⟨ht, hU⟩, rfl⟩
  · rintro ⟨q, t, ⟨ht, hU⟩, rfl⟩
    exact ⟨_, hl.mem_familyFigure ht hU one_pos, rfl⟩

/-- **A ribbon graph is a system of regular curves** away from its coupons. -/
theorem isRegularCurve_familyFigure (hF : F.IsRibbon s)
    (hU : ∀ q, IsClosed {t | t ∈ Icc (0 : ℝ) 1 ∧ (F.curve q s t).1 ∈ U}) (hl : IsFramedLeft F s U) :
    IsRegularCurve (familyFigure F s U) (range fun c => place (F.coupon c s)) where
  isCompact := by
    rw [hl.image_fst]
    refine isCompact_iUnion fun q => IsCompact.image_of_continuousOn
      (isCompact_Icc.of_isClosed_subset (hU q) fun t ht => ht.1)
      (place.continuous.comp_continuousOn ((continuousOn_curve q).mono fun t ht => ht.1))
  tangent := by
    rintro _ ⟨q₀, t₀, ht₀, r, n, htU, hr, -, rfl⟩ hA h0 ε hε
    obtain ⟨u, hu, huc, huv⟩ := exists_mem_window (F := F) (s := s) t₀ q₀ ht₀
    have hinj := eq_of_mem_window hF ht₀ fun c h => hA ⟨c, congrArg place h.symm⟩
    obtain ⟨-, rfl⟩ := hinj q₀ u hu (by rw [huc])
    obtain ⟨N, hN, h⟩ := exists_nhds_chord_le (isCompact_window u)
      (fun q t ht => (hasDerivWithinAt_window q ht).continuousWithinAt) hinj
      (v := place (F.velocity q₀ s u)) (fun h => h0 (by simp [h]))
      (fun η hη => exists_chord_le (convex_window u q₀) (fun t ht => hasDerivWithinAt_window q₀ ht)
        (continuousOn_velocity u q₀ u hu) hη) hε
    have hsub : Prod.fst '' (familyFigure F s U).1 ⊆
        ⋃ q, (fun t => place (F.curve q s t).1) '' window u q := by
      rintro _ ⟨_, ⟨q, t, ht, -, -, -, -, -, rfl⟩, rfl⟩
      obtain ⟨t', ht', h', -⟩ := exists_mem_window (F := F) (s := s) u q ht
      exact mem_iUnion.2 ⟨q, t', ht', by simp only [h']⟩
    refine ⟨N, hN, fun p hp q hq => ?_⟩
    convert h p ⟨hsub hp.1, hp.2⟩ q ⟨hsub hq.1, hq.2⟩ using 3
    rw [smul_smul]
    congr 1
    simp only [Prod.smul_snd, smul_eq_mul]
    field_simp
  oriented := by
    rintro _ ⟨q₀, t₀, ht₀, r, n, htU, hr, -, rfl⟩ hA h0
    obtain ⟨u, hu, huc, huv⟩ := exists_mem_window (F := F) (s := s) t₀ q₀ ht₀
    have hinj := eq_of_mem_window hF ht₀ fun c h => hA ⟨c, congrArg place h.symm⟩
    obtain ⟨-, rfl⟩ := hinj q₀ u hu (by rw [huc])
    have hpos : 0 < (place (F.velocity q₀ s u)).2.2 * (place (F.velocity q₀ s u)).2.2 :=
      mul_self_pos.2 fun h => h0 (by simp [h])
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
      (((continuousOn_velocity u q₀ u hu).snd.snd.mul
        continuousWithinAt_const).eventually (lt_mem_nhds hpos))
    obtain ⟨N, hN, h⟩ := exists_nhds_param (isCompact_window u)
      (fun q t ht => (hasDerivWithinAt_window q ht).continuousWithinAt) hinj hδ
    refine ⟨N, hN, ?_⟩
    rintro _ ⟨q, t, ht, r', n', htU', hr', -, rfl⟩ hN'
    obtain ⟨t', ht', h1, h2⟩ := exists_mem_window (F := F) (s := s) u q ht
    obtain ⟨rfl, h3⟩ := h q t' ht' (by simpa only [h1] using hN')
    have h4 : 0 < (place (F.velocity q s t')).2.2 * (place (F.velocity q s u)).2.2 :=
      hball ⟨h3, ht'⟩
    refine ⟨rfl, ?_⟩
    rw [h2] at h4
    simpa [mul_mul_mul_comm] using mul_pos (mul_pos hr' hr) h4
  coherent := by
    rintro _ ⟨q, t, ht, r, n, htU, hr, -, rfl⟩ hA _ ⟨q', t', ht', r', n', htU', hr', -, rfl⟩ h
    obtain ⟨rfl, k, rfl, hk0⟩ := eq_of_curve_eq hF (fun _ => ht) (fun _ => ht') (place.injective h)
      fun c h => hA ⟨c, congrArg place h.symm⟩
    refine ⟨rfl, r' / r, div_pos hr' hr, ?_⟩
    have hv : F.velocity q s (t' + k) = F.velocity q s t' := by
      rcases q with i | i
      exacts [velocity_add_int i t' k, by simp [hk0 rfl]]
    show r' • place (F.velocity q s t') = (r' / r) • r • place (F.velocity q s (t' + k))
    rw [hv, smul_smul, div_mul_cancel₀ _ hr.ne']

/-- The strands of a layer of a family are strands of the figure. -/
theorem isLayer_iff (hl : IsFramedLeft F s U) {ι : Type*} {e : ι → TangleEnd C} {lo hi : ι → ℝ}
    {γ : ι → ℝ → Point} : F.IsLayer s U e lo hi γ ↔
      IsStrands (familyFigure F s U) e lo hi fun i h => place (γ i h) := by
  constructor
  · intro h
    refine ⟨fun i => place.continuous.comp_continuousOn (h.continuousOn i), h.height, ?_,
      fun i y hy => ?_, ?_⟩
    · rintro _ ⟨q, t, ht, r, n, htU, -, -, rfl⟩
      obtain ⟨i, y, hy, he⟩ := h.cover q t ht htU
      exact ⟨i, y, hy, congrArg place he.symm⟩
    · obtain ⟨hU, q, t, ht, he⟩ := h.mem i y hy
      exact ⟨_, hl.mem_familyFigure ht (he ▸ hU) one_pos, congrArg place he⟩
    · rintro i y hy _ ⟨q, t, ht, r, n, htU, hr, -, rfl⟩ he
      obtain ⟨h1, h2⟩ := h.along i y hy q t ht (place.injective he)
      refine ⟨h1, ?_⟩
      show 0 < RibbonGraphB.outward (e i).2 * (r * F.velocity q s t 1)
      rw [mul_left_comm]
      exact mul_pos hr ((cond_iff_outward_mul_pos _ _).1 h2)
  · intro h
    refine ⟨fun i => ?_, h.height, fun q t ht htU => ?_, fun i y hy => ?_,
      fun i y hy q t ht he => ?_⟩
    · exact (place.symm.continuous.comp_continuousOn (h.continuousOn i)).congr fun y _ =>
        (place.symm_apply_apply _).symm
    · obtain ⟨i, y, hy, he⟩ := h.exists_eq _ (hl.mem_familyFigure ht htU one_pos)
      exact ⟨i, y, hy, (place.injective he).symm⟩
    · obtain ⟨_, ⟨q, t, ht, r, n, htU, -, -, rfl⟩, he⟩ := h.exists_mem i y hy
      have he' := place.injective he
      exact ⟨he' ▸ htU, q, t, ht, he'⟩
    · have hU : (F.curve q s t).1 ∈ U := by
        obtain ⟨_, ⟨q', t', ht', r, n, htU, -, -, rfl⟩, he'⟩ :=
          h.exists_mem i y (Ioo_subset_Icc_self hy)
        rwa [he, ← place.injective he']
      obtain ⟨h1, h2⟩ := h.along i y hy _ (hl.mem_familyFigure ht hU one_pos) (congrArg place he)
      refine ⟨h1, (cond_iff_outward_mul_pos _ _).2 ?_⟩
      simpa [place_apply] using h2

section Layers

variable (hF : F.IsRibbon s) (hU : ∀ q, IsClosed {t | t ∈ Icc (0 : ℝ) 1 ∧ (F.curve q s t).1 ∈ U})
  (hl : IsFramedLeft F s U) {a b : ℝ} (hs : ∀ z ∈ U, z 1 ∈ Icc a b) (hc : ∀ c, F.coupon c s ∉ U)

include hl in
/-- The ribbons of the figure are flat. -/
theorem flat_familyFigure : ∀ z ∈ (familyFigure F s U).1,
    (z.1, z.2.1, (1, 0, 0), z.2.2.2) ∈ (familyFigure F s U).1 := by
  rintro _ ⟨q, t, ht, r, n, htU, hr, -, rfl⟩
  exact hl.mem_familyFigure ht htU hr

include hs in
theorem height_familyFigure : ∀ z ∈ (familyFigure F s U).1, z.1.2.2 ∈ Icc a b := by
  rintro _ ⟨q, t, ht, r, n, htU, hr, -, rfl⟩
  exact hs _ htU

include hF hU hl hc in
theorem isRegularCurve_of_forall_notMem : IsRegularCurve (familyFigure F s U) := by
  refine (isRegularCurve_familyFigure hF hU hl).mono ?_
  rintro _ ⟨q, t, ht, r, n, htU, hr, -, rfl⟩ ⟨c, h⟩
  exact (hc c (place.injective h ▸ htU)).elim

include hF hU hl hs hc in
/-- **Vertical layers agree**: for every ribbon graph with its framing on the left, and in every
region without coupons in which the parts of its ribbons are closed, the official vertical layers
are those of the proofs whose planes at both ends are transverse. -/
theorem isVertical_iff (hab : a < b) {l : List (TangleEnd C)} :
    IsVertical (familyFigure F s U) a b l ↔ F.IsVerticalLayer s U l a b ∧
      IsTransverseLevel (familyFigure F s U) a ∧ IsTransverseLevel (familyFigure F s U) b := by
  rw [RibbonSlices.isVertical_iff (isRegularCurve_of_forall_notMem hF hU hl hc) hab rfl
    (height_familyFigure hs) (flat_familyFigure hl), exists_place_iff]
  simp only [← isLayer_iff hl]
  rfl

include hF in
omit [Category.{v} C] in
/-- A ribbon that reaches a coupon ends at one of its places. -/
theorem exists_port {q : Fin K.numLoops ⊕ Fin K.numEdges} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {c : Fin K.numCoupons} (h : (F.curve q s t).1 = F.coupon c s) : Nonempty (K.label c).Port := by
  have key : ∀ a, (F.stopData s a).1 = F.coupon c s → Nonempty (K.label c).Port := by
    have h1 := hF.coupon_mem c
    rintro (p | i | i) h'
    · obtain rfl := hF.coupon_injective h'
      exact ⟨p.2⟩
    · rw [← h'] at h1
      simp [Strands.Family.stopData] at h1
    · rw [← h'] at h1
      simp [Strands.Family.stopData] at h1
  rcases q with i | i
  · exact absurd h (hF.loop_ne_coupon i t c)
  rcases ht.1.eq_or_lt with rfl | h0
  · exact key _ ((congrArg Prod.fst (hF.edge_zero i)).symm.trans h)
  rcases ht.2.eq_or_lt with rfl | h1
  · exact key _ ((congrArg Prod.fst (hF.edge_one i)).symm.trans h)
  · exact absurd h (hF.edge_ne_coupon i t ⟨h0, h1⟩ c)

variable [MonoidalCategory C] [RightRigidCategory C]

include hF hU hl hs hc in
/-- **Crossings agree**: for every ribbon graph with its framing on the left, and in every region
without coupons in which the parts of its ribbons are closed, the official crossings are the
crossings of the proofs whose planes at both ends are transverse and whose ribbons have different
slopes in the projection where one is behind the other. -/
theorem isPiece_crossing_iff {x y : TangleEnd C} {o : Bool} :
    IsPiece (familyFigure F s U) a b (.crossing x y o) ↔
      F.IsElementaryLayer s U a b (.crossing x y o) ∧ IsTransverseLevel (familyFigure F s U) a ∧
      IsTransverseLevel (familyFigure F s U) b ∧ IsTransverse (familyFigure F s U) := by
  rw [RibbonSlices.isPiece_crossing_iff (isRegularCurve_of_forall_notMem hF hU hl hc) rfl
    (height_familyFigure hs) (flat_familyFigure hl), exists_place_iff]
  simp only [← isLayer_iff hl]
  cases o <;> rfl

include hF hU hl hs hc in
/-- **Minima agree**: for every ribbon graph with its framing on the left, and in every region
without coupons in which the parts of its ribbons are closed, the official minima are the minima of
the proofs whose plane at the upper end is transverse. -/
theorem isPiece_cup_iff {x : TangleEnd C} : IsPiece (familyFigure F s U) a b (.cup x.1 x.2) ↔
    F.IsElementaryLayer s U a b (.cup x) ∧ IsTransverseLevel (familyFigure F s U) b := by
  rw [RibbonSlices.isPiece_cup_iff (isRegularCurve_of_forall_notMem hF hU hl hc) rfl
    (height_familyFigure hs) (flat_familyFigure hl), exists_place_iff]
  simp only [← isLayer_iff hl, place.injective.eq_iff]
  rfl

include hF hU hl hs hc in
/-- **Maxima agree**: for every ribbon graph with its framing on the left, and in every region
without coupons in which the parts of its ribbons are closed, the official maxima are the maxima of
the proofs whose plane at the lower end is transverse. -/
theorem isPiece_cap_iff {x : TangleEnd C} : IsPiece (familyFigure F s U) a b (.cap x.1 x.2) ↔
    F.IsElementaryLayer s U a b (.cap x) ∧ IsTransverseLevel (familyFigure F s U) a := by
  rw [RibbonSlices.isPiece_cap_iff (isRegularCurve_of_forall_notMem hF hU hl hc) rfl
    (height_familyFigure hs) (flat_familyFigure hl), exists_place_iff]
  simp only [← isLayer_iff hl, place.injective.eq_iff]
  rfl

include hF hU hl hs in
omit [MonoidalCategory C] [RightRigidCategory C] in
/-- **Coupons**, which are points in the proofs: for every ribbon graph with its framing on the
left, and in every region with at most one coupon in which the parts of its ribbons are closed, the
layers of the proofs with this coupon and with transverse planes at the ends are those which
horizontal planes cut in one row below the point and in the other above it.  Officially the coupon
is a square with one row below its lower and the other above its upper side. -/
theorem isElementaryLayer_coupon_iff
    (hc : ∀ c c', F.coupon c s ∈ U → F.coupon c' s ∈ U → c = c')
    {src tgt : List (TangleEnd C)} {box : Coupon src tgt} :
    F.IsElementaryLayer s U a b (.coupon box) ∧ IsTransverseLevel (familyFigure F s U) a ∧
        IsTransverseLevel (familyFigure F s U) b ↔
      ∃ c, K.label c = ⟨src, tgt, box⟩ ∧ F.coupon c s ∈ U ∧ F.coupon c s 1 ∈ Ioo a b ∧
        (∀ h ∈ Ico a (F.coupon c s 1), IsRowAt (familyFigure F s U) h src) ∧
        (∀ h ∈ Ioc (F.coupon c s 1) b, IsRowAt (familyFigure F s U) h tgt) ∧
        ∀ z ∈ (familyFigure F s U).1, z.1.2.2 = F.coupon c s 1 → z.1 = place (F.coupon c s) := by
  have hT : ∀ c, F.coupon c s ∈ U → IsRegularCurve (familyFigure F s U) {place (F.coupon c s)} := by
    intro c hcU
    refine (isRegularCurve_familyFigure hF hU hl).mono ?_
    rintro _ ⟨q, t, ht, r, n, htU, hr, -, rfl⟩ ⟨c', h⟩
    rw [hc c c' hcU (place.injective h ▸ htU)]
    exact h.symm
  constructor
  · rintro ⟨⟨c, γ, hlab, hcU, hcm, hγ, hp, h1, h2⟩, ha, hb⟩
    have hγ' := (isLayer_iff hl).1 hγ
    exact ⟨c, hlab, hcU, hcm, (RibbonSlices.rows_iff_strands (hT c hcU) (c := F.coupon c s 1)
      (by rintro _ rfl; rfl) hcm.1 hcm.2 rfl (height_familyFigure hs)
      fun ⟨z, hz⟩ => ⟨(hγ'.exists_eq z hz).choose⟩).2
      ⟨⟨fun i h => place (γ i h), hγ', fun i => congrArg place (hp i), h1, h2⟩, ha, hb⟩⟩
  · rintro ⟨c, hlab, hcU, hcm, H⟩
    have hne : (familyFigure F s U).1.Nonempty → Nonempty (Fin src.length ⊕ Fin tgt.length) := by
      rintro ⟨z, hz⟩
      have h3 := height_familyFigure hs z hz
      rcases lt_trichotomy z.1.2.2 (F.coupon c s 1) with h | h | h
      · obtain ⟨P, hP⟩ := (RibbonSlices.isRowAt_iff.1 (H.1 _ ⟨h3.1, h⟩)).2
        exact ⟨.inl (hP.exists_eq z hz rfl).choose⟩
      · have hz' := H.2.2 z hz h
        obtain ⟨q, t, ht, r, n, htU, hr, -, rfl⟩ := hz
        have := exists_port hF ht (place.injective hz')
        rwa [hlab] at this
      · obtain ⟨P, hP⟩ := (RibbonSlices.isRowAt_iff.1 (H.2.1 _ ⟨h, h3.2⟩)).2
        exact ⟨.inr (hP.exists_eq z hz rfl).choose⟩
    obtain ⟨⟨γ, hγ, hp, h1, h2⟩, hab⟩ := (RibbonSlices.rows_iff_strands (hT c hcU)
      (c := F.coupon c s 1) (by rintro _ rfl; rfl) hcm.1 hcm.2 rfl (height_familyFigure hs) hne).1 H
    exact ⟨⟨c, fun i h => place.symm (γ i h), hlab, hcU, hcm,
      (isLayer_iff hl).2 (by simpa using hγ), fun i => place.toEquiv.symm_apply_eq.2 (hp i),
      h1, h2⟩, hab⟩

end Layers

end Published2.Links.RibbonLayers
