/-
The band sum of two curves in the proofs and the official band sum of two knots.
-/
import Canon.Bridge.Proofs.Kirby.BandedSlide
import Canon.Bridge.Proofs.Kirby.FlatArcs
import Canon.Kirby.BandSum
import Canon.Lemmas.Links2.Proofs.Kirby.CapSides

/-!
# The band sum of two curves

The proofs sum two curves at the sides of a band by two caps.  The sum is an official band sum of
the two knots, along some band, exactly if each cap follows each side of the band in one piece.  The
caps of the proofs are also allowed to come back to a side, and then the sum shares several arcs
with one of the knots, which no official band sum does.

## Main results

* `Published2.Links.Kirby.exists_isBandSum_sumCurve_iff`: the caps whose sum is an official band
  sum.
* `Published2.Links.Kirby.exists_isBandSum_bandCap`: the standard cap is one of them.
-/

noncomputable section

open Set Filter Real Function Canon Canon.Skein.Slide
open scoped ContDiff Topology Manifold

namespace Published2.Links.Kirby

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An embedded loop of period one as an official knot, by the change of parameter `t ↦ t / 2π`. -/
def loopKnot {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : _root_.Kirby.IsEmbeddedLoop γ) :
    Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofPeriodOne h.toLink (Equiv.refl _)

theorem carrier_loopKnot {γ : ℝ → E3} (h : _root_.Kirby.IsEmbeddedLoop γ) :
    (loopKnot h).carrier = range γ := by
  have hs : Surjective fun t : ℝ => (2 * π)⁻¹ * t :=
    fun y => ⟨2 * π * y, inv_mul_cancel_left₀ (by positivity) y⟩
  refine Subset.antisymm (iUnion_subset fun i => ?_) fun x hx => mem_iUnion.2 ⟨0, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  · exact (hs.range_comp γ).symm ▸ hx

/-! ### A strip in the plane of the band -/

/-- The strip of the plane of the band between the graph of `f` below the middle line and the graph
of `g` turned round above it. -/
def strip (f g : ℝ → ℝ) (p : ℝ × ℝ) : E3 :=
  planePoint (2 * p.1 - 1) ((1 - p.2) * f p.1 - p.2 * g (1 - p.1))

section Strip

variable {f g : ℝ → ℝ}

theorem contDiff_strip (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (strip f g) := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact (contDiff_const.mul contDiff_fst).sub contDiff_const
  · exact ((contDiff_const.sub contDiff_snd).mul (hf.comp contDiff_fst)).sub
      (contDiff_snd.mul (hg.comp (contDiff_const.sub contDiff_fst)))
  · exact contDiff_const

variable (hfb : ∀ s, f s ∈ Icc (-1 : ℝ) (-(1 / 2))) (hgb : ∀ s, g s ∈ Icc (-1 : ℝ) (-(1 / 2)))
include hfb hgb

theorem injective_strip : Injective (strip f g) := fun p q h => by
  obtain ⟨h0, h1⟩ := planePoint_inj.1 h
  have e : p.1 = q.1 := by linarith
  rw [e] at h1
  have h2 : (p.2 - q.2) * (f q.1 + g (1 - q.1)) = 0 := by linear_combination -h1
  refine Prod.ext e (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right ?_))
  linarith [(hfb q.1).2, (hgb (1 - q.1)).2]

theorem injective_fderiv_strip (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : ℝ × ℝ) :
    Injective (fderiv ℝ (strip f g) p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hl : HasDerivAt (fun r : ℝ => p + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hd := ((contDiff_strip hf hg).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hl (by simp)
  rw [hv] at hd
  have hk : ∀ k : Fin 3, HasDerivAt (fun r : ℝ => strip f g (p + r • v) k) 0 0 := fun k => by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have h0 : v.1 = 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1 |>.const_mul 2 |>.sub_const 1
    have := (hk 0).unique (by simpa [strip, planePoint] using h)
    linarith
  have h1 : v.2 = 0 := by
    have ht := ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p.2
    have h := ((ht.const_sub 1).mul_const (f p.1)).sub (ht.mul_const (g (1 - p.1)))
    have he := (hk 1).unique (h.congr_of_eventuallyEq (Eventually.of_forall fun r => by
      simp [strip, planePoint, h0]))
    have h2 : v.2 * (f p.1 + g (1 - p.1)) = 0 := by linear_combination he
    refine (mul_eq_zero.1 h2).resolve_right ?_
    linarith [(hfb p.1).2, (hgb (1 - p.1)).2]
  exact Prod.ext h0 h1

theorem strip_mem {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    |2 * p.1 - 1| ≤ 1 ∧ |(1 - p.2) * f p.1 - p.2 * g (1 - p.1)| ≤ 1 := by
  obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := hp
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h0 h0' h1 h1'
  obtain ⟨a, b⟩ := hfb p.1
  obtain ⟨a', b'⟩ := hgb (1 - p.1)
  constructor <;> rw [abs_le] <;> constructor
  · linarith
  · linarith
  · nlinarith
  · nlinarith

theorem exists_strip_eq {x y : ℝ} (hx : |x| ≤ 1) (hf : f ((x + 1) / 2) ≤ y)
    (hg : y ≤ -g (1 - (x + 1) / 2)) : ∃ p ∈ Icc (0 : ℝ × ℝ) 1, strip f g p = planePoint x y := by
  obtain ⟨x0, x1⟩ := abs_le.1 hx
  have hpos : 0 < -g (1 - (x + 1) / 2) - f ((x + 1) / 2) := by
    linarith [(hfb ((x + 1) / 2)).2, (hgb (1 - (x + 1) / 2)).2]
  refine ⟨((x + 1) / 2, (y - f ((x + 1) / 2)) / (-g (1 - (x + 1) / 2) - f ((x + 1) / 2))),
    ⟨⟨?_, ?_⟩, ?_, ?_⟩, planePoint_inj.2 ⟨by ring, ?_⟩⟩
  · change 0 ≤ (x + 1) / 2
    linarith
  · exact div_nonneg (by linarith) hpos.le
  · change (x + 1) / 2 ≤ 1
    linarith
  · exact (div_le_one hpos).2 (by linarith)
  · change (1 - _ / _) * f ((x + 1) / 2) - _ / _ * g (1 - (x + 1) / 2) = y
    linear_combination div_mul_cancel₀ (y - f ((x + 1) / 2)) hpos.ne'

end Strip

variable {S : Set E3} (D : SlideData S) {c d : ℝ → E3}

theorem isEmbeddedLoop_a : _root_.Kirby.IsEmbeddedLoop D.a :=
  ⟨D.smooth_a, D.periodic_a, fun t => (D.independent_a t).ne_zero 0, D.injective_a⟩

theorem isEmbeddedLoop_b : _root_.Kirby.IsEmbeddedLoop D.b := by
  have h0 : (0 : ℝ) ∈ Icc 0 D.width := left_mem_Icc.2 D.width_pos.le
  refine ⟨D.smooth_b, D.periodic_b, fun t => ?_, fun s t e => ?_⟩
  · simpa using (D.independent_b 0 h0 t).ne_zero 0
  · exact (D.injective_annulus 0 h0 0 h0 s t (by simpa using e)).2

theorem isEmbeddedLoop_sumCurve (hc : IsBandCap c) (hd : IsBandCap d) :
    _root_.Kirby.IsEmbeddedLoop (D.sumCurve c d) :=
  ⟨D.contDiff_sumCurve hc hd, D.periodic_sumCurve,
    fun t => (D.linearIndependent_sum hc hd t).ne_zero 0, D.sumCurve_eq_imp hc hd⟩

theorem neg_planePoint (x y : ℝ) : -planePoint x y = planePoint (-x) (-y) := by
  ext k
  fin_cases k <;> simp [planePoint]

theorem planePoint_mem_bandCube {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    planePoint x y ∈ bandCube := fun k => by
  fin_cases k <;> simp [planePoint] <;> linarith

/-- The sides of the band belong to the curves. -/
theorem side_mem_range {y : ℝ} (hy : |y| ≤ 1) :
    D.φ (planePoint (-1) y) ∈ range D.a ∧ D.φ (planePoint 1 y) ∈ range D.b := by
  obtain ⟨y0, y1⟩ := abs_le.1 hy
  constructor
  · refine ⟨(y + 2) / 16, (D.side_a _ ⟨by linarith, by linarith⟩).1.trans (congrArg D.φ ?_)⟩
    exact planePoint_inj.2 ⟨rfl, by ring⟩
  · refine ⟨(2 - y) / 16, (D.side_b _ ⟨by linarith, by linarith⟩).1.trans (congrArg D.φ ?_)⟩
    exact planePoint_inj.2 ⟨rfl, by ring⟩

/-- A part of a curve in the plane of the band that is connected is an interval of heights. -/
theorem ordConnected_heights {x : ℝ} {T : Set E3} (hT : IsPreconnected T)
    (hs : ∀ q ∈ T, ∃ y ∈ Icc (-1 : ℝ) 1, D.φ (planePoint x y) = q) :
    {y ∈ Icc (-1 : ℝ) 1 | D.φ (planePoint x y) ∈ T}.OrdConnected := by
  have hcont : Continuous fun y => planePoint x y := by
    unfold planePoint
    fun_prop
  have hg : Topology.IsClosedEmbedding fun y : Icc (-1 : ℝ) 1 => D.φ (planePoint x y) :=
    ((D.smooth_chart.continuous.comp hcont).comp continuous_subtype_val).isClosedEmbedding
      fun u v e => Subtype.ext (planePoint_inj.1 (D.injective_chart e)).2
  have he : T = (fun y : Icc (-1 : ℝ) 1 => D.φ (planePoint x y)) ''
      ((fun y : Icc (-1 : ℝ) 1 => D.φ (planePoint x y)) ⁻¹' T) := by
    rw [image_preimage_eq_of_subset]
    exact fun q hq => (hs q hq).elim fun y hy => ⟨⟨y, hy.1⟩, hy.2⟩
  rw [he, hg.isInducing.isPreconnected_image] at hT
  have h := (hT.image _ continuous_subtype_val.continuousOn).ordConnected
  rwa [show Subtype.val '' ((fun y : Icc (-1 : ℝ) 1 => D.φ (planePoint x y)) ⁻¹' T) =
    {y ∈ Icc (-1 : ℝ) 1 | D.φ (planePoint x y) ∈ T} from
      Subset.antisymm (by rintro _ ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩)
        fun y hy => ⟨⟨y, hy.1⟩, hy.2, rfl⟩] at h

variable (hc : IsBandCap c) (hd : IsBandCap d)
include hc hd

/-- The caps with their ends belong to the sum. -/
theorem cap_mem_range {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 16)) :
    D.φ (c u) ∈ range (D.sumCurve c d) ∧ D.φ (-d u) ∈ range (D.sumCurve c d) := by
  rcases hu.2.eq_or_lt with rfl | hlt
  · have h3 : (3 / 16 : ℝ) ∈ Ico (3 / 16 : ℝ) (17 / 16) := by norm_num
    rw [cap_end hc, cap_end hd, neg_planePoint]
    constructor
    · refine ⟨_, (congrArg Prod.fst ((D.areSpliceable hc hd).bandSplice_right h3)).trans ?_⟩
      change D.b (3 / 16) = _
      rw [(D.side_b (3 / 16) (by norm_num)).1]
      norm_num [planePoint]
    · refine ⟨_, (congrArg Prod.fst (bandSplice_left (a := fun u => (D.a u, D.va u)) h3)).trans ?_⟩
      change D.a (3 / 16) = _
      rw [(D.side_a (3 / 16) (by norm_num)).1]
      norm_num [planePoint]
  · exact D.cap_mem_range_sumCurve hc hd ⟨hu.1, hlt⟩

/-- The points of the sum on the side `x = -1` of the band. -/
theorem mem_range_left_iff {y : ℝ} (hy : |y| ≤ 1) :
    D.φ (planePoint (-1) y) ∈ range (D.sumCurve c d) ↔
      (∃ u ∈ Icc (0 : ℝ) (1 / 16), c u = planePoint (-1) y) ∨
        ∃ u ∈ Icc (0 : ℝ) (1 / 16), d u = planePoint 1 (-y) := by
  have hq := planePoint_mem_bandCube (x := -1) (by norm_num) hy
  constructor
  · rintro ⟨t, e⟩
    rcases D.sum_cases hc hd t with ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ <;> rw [h.apply_eq] at e
    · obtain ⟨-, -, h1⟩ := D.cube_left hq h.1 e.symm
      rw [(planePoint_apply _ _).2.1] at h1
      have : y = 1 := by
        rcases h1 with h1 | h1 <;> linarith [(abs_le.1 hy).1, (abs_le.1 hy).2]
      exact .inr ⟨1 / 16, by norm_num, by rw [cap_end hd, this]⟩
    · exact .inl ⟨u, Ico_subset_Icc_self h.1, D.injective_chart e⟩
    · have := (D.cube_right hq h.1 e.symm).1
      rw [(planePoint_apply _ _).1] at this
      norm_num at this
    · refine .inr ⟨u, Ico_subset_Icc_self h.1, ?_⟩
      rw [← neg_neg (d u), D.injective_chart e, neg_planePoint, neg_neg]
  · rintro (⟨u, hu, e⟩ | ⟨u, hu, e⟩)
    · exact e ▸ (cap_mem_range D hc hd hu).1
    · have := (cap_mem_range D hc hd hu).2
      rwa [e, neg_planePoint, neg_neg] at this

/-- The points of the sum on the side `x = 1` of the band. -/
theorem mem_range_right_iff {y : ℝ} (hy : |y| ≤ 1) :
    D.φ (planePoint 1 y) ∈ range (D.sumCurve c d) ↔
      (∃ u ∈ Icc (0 : ℝ) (1 / 16), c u = planePoint 1 y) ∨
        ∃ u ∈ Icc (0 : ℝ) (1 / 16), d u = planePoint (-1) (-y) := by
  have hq := planePoint_mem_bandCube (x := 1) (by norm_num) hy
  constructor
  · rintro ⟨t, e⟩
    rcases D.sum_cases hc hd t with ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ <;> rw [h.apply_eq] at e
    · have := (D.cube_left hq h.1 e.symm).1
      rw [(planePoint_apply _ _).1] at this
      norm_num at this
    · exact .inl ⟨u, Ico_subset_Icc_self h.1, D.injective_chart e⟩
    · obtain ⟨-, -, h1⟩ := D.cube_right hq h.1 e.symm
      rw [(planePoint_apply _ _).2.1] at h1
      have : y = -1 := by
        rcases h1 with h1 | h1 <;> linarith [(abs_le.1 hy).1, (abs_le.1 hy).2]
      exact .inl ⟨1 / 16, by norm_num, by rw [cap_end hc, this]⟩
    · refine .inr ⟨u, Ico_subset_Icc_self h.1, ?_⟩
      rw [← neg_neg (d u), D.injective_chart e, neg_planePoint]
  · rintro (⟨u, hu, e⟩ | ⟨u, hu, e⟩)
    · exact e ▸ (cap_mem_range D hc hd hu).1
    · have := (cap_mem_range D hc hd hu).2
      rwa [e, neg_planePoint, neg_neg, neg_neg] at this

/-- The points of the two curves that do not belong to the sum lie on the sides of the band. -/
theorem exists_side_of_notMem :
    (∀ q ∈ range D.a \ range (D.sumCurve c d), ∃ y ∈ Icc (-1 : ℝ) 1, D.φ (planePoint (-1) y) = q) ∧
      ∀ q ∈ range D.b \ range (D.sumCurve c d), ∃ y ∈ Icc (-1 : ℝ) 1, D.φ (planePoint 1 y) = q := by
  constructor
  · rintro _ ⟨⟨u, rfl⟩, hn⟩
    obtain ⟨v, ⟨v0, v1⟩, hv⟩ := D.periodic_a.exists_mem_Ico one_pos u (1 / 16)
    rw [hv] at hn ⊢
    rcases lt_or_ge v (3 / 16) with h | h
    · exact ⟨16 * v - 2, ⟨by linarith, by linarith⟩, (D.side_a v ⟨by linarith, by linarith⟩).1.symm⟩
    · exact absurd ⟨_, congrArg Prod.fst (bandSplice_left
        (a := fun u => (D.a u, D.va u)) ⟨h, by linarith⟩)⟩ hn
  · rintro _ ⟨⟨u, rfl⟩, hn⟩
    obtain ⟨v, ⟨v0, v1⟩, hv⟩ := D.periodic_b.exists_mem_Ico one_pos u (1 / 16)
    rw [hv] at hn ⊢
    rcases lt_or_ge v (3 / 16) with h | h
    · exact ⟨2 - 16 * v, ⟨by linarith, by linarith⟩, (D.side_b v ⟨by linarith, by linarith⟩).1.symm⟩
    · exact absurd ⟨_, congrArg Prod.fst ((D.areSpliceable hc hd).bandSplice_right
        ⟨h, by linarith⟩)⟩ hn

omit hc hd in
/-- A set of heights of a cap is an interval if the heights that it leaves free are one. -/
theorem ordConnected_of_free {H C : Set ℝ} (hH : H.OrdConnected) (h0 : (0 : ℝ) ∈ H)
    (hC : C ⊆ Icc (-1) (-(1 / 2))) (h : ∀ y ∈ Icc (-1 : ℝ) (-(1 / 2)), y ∈ H ↔ y ∉ C) :
    C.OrdConnected := by
  refine ⟨fun x hx z hz y hy => ?_⟩
  have hy' : y ∈ Icc (-1 : ℝ) (-(1 / 2)) := ⟨(hC hx).1.trans hy.1, hy.2.trans (hC hz).2⟩
  by_contra hn
  exact (h z (hC hz)).1 (hH.out ((h y hy').2 hn) h0 ⟨hy.2, by linarith [(hC hz).2]⟩) hz

/-- If the sum of the two curves is an official band sum, then each cap follows each side of the
band in one piece. -/
theorem followsSides_of_isBandSum {β : ℝ × ℝ → E3}
    (h : _root_.Kirby.IsBandSum β (loopKnot (isEmbeddedLoop_a D)) (loopKnot (isEmbeddedLoop_b D))
      (loopKnot (isEmbeddedLoop_sumCurve D hc hd))) : FollowsSides c ∧ FollowsSides d := by
  obtain ⟨⟨hβ, -, -, h₁, h₂⟩, -, -, h₁', h₂', hdis⟩ := h
  rw [carrier_loopKnot] at h₁ h₂ h₁' h₂' hdis
  rw [carrier_loopKnot] at h₁' h₂'
  -- the free parts of the curves are the open edges of the band
  have hpre : ∀ s : ℝ, IsPreconnected (β '' {p | p.1 = s ∧ p.2 ∈ Ioo (0 : ℝ) 1}) := fun s => by
    have : {p : ℝ × ℝ | p.1 = s ∧ p.2 ∈ Ioo (0 : ℝ) 1} = {s} ×ˢ Ioo 0 1 := rfl
    rw [this]
    exact (isPreconnected_singleton.prod isPreconnected_Ioo).image _ hβ.continuous.continuousOn
  have hunit : ∀ {p : ℝ × ℝ}, (p.1 = 0 ∨ p.1 = 1) ∧ p.2 ∈ Ioo (0 : ℝ) 1 →
      p ∈ Icc (0 : ℝ × ℝ) 1 := by
    rintro p ⟨hp | hp, h0, h1⟩ <;> exact ⟨⟨by simp [hp], h0.le⟩, by simp [hp], h1.le⟩
  have hT₁ : range D.a \ range (D.sumCurve c d) = β '' {p | p.1 = 0 ∧ p.2 ∈ Ioo (0 : ℝ) 1} := by
    refine Subset.antisymm (fun q hq => ?_) ?_
    · by_contra hn
      exact hq.2 (h₁' ⟨hq.1, hn⟩)
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(h₁ p (hunit ⟨.inl hp.1, hp.2⟩)).2 hp.1,
        fun hq => disjoint_left.1 hdis hq ⟨p, ⟨.inl hp.1, hp.2⟩, rfl⟩⟩
  have hT₂ : range D.b \ range (D.sumCurve c d) = β '' {p | p.1 = 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1} := by
    refine Subset.antisymm (fun q hq => ?_) ?_
    · by_contra hn
      exact hq.2 (h₂' ⟨hq.1, hn⟩)
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(h₂ p (hunit ⟨.inr hp.1, hp.2⟩)).2 hp.1,
        fun hq => disjoint_left.1 hdis hq ⟨p, ⟨.inr hp.1, hp.2⟩, rfl⟩⟩
  obtain ⟨hs₁, hs₂⟩ := exists_side_of_notMem D hc hd
  have hH₁ := ordConnected_heights D (hT₁ ▸ hpre 0) hs₁
  have hH₂ := ordConnected_heights D (hT₂ ▸ hpre 1) hs₂
  have hb : ∀ {e : ℝ → E3} {x y : ℝ}, IsBandCap e →
      (∃ u ∈ Icc (0 : ℝ) (1 / 16), e u = planePoint x y) → y ∈ Icc (-1 : ℝ) (-(1 / 2)) := by
    rintro e x y he ⟨u, hu, h⟩
    rw [← (planePoint_apply x y).2.1, ← h]
    exact cap_bounds he hu
  have hi₁ : ∀ y : ℝ, |y| ≤ 1 → (y ∈ {y ∈ Icc (-1 : ℝ) 1 | D.φ (planePoint (-1) y) ∈
      range D.a \ range (D.sumCurve c d)} ↔
        ¬((∃ u ∈ Icc (0 : ℝ) (1 / 16), c u = planePoint (-1) y) ∨
          ∃ u ∈ Icc (0 : ℝ) (1 / 16), d u = planePoint 1 (-y))) := fun y hy => by
    rw [← mem_range_left_iff D hc hd hy]
    exact ⟨fun h => h.2.2, fun h => ⟨abs_le.1 hy, (side_mem_range D hy).1, h⟩⟩
  have hi₂ : ∀ y : ℝ, |y| ≤ 1 → (y ∈ {y ∈ Icc (-1 : ℝ) 1 | D.φ (planePoint 1 y) ∈
      range D.b \ range (D.sumCurve c d)} ↔ ¬((∃ u ∈ Icc (0 : ℝ) (1 / 16), c u = planePoint 1 y) ∨
        ∃ u ∈ Icc (0 : ℝ) (1 / 16), d u = planePoint (-1) (-y))) := fun y hy => by
    rw [← mem_range_right_iff D hc hd hy]
    exact ⟨fun h => h.2.2, fun h => ⟨abs_le.1 hy, (side_mem_range D hy).2, h⟩⟩
  have hzero : ∀ {e : ℝ → E3} {x : ℝ}, IsBandCap e →
      ¬∃ u ∈ Icc (0 : ℝ) (1 / 16), e u = planePoint x 0 := fun he h => by
    have := (hb he h).2
    norm_num at this
  have hneg : ∀ {H : Set ℝ}, H.OrdConnected → ((fun y => -y) ⁻¹' H).OrdConnected := fun hH =>
    hH.preimage_anti fun _ _ => neg_le_neg
  have hlow : ∀ {e : ℝ → E3} {x y : ℝ}, IsBandCap e → y ∈ Icc (-1 : ℝ) (-(1 / 2)) →
      ¬∃ u ∈ Icc (0 : ℝ) (1 / 16), e u = planePoint x (-y) := fun he hy h => by
    have := (hb he h).2
    linarith [hy.2]
  have habs : ∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) (-(1 / 2)) → |y| ≤ 1 ∧ |-y| ≤ 1 := fun hy => by
    rw [abs_neg, and_self, abs_le]
    exact ⟨hy.1, by linarith [hy.2]⟩
  constructor
  · refine followsSides_of_ordConnected hc fun x hx => ?_
    rcases (abs_eq zero_le_one).1 hx with rfl | rfl
    · refine ordConnected_of_free hH₂ ((hi₂ 0 (by simp)).2 ?_) (fun y => hb hc) fun y hy => ?_
      · rw [neg_zero, not_or]
        exact ⟨hzero hc, hzero hd⟩
      · rw [hi₂ y (habs hy).1, not_or, and_iff_left (hlow hd hy)]
        rfl
    · refine ordConnected_of_free hH₁ ((hi₁ 0 (by simp)).2 ?_) (fun y => hb hc) fun y hy => ?_
      · rw [neg_zero, not_or]
        exact ⟨hzero hc, hzero hd⟩
      · rw [hi₁ y (habs hy).1, not_or, and_iff_left (hlow hd hy)]
        rfl
  · refine followsSides_of_ordConnected hd fun x hx => ?_
    rcases (abs_eq zero_le_one).1 hx with rfl | rfl
    · refine ordConnected_of_free (hneg hH₁) ?_ (fun y => hb hd) fun y hy => ?_
      · rw [mem_preimage, neg_zero, hi₁ 0 (by simp), neg_zero, not_or]
        exact ⟨hzero hc, hzero hd⟩
      · rw [mem_preimage, hi₁ (-y) (habs hy).2, not_or, and_iff_right (hlow hc hy), neg_neg]
        rfl
    · refine ordConnected_of_free (hneg hH₂) ?_ (fun y => hb hd) fun y hy => ?_
      · rw [mem_preimage, neg_zero, hi₂ 0 (by simp), neg_zero, not_or]
        exact ⟨hzero hc, hzero hd⟩
      · rw [mem_preimage, hi₂ (-y) (habs hy).2, not_or, and_iff_right (hlow hc hy), neg_neg]
        rfl

/-- If each cap follows each side of the band in one piece, then the sum of the two curves is an
official band sum along a part of the plane of the band. -/
theorem exists_isBandSum_plane (hFc : FollowsSides c) (hFd : FollowsSides d) :
    ∃ s : ℝ × ℝ → E3, ContDiff ℝ ∞ s ∧ (∀ p, s p 2 = 0) ∧ MapsTo s (Icc 0 1) bandCube ∧
      _root_.Kirby.IsBandSum (fun p => D.φ (s p)) (loopKnot (isEmbeddedLoop_a D))
        (loopKnot (isEmbeddedLoop_b D)) (loopKnot (isEmbeddedLoop_sumCurve D hc hd)) := by
  obtain ⟨f, hf, hfb, hf0, hf1, hfi⟩ := hFc.exists_edge hc
  obtain ⟨g, hg, hgb, hg0, hg1, hgi⟩ := hFd.exists_edge hd
  have hsm := contDiff_strip hf hg
  have hcube : ∀ {p}, p ∈ Icc (0 : ℝ × ℝ) 1 → strip f g p ∈ bandCube := fun hp =>
    planePoint_mem_bandCube (strip_mem hfb hgb hp).1 (strip_mem hfb hgb hp).2
  have hleft : ∀ y, strip f g (0, y) = planePoint (-1) ((1 - y) * f 0 - y * g 1) := fun y => by
    simp [strip]
  have hright : ∀ y, strip f g (1, y) = planePoint 1 ((1 - y) * f 1 - y * g 0) := fun y => by
    simp [strip]
    norm_num
  have hmid : ∀ l r y : ℝ, l < y → y < r → ∃ t ∈ Ioo (0 : ℝ) 1, (1 - t) * l + t * r = y :=
    fun l r y hl hr => ⟨(y - l) / (r - l), ⟨div_pos (by linarith) (by linarith),
      (div_lt_one (by linarith)).2 (by linarith)⟩, by
        linear_combination div_mul_cancel₀ (y - l) (by linarith : r - l ≠ 0)⟩
  refine ⟨strip f g, hsm, fun p => (planePoint_apply _ _).2.2, fun p => hcube,
    ⟨(D.smooth_chart.comp hsm).contMDiff, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (D.injective_chart.comp (injective_strip hfb hgb)).injOn
  · intro p _
    rw [mfderiv_eq_fderiv, fderiv_fun_comp p (D.smooth_chart.differentiable (by simp) _)
      (hsm.differentiable (by simp) p)]
    exact (D.injective_fderiv _).comp (injective_fderiv_strip hfb hgb hf hg p)
  · intro p hp
    rw [carrier_loopKnot]
    constructor
    · rintro ⟨t, ht⟩
      have := (D.cube_a t _ (hcube hp) ht.symm).1
      rw [strip, (planePoint_apply _ _).1] at this
      linarith
    · intro h
      obtain ⟨x, y⟩ := p
      obtain rfl : x = 0 := h
      change D.φ (strip f g (0, y)) ∈ _
      rw [hleft]
      exact (side_mem_range D (by simpa using (strip_mem hfb hgb hp).2)).1
  · intro p hp
    rw [carrier_loopKnot]
    constructor
    · rintro ⟨t, ht⟩
      have := (D.cube_b t _ (hcube hp) ht.symm).1
      rw [strip, (planePoint_apply _ _).1] at this
      linarith
    · intro h
      obtain ⟨x, y⟩ := p
      obtain rfl : x = 1 := h
      change D.φ (strip f g (1, y)) ∈ _
      rw [hright]
      exact (side_mem_range D (by simpa using (strip_mem hfb hgb hp).2)).2
  rw [carrier_loopKnot, carrier_loopKnot, carrier_loopKnot]
  refine ⟨disjoint_left.2 ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact D.a_ne_b s t ht.symm
  · rintro _ ⟨t, rfl⟩
    rcases D.sum_cases hc hd t with ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ <;> rw [h.apply_eq]
    · exact .inl (.inl ⟨u, rfl⟩)
    · have hu := Ico_subset_Icc_self h.1
      have hb := cap_bounds hc hu
      have hb' : |c u 1| ≤ 1 := abs_le.2 ⟨hb.1, by linarith⟩
      obtain ⟨hx, hx'⟩ := hfi u hu
      rw [eq_planePoint (hc.apply_two u)]
      rcases hx.lt_or_eq with hlt | heq
      · obtain ⟨p, hp, e⟩ := exists_strip_eq hfb hgb hx (hx' hlt)
          (by linarith [(hgb (1 - (c u 0 + 1) / 2)).2])
        exact .inl (.inr ⟨p, hp, congrArg D.φ e⟩)
      · rcases (abs_eq zero_le_one).1 heq with e | e <;> rw [e]
        exacts [.inr (side_mem_range D hb').2, .inl (.inl (side_mem_range D hb').1)]
    · exact .inr ⟨u, rfl⟩
    · have hu := Ico_subset_Icc_self h.1
      have hb := cap_bounds hd hu
      have hb' : |-d u 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      obtain ⟨hx, hx'⟩ := hgi u hu
      rw [eq_planePoint (hd.apply_two u), neg_planePoint]
      rcases hx.lt_or_eq with hlt | heq
      · obtain ⟨p, hp, e⟩ := exists_strip_eq hfb hgb (x := -d u 0) (y := -d u 1) (by rwa [abs_neg])
          (by linarith [(hfb ((-d u 0 + 1) / 2)).2]) (by
            rw [show 1 - (-d u 0 + 1) / 2 = (d u 0 + 1) / 2 by ring]
            linarith [hx' hlt])
        exact .inl (.inr ⟨p, hp, congrArg D.φ e⟩)
      · rcases (abs_eq zero_le_one).1 heq with e | e <;> rw [e]
        · exact .inl (.inl (side_mem_range D hb').1)
        · rw [neg_neg]
          exact .inr (side_mem_range D hb').2
  · rintro q ⟨hq, hn⟩
    by_contra hns
    obtain ⟨y, hy, rfl⟩ := (exists_side_of_notMem D hc hd).1 q ⟨hq, hns⟩
    rw [mem_range_left_iff D hc hd (abs_le.2 hy), hf0, hg1, not_or] at hns
    obtain ⟨t, ht, e⟩ := hmid (f 0) (-g 1) y (not_le.1 fun h => hns.1 ⟨hy.1, h⟩)
      (not_le.1 fun h => hns.2 ⟨by linarith [hy.2], by linarith⟩)
    refine hn ⟨(0, t), ⟨rfl, ht⟩, ?_⟩
    change D.φ (strip f g (0, t)) = _
    rw [hleft, ← e]
    ring_nf
  · rintro q ⟨hq, hn⟩
    by_contra hns
    obtain ⟨y, hy, rfl⟩ := (exists_side_of_notMem D hc hd).2 q ⟨hq, hns⟩
    rw [mem_range_right_iff D hc hd (abs_le.2 hy), hf1, hg0, not_or] at hns
    obtain ⟨t, ht, e⟩ := hmid (f 1) (-g 0) y (not_le.1 fun h => hns.1 ⟨hy.1, h⟩)
      (not_le.1 fun h => hns.2 ⟨by linarith [hy.2], by linarith⟩)
    refine hn ⟨(1, t), ⟨rfl, ht⟩, ?_⟩
    change D.φ (strip f g (1, t)) = _
    rw [hright, ← e]
    ring_nf
  · rw [disjoint_left]
    rintro _ hq ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have hp : ∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 → (x, t) ∈ Icc (0 : ℝ × ℝ) 1 := fun x hx =>
      ⟨⟨hx.1, ht.1.le⟩, hx.2, ht.2.le⟩
    rcases hx with rfl | rfl
    · change D.φ (strip f g (0, t)) ∈ _ at hq
      have hy := (strip_mem hfb hgb (hp 0 (by norm_num))).2
      simp only [sub_zero] at hy
      rw [hleft, mem_range_left_iff D hc hd hy, hf0, hg1] at hq
      rcases hq with hq | hq
      · nlinarith [hq.2, (hfb 0).2, (hgb 1).2, ht.1, ht.2]
      · nlinarith [hq.2, (hfb 0).2, (hgb 1).2, ht.1, ht.2]
    · change D.φ (strip f g (1, t)) ∈ _ at hq
      have hy := (strip_mem hfb hgb (hp 1 (by norm_num))).2
      simp only [sub_self] at hy
      rw [hright, mem_range_right_iff D hc hd hy, hf1, hg0] at hq
      rcases hq with hq | hq
      · nlinarith [hq.2, (hfb 1).2, (hgb 0).2, ht.1, ht.2]
      · nlinarith [hq.2, (hfb 1).2, (hgb 0).2, ht.1, ht.2]

/-- If each cap follows each side of the band in one piece, then the sum of the two curves is an
official band sum. -/
theorem exists_isBandSum (hFc : FollowsSides c) (hFd : FollowsSides d) :
    ∃ β, _root_.Kirby.IsBandSum β (loopKnot (isEmbeddedLoop_a D)) (loopKnot (isEmbeddedLoop_b D))
      (loopKnot (isEmbeddedLoop_sumCurve D hc hd)) :=
  (exists_isBandSum_plane D hc hd hFc hFd).imp' (fun s p => D.φ (s p)) fun _ h => h.2.2.2

/-- **The sum of two curves by two caps is an official band sum of the two knots, along some band,
exactly if each cap follows each side of the band in one piece**, for all pairs of curves at the
sides of a band and all caps. -/
theorem exists_isBandSum_sumCurve_iff :
    (∃ β, _root_.Kirby.IsBandSum β (loopKnot (isEmbeddedLoop_a D)) (loopKnot (isEmbeddedLoop_b D))
      (loopKnot (isEmbeddedLoop_sumCurve D hc hd))) ↔ FollowsSides c ∧ FollowsSides d :=
  ⟨fun ⟨_, h⟩ => followsSides_of_isBandSum D hc hd h, fun h => exists_isBandSum D hc hd h.1 h.2⟩

omit hc hd in
/-- The sum by the standard caps is an official band sum. -/
theorem exists_isBandSum_bandCap :
    ∃ β, _root_.Kirby.IsBandSum β (loopKnot (isEmbeddedLoop_a D)) (loopKnot (isEmbeddedLoop_b D))
      (loopKnot (isEmbeddedLoop_sumCurve D isBandCap_bandCap isBandCap_bandCap)) :=
  exists_isBandSum D isBandCap_bandCap isBandCap_bandCap followsSides_bandCap followsSides_bandCap

end Published2.Links.Kirby

end
