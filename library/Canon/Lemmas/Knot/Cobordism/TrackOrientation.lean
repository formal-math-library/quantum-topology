/-
The orientation of a link cobordism whose levels are a smooth family of links.
-/
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Knot.Cobordism.Trace
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The orientation of a surface swept out by a family of links

A link cobordism whose level at every time is the link of a smooth family is oriented by the
velocity of the family followed by the upward direction: this is so near and below the height
`0`, and the sign cannot change along a connected piece of the surface.

## Main results

* `Knot.LinkCobordism.wedge_coframe_traceMap_pos`: the sign of the orientation on the swept
  surface.
* `Knot.LinkCobordism.isotopic_of_levels`: two cobordisms with the same swept levels are
  isotopic.
* `Knot.LinkCobordism.wedge_coframe_traceMap_pos_of_relabelled`,
  `Knot.LinkCobordism.isotopic_of_levels_of_relabelled`: the same when the family begins at the
  first link with its components numbered in another way.
-/

open scoped Manifold ContDiff Topology

open Filter

namespace Knot.LinkCobordism

variable {n n₀ n₁ : ℕ} {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- Near a point of a positive parametrization `ξ` of a piece of `S`, the points of `S` are values
of `ξ` at parameters near the given one. -/
theorem exists_param_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {W : Set (ℝ × ℝ)} {ξ : ℝ × ℝ → E}
    (hξ : IsPositiveChart S c W ξ) {g : ℝ × ℝ → E} {q r : ℝ × ℝ} (hg : ContinuousAt g q)
    (hS : ∀ x, g x ∈ S) (hr : r ∈ W) (hqr : g q = ξ r) :
    ∃ w : ℝ × ℝ → ℝ × ℝ, Tendsto w (𝓝 q) (𝓝 r) ∧ ∀ᶠ x in 𝓝 q, w x ∈ W ∧ ξ (w x) = g x := by
  classical
  have key : ∀ N ⊆ W, IsOpen N → r ∈ N → ∀ᶠ x in 𝓝 q, ∃ w ∈ N, ξ w = g x := by
    intro N hNW hN hrN
    obtain ⟨U, hU, hNU⟩ := hξ.2.2.2.1 N hNW hN
    have hrU : ξ r ∈ U := (hNU.subset ⟨r, hrN, rfl⟩).2
    filter_upwards [hg.preimage_mem_nhds (hU.mem_nhds (hqr ▸ hrU))] with x hx
    obtain ⟨w, hw, hwx⟩ := hNU.superset ⟨hS x, hx⟩
    exact ⟨w, hw, hwx⟩
  refine ⟨fun x => if h : ∃ w ∈ W, ξ w = g x then h.choose else r, ?_, ?_⟩
  · rw [tendsto_nhds]
    intro s hs hrs
    filter_upwards [key (s ∩ W) Set.inter_subset_right (hs.inter hξ.1) ⟨hrs, hr⟩] with x hx
    obtain ⟨w, hw, hwx⟩ := hx
    have hW : ∃ w ∈ W, ξ w = g x := ⟨w, hw.2, hwx⟩
    show (if h : ∃ w ∈ W, ξ w = g x then h.choose else r) ∈ s
    rw [dif_pos hW, hξ.2.2.1 hW.choose_spec.1 hw.2 (hW.choose_spec.2.trans hwx.symm)]
    exact hw.1
  · filter_upwards [key W subset_rfl hξ.1 hr] with x hx
    rw [dif_pos hx]
    exact hx.choose_spec

/-- A link cobordism whose level at each time is the link of a smooth family, at the times before
`0` the first link with its components numbered in any way, is oriented everywhere by the
velocity of the family followed by the upward direction. -/
theorem wedge_coframe_traceMap_pos_of_relabelled (S : LinkCobordism K K')
    (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hS : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (Φ t).carrier)
    (h0 : ∀ t < 0, ∀ i, ∃ j, ∀ s, Φ t i s = K j s)
    (i : Fin n) (q : ℝ × ℝ) :
    0 < wedge (S.coframe (Φ q.2 i q.1, q.2))
      (fderiv ℝ (fun q : ℝ × ℝ => (Φ q.2 i q.1, q.2)) q (1, 0))
      (fderiv ℝ (fun q : ℝ × ℝ => (Φ q.2 i q.1, q.2)) q (0, 1)) := by
  set g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun q => (Φ q.2 i q.1, q.2) with hgdef
  have hg : ContDiff ℝ ∞ g := ((hΦ i).comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_snd
  have hmem : ∀ x, g x ∈ S.carrier := fun x =>
    (hS x.2 _).2 (Set.mem_iUnion.2 ⟨i, x.1, rfl⟩)
  set D : ℝ × ℝ → ℝ := fun q =>
    wedge (S.coframe (g q)) (fderiv ℝ g q (1, 0)) (fderiv ℝ g q (0, 1))
  -- the sign at a point is the sign nearby
  have hloc : IsLocallyConstant fun x => decide (0 < D x) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun q₀ => ?_
    obtain ⟨W, ξ, hξ, r, hr, hqr⟩ := S.exists_chart' (g q₀) (hmem q₀)
    obtain ⟨w, hwt, hw⟩ := exists_param_tendsto hξ hg.continuous.continuousAt hmem hr hqr.symm
    set c₀ := collarCoframe (deriv (Φ q₀.2 i) q₀.1)
    set A : ℝ × ℝ → ℝ := fun x => wedge c₀ (fderiv ℝ g x (1, 0)) (fderiv ℝ g x (0, 1))
    set B : ℝ × ℝ → ℝ := fun x => wedge c₀ (fderiv ℝ ξ x (1, 0)) (fderiv ℝ ξ x (0, 1))
    have hA0 : 0 < A q₀ := by
      simp only [A, g]
      rw [Link.fderiv_traceMap_fst Φ (hΦ i), Link.fderiv_traceMap_snd Φ (hΦ i)]
      simp only [c₀]
      rw [wedge_collarCoframe_of_height_one]
      have := (Φ q₀.2).deriv_ne_zero i q₀.1
      positivity
    have hdg : ∀ v, Continuous fun x => fderiv ℝ g x v := fun v =>
      (hg.continuous_fderiv (by simp)).clm_apply continuous_const
    have hAc : Continuous A := by
      simp only [A, wedge]
      exact (((c₀.1.continuous.comp (hdg _)).mul (c₀.2.continuous.comp (hdg _))).sub
        ((c₀.1.continuous.comp (hdg _)).mul (c₀.2.continuous.comp (hdg _))))
    have hdξ : ∀ v, ContinuousAt (fun x => fderiv ℝ ξ x v) r := fun v =>
      ((hξ.2.1.continuousOn_fderiv_of_isOpen hξ.1 (by simp)).continuousAt
        (hξ.1.mem_nhds hr)).clm_apply continuousAt_const
    have hBc : ContinuousAt B r := by
      simp only [B, wedge]
      exact ((c₀.1.continuous.continuousAt.comp (hdξ _)).mul
        (c₀.2.continuous.continuousAt.comp (hdξ _))).sub
          ((c₀.1.continuous.continuousAt.comp (hdξ _)).mul
            (c₀.2.continuous.continuousAt.comp (hdξ _)))
    have hmul : ∀ᶠ x in 𝓝 q₀, w x ∈ W ∧ ∃ m : ℝ, A x = m * B (w x) ∧ (0 < D x ↔ 0 < m) := by
      filter_upwards [hw] with x hx
      obtain ⟨m, hm⟩ := hξ.exists_wedge_eq_mul (hg.differentiable (by simp) x)
        (Eventually.of_forall hmem) hx.1 hx.2.symm
      refine ⟨hx.1, m, hm c₀, ?_⟩
      have hP := hξ.2.2.2.2 _ hx.1
      rw [hx.2] at hP
      simp only [D]
      rw [hm (S.coframe (g x))]
      exact mul_pos_iff_of_pos_right hP
    obtain ⟨-, m₀, hm₀, hD₀⟩ := hmul.self_of_nhds
    have hw0 : w q₀ = r := hξ.2.2.1 hw.self_of_nhds.1 hr (hw.self_of_nhds.2.trans hqr.symm)
    rw [hw0] at hm₀
    have hAB : ∀ᶠ x in 𝓝 q₀, 0 < A x ∧ 0 < B (w x) * B r := by
      have hB : B r ≠ 0 := fun h => by rw [h, mul_zero] at hm₀; exact hA0.ne' hm₀
      exact (hAc.continuousAt.eventually_const_lt hA0).and
        (((hBc.tendsto.comp hwt).mul_const (B r)).eventually_const_lt (mul_self_pos.2 hB))
    filter_upwards [hmul, hAB] with x hx hx'
    obtain ⟨-, m, hm, hD⟩ := hx
    refine decide_eq_decide.2 (hD.trans (Iff.trans ?_ hD₀.symm))
    constructor <;> intro hpos
    · by_contra hle
      nlinarith [mul_pos hA0 hx'.1, mul_nonpos_of_nonneg_of_nonpos hpos.le (not_lt.1 hle),
        mul_pos hpos hx'.2]
    · by_contra hle
      nlinarith [mul_pos hA0 hx'.1, mul_nonpos_of_nonneg_of_nonpos hpos.le (not_lt.1 hle),
        mul_pos hpos hx'.2]
  -- below the height zero it is positive
  obtain ⟨ε, hε, hbot⟩ := S.bottom'
  have hneg : 0 < D (q.1, -1) := by
    simp only [D, g]
    rw [Link.fderiv_traceMap_fst Φ (hΦ i), Link.fderiv_traceMap_snd Φ (hΦ i)]
    obtain ⟨j, hj⟩ := h0 (-1) (by norm_num) i
    have hd : deriv (Φ (-1) i) q.1 = deriv (K j) q.1 :=
      congrArg (fun γ => deriv γ q.1) (funext hj)
    rw [hd, hj, (hbot (-1) (by linarith)).2 j q.1, wedge_collarCoframe_of_height_one]
    have := K.deriv_ne_zero j q.1
    positivity
  have heq := hloc.apply_eq_of_preconnectedSpace q (q.1, -1)
  exact (decide_eq_decide.1 heq).2 hneg

/-- Two link cobordisms with the same ends whose levels are the links of one smooth family, which
begins at the first link with its components numbered in any way, are isotopic: they have the
same points and the same orientation. -/
theorem isotopic_of_levels_of_relabelled (S S' : LinkCobordism K K')
    (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hS : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (Φ t).carrier)
    (hS' : ∀ t x, (x, t) ∈ S'.carrier ↔ x ∈ (Φ t).carrier) (h0 : ∀ t < 0, ∀ i, ∃ j, ∀ s, Φ t i s = K j s) :
    S.IsotopicB S' := by
  have hcar : S.carrier = S'.carrier := Set.ext fun p => (hS p.2 p.1).trans (hS' p.2 p.1).symm
  refine ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
    by simpa using hcar, fun V φ hφ => ?_⟩
  show IsPositiveChart S'.carrier S'.coframe V φ
  refine ⟨hφ.1, hφ.2.1, hφ.2.2.1, hcar ▸ hφ.2.2.2.1, fun v hv => ?_⟩
  have hp : φ v ∈ S.carrier := hφ.mapsTo hv
  obtain ⟨i, s, hs⟩ := Set.mem_iUnion.1 ((hS (φ v).2 (φ v).1).1 hp)
  have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => (Φ q.2 i q.1, q.2) :=
    ((hΦ i).comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_snd
  have hgv : (Φ (φ v).2 i s, (φ v).2) = φ v := Prod.ext hs rfl
  obtain ⟨m, hm⟩ := hφ.exists_wedge_eq_mul (Φ := fun q : ℝ × ℝ => (Φ q.2 i q.1, q.2))
    (q := (s, (φ v).2)) (hg.differentiable (by simp) _)
    (Eventually.of_forall fun q => (hS q.2 _).2 (Set.mem_iUnion.2 ⟨i, q.1, rfl⟩)) hv hgv
  have h1 := wedge_coframe_traceMap_pos_of_relabelled S hΦ hS h0 i (s, (φ v).2)
  have h2 := wedge_coframe_traceMap_pos_of_relabelled S' hΦ hS' h0 i (s, (φ v).2)
  rw [hm, hgv] at h1 h2
  have hmpos : 0 < m := (mul_pos_iff_of_pos_right (hφ.2.2.2.2 v hv)).1 h1
  exact (mul_pos_iff_of_pos_left hmpos).1 h2

/-- A link cobordism whose level at each time is the link of a smooth family, the first link at
the times before `0`, is oriented everywhere by the velocity of the family followed by the
upward direction. -/
theorem wedge_coframe_traceMap_pos (S : LinkCobordism L L')
    (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hS : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (Φ t).carrier) (h0 : ∀ t < 0, Φ t = L)
    (i : Fin n) (q : ℝ × ℝ) :
    0 < wedge (S.coframe (Φ q.2 i q.1, q.2))
      (fderiv ℝ (fun q : ℝ × ℝ => (Φ q.2 i q.1, q.2)) q (1, 0))
      (fderiv ℝ (fun q : ℝ × ℝ => (Φ q.2 i q.1, q.2)) q (0, 1)) :=
  wedge_coframe_traceMap_pos_of_relabelled S hΦ hS (fun t ht i => ⟨i, fun s => by rw [h0 t ht]⟩) i q

/-- Two link cobordisms with the same ends whose levels are the links of one smooth family are
isotopic: they have the same points and the same orientation. -/
theorem isotopic_of_levels (S S' : LinkCobordism L L')
    (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hS : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (Φ t).carrier)
    (hS' : ∀ t x, (x, t) ∈ S'.carrier ↔ x ∈ (Φ t).carrier) (h0 : ∀ t < 0, Φ t = L) :
    S.IsotopicB S' :=
  isotopic_of_levels_of_relabelled S S' hΦ hS hS' fun t ht i => ⟨i, fun s => by rw [h0 t ht]⟩

end Knot.LinkCobordism
