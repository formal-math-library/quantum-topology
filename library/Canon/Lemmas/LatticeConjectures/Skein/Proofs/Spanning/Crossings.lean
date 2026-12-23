/-
The crossings of loose data with a level of an edge.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Band
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Crossings of a level of an edge

A chart of an edge is a positive map of the chart domain of the edges, with the coordinate along the
edge first. At a regular level of it that no square meets, loose data that stay in the cross section
consist nearby of finitely many graphs over the coordinate along the edge, each a part of one
ribbon, and their framings are given by moving vectors of the cross section.

## Main definitions

* `LatticeConjectures.Skein.IsRegularLevel`: levels crossed only transversally and by strands.
* `LatticeConjectures.Skein.IsGraphPiece`: data that are a framed graph near a point of an edge.

## Main results

* `LatticeConjectures.Skein.exists_regularLevel`: regular levels near a level free of squares.
* `LatticeConjectures.Skein.exists_crossings`: the graphs.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function Filter RibbonGraphB
open RibbonGraphB.Exists MeasureTheory
open scoped ContDiff Topology

universe v w

noncomputable section

namespace LatticeConjectures.Skein

/-- The closure of the cross section. -/
def closedSection : Set (ℝ × ℝ) :=
  Icc (-(3 / 4)) (3 / 4) ×ˢ Icc (-(1 / 4)) (1 / 4)

/-- The cross section lies in its closure. -/
theorem crossSection_subset_closedSection : crossSection ⊆ closedSection :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

/-- A closed part of an edge away from its ends. -/
theorem Icc_prod_closedSection_subset {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    Icc a b ×ˢ closedSection ⊆ bandDom :=
  prod_mono (Icc_subset_Ioo ha hb)
    (prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num))
      (Icc_subset_Ioo (by norm_num) (by norm_num)))

/-- Closed parts of an edge are compact. -/
theorem isCompact_Icc_prod_closedSection (a b : ℝ) : IsCompact (Icc a b ×ˢ closedSection) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Shape C}
  {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

variable (Φ) in
/-- The inverse of a chart of an edge. -/
def bandInv : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  invFunOn Φ bandDom

/-- The inverse of a chart of an edge inverts it. -/
theorem bandInv_apply (hΦ : IsPositiveMap Φ bandDom) {q : ℝ × ℝ × ℝ} (hq : q ∈ bandDom) :
    bandInv Φ (Φ q) = q :=
  hΦ.injOn.leftInvOn_invFunOn hq

/-- The inverse of a chart of an edge is smooth. -/
theorem contDiffOn_bandInv (hΦ : IsPositiveMap Φ bandDom) :
    IsOpen (Φ '' bandDom) ∧ ContDiffOn ℝ ∞ (bandInv Φ) (Φ '' bandDom) :=
  Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_bandDom
    hΦ.contDiffOn hΦ.injOn
    fun x hx => bijective_fderiv_of_det3_pos (hΦ.det_pos x hx)

/-- A level of an edge that no square meets and every strand crosses transversally. -/
structure IsRegularLevel (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (S : Shape C) (t : ℝ) : Prop where
  mem : t ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  plaque_notMem : ∀ c, ∀ q ∈ unitSquare, S.plaque c q ∉ Φ '' ({t} ×ˢ closedSection)
  regular : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ ({t} : Set ℝ) ×ˢ closedSection,
    S.strand r s = Φ q → deriv (fun s => (bandInv Φ (S.strand r s)).1) s ≠ 0

/-- **Regular levels** lie near every level that no square meets. -/
theorem exists_regularLevel (hΦ : IsPositiveMap Φ bandDom) (hS : S.IsLoose) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (hsq : ∀ c, ∀ q ∈ unitSquare, S.plaque c q ∉ Φ '' ({t₀} ×ˢ closedSection)) :
    ∃ t, IsRegularLevel Φ S t := by
  have hsub : Icc (1 / 4) (3 / 4) ×ˢ closedSection ⊆ bandDom :=
    Icc_prod_closedSection_subset (by norm_num) (by norm_num)
  have hcont := (hΦ.contDiffOn.continuousOn.mono hsub)
  set Q : Set (ℝ × ℝ × ℝ) := (Icc (1 / 4) (3 / 4) ×ˢ closedSection) ∩
    Φ ⁻¹' ⋃ c, S.plaque c '' unitSquare with hQ
  have hQc : IsCompact Q := (isCompact_Icc_prod_closedSection _ _).of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed (isCompact_Icc_prod_closedSection _ _).isClosed
      ((isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc).image
        (hS.plaque_contDiff c).continuous).isClosed)) inter_subset_left
  have hnot : t₀ ∉ Prod.fst '' Q := by
    rintro ⟨q, ⟨⟨-, hq2⟩, hq⟩, rfl⟩
    obtain ⟨c, q', hq', he⟩ := mem_iUnion.1 hq
    exact hsq c q' hq' ⟨q, ⟨rfl, hq2⟩, he.symm⟩
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1
    (isOpen_Ioo.inter (hQc.image continuous_fst).isClosed.isOpen_compl) t₀
    (show t₀ ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∩ (Prod.fst '' Q)ᶜ from ⟨ht₀, hnot⟩)
  set crit : Fin S.graph.ribbons → Set ℝ := fun r => {s | S.strand r s ∈ Φ '' bandDom ∧
    deriv (fun s => (bandInv Φ (S.strand r s)).1) s = 0}
  have hnull : volume (⋃ r, (fun s => (bandInv Φ (S.strand r s)).1) '' crit r) = 0 := by
    refine measure_iUnion_null fun r => ?_
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun s => fderiv ℝ (fun s => (bandInv Φ (S.strand r s)).1) s) (fun s hs => ?_)
      fun s hs => ?_
    · obtain ⟨hopen, hsm⟩ := contDiffOn_bandInv hΦ
      exact (((hsm.contDiffAt (hopen.mem_nhds hs.1)).comp s (hS.strand_contDiff r).contDiffAt).fst
        |>.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    · have h0 : fderiv ℝ (fun s => (bandInv Φ (S.strand r s)).1) s = 0 :=
        ContinuousLinearMap.ext_ring (by simpa using hs.2)
      change (fderiv ℝ (fun s => (bandInv Φ (S.strand r s)).1) s).det = 0
      rw [h0]
      simp [ContinuousLinearMap.det]
  obtain ⟨t, ht, htn⟩ := not_subset.1 fun hsub : Ioo (t₀ - η) (t₀ + η) ⊆
      ⋃ r, (fun s => (bandInv Φ (S.strand r s)).1) '' crit r => by
    have h := measure_mono_null hsub hnull
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h
    linarith
  obtain ⟨htI, htQ⟩ := hball (by rw [Real.ball_eq_Ioo]; exact ht)
  refine ⟨t, htI, fun c q hq hm => ?_, fun r s hs q hq he hd => htn ?_⟩
  · obtain ⟨x, hx, hxe⟩ := hm
    exact htQ ⟨x, ⟨⟨hx.1.symm ▸ Ioo_subset_Icc_self htI, hx.2⟩,
      mem_iUnion.2 ⟨c, q, hq, hxe.symm⟩⟩, hx.1⟩
  · have hqd : q ∈ bandDom := hsub ⟨hq.1.symm ▸ Ioo_subset_Icc_self htI, hq.2⟩
    exact mem_iUnion.2 ⟨r, s, ⟨⟨q, hqd, he.symm⟩, hd⟩, by
      simp only [he, bandInv_apply hΦ hqd]
      exact hq.1⟩

/-- Near the points of the open set `Ω` of an edge the data are the graph of `g`, a part of the
ribbon `r` run through along the edge or, for `u = false`, against it, framed by the vectors
`m`. -/
structure IsGraphPiece (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (S : Shape C) (Ω : Set (ℝ × ℝ × ℝ)) (J : Set ℝ)
    (r : Fin S.graph.ribbons) (u : Bool) (g m : ℝ → ℝ × ℝ) : Prop where
  plaque_ne : ∀ q ∈ Ω, ∀ c, ∀ x ∈ unitSquare, S.plaque c x ≠ Φ q
  g_contDiffOn : ContDiffOn ℝ ∞ g J
  m_contDiffOn : ContDiffOn ℝ ∞ m J
  graph_mem : ∀ t ∈ J, (t, g t) ∈ bandDom ∧ Φ (t, g t) ∈ shapePoints S
  eq_graph : ∀ q ∈ Ω, Φ q ∈ shapePoints S → q.1 ∈ J ∧ q.2 = g q.1
  strand_eq : ∀ r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Ω, S.strand r' s = Φ q → r' = r ∧
    ∃ a d : ℝ, 0 < a ∧
      deriv (S.strand r') s = fderiv ℝ Φ q ((a * outward u) • ((1 : ℝ), deriv g q.1)) ∧
      S.framing r' s = fderiv ℝ Φ q (d • ((1 : ℝ), deriv g q.1) + ((0 : ℝ), m q.1))

/-- A strand that runs through a level meeting no square does not end there. -/
theorem mem_Ioo_of_crossing (hS : S.IsLoose) {t : ℝ} (hlev : IsRegularLevel Φ S t)
    {r : Fin S.graph.ribbons} (hr : S.graph.annular r = false) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ ({t} : Set ℝ) ×ˢ closedSection)
    (he : S.strand r s = Φ q) : s ∈ Ioo (0 : ℝ) 1 := by
  have key : ∀ top : Bool, s ≠ level top := fun top hst => by
    have hb := hS.closed (r, top)
    simp only [RibbonGraphB.IsFree, hr, true_and, not_forall, not_not] at hb
    obtain ⟨c, top', hmem⟩ := hb
    obtain ⟨xs, -, hxs, h2⟩ := hS.legs_attached c top'
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    have hlen := h2.length_eq
    have hleg := List.forall₂_iff_get.1 h2
    obtain ⟨h1, -, -⟩ := hleg.2 i hi (hlen ▸ hi)
    simp only [List.get_eq_getElem, hget] at h1
    refine hlev.plaque_notMem c (xs[i]'(hlen ▸ hi), level top')
      ⟨Ioo_subset_Icc_self (hxs _ (List.getElem_mem _)), level_mem_Icc top'⟩ ⟨q, hq, ?_⟩
    rw [← he, hst]
    exact h1
  exact ⟨lt_of_le_of_ne hs.1 fun h => key false (by simpa [level] using h.symm),
    lt_of_le_of_ne hs.2 fun h => key true (by simpa [level] using h)⟩

/-- Near a parameter in the unit interval an annular strand stays in the data, and so does a
strand that stays in the unit interval. -/
theorem strand_mem_shapePoints_of_abs_lt (hS : S.IsLoose) {r : Fin S.graph.ribbons} {s₀ s : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hd : |s - s₀| < 1 / 2)
    (hr : S.graph.annular r = false → s ∈ Icc (0 : ℝ) 1) : S.strand r s ∈ shapePoints S := by
  by_cases ha : S.graph.annular r = false
  · exact strand_mem_shapePoints r (hr ha)
  obtain ⟨hp, -⟩ := hS.annular_periodic r (by simpa using ha)
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hd
  rcases lt_or_ge s 0 with h0 | h0
  · rw [← hp s]
    exact strand_mem_shapePoints r ⟨by linarith [hs₀.1], by linarith⟩
  rcases le_or_gt s 1 with h1 | h1
  · exact strand_mem_shapePoints r ⟨h0, h1⟩
  · rw [← hp.sub_eq s]
    exact strand_mem_shapePoints r ⟨by linarith, by linarith [hs₀.2]⟩

/-- Near a point of an edge that no square meets, no square meets the edge. -/
theorem eventually_plaque_ne (hΦ : IsPositiveMap Φ bandDom) (hS : S.IsLoose) {z : ℝ × ℝ × ℝ}
    (hzd : z ∈ bandDom)
    (h : ∀ c, ∀ q ∈ unitSquare, S.plaque c q ≠ Φ z) :
    ∀ᶠ x in 𝓝 z, ∀ c, ∀ q ∈ unitSquare, S.plaque c q ≠ Φ x := by
  refine eventually_all.2 fun c =>
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q hq => ?_
  have h1 : ContinuousAt (fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ => S.plaque c p.2) (z, q) :=
    ((hS.plaque_contDiff c).continuous.comp continuous_snd).continuousAt
  have h2 : ContinuousAt (fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ => Φ p.1) (z, q) :=
    ContinuousAt.comp' (g := Φ)
      (hΦ.contDiffOn.continuousOn.continuousAt (isOpen_bandDom.mem_nhds hzd))
      continuousAt_fst
  filter_upwards [(h1.sub h2).eventually_ne (sub_ne_zero.2 (h c q hq))] with p hp hpe
    using hp (sub_eq_zero.2 hpe)

/-- Near a point of an edge on a strand, every strand there is that strand at a nearby
parameter. -/
theorem eventually_strand_eq (hΦ : IsPositiveMap Φ bandDom) (hS : S.IsLoose)
    {r : Fin S.graph.ribbons} {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) {z : ℝ × ℝ × ℝ}
    (hzd : z ∈ bandDom) (he : S.strand r s₀ = Φ z) {I : Set ℝ} (hI : I ∈ 𝓝 s₀) :
    ∀ᶠ x in 𝓝 z, ∀ r', ∀ s ∈ Icc (0 : ℝ) 1, S.strand r' s = Φ x →
      r' = r ∧ ∃ s' ∈ I, bandInv Φ (S.strand r s') = x ∧
        deriv (S.strand r') s = deriv (S.strand r) s' ∧ S.framing r' s = S.framing r s' := by
  refine eventually_all.2 fun r' => ?_
  have key : ∀ᶠ x in 𝓝 z, ∀ s ∈ Icc (0 : ℝ) 1, s ∈ Icc (0 : ℝ) 1 →
      S.strand r' s = Φ x → r' = r ∧ ∃ s' ∈ I, bandInv Φ (S.strand r s') = x ∧
        deriv (S.strand r') s = deriv (S.strand r) s' ∧ S.framing r' s = S.framing r s' := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    by_cases hne : S.strand r' s = Φ z
    swap
    · have h1 : ContinuousAt (fun p : (ℝ × ℝ × ℝ) × ℝ => S.strand r' p.2) (z, s) :=
        ((hS.strand_contDiff r').continuous.comp continuous_snd).continuousAt
      have h2 : ContinuousAt (fun p : (ℝ × ℝ × ℝ) × ℝ => Φ p.1) (z, s) :=
        ContinuousAt.comp' (g := Φ)
          (hΦ.contDiffOn.continuousOn.continuousAt
            (isOpen_bandDom.mem_nhds hzd)) continuousAt_fst
      filter_upwards [(h1.sub h2).eventually_ne (sub_ne_zero.2 hne)] with p hp _ h
      exact absurd (sub_eq_zero.2 h) hp
    obtain ⟨rfl, hcases⟩ := hS.strand_injective r' r s hs s₀ hs₀ (hne.trans he.symm)
    obtain ⟨k, hks, hk⟩ : ∃ k : ℝ, s + k = s₀ ∧
        ∀ x, S.strand r' (x + k) = S.strand r' x ∧ S.framing r' (x + k) = S.framing r' x := by
      rcases hcases with rfl | ⟨ha, h1⟩
      · exact ⟨0, add_zero _, fun x => by simp⟩
      obtain ⟨hp, hp'⟩ := hS.annular_periodic r' ha
      rcases (abs_eq zero_le_one).1 h1 with h | h
      · exact ⟨-1, by linarith, fun x => ⟨by simpa [← sub_eq_add_neg] using hp.sub_eq x,
          by simpa [← sub_eq_add_neg] using hp'.sub_eq x⟩⟩
      · exact ⟨1, by linarith, fun x => ⟨hp x, hp' x⟩⟩
    have hc1 : ContinuousAt (fun p : (ℝ × ℝ × ℝ) × ℝ => p.2 + k) (z, s) := by fun_prop
    filter_upwards [hc1.preimage_mem_nhds (show I ∈ 𝓝 (s + k) from hks.symm ▸ hI),
      continuous_fst.continuousAt.eventually_mem (isOpen_bandDom.mem_nhds hzd)]
      with p hp hpd _ h
    refine ⟨rfl, p.2 + k, hp, ?_, ?_, (hk p.2).2.symm⟩
    · rw [(hk p.2).1, h]
      exact bandInv_apply hΦ hpd
    · rw [← deriv_comp_add_const]
      exact congrArg (fun f : ℝ → ℝ × ℝ × ℝ => deriv f p.2) (funext fun x => ((hk x).1).symm)
  exact key.mono fun x hx s hs => hx s hs hs

/-- The interval of parameters of a crossing: there the strand stays in the chart of the edge and
runs strictly along it. -/
theorem exists_crossingWindow (hΦ : IsPositiveMap Φ bandDom) (hS : S.IsLoose) {t₀ : ℝ}
    (hlev : IsRegularLevel Φ S t₀)
    {z : ℝ × ℝ × ℝ} (hz : z ∈ ({t₀} : Set ℝ) ×ˢ closedSection) (hzd : z ∈ bandDom)
    {r : Fin S.graph.ribbons} {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (he : S.strand r s₀ = Φ z) :
    ∃ (u : Bool) (ρ : ℝ), 0 < ρ ∧ (∀ s ∈ Ioo (s₀ - ρ) (s₀ + ρ), S.strand r s ∈ Φ '' bandDom ∧
        0 < outward u * (deriv (fun s => bandInv Φ (S.strand r s)) s).1 ∧
        (S.graph.annular r = false → s ∈ Ioo (0 : ℝ) 1) ∧ |s - s₀| < 1 / 2) ∧
      InjOn (fun s => (bandInv Φ (S.strand r s)).1) (Ioo (s₀ - ρ) (s₀ + ρ)) := by
  obtain ⟨hopen, hinv⟩ := contDiffOn_bandInv hΦ
  set c : ℝ → ℝ × ℝ × ℝ := fun s => bandInv Φ (S.strand r s)
  set ρ₀ : Set ℝ := S.strand r ⁻¹' (Φ '' bandDom)
  have hρo : IsOpen ρ₀ := hopen.preimage (hS.strand_contDiff r).continuous
  have hcc : ContDiffOn ℝ ∞ c ρ₀ := hinv.comp (hS.strand_contDiff r).contDiffOn fun _ h => h
  have hdc : ContDiffOn ℝ ∞ (deriv c) ρ₀ := hcc.deriv_of_isOpen hρo (by simp)
  have hct : ∀ s ∈ ρ₀, HasDerivAt (fun s => (c s).1) (deriv c s).1 s := fun s hs =>
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s
      ((hcc.contDiffAt (hρo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hmem : s₀ ∈ ρ₀ := ⟨z, hzd, he.symm⟩
  have hd0 : (deriv c s₀).1 ≠ 0 := fun h0 =>
    hlev.regular r s₀ hs₀ z hz he ((hct s₀ hmem).deriv.trans h0)
  obtain ⟨u, hu⟩ : ∃ u, 0 < outward u * (deriv c s₀).1 := by
    rcases lt_or_gt_of_ne hd0 with h | h
    exacts [⟨false, by simpa [outward] using h⟩, ⟨true, by simpa [outward] using h⟩]
  obtain ⟨ρ, hρ, hI⟩ : ∃ ρ > (0 : ℝ), ∀ s ∈ Ioo (s₀ - ρ) (s₀ + ρ), s ∈ ρ₀ ∧
      0 < outward u * (deriv c s).1 ∧
      (S.graph.annular r = false → s ∈ Ioo (0 : ℝ) 1) ∧ |s - s₀| < 1 / 2 := by
    have h1 : ∀ᶠ s in 𝓝 s₀, s ∈ ρ₀ ∧ 0 < outward u * (deriv c s).1 ∧
        (S.graph.annular r = false → s ∈ Ioo (0 : ℝ) 1) ∧ |s - s₀| < 1 / 2 := by
      refine (hρo.eventually_mem hmem).and
        (((continuousAt_const.mul ((hdc.continuousOn.fst).continuousAt
          (hρo.mem_nhds hmem))).eventually_const_lt hu).and (Eventually.and ?_ ?_))
      · by_cases hr : S.graph.annular r = false
        · filter_upwards [isOpen_Ioo.eventually_mem
            (mem_Ioo_of_crossing hS hlev hr hs₀ hz he)] with s hs _ using hs
        · exact Eventually.of_forall fun s h => absurd h hr
      · exact (continuous_id.sub continuous_const).abs.continuousAt.eventually_lt_const
          (by simp)
    obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
    exact ⟨ρ, hρ, fun s hs => hb s (by rwa [Real.ball_eq_Ioo])⟩
  refine ⟨u, ρ, hρ, hI, ?_⟩
  have key : ∀ a ∈ Ioo (s₀ - ρ) (s₀ + ρ), ∀ b ∈ Ioo (s₀ - ρ) (s₀ + ρ), a < b →
      (c a).1 ≠ (c b).1 := by
    intro a ha b hb h hab
    have hsub : ∀ x ∈ Icc a b, x ∈ Ioo (s₀ - ρ) (s₀ + ρ) := fun x hx =>
      ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
    obtain ⟨x, hx, hx0⟩ := exists_deriv_eq_zero h
      (fun x hx => (hct x (hI x (hsub x hx)).1).continuousAt.continuousWithinAt) hab
    obtain ⟨hx1, hx2, -⟩ := hI x (hsub x (Ioo_subset_Icc_self hx))
    exact hx2.ne' (by rw [← (hct x hx1).deriv, hx0, mul_zero])
  intro a ha b hb hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  exacts [key a ha b hb h hab, key b hb a ha h hab.symm]

/-- A curve that runs strictly along the first coordinate is a graph over it. -/
theorem exists_graphParameter {c : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hcc : ContDiffOn ℝ ∞ c I) (hinj : InjOn (fun s => (c s).1) I)
    (hne : ∀ s ∈ I, (deriv c s).1 ≠ 0) :
    ∃ σ : ℝ → ℝ, IsOpen ((fun s => (c s).1) '' I) ∧
      ContDiffOn ℝ ∞ σ ((fun s => (c s).1) '' I) ∧ (∀ s ∈ I, σ ((c s).1) = s) ∧
      (∀ t ∈ (fun s => (c s).1) '' I, σ t ∈ I ∧ (c (σ t)).1 = t) ∧
      ∀ s ∈ I, deriv c s = (deriv c s).1 • ((1 : ℝ), deriv (fun t => (c (σ t)).2) (c s).1) := by
  have hd : ∀ s ∈ I, HasDerivAt c (deriv c s) s := fun s hs =>
    ((hcc.contDiffAt (hI.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hct : ∀ s ∈ I, HasDerivAt (fun s => (c s).1) (deriv c s).1 s := fun s hs =>
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s (hd s hs)
  obtain ⟨hJ, hσ⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hI hcc.fst hinj fun s hs => by
    have h1 : fderiv ℝ (fun s => (c s).1) s 1 ≠ 0 := by
      rw [fderiv_apply_one_eq_deriv, (hct s hs).deriv]
      exact hne s hs
    have hinj' : Function.Injective (fderiv ℝ (fun s => (c s).1) s) :=
      (injective_iff_map_eq_zero _).2 fun v hv => by
        rw [show v = v • (1 : ℝ) by simp, map_smul] at hv
        exact (smul_eq_zero.1 hv).resolve_right h1
    exact ⟨hinj', (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (fun s => (c s).1) s : ℝ →ₗ[ℝ] ℝ))).1 hinj'⟩
  set σ := invFunOn (fun s => (c s).1) I
  have hσI : ∀ t ∈ (fun s => (c s).1) '' I, σ t ∈ I ∧ (c (σ t)).1 = t := fun t ht =>
    ⟨invFunOn_mem ht, invFunOn_eq ht⟩
  have hσc : ∀ s ∈ I, σ ((c s).1) = s := fun s hs => hinj.leftInvOn_invFunOn hs
  refine ⟨σ, hJ, hσ, hσc, hσI, fun s hs => Prod.ext (by simp) ?_⟩
  have hev : (fun s => (c (σ (c s).1)).2) =ᶠ[𝓝 s] fun s => (c s).2 := by
    filter_upwards [hI.mem_nhds hs] with x hx
    rw [hσc x hx]
  have hgc : ContDiffOn ℝ ∞ (fun t => (c (σ t)).2) ((fun s => (c s).1) '' I) :=
    (hcc.comp hσ fun t ht => (hσI t ht).1).snd
  have h1 : HasDerivAt (fun s => (c (σ (c s).1)).2)
      ((deriv c s).1 • deriv (fun t => (c (σ t)).2) (c s).1) s :=
    HasDerivAt.scomp (g₁ := fun t => (c (σ t)).2) (h := fun s => (c s).1) s
      ((hgc.contDiffAt (hJ.mem_nhds ⟨s, hs, rfl⟩)).differentiableAt (by simp)).hasDerivAt
      (hct s hs)
  have h2 := h1.unique (((
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s (hd s hs)) :
    HasDerivAt (fun s => (c s).2) (deriv c s).2 s).congr_of_eventuallyEq hev)
  simpa using h2.symm

/-- The differentials of a chart of an edge and of its inverse are inverse to each other. -/
theorem fderiv_bandInv (hΦ : IsPositiveMap Φ bandDom) {x : ℝ × ℝ × ℝ} (hx : x ∈ Φ '' bandDom)
    (v : ℝ × ℝ × ℝ) :
    fderiv ℝ Φ (bandInv Φ x) (fderiv ℝ (bandInv Φ) x v) = v := by
  obtain ⟨hopen, hinv⟩ := contDiffOn_bandInv hΦ
  have hid : Φ ∘ bandInv Φ =ᶠ[𝓝 x] id := by
    filter_upwards [hopen.mem_nhds hx] with y hy using invFunOn_eq hy
  have hB : DifferentiableAt ℝ Φ (bandInv Φ x) :=
    (hΦ.contDiffOn.contDiffAt (isOpen_bandDom.mem_nhds
      (invFunOn_mem hx : bandInv Φ x ∈ bandDom))).differentiableAt (by simp)
  have h1 := hid.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x hB ((hinv.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)),
    fderiv_id] at h1
  exact congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L v) h1

/-- **One crossing**: near a point of a regular level the data are one framed graph. -/
theorem exists_graphPiece (hΦ : IsPositiveMap Φ bandDom) (hS : S.IsLoose) {t₀ : ℝ}
    (hlev : IsRegularLevel Φ S t₀)
    {z : ℝ × ℝ × ℝ} (hz : z ∈ ({t₀} : Set ℝ) ×ˢ closedSection)
    (hzS : Φ z ∈ shapePoints S) :
    ∃ (Ω : Set (ℝ × ℝ × ℝ)) (J : Set ℝ) (r : Fin S.graph.ribbons) (u : Bool) (g m : ℝ → ℝ × ℝ),
      IsOpen Ω ∧ z ∈ Ω ∧ IsOpen J ∧ t₀ ∈ J ∧ g t₀ = z.2 ∧ m t₀ ≠ 0 ∧
        IsGraphPiece Φ S Ω J r u g m := by
  classical
  have hzd : z ∈ bandDom := Icc_prod_closedSection_subset (a := 1 / 4) (b := 3 / 4) (by norm_num)
    (by norm_num) ⟨(show z.1 = t₀ from hz.1).symm ▸ Ioo_subset_Icc_self hlev.mem, hz.2⟩
  obtain ⟨r, s₀, hs₀, he⟩ : ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, S.strand r s = Φ z := by
    rcases hzS with h | h
    · simp only [mem_iUnion, mem_image] at h
      exact h
    · simp only [mem_iUnion, mem_image] at h
      obtain ⟨c, q, hq, hc⟩ := h
      exact absurd ⟨z, hz, hc.symm⟩ (hlev.plaque_notMem c q hq)
  obtain ⟨hopen, hinv⟩ := contDiffOn_bandInv hΦ
  set ρ₀ : Set ℝ := S.strand r ⁻¹' (Φ '' bandDom) with hρ₀
  have hρo : IsOpen ρ₀ := hopen.preimage (hS.strand_contDiff r).continuous
  set c : ℝ → ℝ × ℝ × ℝ := fun s => bandInv Φ (S.strand r s) with hc
  have hcc : ContDiffOn ℝ ∞ c ρ₀ := hinv.comp (hS.strand_contDiff r).contDiffOn fun _ h => h
  set N : ℝ → ℝ × ℝ × ℝ := fun s => fderiv ℝ (bandInv Φ) (S.strand r s) (S.framing r s) with hN
  have hNc : ContDiffOn ℝ ∞ N ρ₀ :=
    ((hinv.fderiv_of_isOpen hopen (m := ∞) (by simp)).comp (hS.strand_contDiff r).contDiffOn
      fun _ h => h).clm_apply (hS.framing_contDiff r).contDiffOn
  obtain ⟨u, ρ, hρ, hI, hinj⟩ := exists_crossingWindow hΦ hS hlev hz hzd hs₀ he
  have hne : ∀ s ∈ Ioo (s₀ - ρ) (s₀ + ρ), (deriv c s).1 ≠ 0 := fun s hs h0 =>
    (hI s hs).2.1.ne' (by rw [h0, mul_zero])
  set I : Set ℝ := Ioo (s₀ - ρ) (s₀ + ρ) with hIdef
  have hs₀I : s₀ ∈ I := ⟨by linarith, by linarith⟩
  obtain ⟨σ, hJ, hσ, hσc, hσI, hvel⟩ := exists_graphParameter isOpen_Ioo
    (hcc.mono fun s hs => (hI s hs).1) hinj hne
  set J := (fun s => (c s).1) '' I with hJdef
  set g : ℝ → ℝ × ℝ := fun t => (c (σ t)).2 with hg
  have hgc : ContDiffOn ℝ ∞ g J :=
    (hcc.comp hσ fun t ht => (hI _ (hσI t ht).1).1).snd
  set m : ℝ → ℝ × ℝ := fun t => (N (σ t)).2 - (N (σ t)).1 • deriv g t with hm
  have hNσ : ContDiffOn ℝ ∞ (fun t => N (σ t)) J := hNc.comp hσ fun t ht => (hI _ (hσI t ht).1).1
  have hgd : ContDiffOn ℝ ∞ (deriv g) J := hgc.deriv_of_isOpen hJ (by simp)
  have hmc : ContDiffOn ℝ ∞ m J := hNσ.snd.sub (hNσ.fst.smul hgd)
  have hB : ∀ q ∈ bandDom, DifferentiableAt ℝ Φ q := fun q hq =>
    (hΦ.contDiffOn.contDiffAt (isOpen_bandDom.mem_nhds hq)).differentiableAt
      (by simp)
  have hBc : ∀ s ∈ I, c s ∈ bandDom ∧ Φ (c s) = S.strand r s := fun s hs =>
    ⟨invFunOn_mem (hI s hs).1, invFunOn_eq (hI s hs).1⟩
  have hdata : ∀ s ∈ I, deriv (S.strand r) s =
      fderiv ℝ Φ (c s) ((deriv c s).1 • ((1 : ℝ), deriv g (c s).1)) ∧
      S.framing r s = fderiv ℝ Φ (c s)
        ((N s).1 • ((1 : ℝ), deriv g (c s).1) + ((0 : ℝ), m (c s).1)) := by
    intro s hs
    have hd := ((hcc.contDiffAt (hρo.mem_nhds (hI s hs).1)).differentiableAt (by simp)).hasDerivAt
    refine ⟨?_, ?_⟩
    · have hev : Φ ∘ c =ᶠ[𝓝 s] S.strand r := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx using (hBc x hx).2
      rw [← hvel s hs, ← hev.deriv_eq]
      exact ((hB _ (hBc s hs).1).hasFDerivAt.comp_hasDerivAt s hd).deriv
    · have hNsplit : (N s).1 • ((1 : ℝ), deriv g (c s).1) + ((0 : ℝ), m (c s).1) = N s := by
        simp only [hm, hσc s hs]
        exact Prod.ext (by simp) (by simp)
      rw [hNsplit]
      exact (fderiv_bandInv hΦ (hI s hs).1 _).symm
  have hcs₀ : c s₀ = z := by rw [hc]; simp only [he]; exact bandInv_apply hΦ hzd
  have hz1 : z.1 = t₀ := hz.1
  have hev := eventually_strand_eq hΦ hS hs₀ hzd he (isOpen_Ioo.mem_nhds hs₀I)
  have hsqev := eventually_plaque_ne hΦ hS hzd
    fun k q hq h => hlev.plaque_notMem k q hq ⟨z, hz, h.symm⟩
  obtain ⟨Ω, hΩ, hΩo, hzΩ⟩ := eventually_nhds_iff.1 (hev.and hsqev)
  refine ⟨Ω, J, r, u, g, m, hΩo, hzΩ, hJ, ⟨s₀, hs₀I, by simp only [hcs₀, hz1]⟩, ?_, ?_,
    ⟨fun q hq k x hx => (hΩ q hq).2 k x hx, hgc, hmc, fun t ht => ?_, fun q hq hqS => ?_,
      fun r' s hs q hq he' => ?_⟩⟩
  · simp only [hg]
    rw [show σ t₀ = s₀ by rw [← hz1, ← hcs₀]; exact hσc s₀ hs₀I, hcs₀]
  · intro hm0
    have hfr := hS.framing_independent r s₀ hs₀
    obtain ⟨h1, h2⟩ := hdata s₀ hs₀I
    rw [h1, h2, hcs₀, hz1, hm0] at hfr
    have hli := LinearIndependent.pair_iff.1 hfr (N s₀).1 (-(deriv c s₀).1) (by
      simp only [map_smul, Prod.mk_zero_zero, add_zero, smul_smul]
      rw [← add_smul]
      simp [mul_comm])
    exact hne s₀ hs₀I (by simpa using hli.2)
  · obtain ⟨hIt, hct'⟩ := hσI t ht
    have htg : (t, g t) = c (σ t) := Prod.ext hct'.symm rfl
    refine ⟨htg ▸ (hBc _ hIt).1, ?_⟩
    rw [htg, (hBc _ hIt).2]
    exact strand_mem_shapePoints_of_abs_lt hS hs₀ (hI _ hIt).2.2.2
      fun hr => Ioo_subset_Icc_self ((hI _ hIt).2.2.1 hr)
  · rcases hqS with h | h <;> simp only [mem_iUnion, mem_image] at h
    · obtain ⟨r', s, hs, h⟩ := h
      obtain ⟨-, s', hs', rfl, -, -⟩ := (hΩ q hq).1 r' s hs h
      exact ⟨⟨s', hs', rfl⟩, (congrArg (fun x => (c x).2) (hσc s' hs')).symm⟩
    · obtain ⟨k, p, hp, h⟩ := h
      exact absurd h ((hΩ q hq).2 k p hp)
  · obtain ⟨hr, s', hs', rfl, hd, hf⟩ := (hΩ q hq).1 r' s hs he'
    obtain ⟨h1, h2⟩ := hdata s' hs'
    refine ⟨hr, outward u * (deriv c s').1, (N s').1, (hI s' hs').2.1, ?_, hf.trans h2⟩
    rw [hd, h1, mul_right_comm, outward_mul_self, one_mul]

/-- **Crossings**: near a regular level the data are finitely many disjoint framed graphs, each a
part of one ribbon, run through in one direction. -/
theorem exists_crossings (hΦ : IsPositiveMap Φ bandDom) (hS : S.IsLoose)
    (hcore : ∀ q ∈ bandDom, q.1 ∈ Icc (1 / 4 : ℝ) (3 / 4) → Φ q ∈ shapePoints S →
      q.2 ∈ crossSection) {t₀ : ℝ} (hlev : IsRegularLevel Φ S t₀) :
    ∃ (n : ℕ) (r : Fin n → Fin S.graph.ribbons) (u : Fin n → Bool) (g m : Fin n → ℝ → ℝ × ℝ)
      (δ : ℝ), 0 < δ ∧ Icc (t₀ - δ) (t₀ + δ) ⊆ Ioo (1 / 4 : ℝ) (3 / 4) ∧
      (Function.Injective fun i => g i t₀) ∧
      (∀ i, g i t₀ ∈ crossSection ∧ m i t₀ ≠ 0 ∧
        ContDiffOn ℝ ∞ (g i) (Ioo (t₀ - δ) (t₀ + δ)) ∧
        ContDiffOn ℝ ∞ (m i) (Ioo (t₀ - δ) (t₀ + δ)) ∧
        ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), Φ (t, g i t) ∈ shapePoints S) ∧
      (∀ c, ∀ x ∈ unitSquare, ∀ q ∈ bandDom, q.1 ∈ Ioo (t₀ - δ) (t₀ + δ) →
        S.plaque c x ≠ Φ q) ∧
      (∀ q ∈ bandDom, q.1 ∈ Ioo (t₀ - δ) (t₀ + δ) → Φ q ∈ shapePoints S →
        ∃ i, q.2 = g i q.1) ∧
      ∀ r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ bandDom, q.1 ∈ Ioo (t₀ - δ) (t₀ + δ) →
        S.strand r' s = Φ q → ∃ i, r' = r i ∧ q.2 = g i q.1 ∧ ∃ a d : ℝ, 0 < a ∧
          deriv (S.strand r') s =
            fderiv ℝ Φ q ((a * outward (u i)) • ((1 : ℝ), deriv (g i) q.1)) ∧
          S.framing r' s = fderiv ℝ Φ q
            (d • ((1 : ℝ), deriv (g i) q.1) + ((0 : ℝ), m i q.1)) := by
  classical
  set X := Icc (1 / 4 : ℝ) (3 / 4) ×ˢ closedSection with hX
  have hXd : X ⊆ bandDom := Icc_prod_closedSection_subset (by norm_num) (by norm_num)
  have hcont : ContinuousOn Φ X :=
    hΦ.contDiffOn.continuousOn.mono hXd
  have hXS : IsCompact (X ∩ Φ ⁻¹' shapePoints S) :=
    (isCompact_Icc_prod_closedSection _ _).of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed (isCompact_Icc_prod_closedSection _ _).isClosed
        (isCompact_shapePoints hS).isClosed) inter_subset_left
  set Z := (X ∩ Φ ⁻¹' shapePoints S) ∩ {q | q.1 = t₀} with hZ
  have hZc : IsCompact Z := hXS.inter_right (isClosed_eq continuous_fst continuous_const)
  have hpc : ∀ z : Z, ∃ (Ω : Set (ℝ × ℝ × ℝ)) (J : Set ℝ) (r : Fin S.graph.ribbons) (u : Bool)
      (g m : ℝ → ℝ × ℝ), IsOpen Ω ∧ z.1 ∈ Ω ∧ IsOpen J ∧ t₀ ∈ J ∧ g t₀ = z.1.2 ∧ m t₀ ≠ 0 ∧
        IsGraphPiece Φ S Ω J r u g m := fun z =>
    exists_graphPiece hΦ hS hlev ⟨z.2.2, z.2.1.1.2⟩ z.2.1.2
  choose Ω J r u g m hΩo hzΩ hJo htJ hgz hm0 hpiece using hpc
  have hfin : Z.Finite := hZc.finite ⟨discreteTopology_iff_isOpen_singleton.2 fun z => by
    convert (hΩo z).preimage continuous_subtype_val using 1
    ext y
    refine ⟨fun h => h ▸ hzΩ z, fun hy => Subtype.ext ?_⟩
    obtain ⟨-, h2⟩ := (hpiece z).eq_graph y.1 hy y.2.1.2
    have hy1 : y.1.1 = t₀ := y.2.2
    exact Prod.ext (hy1.trans (Eq.symm z.2.2)) (by rw [h2, hy1, hgz])⟩
  have := hfin.to_subtype
  obtain ⟨n, ⟨φ⟩⟩ := Finite.exists_equiv_fin Z
  set bad := (X ∩ Φ ⁻¹' shapePoints S) \ ⋃ z, Ω z with hbad
  have hbadc : IsCompact bad := hXS.diff (isOpen_iUnion hΩo)
  have hnot : t₀ ∉ Prod.fst '' bad := by
    rintro ⟨q, ⟨hq, hqΩ⟩, hqt⟩
    exact hqΩ (mem_iUnion.2 ⟨⟨q, hq, hqt⟩, hzΩ _⟩)
  obtain ⟨δ', hδ', hball⟩ := Metric.isOpen_iff.1
    ((isOpen_Ioo.inter (isOpen_iInter_of_finite hJo)).inter
      (hbadc.image continuous_fst).isClosed.isOpen_compl) t₀
    (show t₀ ∈ (Ioo (1 / 4 : ℝ) (3 / 4) ∩ ⋂ z, J z) ∩ (Prod.fst '' bad)ᶜ from
      ⟨⟨hlev.mem, mem_iInter.2 htJ⟩, hnot⟩)
  rw [Real.ball_eq_Ioo] at hball
  have hIcc : Icc (t₀ - δ' / 2) (t₀ + δ' / 2) ⊆ Ioo (t₀ - δ') (t₀ + δ') :=
    Icc_subset_Ioo (by linarith) (by linarith)
  have hmem : ∀ q ∈ bandDom, q.1 ∈ Ioo (t₀ - δ' / 2) (t₀ + δ' / 2) →
      Φ q ∈ shapePoints S → ∃ z, q ∈ Ω z := by
    intro q hq ht hqS
    obtain ⟨⟨hI, -⟩, hb⟩ := hball (hIcc (Ioo_subset_Icc_self ht))
    have hqc := hcore q hq (Ioo_subset_Icc_self hI) hqS
    by_contra hno
    exact hb ⟨q, ⟨⟨⟨Ioo_subset_Icc_self hI, crossSection_subset_closedSection hqc⟩, hqS⟩,
      fun h => hno (mem_iUnion.1 h)⟩, rfl⟩
  have hJsub : ∀ z, Ioo (t₀ - δ' / 2) (t₀ + δ' / 2) ⊆ J z := fun z t ht =>
    mem_iInter.1 (hball (hIcc (Ioo_subset_Icc_self ht))).1.2 z
  have hinj : ∀ z z' : Z, g z t₀ = g z' t₀ → z = z' := fun z z' h => Subtype.ext (Prod.ext
    ((z.2.2 : z.1.1 = t₀).trans (Eq.symm z'.2.2)) ((hgz z).symm.trans (h.trans (hgz z'))))
  refine ⟨n, fun i => r (φ.symm i), fun i => u (φ.symm i), fun i => g (φ.symm i),
    fun i => m (φ.symm i), δ' / 2, by linarith, fun t ht => (hball (hIcc ht)).1.1,
    fun i j h => φ.symm.injective (hinj _ _ h), fun i => ⟨?_, hm0 _,
      (hpiece _).g_contDiffOn.mono (hJsub _), (hpiece _).m_contDiffOn.mono (hJsub _),
      fun t ht => ((hpiece _).graph_mem t (hJsub _ ht)).2⟩, ?_, ?_, ?_⟩
  · have hz := (φ.symm i).2.1
    exact mem_of_eq_of_mem (hgz _) (hcore _ (hXd hz.1) hz.1.1 hz.2)
  · intro c x hx q hq ht he
    obtain ⟨z, hz⟩ := hmem q hq ht (he ▸ plaque_mem_shapePoints c hx)
    exact (hpiece z).plaque_ne q hz c x hx he
  · intro q hq ht hqS
    obtain ⟨z, hz⟩ := hmem q hq ht hqS
    exact ⟨φ z, by simpa using ((hpiece z).eq_graph q hz hqS).2⟩
  · intro r' s hs q hq ht he
    have hqS : Φ q ∈ shapePoints S := he ▸ strand_mem_shapePoints r' hs
    obtain ⟨z, hz⟩ := hmem q hq ht hqS
    exact ⟨φ z, by simpa using ((hpiece z).strand_eq r' s hs q hz he).1,
      by simpa using ((hpiece z).eq_graph q hz hqS).2,
      by simpa using ((hpiece z).strand_eq r' s hs q hz he).2⟩

end LatticeConjectures.Skein
