/-
Lemmas only: the circles before a slide and a thin family bound lenses at their rising zeros.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.Proofs.ThinGraphs
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCrossings
import Canon.Lemmas.FloerTheory.Invariance.Theta.GraphLens
import Canon.Lemmas.FloerAnalysis.ISO.PairDomains

/-!
# The lenses of a thin slide

Over each circle before a slide the thin circle of the same index runs above the core on the long
arc between its rising and its falling zero.  The part under this arc is a lens, free of the
avoided set, and distinct indices do not meet.  So the tuple of the rising zeros is of top degree:
classes off the basepoints and of index at least zero lead from it to every generator (Ozsváth and
Szabó, Section 9.2).

## Main results

* `FloerTheory.Theta.posHeight_reflect`: the heights are symmetric about their phases.
* `FloerTheory.Theta.eventually_exists_lenses`: the lenses.
* `FloerTheory.Theta.eventually_exists_class_thinTop`: the top degree.
-/

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.HS
open FloerAnalysis.Isotopy FarFloer.Signs
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.Theta

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ} {K : Set S}

/-- The heights of the thin circles are symmetric about their phases. -/
theorem posHeight_reflect (B : SlideFrame S d K) (ν η : ℝ) (l : Fin d) (s : ℝ) :
    posHeight B ν η l (2 * topPhase B l + 2 * π - s) = posHeight B ν η l s := by
  by_cases h : l = B.slid ∨ l = B.kept
  · simp only [posHeight, topPhase, if_pos h]
    rw [show 2 * -π + 2 * π - s + π = π - s by ring]
    rcases h with rfl | rfl
    · simp [translateHeight, shiftHeight, shiftRadius, shiftGap, Real.cos_add_pi, Real.sin_add_pi,
        Real.cos_pi_sub, Real.sin_pi_sub]
    · simp [translateHeight, B.kept_ne, shiftHeight, shiftRadius, shiftGap, Real.cos_add_pi,
        Real.sin_add_pi, Real.cos_pi_sub, Real.sin_pi_sub]
  · simp only [posHeight, topPhase, if_neg h]
    rw [show 2 * -(π / 2) + 2 * π - s = π - s by ring, Real.sin_pi_sub]

end Surface

variable {D : PointedDiagram} {K : Set D.Surface} {B : SlideFrame D.Surface D.d K}

/-- **The lenses of a thin slide** for small parameters: the part under the long arc of each
height is a lens of the two families with the rising zero as first corner, off the avoided
set. -/
theorem eventually_exists_lenses {a : Fin D.d → Circle → D.Surface} (ha : IsCurveFamily a)
    (haA : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a)) :
    ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η ∧
      ∀ (hcore : IsDiagramFamily D B.coreCurve) (hc : IsDiagramFamily D (thinFamily B ν η))
        (hx : CurveFamily.Crosses B.coreCurve (thinFamily B ν η)),
        ∃ (R : Fin D.d → Set D.Surface) (bot : Fin D.d → D.Surface),
          ∀ l, IsLens (withCircles hcore hc hx) l (R l) (thinTop B ν η l) (bot l) ∧
            Disjoint (R l) K := by
  filter_upwards [eventually_thinGraphs ha haA, self_mem_nhdsWithin] with ν hgr hν
  have hsmooth : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ l,
      ContDiff ℝ ∞ fun θ => translateHeight B ν (1 / 2) 0 l (η, θ) := eventually_all.2 fun l => by
    obtain ⟨hO, hmem, hg, hper, h0⟩ := translateHeight_spec B ν (1 / 2) 0 l
    exact ((eventually_small_family hO hmem hg hper h0 one_pos).filter_mono
      nhdsWithin_le_nhds).mono fun η h => h.1
  filter_upwards [hgr.2 1 one_pos, hsmooth] with η ⟨P, hall⟩ hT
  refine ⟨P, fun hcore hc hx => ?_⟩
  set E := withCircles hcore hc hx
  set R : Fin D.d → Set D.Surface := fun l => posBand B l ''
    {q | q.1 ∈ Ioo (topPhase B l + Real.arccos (topCos B ν η l))
        (topPhase B l + 2 * π - Real.arccos (topCos B ν η l)) ∧
      0 < q.2 ∧ q.2 < posHeight B ν η l q.1}
  refine ⟨R, fun l => posBand B l (topPhase B l + 2 * π - Real.arccos (topCos B ν η l), 0),
    fun l => ?_⟩
  obtain ⟨⟨-, hper, habs, -⟩, ⟨hc01, hcut, hsign, hrise⟩, hgraph, hother, hslid, -⟩ := hall l
  set φ := topPhase B l
  set c := topCos B ν η l
  set α := Real.arccos c
  set h := posHeight B ν η l
  have hπ := Real.pi_pos
  have hb : ∀ s, |h s| < 1 := fun s => (habs s).trans_le (min_le_right _ _)
  have hcα : Real.cos α = c := Real.cos_arccos hc01.1.le hc01.2.le
  have hα : α ∈ Ioo 0 π := by
    refine ⟨Real.arccos_pos.2 hc01.2, (Real.arccos_le_pi c).lt_of_ne fun e => ?_⟩
    rw [show Real.arccos c = α from rfl] at e
    rw [e, Real.cos_pi] at hcα
    linarith [hc01.1]
  have hh : ContDiff ℝ ∞ h := by
    by_cases hl : l = B.slid ∨ l = B.kept
    · rw [show h = fun s => -translateHeight B ν (1 / 2) 0 l (η, s + π) from
        funext fun s => if_pos hl]
      exact ((hT l).comp (contDiff_id.add contDiff_const)).neg
    · rw [show h = fun s => η * Real.sin s from funext fun s => if_neg hl]
      exact contDiff_const.mul Real.contDiff_sin
  -- the signs on the long arc
  have hcos : ∀ x ∈ Icc α (2 * π - α), Real.cos x ≤ c ∧
      (x ∈ Ioo α (2 * π - α) → Real.cos x < c) := by
    intro x hxI
    rcases le_total x π with hle | hge
    · refine ⟨hcα ▸ Real.cos_le_cos_of_nonneg_of_le_pi hα.1.le hle hxI.1, fun hxo => ?_⟩
      exact hcα ▸ Real.cos_lt_cos_of_nonneg_of_le_pi hα.1.le hle hxo.1
    · rw [← Real.cos_two_pi_sub x]
      refine ⟨hcα ▸ Real.cos_le_cos_of_nonneg_of_le_pi hα.1.le (by linarith) (by linarith [hxI.2]),
        fun hxo => ?_⟩
      exact hcα ▸ Real.cos_lt_cos_of_nonneg_of_le_pi hα.1.le (by linarith) (by linarith [hxo.2])
  have hzero : ∀ x, Real.cos (x - φ) = c → h x = 0 := fun x e => by
    obtain ⟨h1, h2⟩ := hsign x
    rw [e] at h1 h2
    exact le_antisymm (not_lt.1 fun hp => lt_irrefl c (h1.1 hp))
      (not_lt.1 fun hn => lt_irrefl c (h2.1 hn))
  have h₁ : h (φ + α) = 0 := hzero _ (by simpa using hcα)
  have h₂ : h (φ + 2 * π - α) = 0 := hzero _ (by
    rw [show φ + 2 * π - α - φ = 2 * π - α by ring, Real.cos_two_pi_sub, hcα])
  have hfall : deriv h (φ + 2 * π - α) < 0 := by
    rw [show h = fun s => h (2 * φ + 2 * π - s) from
      funext fun s => (posHeight_reflect B ν η l s).symm, deriv_comp_const_sub h]
    rw [show 2 * φ + 2 * π - (φ + 2 * π - α) = φ + α by ring, neg_lt_zero]
    exact hrise
  -- the points of the closed part
  have hq1 : ∀ q : ℝ × ℝ, q.1 ∈ Icc (φ + α) (φ + 2 * π - α) → 0 ≤ q.2 → q.2 ≤ h q.1 →
      |q.2| < 1 ∧ q.2 ∈ uIcc 0 (h q.1) ∧ Real.cos (q.1 - φ) ≤ c := fun q hq h0 h1 =>
    ⟨abs_lt.2 ⟨by linarith, by linarith [le_abs_self (h q.1), hb q.1]⟩,
      mem_uIcc.2 (Or.inl ⟨h0, h1⟩), (hcos _ ⟨by linarith [hq.1], by linarith [hq.2]⟩).1⟩
  have hband : ∀ q : ℝ × ℝ, |q.2| < 1 → ∀ (j : Fin D.d) (p : ℝ × ℝ), |p.2| < 1 →
      posBand B l q = posBand B j p → l = j := fun q hq j p hp e => by
    obtain ⟨q', hq', eq'⟩ := exists_shell_eq_posBand B l q
    obtain ⟨p', hp', ep'⟩ := exists_shell_eq_posBand B j p
    exact B.isBandFamily_shell.eq_of_apply_eq l j q' p' (hq'.trans_lt hq) (hp'.trans_lt hp)
      ((eq'.trans e).trans ep'.symm)
  have hl : range (E.lower l) = range fun s => posBand B l (s, 0) := (range_posBand_zero B l).symm
  refine ⟨isLens_of_graph (isBand_posBand B l) (isPositive_posBand B l) hh hb
    (by linarith [hα.2]) (by linarith [hα.1]) h₁ h₂
    (fun s hs => (hsign s).1.2 ((hcos _ ⟨by linarith [hs.1], by linarith [hs.2]⟩).2
      ⟨by linarith [hs.1], by linarith [hs.2]⟩))
    hrise hfall hl (fun s hs => ?_) (fun q hq h0 hqh hmem => ?_)
    (fun q hq h0 hqh j hj => ?_) (ncard_core_inter_thinFamily_le P l), ?_⟩
  · by_cases hls : l = B.slid
    · have hlt : Real.cos (s - φ) < cutCos ν :=
        ((hcos _ ⟨by linarith [hs.1], by linarith [hs.2]⟩).1).trans_lt (hcut hls)
      filter_upwards [((Real.continuous_cos.comp (continuous_id.sub continuous_const)).continuousAt
        (x := s)).eventually (eventually_lt_nhds hlt)] with u hu
      exact hgraph u fun _ => hu.le
    · exact Eventually.of_forall fun u => hgraph u fun e => absurd e hls
  · obtain ⟨hq2, hqu, hqc⟩ := hq1 q hq h0 hqh
    obtain ⟨s, hs⟩ : posBand B l q ∈ range fun s => posBand B l (s, h s) := by
      by_cases hls : l = B.slid
      · exact hslid hls q.1 q.2 (hqc.trans (hcut hls).le) hqu hmem
      · exact hother hls hmem
    obtain ⟨e2, k, hk⟩ := (isBand_posBand B l).injective q (s, h s) hq2 (hb s) hs.symm
    simp only at e2 hk
    rw [e2, show q.1 = s + k * (2 * π) by linarith]
    exact (hper.int_mul k s).symm
  · obtain ⟨hq2, hqu, hqc⟩ := hq1 q hq h0 hqh
    refine ⟨fun hmem => ?_, fun hmem => ?_⟩
    · obtain ⟨s, hs⟩ := (range_posBand_zero B j).symm.subset hmem
      exact hj (hband q hq2 j (s, 0) (by simp) hs.symm).symm
    · by_cases hjs : j = B.slid
      swap
      · obtain ⟨⟨-, -, habsj, -⟩, -, -, hotherj, -⟩ := hall j
        obtain ⟨s, hs⟩ := hotherj hjs hmem
        exact hj (hband q hq2 j (s, posHeight B ν η j s)
          ((habsj s).trans_le (min_le_right _ _)) hs.symm).symm
      subst hjs
      obtain ⟨q', hq', eq'⟩ := exists_shell_eq_posBand B l q
      by_cases hlk : l = B.kept
      swap
      · exact B.shell_window l hlk (Ne.symm hj) q' (hq'.trans_lt hq2)
          (eq' ▸ ((range_subset_pants P (l := B.slid)).1 (Or.inl rfl)).2 hmem)
      subst hlk
      have hy : (-q.2) ∈ uIcc 0 (translateHeight B ν (1 / 2) 0 B.kept (η, q.1 + π)) := by
        have e : h q.1 = -translateHeight B ν (1 / 2) 0 B.kept (η, q.1 + π) := if_pos (Or.inr rfl)
        exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
      have hform := thinForm_neg_of_between P hy
      have hw := roundPoint_mem_window B (l := B.kept) (Or.inr rfl) (q.1 + π) (y := -q.2)
        (by rw [abs_neg]; linarith)
      simp only [coreRadius, B.kept_ne, if_false] at hw
      have he : posBand B B.kept q = B.chart (roundPoint
          ((B.shape.keptLeft + B.shape.keptRight) / 2)
          ((B.shape.keptRight - B.shape.keptLeft) / 2) B.δ (q.1 + π, -q.2)) := by
        simp [posBand, flipBand, B.shell_kept, roundBand,
          heightClamp_of_abs_le (show |-q.2| ≤ 1 by rw [abs_neg]; exact hq2.le)]
      have hmem' : posBand B B.kept q ∈ range (thinFamily B ν η B.slid) := hmem
      rw [he, thinFamily_slid, range_comp] at hmem'
      obtain ⟨z, hz, hze⟩ := hmem'
      have hzw : z ∈ B.window := P.range_thinCurve_subset (s := 1) ⟨zero_le_one, le_rfl⟩ (by
        obtain ⟨u, rfl⟩ := hz
        exact ⟨u, by simp [thinCurve, movingProfile, profileMap]⟩)
      obtain rfl := B.isDisc.injOn (B.window_subset hzw) (B.window_subset hw) hze
      obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
      simp only [oldWidth, keptWidth] at b1 b2
      rw [thinCurve, mem_range_profileCurve_iff (by linarith [P.η_le, P.η_pos])
        fun x _ => P.slidProfile_pos x] at hz
      rw [thinForm, hz.2] at hform
      linarith
  · refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ hK
    obtain ⟨hq2, -, -⟩ := hq1 q (Ioo_subset_Icc_self hq.1) hq.2.1.le hq.2.2.le
    obtain ⟨q', hq', eq'⟩ := exists_shell_eq_posBand B l q
    exact B.isBandFamily_shell.notMem l q' (hq'.trans_lt hq2) (eq'.symm ▸ hK)

/-- **The rising zeros are of top degree**: for small parameters classes off the basepoints and of
index at least zero lead from their tuple to every generator of the middle pair. -/
theorem eventually_exists_class_thinTop {a : Fin D.d → Circle → D.Surface} (ha : IsCurveFamily a)
    (haA : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a))
    (hw : range D.w ⊆ K) :
    ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η ∧
      ∀ (hcore : IsDiagramFamily D B.coreCurve) (hc : IsDiagramFamily D (thinFamily B ν η))
        (hx : CurveFamily.Crosses B.coreCurve (thinFamily B ν η))
        (θ : (withCircles hcore hc hx).Generator),
        θ.1 = SymmetricProductSpace.mk (thinTop B ν η) →
        ∀ y : (withCircles hcore hc hx).Generator,
          ∃ (φ : WhitneyClass (torus (range ∘ B.coreCurve)) (torus (range ∘ thinFamily B ν η))
              θ.1 y.1) (μ : ℤ),
            IsMaslovIndex (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) φ μ ∧
              IsWFree (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) D.w φ ∧ 0 ≤ μ := by
  filter_upwards [eventually_exists_lenses (B := B) ha haA] with ν hν
  filter_upwards [hν] with η ⟨P, hη⟩
  refine ⟨P, fun hcore hc hx θ hθ y => ?_⟩
  obtain ⟨R, bot, hR⟩ := hη hcore hc hx
  have hd : 2 ≤ D.d := by
    have h : 1 < Fintype.card (Fin D.d) := Fintype.one_lt_card_iff.2 ⟨_, _, B.kept_ne⟩
    rwa [Fintype.card_fin] at h
  exact exists_class_of_lenses (D := withCircles hcore hc hx) hd
    (fun i j hij => disjoint_left.2 fun p hi hj => hij (eq_of_mem_thinFamily P hi hj))
    (fun l => (hR l).1) (fun m l h => disjoint_left.1 (hR l).2 h (hw (mem_range_self m))) hθ y

end FloerTheory.Theta

end
