/-
Equicontinuity of the twisted curves of a birth over the strip.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.BoundaryFibres
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.ShortArcs
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.ThinDisc
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.TwistContinuity

/-!
# Equicontinuity of twisted curves

As for the curves of the diagram, small energy over a disc of the strip makes the image of the
moving map over a smaller disc small, wherever the edge of the moving map goes to one fixed family
of curves.  This fails only at the left edge at the heights where the circles of a birth move.
There the pieces with a large image stay near the moving part of the circles, and so they are
Lipschitz.

## Main results

* `BorderedFloer.Isotopy.IsDensity.exists_short_arc`: an arc over which all sheets are short.
* `BorderedFloer.Isotopy.exists_moving_small`: small energy, small image of the moving map.
* `BorderedFloer.Isotopy.BirthDisc.exists_edge_small`: the same at the moving part of the edge.
* `BorderedFloer.Isotopy.TwistedDiagram.IsBirth.exists_equicontinuity_radius`: equicontinuity.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal Real
open Set Filter MeasureTheory HeegaardFloer FloerAnalysis BorderedRiemannSurface Metric

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {G : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {e : H.Surface → G} {X : Type}
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {J : H.StructureFamily}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}

/-- The part in the strip of a circle about a point of an edge, or of a circle inside, is an arc. -/
private theorem exists_arc_parameters {c : ℂ} {R : ℝ}
    (hc : (c.re = 0 ∨ c.re = 1) ∧ R ≤ 1 ∨ R ≤ c.re ∧ c.re ≤ 1 - R) :
    ∃ (I : Set ℝ) (θ₀ : ℝ), I.OrdConnected ∧ θ₀ ∈ I ∧ I ⊆ Icc (-π) (3 * π) ∧
      ∀ s ∈ Ioo 0 R, (∀ θ ∈ I, (circleMap c s θ).re ∈ Ioo (0 : ℝ) 1) ∧
        ∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → dist w c = s → ∃ θ ∈ I, circleMap c s θ = w := by
  have hπ := Real.pi_pos
  have hre : ∀ s θ : ℝ, (circleMap c s θ).re = c.re + s * Real.cos θ := fun s θ => by
    simp [circleMap, Complex.exp_ofReal_mul_I_re]
  have harg : ∀ (w : ℂ) (s : ℝ), dist w c = s → circleMap c s (Complex.arg (w - c)) = w :=
    fun w s hs => by
      rw [circleMap, ← hs, dist_eq_norm, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
  rcases hc with ⟨h0 | h1, hR⟩ | ⟨h0, h1⟩
  · refine ⟨Ioo (-(π / 2)) (π / 2), 0, ordConnected_Ioo, ⟨by linarith, by linarith⟩,
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun s hs => ⟨fun θ hθ => ?_, ?_⟩⟩
    · rw [hre, h0, zero_add]
      have hcos := Real.cos_pos_of_mem_Ioo hθ
      exact ⟨mul_pos hs.1 hcos, by nlinarith [Real.cos_le_one θ, hs.1, hs.2]⟩
    · intro w hw hwd
      refine ⟨_, ?_, harg w s hwd⟩
      have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (w - c).re by
        simpa [h0] using hw.1))
      exact ⟨(abs_lt.1 this).1, (abs_lt.1 this).2⟩
  · refine ⟨Ioo (π / 2) (3 * π / 2), π, ordConnected_Ioo, ⟨by linarith, by linarith⟩,
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun s hs => ⟨fun θ hθ => ?_, ?_⟩⟩
    · rw [hre, h1]
      have hcos := Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [hθ.2])
      constructor <;> nlinarith [Real.neg_one_le_cos θ, hs.1, hs.2]
    · intro w hw hwd
      have h0 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (c - w).re by
        simpa [h1] using hw.2))
      refine ⟨Complex.arg (c - w) + π, ⟨by linarith [(abs_lt.1 h0).1],
        by linarith [(abs_lt.1 h0).2]⟩, ?_⟩
      rw [circleMap, ← hwd, dist_comm, dist_eq_norm, Complex.ofReal_add, add_mul, Complex.exp_add,
        Complex.exp_pi_mul_I, mul_neg_one, mul_neg, Complex.norm_mul_exp_arg_mul_I]
      ring
  · refine ⟨Icc (-π) π, 0, ordConnected_Icc, ⟨by linarith, by linarith⟩,
      fun t ht => ⟨ht.1, by linarith [ht.2]⟩, fun s hs => ⟨fun θ _ => ?_, fun w _ hwd =>
        ⟨_, Ioc_subset_Icc_self (Complex.arg_mem_Ioc _), harg w s hwd⟩⟩⟩
    rw [hre]
    constructor <;> nlinarith [Real.cos_le_one θ, Real.neg_one_le_cos θ, hs.1, hs.2]

/-- **A short arc.**  Among the circles about a point of the strip or of an edge there is one over
which all sheets of the moving map are near `g` centres, if the density has little energy there. -/
theorem IsDensity.exists_short_arc {B : Set ℂ} {ρ : ℂ → ℝ≥0∞} (hρ : IsDensity H e Pm Pp u v B ρ)
    (h : IsCurveData H J x y ρs Pm Pp E u v) {η l : ℝ} (hη : 0 < η) (hl : 1 ≤ l) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hc : (c.re = 0 ∨ c.re = 1) ∧ R ≤ 1 ∨ R ≤ c.re ∧ c.re ≤ 1 - R)
    (hE : ∫⁻ z in {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1} ∩ ball c R, ρ z ^ 2 ≤
      ENNReal.ofReal ((l - 1) * η ^ 2 / (8 * π))) :
    ∃ s ∈ Ioo (Real.exp (-l) * R) R, ∃ a : Fin H.genus → H.Surface, ∀ q ∉ Pm ∪ Pp,
      (v q).re ∈ Ioo (0 : ℝ) 1 → dist (v q) c = s →
        ∃ j, dist (e (H.moving Pm Pp u v q)) (e (a j)) ≤ η := by
  obtain ⟨I, θ₀, hI, hθ₀, hIsub, hI'⟩ := exists_arc_parameters hc
  obtain ⟨s, ⟨hs, hsF⟩, hlen⟩ := Strips.exists_small_radius hη hl hρ.measurable hR hE
    (hρ.finite.image fun b => dist b c)
  have hs0 : 0 < s := (mul_pos (Real.exp_pos _) hR).trans hs.1
  obtain ⟨hIre, hIsurj⟩ := hI' s ⟨hs0, hs.2⟩
  obtain ⟨a, ha⟩ := hρ.exists_near_centres h hs0.le hI hθ₀ fun θ hθ =>
    ⟨hIre θ hθ, fun hb => hsF ⟨_, hb, show dist (circleMap c s θ) c = s by
      rw [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hs0]⟩⟩
  refine ⟨s, hs, a, fun r hrP hre hrd => ?_⟩
  obtain ⟨θ, hθ, hθr⟩ := hIsurj _ hre hrd
  obtain ⟨j, hj⟩ := ha θ hθ r hrP hθr.symm
  refine ⟨j, ?_⟩
  have := hj.trans (hlen _ _ (le_min (hIsub hθ).1 (hIsub hθ₀).1)
    (max_le (hIsub hθ).2 (hIsub hθ₀).2))
  rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff hη.le] at this

/-- There is no twist on the right edge. -/
private theorem inv_one (T : Twist H.1) (a : H.Surface) : T.inv 1 a = a :=
  T.symm.toFun_right 1 (by norm_num) a

/-- **Small energy, small image.**  For every `ε` there is `η` such that the following holds for
`l ≥ 1` and twisted curves with a density.  Consider a disc of radius `R` inside the strip or about
a point of an edge over which the twist is constant along the edge.  If the square integral of the
density over the disc is at most `(l - 1) η² / 8π`, then every preconnected part of the interior
over the disc of radius `e^{-l} R` has an image of diameter at most `ε` under the moving map. -/
theorem exists_moving_small {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (he : Continuous e) (hinj : Function.Injective e) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ l : ℝ, 1 ≤ l → ∀ (x y : H.Generator)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (X : Type)
      (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X) (Pm Pp E : Set X)
      (u : X → H.Surface) (v : X → ℂ), IsSimpleCurve H J x y ρs Pm Pp E u v →
      ∀ (B : Set ℂ) (ρ : ℂ → ℝ≥0∞), IsDensity H e Pm Pp u v B ρ → ∀ (c : ℂ) (R : ℝ), 0 < R →
      (c.re = 0 ∧ R ≤ 1 ∧ ∀ t : ℝ, |t - c.im| < R → H.twist (t * Complex.I) = H.twist c) ∨
        c.re = 1 ∧ R ≤ 1 / 2 ∨ R ≤ c.re ∧ c.re ≤ 1 - R →
      ∫⁻ z in {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1} ∩ ball c R, ρ z ^ 2 ≤
        ENNReal.ofReal ((l - 1) * η ^ 2 / (8 * π)) →
      ∀ P : Set X, IsPreconnected P → P ⊆ (𝓡∂ 2).interior X →
        MapsTo v P (ball c (Real.exp (-l) * R)) → ∀ p ∈ P, ∀ q ∈ P,
          dist (e (H.moving Pm Pp u v p)) (e (H.moving Pm Pp u v q)) ≤ ε := by
  obtain ⟨κ, hκ, hT⟩ := H.twist.exists_uniform he hinj hε
  set ε' := κ / (2 * H.genus + 1)
  have hε' : 0 < ε' := by positivity
  have hε'lt : 2 * H.genus * ε' < κ := by
    rw [show κ = (2 * H.genus + 1) * ε' from (mul_div_cancel₀ κ (by positivity)).symm]
    exact mul_lt_mul_of_pos_right (by linarith) hε'
  obtain ⟨da, hda, hfa⟩ := exists_thick_fill_radius H.1 (DomainFiniteness.isClosed_alphaSet H.1)
    (Strips.isPreconnected_compl_alphaSet H.1) subset_union_left isClosed_empty (empty_subset _)
    he hinj H.genus hε'
  obtain ⟨db, hdb, hfb⟩ := exists_thick_fill_radius H.1 (DomainFiniteness.isClosed_betaSet H.1)
    (Strips.isPreconnected_compl_betaSet H.1) subset_union_right isClosed_empty (empty_subset _)
    he hinj H.genus hε'
  obtain ⟨d0, hd0, hf0⟩ := exists_thick_fill_radius H.1 (A := ∅) isClosed_empty
    (by rw [compl_empty]; exact isPreconnected_univ) (empty_subset _) isClosed_empty Subset.rfl
    he hinj H.genus hε'
  obtain ⟨κ', hκ', hT'⟩ := H.twist.symm.exists_uniform he hinj
    (show 0 < min da (min db d0) by positivity)
  refine ⟨κ' / 2, half_pos hκ', fun l hl x y ρs X _ _ Pm Pp E u v h B ρ hρ c R hR hc hE P hP hPi
    hPv p hp q hq => ?_⟩
  have := h.source.1
  have := h.source.2
  set m := H.moving Pm Pp u v
  have hm : Continuous m := h.continuous_moving
  obtain ⟨s, hs, a, ha⟩ := hρ.exists_short_arc h.toIsCurveData (half_pos hκ') hl hR
    (hc.elim (fun h' => .inl ⟨.inl h'.1, h'.2.1⟩) fun h' => h'.imp
      (fun h' => ⟨.inr h'.1, h'.2.trans (by norm_num)⟩) id) hE
  -- one circle
  have main : ∀ {A : Set H.Surface} {d : ℝ}, min da (min db d0) ≤ d →
      (∀ (c : Fin H.genus → H.Surface) (K : Set H.Surface), IsClosed K →
        Disjoint K H.baseRay → K ⊆ closure (K \ (H.alphaSet ∪ H.betaSet)) →
        (∀ s ∈ K, s ∉ A → (∀ i, d ≤ dist (e s) (e (c i))) →
          (∀ a ∈ (∅ : Set H.Surface), d ≤ dist (e s) (e a)) → K ∈ 𝓝 s) →
        ∀ s ∈ K, (∃ i, dist (e s) (e (c i)) ≤ ε') ∨
          ∃ a ∈ (∅ : Set H.Surface), dist (e s) (e a) ≤ ε') →
      ∀ z₀ ∈ planeStrip, (∀ r ∈ (𝓡∂ 2).boundary X, r ∉ Pm ∪ Pp → dist (v r) c < R →
        H.twist.inv z₀ (m r) ∈ A) → dist (e (m p)) (e (m q)) ≤ ε := by
    intro A d hd hfill z₀ hz₀ hedge
    have hPC : P ⊆ connectedComponentIn ((𝓡∂ 2).interior X ∩ v ⁻¹' ball c s) p :=
      hP.subset_connectedComponentIn hp fun r hr => ⟨hPi hr, ball_subset_ball hs.1.le (hPv hr)⟩
    rcases h.near_of_arc hJ hfill z₀ (c := c) (s := s)
      (fun r hr hrP hrv => .inl (hedge r hr hrP ((mem_closedBall.1 hrv).trans_lt hs.2)))
      (a := fun j => H.twist.inv z₀ (a j)) (fun r hrP hre hrd => (ha r hrP hre hrd).imp fun j hj =>
        (hT' z₀ hz₀ z₀ hz₀ (by rwa [dist_self]) _ _ (hj.trans_lt (half_lt_self hκ'))).trans_le hd)
      p with hconst | hnear
    · rw [show m q = m p from hconst q (hPC hq), dist_self]
      exact hε.le
    · have hsmall := Analysis.ShortArc.dist_le_of_subset_biUnion (c := fun i =>
        e (H.twist.inv z₀ (a i))) (hP.image (fun r => e (H.twist.inv z₀ (m r)))
          (he.comp ((H.twist.contMDiff_inv_apply z₀).continuous.comp hm)).continuousOn) hε'.le
        (by
          rintro _ ⟨r, hr, rfl⟩
          exact (hnear r (hPC hr)).resolve_right fun ⟨b, hb, _⟩ => hb)
        (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
      have := hT z₀ hz₀ z₀ hz₀ (by rwa [dist_self]) _ _ (hsmall.trans_lt hε'lt)
      rw [H.twist.toFun_inv, H.twist.toFun_inv] at this
      exact this.le
  have hre_dist : ∀ w : ℂ, dist w c < R → |w.re - c.re| < R ∧ |w.im - c.im| < R := fun w hw =>
    ⟨(Complex.sub_re w c ▸ Complex.abs_re_le_norm (w - c)).trans_lt (dist_eq_norm w c ▸ hw),
      (Complex.sub_im w c ▸ Complex.abs_im_le_norm (w - c)).trans_lt (dist_eq_norm w c ▸ hw)⟩
  have hbd : ∀ r ∈ (𝓡∂ 2).boundary X, r ∉ Pm ∪ Pp → (v r).re = 0 ∨ (v r).re = 1 := fun r hr hrP =>
    h.isStripMap.boundary r hr hrP
  rcases hc with ⟨h0, hR1, hstill⟩ | ⟨h1, hR1⟩ | ⟨h0, h1⟩
  · refine main ((min_le_right _ _).trans (min_le_left _ _)) hfb c (by simp [planeStrip, h0])
      fun r hr hrP hrd => ?_
    obtain ⟨hd1, hd2⟩ := hre_dist _ hrd
    have hr0 : (v r).re = 0 := (hbd r hr hrP).resolve_right fun h' => by
      rw [h', h0, sub_zero, abs_one] at hd1
      linarith
    have hvr : v r = (v r).im * Complex.I := Complex.ext (by simp [hr0]) (by simp)
    rw [show m r = _ from TwistedDiagram.moving_of_notMem hrP, hvr, hstill _ hd2, H.twist.inv_toFun]
    exact h.mem_betaSet hrP hr0
  · refine main (min_le_left _ _) hfa 1 (by simp [planeStrip]) fun r hr hrP hrd => ?_
    obtain ⟨hd1, -⟩ := hre_dist _ hrd
    have hr1 : (v r).re = 1 := (hbd r hr hrP).resolve_left fun h' => by
      rw [h', h1, zero_sub, abs_neg, abs_one] at hd1
      linarith
    rw [inv_one, show m r = _ from TwistedDiagram.moving_of_notMem hrP,
      H.twist.toFun_right _ (by rw [hr1]; norm_num)]
    exact h.mem_alphaSet hrP hr1
  · refine main ((min_le_right _ _).trans (min_le_right _ _)) hf0 1 (by simp [planeStrip])
      fun r hr hrP hrd => ?_
    have hd := abs_lt.1 (hre_dist _ hrd).1
    rcases hbd r hr hrP with h' | h' <;> linarith

omit [NormedSpace ℝ G] [CompleteSpace G] in
/-- A preconnected set in `n` small balls and a small neighbourhood of `F` stays near `F` if it
comes near it. -/
private theorem infDist_le_of_near {S F : Set G} (hS : IsPreconnected S) {n : ℕ} {c : Fin n → G}
    {r : ℝ} (hr : 0 ≤ r)
    (hcov : ∀ x ∈ S, (∃ i, dist x (c i) ≤ r) ∨ ∃ b ∈ F, dist x b ≤ r) {a b x : G} (ha : a ∈ S)
    (hb : b ∈ F) (hab : dist a b ≤ r) (hx : x ∈ S) : infDist x F ≤ (2 * n + 3) * r := by
  have h := Analysis.ShortArc.dist_le_of_subset_biUnion (s := (infDist · F) '' S)
    (c := Fin.cons 0 fun i => infDist (c i) F) (hS.image _ (continuous_infDist_pt F).continuousOn)
    hr (by
      rintro _ ⟨y, hy, rfl⟩
      rcases hcov y hy with ⟨i, hi⟩ | ⟨b, hb, h⟩
      · exact ⟨i.succ, ((lipschitz_infDist_pt F).dist_le_mul _ _).trans (by simpa using hi)⟩
      · refine ⟨0, ?_⟩
        rw [Fin.cons_zero, Real.dist_0_eq_abs, abs_of_nonneg infDist_nonneg]
        exact (infDist_le_dist_of_mem hb).trans h)
    (mem_image_of_mem _ hx) (mem_image_of_mem _ ha)
  have h1 := (abs_le.1 (Real.dist_eq _ _ ▸ h)).2
  have h2 := (infDist_le_dist_of_mem hb).trans hab
  push_cast at h1
  linarith

namespace BirthDisc

variable {H : AnalyticBorderedDiagram Z} (D : BirthDisc H)

omit [NormedSpace ℝ G] [CompleteSpace G] in
/-- Near the part of the β-circles in its disc the chart of a birth is thin about them. -/
private theorem exists_thin_radius {e : H.Surface → G} (he : Continuous e)
    (hinj : Function.Injective e) {ν : ℝ} (hν : 0 < ν) :
    ∃ κ > 0, ∀ a, ∀ b ∈ H.betaSet ∩ D.disc, dist (e a) (e b) < κ → a ∈ D.chart.source ∧
      |(D.chart a).re| ≤ D.size + 1 ∧ |(D.chart a).im - D.profile (D.chart a).re| ≤ ν := by
  set O := D.chart.source ∩ D.chart ⁻¹' {z | |z.re| < D.size + 1 ∧ |z.im - D.profile z.re| < ν}
  have hO : IsOpen O := D.chart.continuousOn.isOpen_inter_preimage D.chart.open_source
    ((isOpen_lt Complex.continuous_re.abs continuous_const).inter (isOpen_lt
      (Complex.continuous_im.sub (D.contDiff_profile.continuous.comp Complex.continuous_re)).abs
        continuous_const))
  have hF : IsCompact (H.betaSet ∩ D.disc) :=
    ((DomainFiniteness.isClosed_betaSet H).inter D.isClosed_disc).isCompact
  obtain ⟨κ, hκ, hsub⟩ := (hF.image he).exists_thickening_subset_open
    (hO.isClosed_compl.isCompact.image he).isClosed.isOpen_compl (by
      rintro _ ⟨b, ⟨hb, hbD⟩, rfl⟩ ⟨b', hb', h⟩
      have hs := D.disc_subset hbD
      obtain ⟨z, hz, hzb⟩ := hbD
      have hzc : D.chart b = z := by rw [← hzb, D.chart.right_inv (D.target_eq ▸ mem_univ z)]
      refine hinj h ▸ hb' <| ⟨hs, ?_, ?_⟩
      · exact hzc ▸ hz.1.trans_lt (lt_add_one _)
      · rwa [(D.mem_betaSet_iff b hs).1 hb, sub_self, abs_zero])
  refine ⟨κ, hκ, fun a b hb hab => ?_⟩
  have ha : a ∈ O := by
    by_contra ha
    exact hsub (mem_thickening_iff.2 ⟨e b, mem_image_of_mem e hb, hab⟩) ⟨a, ha, rfl⟩
  exact ⟨ha.1, ha.2.1.le, ha.2.2.le⟩

/-- **Small energy, small image at the left edge.**  For every `ε` there are `η` and a radius `R`,
and for each `l ≥ 1` a smaller radius `δ`, such that the following holds at every height of the left
edge.  If a density of a twisted curve has square integral at most `(l - 1) η² / 8π` over the half
disc of radius `R`, then every preconnected part of the interior over that of radius `δ` has an
image of diameter at most `ε`. -/
theorem exists_edge_small {V : Set H.Surface} {J : D.twisted.StructureFamily}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {e : H.Surface → G} (he : Continuous e) (hinj : Function.Injective e) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∃ R > 0, R ≤ 1 / 2 ∧ ∀ l : ℝ, 1 ≤ l → ∃ δ > 0, ∀ (x y : D.twisted.Generator)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (X : Type)
      (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X) (Pm Pp E : Set X)
      (u : X → H.Surface) (v : X → ℂ), IsSimpleCurve D.twisted J x y ρs Pm Pp E u v →
      ∀ (B : Set ℂ) (ρ : ℂ → ℝ≥0∞), IsDensity D.twisted e Pm Pp u v B ρ → ∀ t : ℝ,
      ∫⁻ z in {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1} ∩ ball (t * Complex.I) R, ρ z ^ 2 ≤
        ENNReal.ofReal ((l - 1) * η ^ 2 / (8 * π)) →
      ∀ P : Set X, IsPreconnected P → P ⊆ (𝓡∂ 2).interior X →
        MapsTo v P (ball (t * Complex.I) δ) → ∀ p ∈ P, ∀ q ∈ P, dist (e (u p)) (e (u q)) ≤ ε := by
  obtain ⟨ν, hν, L, hL⟩ := D.exists_lipschitz_of_thin hJ
  obtain ⟨κ, hκ, hthin⟩ := D.exists_thin_radius he hinj hν
  set g : ℝ := ((D.twisted.genus : ℕ) : ℝ)
  have hg : 0 ≤ g := Nat.cast_nonneg _
  have hκε : 0 < min κ ε := lt_min hκ hε
  set r := min κ ε / (4 * (2 * g + 3))
  have hr : 0 < r := div_pos hκε (by positivity)
  have hr4 : (2 * g + 3) * r = min κ ε / 4 := by simp only [r]; field_simp
  obtain ⟨d, hd, hfill⟩ := exists_thick_fill_radius H (DomainFiniteness.isClosed_betaSet H)
    (Strips.isPreconnected_compl_betaSet H) subset_union_right
    ((DomainFiniteness.isClosed_betaSet H).inter D.isClosed_disc) inter_subset_left he hinj
    D.twisted.genus hr
  obtain ⟨τ, hτ, hT⟩ := D.twist.symm.exists_uniform he hinj
    (show 0 < min d (min κ ε / 4) from lt_min hd (by positivity))
  -- the inverse of the chart on the box
  obtain ⟨σ, hσ, hbox⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_box (D.size + 1 + ν)).uniformContinuousOn_of_continuous (he.comp_continuousOn
      (D.chart.continuousOn_symm.mono fun z _ => D.target_eq ▸ mem_univ z))) ε hε
  set R := min (1 / 2) τ
  have hR : 0 < R := lt_min (by norm_num) hτ
  refine ⟨τ / 2, half_pos hτ, R, hR, min_le_left _ _, fun l hl => ?_⟩
  set s₀ := Real.exp (-l) * R
  have hs₀ : 0 < s₀ := by positivity
  refine ⟨min (s₀ / 8) (σ * s₀ / (2 * (|L| + 1))), by positivity,
    fun x y ρs X _ _ Pm Pp E u v h B ρ hρ t hE P hP hPi hPv p hp q hq => ?_⟩
  have := h.source.1
  have := h.source.2
  set m := D.twisted.moving Pm Pp u v
  have hm : Continuous m := h.continuous_moving
  obtain ⟨s, hs, a, ha⟩ := hρ.exists_short_arc h.toIsCurveData (half_pos hτ) hl hR
    (.inl ⟨.inl (by simp), (min_le_left _ _).trans (by norm_num)⟩) hE
  have hs0 : 0 < s := hs₀.trans hs.1
  have hs1 : s ≤ 1 / 2 := hs.2.le.trans (min_le_left _ _)
  set z₀ : ℂ := t * Complex.I
  have hz₀ : z₀ ∈ planeStrip := by simp [planeStrip, z₀]
  set C := connectedComponentIn ((𝓡∂ 2).interior X ∩ v ⁻¹' ball z₀ s) p
  have hPs : ∀ r ∈ P, v r ∈ ball z₀ (s / 8) := fun r hr => ball_subset_ball
    ((min_le_left _ _).trans (by linarith [hs.1])) (hPv hr)
  have hPO : P ⊆ (𝓡∂ 2).interior X ∩ v ⁻¹' ball z₀ s := fun r hr =>
    ⟨hPi hr, ball_subset_ball (by linarith) (hPs r hr)⟩
  have hPC : P ⊆ C := hP.subset_connectedComponentIn hp hPO
  -- the twist at the centre
  have hclose : ∀ r ∉ Pm ∪ Pp, v r ∈ planeStrip → dist (v r) z₀ < R →
      dist (e (D.twist.inv z₀ (m r))) (e (u r)) < min d (min κ ε / 4) := fun r hrP hr hrd => by
    have h1 := hT z₀ hz₀ (v r) hr (by rw [dist_comm]; exact hrd.trans_le (min_le_right _ _))
      (m r) (m r) (by rwa [dist_self])
    rwa [show D.twist.symm (v r) (m r) = u r by
      rw [show m r = D.twist (v r) (u r) from TwistedDiagram.moving_of_notMem hrP]
      exact D.twist.inv_toFun _ _] at h1
  have hC : ∀ r ∈ C, dist (e (D.twist.inv z₀ (m r))) (e (u r)) < min κ ε / 4 := fun r hr => by
    obtain ⟨hri, hrv⟩ := connectedComponentIn_subset _ _ hr
    exact (hclose r ((h.isInsideCurve hJ).notMem_punctures hri)
      (Ioo_subset_Icc_self (h.isStripMap.re_mem_Ioo fun hb =>
        (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hri, hb⟩))
          ((mem_ball.1 hrv).trans hs.2)).trans_le (min_le_right _ _)
  have hend : dist (e (D.twist.inv z₀ (m p))) (e (D.twist.inv z₀ (m q))) ≤ min κ ε / 4 →
      dist (e (u p)) (e (u q)) ≤ ε := fun hpq => by
    have h1 := hC p (hPC hp)
    have h2 := hC q (hPC hq)
    have h3 := dist_triangle4_left (e (D.twist.inv z₀ (m p))) (e (D.twist.inv z₀ (m q)))
      (e (u p)) (e (u q))
    linarith [min_le_right κ ε]
  have hedge : ∀ r ∈ (𝓡∂ 2).boundary X, r ∉ Pm ∪ Pp → v r ∈ closedBall z₀ s →
      D.twist.inv z₀ (m r) ∈ H.betaSet ∨ ∃ b ∈ H.betaSet ∩ D.disc,
        dist (e (D.twist.inv z₀ (m r))) (e b) < d := fun r hr hrP hrv => by
    have hrd : dist (v r) z₀ < R := (mem_closedBall.1 hrv).trans_lt hs.2
    have hr0 : (v r).re = 0 := (h.isStripMap.boundary r hr hrP).resolve_right fun h1 => by
      have h2 := (Complex.abs_re_le_norm _).trans (mem_closedBall_iff_norm.1 hrv)
      rw [Complex.sub_re, h1, show z₀.re = 0 by simp [z₀], sub_zero, abs_one] at h2
      linarith
    have hu := h.mem_betaSet hrP hr0
    by_cases huD : u r ∈ D.disc
    · exact .inr ⟨u r, ⟨hu, huD⟩, (hclose r hrP (by simp [planeStrip, hr0]) hrd).trans_le
        (min_le_left _ _)⟩
    · left
      rwa [show m r = D.twist (v r) (u r) from TwistedDiagram.moving_of_notMem hrP,
        D.twist.toFun_of_notMem _ _ huD, show D.twist.inv z₀ (u r) = u r from
          D.twist.symm.toFun_of_notMem _ _ huD]
  rcases h.near_of_arc hJ hfill z₀ (c := z₀) (s := s) hedge
    (a := fun j => D.twist.inv z₀ (a j)) (fun r hrP hre hrd => (ha r hrP hre hrd).imp fun j hj =>
      (hT z₀ hz₀ z₀ hz₀ (by rwa [dist_self]) _ _ (hj.trans_lt (half_lt_self hτ))).trans_le
        (min_le_left _ _)) p with hconst | hnear
  · refine hend ?_
    rw [show m q = m p from hconst q (hPC hq), dist_self]
    positivity
  have hx : Continuous fun r => e (D.twist.inv z₀ (m r)) :=
    he.comp ((D.twist.contMDiff_inv_apply z₀).continuous.comp hm)
  have hCp : IsPreconnected C := isPreconnected_connectedComponentIn
  by_cases hF : ∃ r' ∈ C, ∃ b ∈ H.betaSet ∩ D.disc, dist (e (D.twist.inv z₀ (m r'))) (e b) ≤ r
  · -- the piece is thin
    obtain ⟨r₀, hr₀, b₀, hb₀, hrb₀⟩ := hF
    have hthin' : ∀ r' ∈ C, u r' ∈ D.chart.source ∧ |(D.chart (u r')).re| ≤ D.size + 1 ∧
        |(D.chart (u r')).im - D.profile (D.chart (u r')).re| ≤ ν := fun r' hr' => by
      have h1 := infDist_le_of_near (F := e '' (H.betaSet ∩ D.disc)) (hCp.image _ hx.continuousOn)
        (c := fun j => e (D.twist.inv z₀ (a j))) hr.le (by
          rintro _ ⟨r', hr', rfl⟩
          exact (hnear r' hr').imp id fun ⟨b, hb, h⟩ => ⟨e b, mem_image_of_mem e hb, h⟩)
        (mem_image_of_mem _ hr₀) (mem_image_of_mem e hb₀) hrb₀ (mem_image_of_mem _ hr')
      obtain ⟨_, ⟨b, hb, rfl⟩, h2⟩ := (infDist_lt_iff ⟨_, mem_image_of_mem e hb₀⟩).1
        ((h1.trans_eq hr4).trans_lt (show min κ ε / 4 < min κ ε / 2 by linarith))
      refine hthin _ b hb ((dist_triangle_left _ _ _).trans_lt (add_lt_add (hC r' hr') h2)
        |>.trans_le ?_)
      linarith [min_le_left κ ε]
    have hlip := hL x y ρs X _ _ Pm Pp E u v h.toIsCurveData t s hs0 hs1 p (hPO hp) hthin'
      p (hPC hp) q (hPC hq) (hPs p hp) (hPs q hq)
    have hmem : ∀ r' ∈ C, D.chart (u r') ∈ box (D.size + 1 + ν) := fun r' hr' => by
      obtain ⟨-, h1, h2⟩ := hthin' r' hr'
      refine ⟨h1.trans (by linarith), ?_⟩
      have h3 := abs_sub_abs_le_abs_sub (D.chart (u r')).im (D.profile (D.chart (u r')).re)
      linarith [D.abs_profile_le (D.chart (u r')).re]
    have h1 := hbox _ (hmem p (hPC hp)) _ (hmem q (hPC hq)) (by
      have hN : ‖v p - v q‖ ≤ σ * s₀ / (|L| + 1) := by
        rw [← dist_eq_norm]
        refine (dist_triangle_right _ _ z₀).trans ((add_le_add
          ((mem_ball.1 (hPv hp)).le.trans (min_le_right _ _))
          ((mem_ball.1 (hPv hq)).le.trans (min_le_right _ _))).trans_eq ?_)
        field_simp
        norm_num
      have hLs : L / s ≤ (|L| + 1) / s₀ :=
        div_le_div₀ (by positivity) (by linarith [le_abs_self L]) hs₀ hs.1.le
      rw [dist_eq_norm]
      refine hlip.trans ((mul_le_mul hLs hN (norm_nonneg _) (by positivity)).trans_eq ?_)
      field_simp)
    rwa [Function.comp_apply, Function.comp_apply, D.chart.left_inv (hthin' p (hPC hp)).1,
      D.chart.left_inv (hthin' q (hPC hq)).1] at h1
  · -- the piece is small
    push Not at hF
    refine hend ?_
    have h1 := Analysis.ShortArc.dist_le_of_subset_biUnion (hCp.image _ hx.continuousOn)
      (c := fun j => e (D.twist.inv z₀ (a j))) hr.le (by
        rintro _ ⟨r', hr', rfl⟩
        exact (hnear r' hr').resolve_right fun ⟨b, hb, h⟩ => (hF r' hr' b hb).not_ge h)
      (mem_image_of_mem _ (hPC hp)) (mem_image_of_mem _ (hPC hq))
    refine h1.trans (le_trans ?_ hr4.le)
    exact mul_le_mul_of_nonneg_right (by linarith) hr.le

end BirthDisc

/-- **Equicontinuity.**  For a birth, an admissible path of structures and a bound on the
multiplicities there is for every `ε` a radius such that every preconnected part of the interior of
such a curve over a disc of this radius has an image of diameter at most `ε`. -/
theorem TwistedDiagram.IsBirth.exists_equicontinuity_radius (hH : H.IsBirth)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : H.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g) {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, G) 1 e) (hinj : Function.Injective e) (M : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (X : Type)
      (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X) (Pm Pp E : Set X)
      (u : X → H.Surface) (v : X → ℂ) (n : H.Surface → ℤ),
      IsSimpleCurve H J x y ρs Pm Pp E u v → H.IsDomain Pm Pp u v n →
      (∀ a ∉ H.alphaSet ∪ H.betaSet, n a ≤ M) →
      ∀ (z : ℂ) (P : Set X), IsPreconnected P → P ⊆ (𝓡∂ 2).interior X →
        MapsTo v P (ball z δ) → ∀ p ∈ P, ∀ q ∈ P, dist (e (u p)) (e (u q)) ≤ ε := by
  obtain ⟨C, hC⟩ := hH.exists_density hg hJ he M
  obtain ⟨H₀, D, rfl⟩ := hH
  obtain ⟨η₁, hη₁, R, hR, hR1, hedge⟩ := D.exists_edge_small hJ he.continuous hinj hε
  obtain ⟨κ, hκ, hT⟩ := D.twist.symm.exists_uniform he.continuous hinj hε
  obtain ⟨η₂, hη₂, hsmall⟩ := exists_moving_small hJ he.continuous hinj (half_pos hκ)
  set η := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  set l : ℝ := 8 * π * C / η ^ 2 + 1
  have hl : 1 ≤ l := le_add_of_nonneg_left (by positivity)
  obtain ⟨δ₁, hδ₁, hedge⟩ := hedge l hl
  set c := Real.exp (-l)
  have hc : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set r := min (δ₁ / 2) (c / 4)
  have hr : 0 < r := by positivity
  refine ⟨min (κ / 2) (c * r), by positivity,
    fun x y ρs X _ _ Pm Pp E u v n h hn hM z P hP hPi hPv p hp q hq => ?_⟩
  have := h.source.1
  have := h.source.2
  obtain ⟨B, ρ, hρ, hρE⟩ := hC x y ρs X _ _ Pm Pp E u v n h hn hM
  have henergy : ∀ (η' : ℝ) (A : Set ℂ), η ≤ η' →
      ∫⁻ z in {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1} ∩ A, ρ z ^ 2 ≤
        ENNReal.ofReal ((l - 1) * η' ^ 2 / (8 * π)) := fun η' A hηη => by
    refine ((lintegral_mono_set inter_subset_left).trans hρE).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ η' ^ 2 / η ^ 2 :=
      (one_le_div (by positivity)).2 (pow_le_pow_left₀ hη.le hηη 2)
    refine (le_mul_of_one_le_right C.coe_nonneg h1).trans_eq ?_
    simp only [l]
    field_simp
    ring
  have hv : ∀ r' ∈ P, dist (v r') z < c * r ∧ (v r').re ∈ Ioo (0 : ℝ) 1 := fun r' hr' =>
    ⟨(mem_ball.1 (hPv hr')).trans_le (min_le_right _ _), h.isStripMap.re_mem_Ioo fun hb =>
      (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hPi hr', hb⟩⟩
  have hcr : c * r ≤ r := mul_le_of_le_one_left hr.le hc1.le
  have hrδ : r ≤ δ₁ / 2 := min_le_left _ _
  have hrc : r ≤ c / 4 := min_le_right _ _
  have hzre := abs_lt.1 ((Complex.sub_re (v p) z ▸ Complex.abs_re_le_norm (v p - z)).trans_lt
    (dist_eq_norm (v p) z ▸ (hv p hp).1))
  have hdist : ∀ c : ℝ, dist z (c + z.im * Complex.I) = |z.re - c| := fun c => by
    rw [dist_eq_norm, show z - (c + z.im * Complex.I) = ((z.re - c : ℝ) : ℂ) by
      apply Complex.ext <;> simp, Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt z.re (δ₁ / 2) with h0 | h0
  · -- the left edge
    refine hedge x y ρs X _ _ Pm Pp E u v h B ρ hρ z.im (henergy _ _ (min_le_left _ _)) P hP hPi
      (fun r' hr' => ?_) p hp q hq
    have h1 := hdist 0
    rw [Complex.ofReal_zero, zero_add, sub_zero] at h1
    refine mem_ball.2 ((dist_triangle _ z _).trans_lt (h1 ▸ ?_))
    have h2 : |z.re| ≤ δ₁ / 2 := abs_le.2 ⟨by linarith [(hv p hp).2.1], h0⟩
    linarith [(hv r' hr').1]
  -- off it the twist is uniformly continuous
  have hnP : ∀ r' ∈ P, D.twist.symm (v r') (D.twisted.moving Pm Pp u v r') = u r' :=
      fun r' hr' => by
    rw [TwistedDiagram.moving_of_notMem ((h.isInsideCurve hJ).notMem_punctures (hPi hr'))]
    exact D.twist.inv_toFun _ _
  rw [← hnP p hp, ← hnP q hq]
  refine (hT (v p) (Ioo_subset_Icc_self (hv p hp).2) (v q) (Ioo_subset_Icc_self (hv q hq).2)
    ((dist_triangle_right _ _ z).trans_lt ((add_lt_add ((mem_ball.1 (hPv hp)).trans_le
      (min_le_left _ _)) ((mem_ball.1 (hPv hq)).trans_le (min_le_left _ _))).trans_eq
        (add_halves κ))) _ _ (lt_of_le_of_lt ?_ (half_lt_self hκ))).le
  rcases le_or_gt (1 - z.re) (c / 4) with h1 | h1
  · -- the right edge
    refine hsmall l hl x y ρs X _ _ Pm Pp E u v h B ρ hρ ((1 : ℝ) + z.im * Complex.I) (1 / 2)
      (by norm_num) (.inr (.inl ⟨by simp, le_rfl⟩)) (henergy _ _ (min_le_right _ _)) P hP hPi
        (fun r' hr' => mem_ball.2 ((dist_triangle _ z _).trans_lt (hdist 1 ▸ ?_))) p hp q hq
    have h2 : |z.re - 1| ≤ c / 4 := abs_le.2 ⟨by linarith, by linarith [(hv p hp).2.2]⟩
    linarith [(hv r' hr').1]
  · -- inside
    exact hsmall l hl x y ρs X _ _ Pm Pp E u v h B ρ hρ z r hr
      (.inr (.inr ⟨hrδ.trans h0.le, by linarith⟩)) (henergy _ _ (min_le_right _ _)) P hP hPi
        (fun r' hr' => mem_ball.2 (hv r' hr').1) p hp q hq

end BorderedFloer.Isotopy
