/-
A parametrisation of the torus at a middle level by the chart at the puncture and the arcs.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.FloerTheory.BorderedSides.CrossGerm
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.TorusSpokes
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.TorusAxes
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.IntermediateValue

/-!
# The parametrisation along the arcs

Over a pointed matched circle of genus one, when a map carries the surface of a diagram less its
α-circles openly and injectively into a torus, that torus is parametrised by the surface of the
circle: near the centre by the conjugated chart at the puncture, scaled, and with the cores on
the arcs.

Route: coordinates along two curves crossing once, and the extension of a germ that keeps the
axes.

## Main results

* `FloerTheory.BorderedSides.exists_spokeParametrisation`.
-/

open scoped Manifold ContDiff Real Topology ComplexConjugate
open Set Function Metric Topology BorderedFloer BorderedFloer.PointedMatchedCircle

noncomputable section

namespace FloerTheory.BorderedSides

/-- A function vanishing just on the imaginary axis of a disc, one to one along the real one, has
the sign of the real part, up to one sign. -/
theorem exists_sign_eq {g : ℂ → ℝ} {r : ℝ} (hr : 0 < r) (hg : ContinuousOn g (closedBall 0 r))
    (h0 : ∀ z ∈ closedBall (0 : ℂ) r, g z = 0 ↔ z.re = 0)
    (hinj : InjOn (fun t : ℝ => g t) (Icc (-r) r)) :
    ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
      ∀ z ∈ closedBall (0 : ℂ) r, SignType.sign (a * g z) = SignType.sign z.re := by
  have hseg : ∀ t ∈ Icc (-r) r, (t : ℂ) ∈ closedBall (0 : ℂ) r := fun t ht => by
    simpa [abs_le] using ht
  have hgc : ContinuousOn (fun t : ℝ => g t) (Icc (-r) r) :=
    hg.comp Complex.continuous_ofReal.continuousOn hseg
  have hmz : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hg0 : g (0 : ℝ) = 0 := (h0 _ (hseg 0 hmz)).2 (by simp)
  obtain ⟨a, ha, hap, han⟩ : ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ 0 < a * g r ∧ a * g (-r : ℝ) < 0 := by
    rcases hgc.strictMonoOn_of_injOn_Icc' (by linarith) hinj with h | h
    · refine ⟨1, .inl rfl, ?_, ?_⟩
      · linarith [h hmz (right_mem_Icc.2 (by linarith)) hr]
      · linarith [h (left_mem_Icc.2 (by linarith)) hmz (by linarith)]
    · refine ⟨-1, .inr rfl, ?_, ?_⟩
      · linarith [h hmz (right_mem_Icc.2 (by linarith)) hr]
      · linarith [h (left_mem_Icc.2 (by linarith)) hmz (by linarith)]
  have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
  -- on each half disc there is no change of sign
  have half : ∀ {σ : ℝ} {z : ℂ}, z ∈ closedBall (0 : ℂ) r → 0 < σ * z.re → (σ = 1 ∨ σ = -1) →
      0 < σ * (a * g z) := by
    intro σ z hz hzre hσ
    set S : Set ℂ := closedBall 0 r ∩ {w : ℂ | 0 < σ * w.re}
    have hSc : IsPreconnected S := ((convex_closedBall (0 : ℂ) r).inter (by
      exact convex_halfSpace_gt (f := fun w : ℂ => σ * w.re)
        ⟨fun x y => by simp [mul_add], fun c x => by simp; ring⟩ 0)).isPreconnected
    have hbase : ((σ * r : ℝ) : ℂ) ∈ S ∧ 0 < σ * (a * g (σ * r : ℝ)) := by
      rcases hσ with rfl | rfl
      · exact ⟨⟨hseg _ ⟨by linarith, by linarith⟩, by simpa using hr⟩, by simpa using hap⟩
      · exact ⟨⟨hseg _ ⟨by linarith, by linarith⟩, by simpa using hr⟩, by simpa using han⟩
    by_contra hle
    obtain ⟨w, ⟨hw, hwre⟩, hw0⟩ := hSc.intermediate_value ⟨hz, hzre⟩ hbase.1
      ((continuousOn_const.mul (continuousOn_const.mul (hg.mono inter_subset_left))) :
        ContinuousOn (fun w => σ * (a * g w)) S) ⟨not_lt.1 hle, hbase.2.le⟩
    rcases mul_eq_zero.1 hw0 with h | h
    · rcases hσ with rfl | rfl <;> norm_num at h
    · have := (h0 w hw).1 ((mul_eq_zero.1 h).resolve_left ha0)
      simp [this] at hwre
  refine ⟨a, ha, fun z hz => ?_⟩
  rcases lt_trichotomy z.re 0 with h | h | h
  · have := half (σ := -1) hz (by linarith) (.inr rfl)
    rw [sign_neg h, sign_neg (by linarith)]
  · rw [h, (h0 z hz).2 h, mul_zero]
  · have := half (σ := 1) hz (by linarith) (.inl rfl)
    rw [sign_pos h, sign_pos (by linarith)]

/-- A circle turned or not. -/
theorem exists_circleFlip {a : ℝ} (ha : a = 1 ∨ a = -1) :
    ∃ h : Circle ≃ₜ Circle, h 1 = 1 ∧ ∀ t, h (Circle.exp t) = Circle.exp (a * t) := by
  rcases ha with rfl | rfl
  · exact ⟨Homeomorph.refl _, rfl, fun t => by simp⟩
  · exact ⟨Homeomorph.inv Circle, inv_one, fun t => by simp [← Circle.exp_neg]⟩

/-- The axis of the turned plane of the pair of a point. -/
def axisPart (p : Fin (4 * 1)) (w : ℂ) : ℝ :=
  if (p : ℕ) % 2 = 0 then w.im else w.re

variable {Z : PointedMatchedCircle 1} (H : AnalyticBorderedDiagram Z)

variable (hang : ∀ q, H.angle q = -PointedMatchedCircle.midAngle q)

include hang in
/-- The arcs in the conjugated and turned chart are the axes. -/
theorem symm_mem_range_arc_iff {w : ℂ} (hw : ‖w‖ < 1) (p : Fin (4 * 1)) :
    H.endChart.symm (conj (eighthTurn w)) ∈ range (H.arc (Z.matching p)) ↔ axisPart p w = 0 := by
  have hn : ‖conj (eighthTurn w)‖ = ‖w‖ := by
    rw [Complex.norm_conj, LinearIsometryEquiv.norm_map]
  have hmid : ∀ q : Fin (4 * 1),
      Complex.exp ((PointedMatchedCircle.midAngle q : ℂ) * Complex.I) = sidePoint q (1 / 2) :=
    fun q => by
      rw [sidePoint, PointedMatchedCircle.midAngle]
      push_cast
      ring_nf
  rw [H.arc_rays _ _ (mem_ball_zero_iff.2 (hn.trans_lt hw)), hn]
  have key : ∀ q : Fin (4 * 1), conj (eighthTurn w) =
      (‖w‖ : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I) ↔
      w = (‖w‖ : ℂ) * Complex.I ^ (q : ℕ) := fun q => by
    have he : (‖w‖ : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I) =
        conj (eighthTurn ((‖w‖ : ℂ) * Complex.I ^ (q : ℕ))) := by
      rw [eighthTurn_I_pow, ← hmid, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, hang q]
      simp
    rw [he, (starRingEnd ℂ).injective.eq_iff, eighthTurn.injective.eq_iff]
  constructor
  · rintro (h0 | ⟨q, hq, hwq⟩)
    · have hw0 : w = 0 := by
        rw [map_eq_zero] at h0
        exact eighthTurn.map_eq_iff.1 (h0.trans (map_zero _).symm)
      simp [axisPart, hw0]
    · obtain ⟨he, ho⟩ := I_pow_axis q q (.inl rfl)
      have hpar := (matching_eq_iff Z p q).1 hq
      rw [(key q).1 hwq]
      rcases Nat.mod_two_eq_zero_or_one (p : ℕ) with hp | hp
      · simp [axisPart, hp, he (hpar.trans hp)]
      · simp [axisPart, hp, ho (hpar.trans hp)]
  · intro h
    obtain ⟨q, hq, hwq⟩ : ∃ q : Fin (4 * 1), (q : ℕ) % 2 = (p : ℕ) % 2 ∧
        w = (‖w‖ : ℂ) * Complex.I ^ (q : ℕ) := by
      rcases Nat.mod_two_eq_zero_or_one (p : ℕ) with hp | hp <;> rw [hp]
      · exact exists_I_pow.1 (by simpa [axisPart, hp] using h)
      · exact exists_I_pow.2 (by simpa [axisPart, hp] using h)
    exact .inr ⟨q, (matching_eq_iff Z p q).2 hq, (key q).2 hwq⟩

variable {M : Type*} [TopologicalSpace M] {sh : H.Surface → M}
  (hsh : IsOpenEmbedding ((⋃ i, range (H.alpha i))ᶜ.domRestrict sh))

include hsh in
/-- The germ at the puncture seen on the torus. -/
theorem isOpenEmbedding_chartGerm :
    IsOpenEmbedding ((ball (0 : ℂ) 1).domRestrict fun w =>
      sh (H.endChart.symm (conj (eighthTurn w)))) := by
  set τ : ℂ ≃ₗᵢ[ℝ] ℂ := eighthTurn.trans Complex.conjLIE
  have hτ : ∀ w, w ∈ ball (0 : ℂ) 1 ↔ τ w ∈ H.endChart.symm.source := fun w => by
    rw [OpenPartialHomeomorph.symm_source, H.endChart_spec.2.2.1, mem_ball_zero_iff,
      mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
  let g : ball (0 : ℂ) 1 → ↥((⋃ i, range (H.alpha i))ᶜ) := fun w =>
    ⟨H.endChart.symm (τ w), fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (H.circle_spec.2.1 i).2 hi (H.endChart.map_target ((hτ w).1 w.2))⟩
  have hA : IsOpen (⋃ i, range (H.alpha i))ᶜ :=
    (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (H.circle_spec.2.1 i).1.contMDiff.continuous).isClosed).isOpen_compl
  have hg : IsOpenEmbedding g := IsOpenEmbedding.of_comp g hA.isOpenEmbedding_subtypeVal
    (H.endChart.symm.isOpenEmbedding_restrict.comp
      (τ.toHomeomorph.subtype hτ).isOpenEmbedding)
  exact hsh.comp hg

include hang hsh in
/-- The images of the two arcs cross once at that of the puncture. -/
theorem crossOnce_shadow :
    Surface.CrossOnce (range (sh ∘ H.arc (Z.matching 0))) (range (sh ∘ H.arc (Z.matching 1))) := by
  set S := (⋃ i, range (H.alpha i))ᶜ
  have hi : InjOn sh S := fun a ha b hb h =>
    congrArg Subtype.val (hsh.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  have harc : ∀ i, range (H.arc i) ⊆ S := fun i x hx hA => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hA
    exact disjoint_left.1 ((H.arc_spec.1 i).2.2.2 j) hx hj
  let f : ℝ × ℝ → ball (0 : ℂ) 1 := fun x =>
    ⟨OpenPartialHomeomorph.univUnitBall (Complex.equivRealProdCLM.symm x),
      OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _)⟩
  have hf : IsOpenEmbedding f := IsOpenEmbedding.of_comp f isOpen_ball.isOpenEmbedding_subtypeVal
    ((OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl).comp
      Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding)
  have hf0 : (f (0, 0) : ℂ) = 0 := by
    show OpenPartialHomeomorph.univUnitBall (Complex.equivRealProdCLM.symm (0 : ℝ × ℝ)) = 0
    rw [map_zero, OpenPartialHomeomorph.univUnitBall_apply, smul_zero]
  have hax : ∀ x, ((f x : ℂ).im = 0 ↔ x.2 = 0) ∧ ((f x : ℂ).re = 0 ↔ x.1 = 0) := fun x => by
    have hpos : (√(1 + ‖Complex.equivRealProdCLM.symm x‖ ^ 2))⁻¹ ≠ 0 := by positivity
    simp only [f, OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul, Complex.mul_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero,
      mul_eq_zero, hpos, false_or]
    simp
  have hmem : ∀ (x : ℝ × ℝ) (p : Fin (4 * 1)),
      sh (H.endChart.symm (conj (eighthTurn (f x : ℂ)))) ∈ range (sh ∘ H.arc (Z.matching p)) ↔
        axisPart p (f x) = 0 := fun x p => by
    have hw : ‖(f x : ℂ)‖ < 1 := mem_ball_zero_iff.1 (f x).2
    have hS : H.endChart.symm (conj (eighthTurn (f x : ℂ))) ∈ S := fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      refine disjoint_left.1 (H.circle_spec.2.1 j).2 hj (H.endChart.map_target ?_)
      rw [H.endChart_spec.2.2.1, mem_ball_zero_iff, Complex.norm_conj,
        LinearIsometryEquiv.norm_map]
      exact hw
    rw [range_comp, hi.mem_image_iff (harc _) hS, symm_mem_range_arc_iff H hang hw p]
  refine ⟨_, (isOpenEmbedding_chartGerm H hsh).comp hf, ?_, ?_, ?_⟩
  · show _ = {sh (H.endChart.symm (conj (eighthTurn (f (0, 0) : ℂ))))}
    rw [range_comp, range_comp, ← hi.image_inter (harc _) (harc _),
      H.arc_spec.2 _ _ (by rw [ne_eq, matching_eq_iff]; decide), image_singleton, hf0, map_zero,
      map_zero, ← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]
  · ext x
    exact (hmem x 0).trans (hax x).1
  · ext x
    exact (hmem x 1).trans (hax x).2

include hang hsh in
/-- **The parametrisation along the arcs.** -/
theorem exists_spokeParametrisation (e : M ≃ₜ Circle × Circle) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∃ ψ : Z.Surface ≃ₜ M,
      (∀ z : ℂ, ‖z‖ ≤ 9 / 10 → ψ (Z.planePoint z) = sh (H.endChart.symm ((ε : ℂ) * conj z))) ∧
      ∀ i, ψ '' Surface.handleCore Z i =
        sh '' range (H.arc i) \ sh '' (H.endChart.symm '' ball 0 (ε / 2)) := by
  set S := (⋃ i, range (H.alpha i))ᶜ
  have hi : InjOn sh S := fun a ha b hb h =>
    congrArg Subtype.val (hsh.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  have hcs : ContinuousOn sh S := continuousOn_iff_continuous_domRestrict.2 hsh.continuous
  have harc : ∀ i, range (H.arc i) ⊆ S := fun i x hx hA => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hA
    exact disjoint_left.1 ((H.arc_spec.1 i).2.2.2 j) hx hj
  have hchart : ∀ z ∈ ball (0 : ℂ) 1, H.endChart.symm z ∈ S := fun z hz h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (H.circle_spec.2.1 j).2 hj
      (H.endChart.map_target (H.endChart_spec.2.2.1.symm ▸ hz))
  let L : Fin (2 * 1) → C(Circle, M) := fun i => ⟨sh ∘ H.arc i,
    hcs.comp_continuous (H.arc_spec.1 i).1.continuous fun s => harc i (mem_range_self s)⟩
  have hL : ∀ i, Injective (L i) := fun i a b h => (H.arc_spec.1 i).1.injective
    (hi (harc i (mem_range_self a)) (harc i (mem_range_self b)) h)
  obtain ⟨A, hA1, hA2⟩ := BorderedUniqueness.exists_homeomorph_axes e (hL (Z.matching 1))
    (hL (Z.matching 0)) (crossOnce_shadow H hang hsh)
    (congrArg sh ((H.arc_spec.1 _).2.1.trans (H.arc_spec.1 _).2.1.symm))
  obtain ⟨T, hT⟩ := exists_torusHomeomorph Z
  set B := T.trans A
  -- the germ in the coordinates of the surface
  set q : ℂ → M := fun w => sh (H.endChart.symm (conj (eighthTurn w)))
  have hqe := isOpenEmbedding_chartGerm H hsh
  have hBax : ∀ (w : ℂ), ‖w‖ ≤ 1 → ∀ p : Fin (4 * 1),
      B (Z.planePoint (eighthTurn w)) ∈ range (L (Z.matching p)) ↔ axisPart p w = 0 := by
    intro w hw p
    show A (T _) ∈ _ ↔ _
    rw [hT w hw]
    rcases Nat.mod_two_eq_zero_or_one (p : ℕ) with hp | hp
    · rw [(matching_eq_iff Z 0 p).2 (by simpa using hp),
        show axisPart p w = w.im by simp [axisPart, hp], ← exp_squareScale_im_eq_one hw]
      refine ⟨fun ⟨s, hs⟩ => ?_, fun h => ⟨_, (hA2 _).symm.trans (by rw [h])⟩⟩
      exact (Prod.ext_iff.1 (A.injective ((hA2 s).trans hs))).2.symm
    · rw [(matching_eq_iff Z 1 p).2 (by simpa using hp),
        show axisPart p w = w.re by simp [axisPart, hp], ← exp_squareScale_re_eq_one hw]
      refine ⟨fun ⟨s, hs⟩ => ?_, fun h => ⟨_, (hA1 _).symm.trans (by rw [h])⟩⟩
      exact (Prod.ext_iff.1 (A.injective ((hA1 s).trans hs))).1.symm
  let d : ball (0 : ℂ) 1 → M := fun w => B (Z.planePoint (eighthTurn w))
  have hd : IsOpenEmbedding d := B.isOpenEmbedding.comp (Z.isOpenEmbedding_discEmb.comp
    (eighthTurn.toHomeomorph.subtype (p := fun w => w ∈ ball (0 : ℂ) 1)
      (q := fun w => w ∈ ball (0 : ℂ) 1)
      fun w => by simp).isOpenEmbedding)
  have hq0 : q 0 = d ⟨0, mem_ball_self one_pos⟩ := by
    show _ = A (T _)
    rw [hT 0 (by simp), show q 0 = sh H.puncture by
      show sh (H.endChart.symm (conj (eighthTurn 0))) = _
      rw [map_zero, map_zero, ← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]]
    simp only [Complex.zero_re, Complex.zero_im, mul_zero, neg_zero, Circle.exp_zero]
    exact ((hA1 1).trans (congrArg sh (H.arc_spec.1 _).2.1)).symm
  have hqc : ContinuousOn q (ball 0 1) := continuousOn_iff_continuous_domRestrict.2 hqe.continuous
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1
    ((hqc.continuousAt (ball_mem_nhds 0 one_pos)).preimage_mem_nhds
      (hd.isOpen_range.mem_nhds ⟨_, hq0.symm⟩))
  set ε := min δ 1
  have hε : 0 < ε := lt_min hδ one_pos
  have hεw : ∀ w ∈ closedBall (0 : ℂ) (9 / 10),
      ‖(ε : ℂ) * w‖ < 1 ∧ q ((ε : ℂ) * w) ∈ range d := fun w hw => by
    rw [mem_closedBall_zero_iff] at hw
    have h1 : ‖(ε : ℂ) * w‖ ≤ ε * (9 / 10) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      exact mul_le_mul_of_nonneg_left hw hε.le
    refine ⟨lt_of_le_of_lt h1 (by linarith [min_le_right δ 1]), hδs ?_⟩
    rw [dist_zero_right]
    exact lt_of_le_of_lt h1 (by linarith [min_le_left δ 1])
  have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  set dp := hd.toOpenPartialHomeomorph d
  let G : ℂ → ℂ := fun w => (dp.symm (q ((ε : ℂ) * w)) : ℂ)
  have hGm : ∀ w, ‖G w‖ < 1 := fun w => mem_ball_zero_iff.1 (dp.symm _).2
  have hGd : ∀ w ∈ closedBall (0 : ℂ) (9 / 10),
      B (Z.planePoint (eighthTurn (G w))) = q ((ε : ℂ) * w) := fun w hw =>
    hd.toOpenPartialHomeomorph_right_inv d (hεw w hw).2
  have hGc : ContinuousOn G (closedBall 0 (9 / 10)) :=
    continuous_subtype_val.comp_continuousOn (dp.continuousOn_symm.comp
      (hqc.comp (continuous_const.mul continuous_id).continuousOn
        fun w hw => mem_ball_zero_iff.2 (hεw w hw).1) fun w hw => by
      simpa [dp] using (hεw w hw).2)
  have hqi : ∀ v w : ℂ, ‖v‖ < 1 → ‖w‖ < 1 → q v = q w → v = w := fun v w hv hw h =>
    congrArg Subtype.val (hqe.injective (a₁ := ⟨v, mem_ball_zero_iff.2 hv⟩)
      (a₂ := ⟨w, mem_ball_zero_iff.2 hw⟩) h)
  have hGi : InjOn G (closedBall 0 (9 / 10)) := fun v hv w hw h => by
    have := hqi _ _ (hεw v hv).1 (hεw w hw).1 ((hGd v hv).symm.trans
      ((congrArg (fun u => B (Z.planePoint (eighthTurn u))) h).trans (hGd w hw)))
    exact mul_left_cancel₀ (by exact_mod_cast hε.ne') this
  have hqax : ∀ w : ℂ, ‖w‖ < 1 → ∀ p : Fin (4 * 1),
      q w ∈ range (L (Z.matching p)) ↔ axisPart p w = 0 := fun w hw p => by
    have hS : H.endChart.symm (conj (eighthTurn w)) ∈ S := hchart _ (mem_ball_zero_iff.2
      (by rwa [Complex.norm_conj, LinearIsometryEquiv.norm_map]))
    show _ ∈ range (sh ∘ H.arc _) ↔ _
    rw [range_comp, hi.mem_image_iff (harc _) hS, symm_mem_range_arc_iff H hang hw p]
  have hG0 : ∀ w ∈ closedBall (0 : ℂ) (9 / 10), ∀ p : Fin (4 * 1),
      axisPart p (G w) = 0 ↔ axisPart p w = 0 := fun w hw p => by
    rw [← hBax _ (hGm w).le p, hGd w hw, hqax _ (hεw w hw).1 p]
    simp [axisPart, hε.ne', apply_ite (fun x : ℝ => x = 0)]
  -- the two signs
  obtain ⟨a, ha, hsa⟩ := exists_sign_eq (g := fun w => (G w).re) (by norm_num : (0 : ℝ) < 9 / 10)
    (Complex.continuous_re.comp_continuousOn hGc) (fun w hw => by simpa [axisPart] using hG0 w hw 1)
    fun s hs t ht h => by
      have him : ∀ u ∈ Icc (-(9 / 10) : ℝ) (9 / 10), (G u).im = 0 := fun u hu => by
        simpa [axisPart] using (hG0 (u : ℂ) (by simpa [abs_le] using hu) 0).2 (by simp [axisPart])
      have := hGi (by simpa [abs_le] using hs) (by simpa [abs_le] using ht)
        (Complex.ext h (by rw [him s hs, him t ht]))
      exact_mod_cast this
  have hmaps : MapsTo (fun w => Complex.I * w) (closedBall (0 : ℂ) (9 / 10))
      (closedBall 0 (9 / 10)) := fun w hw => by simpa using hw
  obtain ⟨b, hb, hsb⟩ := exists_sign_eq (g := fun w => (G (Complex.I * w)).im)
    (by norm_num : (0 : ℝ) < 9 / 10)
    (Complex.continuous_im.comp_continuousOn
      (hGc.comp (continuous_const.mul continuous_id).continuousOn hmaps))
    (fun w hw => by simpa [axisPart] using hG0 _ (hmaps hw) 0)
    fun s hs t ht h => by
      have hre : ∀ u ∈ Icc (-(9 / 10) : ℝ) (9 / 10), (G (Complex.I * u)).re = 0 := fun u hu => by
        simpa [axisPart] using
          (hG0 (Complex.I * u) (by simpa [abs_le] using hu) 1).2 (by simp [axisPart])
      have := hGi (by simpa [abs_le] using hs) (by simpa [abs_le] using ht)
        (Complex.ext (by rw [hre s hs, hre t ht]) h)
      simpa using mul_left_cancel₀ Complex.I_ne_zero this
  obtain ⟨fa, hfa1, hfa⟩ := exists_circleFlip ha
  obtain ⟨fb, hfb1, hfb⟩ := exists_circleFlip hb
  let μ : ℂ → ℂ := fun w => ⟨a * w.re, b * w.im⟩
  have haa : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  have hbb : b * b = 1 := by rcases hb with rfl | rfl <;> norm_num
  have hμn : ∀ w, ‖μ w‖ = ‖w‖ := fun w => by
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, Complex.sq_norm,
      Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    linear_combination (w.re * w.re) * haa + (w.im * w.im) * hbb
  have hμs : ∀ w, squareScale (μ w) = squareScale w := fun w => by
    rw [squareScale, squareScale, hμn]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp only [μ] <;> congr 1
    · simp
    · simp [add_comm, ← sub_eq_add_neg]
    · rw [← abs_neg (_ - _), ← abs_neg (_ + _), add_comm]
      ring_nf
    · rw [← abs_neg (_ - _), ← abs_neg (_ + _)]
      ring_nf
  have hμax : ∀ w p, axisPart p (μ w) = 0 ↔ axisPart p w = 0 := fun w p => by
    have ha0 : a ≠ 0 := fun h => by simp [h] at haa
    have hb0 : b ≠ 0 := fun h => by simp [h] at hbb
    unfold axisPart
    split_ifs <;> simp [μ, ha0, hb0]
  set B' : Z.Surface ≃ₜ M := T.trans ((fa.prodCongr fb).trans A)
  have hB' : ∀ v : ℂ, ‖v‖ ≤ 1 →
      B' (Z.planePoint (eighthTurn (μ v))) = B (Z.planePoint (eighthTurn v)) := fun v hv => by
    show A (fa (T _).1, fb (T _).2) = A (T _)
    rw [hT v hv, hT _ (by rwa [hμn]), hfa, hfb, hμs]
    refine congrArg A (Prod.ext (congrArg Circle.exp ?_) (congrArg Circle.exp ?_))
    · linear_combination (2 * π * squareScale v * v.re) * haa
    · linear_combination -(2 * π * squareScale v * v.im) * hbb
  have hμμ : ∀ w, μ (μ w) = w := fun w => Complex.ext
    (by show a * (a * w.re) = _; rw [← mul_assoc, haa, one_mul])
    (by show b * (b * w.im) = _; rw [← mul_assoc, hbb, one_mul])
  -- the germ extended
  obtain ⟨Φ, hΦG, hΦid, hΦre, hΦim⟩ := Jordan.exists_homeomorph_extend_crossGerm
    (G := μ ∘ G) (r := 9 / 10) (R := 1) (by norm_num) (by norm_num)
    ((Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const.mul Complex.continuous_re).prodMk
        (continuous_const.mul Complex.continuous_im))).comp_continuousOn hGc)
    (fun v hv w hw h => hGi hv hw ((hμμ _).symm.trans ((congrArg μ h).trans (hμμ _))))
    (fun w hw => hsa w hw)
    (fun w hw => by
      have hw' : -Complex.I * w ∈ closedBall (0 : ℂ) (9 / 10) := by simpa using hw
      have := hsb _ hw'
      rw [show Complex.I * (-Complex.I * w) = w by
        rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]] at this
      rw [show (-Complex.I * w).re = w.im by simp] at this
      exact this)
    fun w hw => mem_ball_zero_iff.2 ((hμn _).trans_lt (hGm w))
  set Ψ : ℂ ≃ₜ ℂ := eighthTurn.toHomeomorph.symm.trans (Φ.trans eighthTurn.toHomeomorph)
  obtain ⟨D, hD⟩ := exists_discHomeomorph Z Ψ fun z hz => by
    show eighthTurn (Φ (eighthTurn.symm z)) = z
    rw [hΦid _ (by rwa [LinearIsometryEquiv.norm_map]), eighthTurn.apply_symm_apply]
  set ψ := D.trans B'
  have hψ : ∀ w : ℂ, ‖w‖ ≤ 1 →
      ψ (Z.planePoint (eighthTurn w)) = B' (Z.planePoint (eighthTurn (Φ w))) := fun w hw => by
    show B' (D _) = _
    rw [hD _ (by rwa [LinearIsometryEquiv.norm_map])]
    show B' (Z.planePoint (eighthTurn (Φ (eighthTurn.symm (eighthTurn w))))) = _
    rw [eighthTurn.symm_apply_apply]
  have hψin : ∀ w : ℂ, ‖w‖ ≤ 9 / 10 →
      ψ (Z.planePoint (eighthTurn w)) = q ((ε : ℂ) * w) := fun w hw => by
    have hw' := mem_closedBall_zero_iff.2 hw
    rw [hψ w (by linarith), hΦG hw', comp_apply, hB' _ (hGm w).le, hGd w hw']
  have hΦm : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖Φ w‖ ≤ 1 := fun w hw => by
    by_contra h
    exact h ((congrArg norm (Φ.injective (hΦid _ (not_le.1 h).le))).trans_le hw)
  have hψax : ∀ w : ℂ, ‖w‖ ≤ 1 → ∀ p : Fin (4 * 1),
      ψ (Z.planePoint (eighthTurn w)) ∈ range (L (Z.matching p)) ↔ axisPart p w = 0 := by
    intro w hw p
    rw [hψ w hw, ← hμμ (Φ w), hB' _ (by rw [hμn]; exact hΦm w hw),
      hBax _ (by rw [hμn]; exact hΦm w hw) p, hμax]
    unfold axisPart
    split_ifs
    · rw [← sign_eq_zero_iff, hΦim w, sign_eq_zero_iff]
    · rw [← sign_eq_zero_iff, hΦre w, sign_eq_zero_iff]
  have hεconj : ∀ z : ℂ, conj (eighthTurn ((ε : ℂ) * z)) = (ε : ℂ) * conj (eighthTurn z) :=
    fun z => by rw [← Complex.real_smul, map_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
  refine ⟨ε, ⟨hε, min_le_right _ _⟩, ψ, fun z hz => ?_, fun i => ?_⟩
  · have := hψin (eighthTurn.symm z) (by rwa [LinearIsometryEquiv.norm_map])
    rw [eighthTurn.apply_symm_apply] at this
    rw [this]
    show sh _ = _
    rw [hεconj, eighthTurn.apply_symm_apply]
  obtain ⟨p, rfl⟩ : ∃ p : Fin (4 * 1), Z.matching p = i := by
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (by rw [Z.card_fiber i]; norm_num :
      0 < (Finset.univ.filter fun x => Z.matching x = i).card)
    exact ⟨p, (Finset.mem_filter.1 hp).2⟩
  rw [handleCore_eq_axis Z p, image_image, ← range_comp]
  ext x
  constructor
  · rintro ⟨w, ⟨hw, hn⟩, rfl⟩
    refine ⟨(hψax w hn.2 p).2 hw, ?_⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
    rw [mem_ball_zero_iff] at hy
    obtain ⟨v, rfl⟩ : ∃ v, conj (eighthTurn ((ε : ℂ) * v)) = y := by
      refine ⟨eighthTurn.symm ((ε : ℂ)⁻¹ * conj y), ?_⟩
      rw [hεconj, eighthTurn.apply_symm_apply, map_mul, map_inv₀, Complex.conj_ofReal,
        Complex.conj_conj, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hε.ne'), one_mul]
    rw [Complex.norm_conj, LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hε.le] at hy
    have hv : ‖v‖ < 1 / 2 := by nlinarith
    have := Z.eq_of_planePoint_eq
      (z := eighthTurn v) (z' := eighthTurn w)
      (by rw [LinearIsometryEquiv.norm_map]; linarith)
      (by rw [LinearIsometryEquiv.norm_map]; exact hn.2)
      (ψ.injective ((hψin v (by linarith)).trans hyx))
    rw [eighthTurn.injective this] at hv
    linarith [hn.1]
  · rintro ⟨hx, hxo⟩
    obtain ⟨s, rfl⟩ := ψ.surjective x
    induction s using Quot.ind with
    | mk z =>
      have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
      have hzp : Quot.mk Z.IsGlued z = Z.planePoint (eighthTurn (eighthTurn.symm z)) := by
        rw [eighthTurn.apply_symm_apply, Z.planePoint_of_le hz]
        rfl
      rw [hzp] at hx hxo ⊢
      set w := eighthTurn.symm z
      have hw : ‖w‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
      refine ⟨w, ⟨(hψax w hw p).1 hx, not_lt.1 fun hlt => hxo ?_, hw⟩, rfl⟩
      refine ⟨_, ⟨conj (eighthTurn ((ε : ℂ) * w)), ?_, rfl⟩, (hψin w (by linarith)).symm⟩
      rw [mem_ball_zero_iff, Complex.norm_conj, LinearIsometryEquiv.norm_map, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hε.le]
      nlinarith

end FloerTheory.BorderedSides

end
