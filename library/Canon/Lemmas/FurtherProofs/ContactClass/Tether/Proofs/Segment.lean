/-
Segments of discs shrink to an end point.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscTheorem
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareShear
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.Shrink

/-!
# Segments shrink

A closed set of a surface together with a segment of a disc that meets the set in one end point
shrinks to the set: the segment is pushed along itself towards that end point.

## Main results

* `FurtherProofs.ContactClass.exists_supportedFamily_segment`: a segment of the plane.
* `FurtherProofs.ContactClass.shrinksTo_union_segment`: a segment of a disc.
-/

open Set Function Metric FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- **A segment is pushed along itself** into a neighbourhood of its first end point by a family
supported next to its other points. -/
theorem exists_supportedFamily_segment {p q : ℂ} (hpq : p ≠ q) {N G : Set ℂ} (hN : IsOpen N)
    (hG : IsOpen G) (hp : p ∈ G) (h : ∀ z ∈ segment ℝ p q, z ≠ p → z ∈ N) :
    ∃ Θ, Manifold.IsSupportedFamily N Θ ∧ MapsTo (Θ 1) (segment ℝ p q) G := by
  have hne : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
  set A : ℂ → ℂ := fun w => p + (q - p) * w with hA
  have hAc : ContDiff ℝ ∞ A := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hAi : Injective A := fun v w hvw => mul_left_cancel₀ hne (add_left_cancel hvw)
  have hseg : segment ℝ p q = (fun s : ℝ => A s) '' Icc (0 : ℝ) 1 := by
    rw [segment_eq_image']
    exact image_congr fun s _ => by simp [hA, mul_comm]
  -- the first part of the segment that lies in `G`
  obtain ⟨s, hs0, hs1, hsG⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ u ∈ Icc 0 s, A u ∈ G := by
    obtain ⟨ε, hε, hεG⟩ := Metric.isOpen_iff.1 (hG.preimage (hAc.continuous.comp
      Complex.continuous_ofReal)) 0 (by simpa [hA] using hp)
    refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _, fun u hu => hεG ?_⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    exact (hu.2.trans (min_le_left _ _)).trans_lt (half_lt_self hε)
  -- a thin rectangle about the rest
  obtain ⟨δ, hδ, hδN⟩ : ∃ δ > 0, Link.openRect (s / 2) (1 + δ) (-δ) δ ⊆ A ⁻¹' N := by
    have hK : IsCompact ((fun u : ℝ => (u : ℂ)) '' Icc (s / 2) 1) :=
      isCompact_Icc.image Complex.continuous_ofReal
    obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open (hN.preimage hAc.continuous) (by
      rintro _ ⟨u, hu, rfl⟩
      have hu0 : 0 < u := (half_pos hs0).trans_le hu.1
      refine h _ (hseg ▸ mem_image_of_mem _ ⟨hu0.le, hu.2⟩) fun e => hu0.ne' ?_
      simpa [hA, hne] using e)
    refine ⟨δ / 2, half_pos hδ, fun z hz => hsub (mem_thickening_iff.2 ⟨(min z.re 1 : ℝ),
      mem_image_of_mem _ ⟨le_min hz.1.1.le (by linarith), min_le_right _ _⟩, ?_⟩)⟩
    have h1 : |z.re - min z.re 1| < δ / 2 := by
      rcases le_total z.re 1 with hz1 | hz1
      · rw [min_eq_left hz1, sub_self, abs_zero]
        exact half_pos hδ
      · rw [min_eq_right hz1, abs_of_nonneg (sub_nonneg.2 hz1)]
        linarith [hz.1.2]
    have h2 : |z.im| < δ / 2 := abs_lt.2 hz.2
    rw [Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    linarith
  obtain ⟨θ, hθ, hθ1⟩ := Manifold.exists_isSupportedFamily_apply_eq
    (isOpen_Ioo (a := s / 2) (b := 1 + δ)) isPreconnected_Ioo (x := 1) (y := s)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  obtain ⟨Θ, hΘ, -, -, hΘθ⟩ := Link.exists_supportedFamily_fst hθ (c := -δ) (c' := 0) (d' := 0)
    (d := δ) (by linarith) hδ
  have hopen : IsOpen (Link.openRect (s / 2) (1 + δ) (-δ) δ) :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  obtain ⟨R, hR, hRA⟩ := hΘ.exists_conj hopen hAc.contDiffOn hAi.injOn fun z _ => by
    have hd : HasFDerivAt A ((q - p) • ContinuousLinearMap.id ℝ ℂ) z :=
      ((hasFDerivAt_id z).const_mul (q - p)).const_add p
    rw [hd.fderiv]
    exact ⟨mul_right_injective₀ hne, fun w => ⟨(q - p)⁻¹ * w, by simp [hne]⟩⟩
  refine ⟨R, hR.mono (image_subset_iff.2 hδN), ?_⟩
  rw [hseg]
  rintro _ ⟨u, hu, rfl⟩
  have hm := (Link.strictMono_supportedFamily hθ 1).monotone
  have hθu : A (θ 1 u) ∈ G := hsG _ ⟨(hθ.eq_of_notMem 1 fun h => by linarith [h.1]).ge.trans
    (hm hu.1), (hm hu.2).trans_eq hθ1⟩
  by_cases hu' : (u : ℂ) ∈ Link.openRect (s / 2) (1 + δ) (-δ) δ
  · have h0 : Θ 1 u = θ 1 u := hΘθ 1 u 0 ⟨le_rfl, le_rfl⟩
    rwa [hRA 1 u hu', h0]
  · rw [hR.eq_of_notMem 1 fun h => hu' (hAi.mem_set_image.1 h)]
    rwa [hθ.eq_of_notMem 1 (x := u) fun h => hu' ⟨h, by simpa using hδ⟩] at hθu

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **A segment of a disc shrinks** to the closed set that it meets in its first end point. -/
theorem shrinksTo_union_segment {L : Set S} (hL : IsClosed L) {ψ : ℂ → S} {O : Set ℂ}
    (hψ : BP.IsDisc ψ O) {p q : ℂ} (hpq : segment ℝ p q ⊆ O)
    (h : L ∩ ψ '' segment ℝ p q = {ψ p}) : ShrinksTo (L ∪ ψ '' segment ℝ p q) L := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  intro V hV hK U hU hLU
  have hpL : ψ p ∈ L := (h.ge rfl).1
  have hpO : p ∈ O := hpq (left_mem_segment ℝ p q)
  rcases eq_or_ne p q with rfl | hne
  · refine ⟨Diffeomorph.refl _ _ _, fun _ _ => rfl, ?_⟩
    rw [Diffeomorph.coe_refl, image_id, segment_same, image_singleton, union_singleton,
      insert_eq_of_mem hpL]
    exact hLU
  have hopen : ∀ {W : Set S}, IsOpen W → IsOpen (O ∩ ψ ⁻¹' W) := fun hW =>
    hψ.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen hW
  obtain ⟨Θ, hΘ, hG⟩ := exists_supportedFamily_segment hne (hopen (hV.sdiff hL)) (hopen hU)
    ⟨hpO, hLU hpL⟩ fun z hz hzp => ⟨hpq hz, hK (Or.inr (mem_image_of_mem ψ hz)), fun hzL =>
      hzp (hψ.injOn (hpq hz) hpO (h.le ⟨hzL, mem_image_of_mem ψ hz⟩))⟩
  obtain ⟨φ, -, hφ, hfix⟩ := BP.exists_diffeomorph_of_supportedFamily hψ inter_subset_left hΘ
  have hfix' : ∀ x, x ∉ V \ L → φ x = x := fun x hx => hfix x (by
    rintro ⟨z, hz, rfl⟩
    exact hx hz.2)
  refine ⟨φ, fun x hx => hfix' x fun hx' => hx hx'.1, ?_⟩
  rintro _ ⟨x, hx | ⟨z, hz, rfl⟩, rfl⟩
  · rw [hfix' x fun hx' => hx'.2 hx]
    exact hLU hx
  · rw [hφ z (hpq hz)]
    exact (hG hz).2

end FurtherProofs.ContactClass

end
