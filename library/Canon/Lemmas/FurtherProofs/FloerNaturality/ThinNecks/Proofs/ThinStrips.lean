/-
Strips in the torus between the lower circle and a thin one.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.TwistedDiscs
import Canon.Lemmas.FloerAnalysis.CPT.DiscOfStrip
import Canon.Lemmas.HeegaardFloer.TorusDisk
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ShortNeck
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.Proofs.TorusStrips
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ThinAreas

/-!
# Thin strips in the torus

A strip in the torus for a structure compatible with the orientation stays as near the lower circle
as its edges.  If the structure is the complex structure there, then it is a holomorphic disc.

## Main results

* `FurtherProofs.FloerNaturality.abs_im_le_of_isStripSolution`: strips stay near the circle.
* `FurtherProofs.FloerNaturality.exists_disc_of_thin_strip`: they are holomorphic discs.
-/

open Set Filter MeasureTheory Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **Strips stay near the lower circle** when their edges do. -/
theorem abs_im_le_of_isStripSolution {T₀ T₁ : Set AngleTorus}
    {F : ℝ × ℝ → ∀ x : AngleTorus, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x}
    (hF : ∀ z ∈ Pinch.openStrip, ∀ (x : AngleTorus) (u : ℂ), u ≠ 0 →
      0 < u.re * Complex.im (F z x u) - u.im * Complex.re (F z x u)) {v : ℝ × ℝ → AngleTorus}
    (hv : IsStripSolution T₀ T₁ F univ v) (hA : dirichletIntegral (torusEmbedding ∘ v) univ ≠ ⊤)
    {L : C(closedBall (0 : ℂ) 1, ℂ)}
    (hL : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), AngleTorus.proj (stripForm L z) = v z) {a : ℝ}
    (hedge : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → |(L z).im| ≤ a)
    (ζ : closedBall (0 : ℂ) 1) : |(L ζ).im| ≤ a := by
  have hVc : ContinuousOn (stripForm L) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    StripDisc.continuousOn_stripForm L
  have hVs := contDiffOn_infty.1 (contDiffOn_torus_lift hv hVc hL) 2
  have hjac := fun z hz => jacobian_torus_lift hv hVc hL hF (z := z) hz
  have hfin := lintegral_torus_lift_ne_top hv hVc hL hA
  obtain ⟨M, hM⟩ := (isCompact_range L.continuous).exists_bound_of_continuousOn continuousOn_id
  have hVM : ∀ z, ‖stripForm L z‖ ≤ M := fun z => by
    rw [StripDisc.stripForm_eq, diskExtension]
    split_ifs
    exacts [hM _ (mem_range_self _), hM _ (mem_range_self _)]
  have hVe : ∀ s t : ℝ, s = 0 ∨ s = 1 → |(stripForm L (s, t)).im| ≤ a := fun s t hs => by
    have h1 : ‖stripMap (Complex.equivRealProdCLM.symm (s, t))‖ = 1 := by
      rcases hs with rfl | rfl
      exacts [norm_stripMap_of_re_eq_zero (by simp), norm_stripMap_of_re_eq_one (by simp)]
    rw [StripDisc.stripForm_eq, diskExtension, dif_pos (mem_closedBall_zero_iff.2 h1.le)]
    exact hedge _ h1
  have hup := im_le_of_jacobian hVs (fun z _ => hVM z) hfin hjac fun t =>
    ⟨(le_abs_self _).trans (hVe 0 t (.inl rfl)), (le_abs_self _).trans (hVe 1 t (.inr rfl))⟩
  have hneg : ∀ z, Pinch.jacobian (-stripForm L) z = Pinch.jacobian (stripForm L) z ∧
      Pinch.sqLength (-stripForm L) z = Pinch.sqLength (stripForm L) z := fun z => by
    simp [Pinch.jacobian, Pinch.sqLength, Pinch.partialS, Pinch.partialT, fderiv_neg]
  have hdown := im_le_of_jacobian (V := -stripForm L) hVs.neg
    (fun z _ => (norm_neg _).trans_le (hVM z))
    (by simpa only [(hneg _).2] using hfin)
    (fun z hz => by rw [fderiv_neg, neg_eq_zero, (hneg z).1]; exact hjac z hz)
    fun t => ⟨(neg_le_abs _).trans (hVe 0 t (.inl rfl)), (neg_le_abs _).trans (hVe 1 t (.inr rfl))⟩
  rcases eq_or_exists_stripForm_eq (u := L) (T₀ := univ) (T₁ := univ)
    (a := L StripPath.bottomPoint) (b := L StripPath.topPoint)
    ⟨fun z hz => congrArg L (Subtype.ext hz), fun z hz => congrArg L (Subtype.ext hz),
      fun _ _ _ => mem_univ _, fun _ _ _ => mem_univ _⟩ ζ with h | h | ⟨z, hz, h⟩
  · exact h ▸ hedge _ (by rw [show ((StripPath.bottomPoint : closedBall (0 : ℂ) 1) : ℂ) =
      -Complex.I from rfl, norm_neg, Complex.norm_I])
  · exact h ▸ hedge _ Complex.norm_I
  · rw [← h]
    exact abs_le.2 ⟨neg_le.1 (hdown z hz), hup z hz⟩

/-- **Thin strips are holomorphic discs** near the lower circle, if the structure is the complex
structure there. -/
theorem exists_disc_of_thin_strip {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} (hP : IsTorusStructure P)
    (hI : ∀ z : ℂ, |z.im| ≤ h → ∀ u : ℂ, P (AngleTorus.proj z) u = (Complex.I * u : ℂ))
    {v : ℝ × ℝ → AngleTorus}
    (hv : IsStripSolution (range (thinTriple h 1)) (range (thinTriple h 0)) (fun _ => P) univ v)
    (hA : dirichletIntegral (torusEmbedding ∘ v) univ ≠ ⊤) {x y : AngleTorus}
    (hx : x ∈ range (thinTriple h 1) ∩ range (thinTriple h 0))
    (hy : y ∈ range (thinTriple h 1) ∩ range (thinTriple h 0))
    (hbot : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
      dist (torusEmbedding (v z)) (torusEmbedding x) < ε)
    (htop : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
      dist (torusEmbedding (v z)) (torusEmbedding y) < ε) :
    ∃ u : C(closedBall (0 : ℂ) 1, AngleTorus),
      IsWhitneyDisk (range (thinTriple h 0)) (range (thinTriple h 1)) x y u ∧
      (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension u) z) ∧
      (∀ z, ∃ w : ℂ, |w.im| ≤ h ∧ AngleTorus.proj w = u z) ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm u z = v z := by
  obtain ⟨u, hu, huv⟩ := exists_whitneyDisk_of_strip
    isStripTarget_torus.isClosedEmbedding.isInducing hx.symm hy.symm
    (hv.contMDiffOn.continuousOn.mono fun z hz => ⟨mem_univ z, hz⟩)
    (fun t => hv.edge_zero t (mem_univ _)) (fun t => hv.edge_one t (mem_univ _)) hbot htop
  obtain ⟨L, hL, hLe⟩ :=
    exists_bigon_lift (by rwa [abs_of_nonneg h0]) (i := 0) (j := 1) (by decide) hu
  have him : ∀ z, |(L z).im| ≤ h := by
    refine abs_im_le_of_isStripSolution (fun z _ y u hu => ?_) hv hA (fun z hz => ?_) fun z hz => ?_
    · have h1 := hP.pos y u hu
      rw [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h1
      linarith
    · rw [← huv z hz, StripDisc.stripForm_eq, StripDisc.stripForm_eq]
      exact (TorusDisk.diskExtension_eq_proj hL _).symm
    · rcases le_total 0 (z : ℂ).re with hre | hre
      · rw [show (L z).im = 0 from hLe.2.2.1 z hz hre, abs_zero]
        exact h0
      · rw [show (L z).im = h * thinHeight (L z).re from hLe.2.2.2 z hz hre, abs_mul,
          abs_of_nonneg h0]
        exact mul_le_of_le_one_right h0 (abs_thinHeight_le_one _)
  have hub : ∀ z, ∃ w : ℂ, |w.im| ≤ h ∧ AngleTorus.proj w = u z := fun z => ⟨L z, him z, hL z⟩
  have hhol : IsHolomorphicDisk 𝓘(ℝ, ℂ) (fun _ (p : AngleTorus) => (Complex.I •
      ContinuousLinearMap.id ℝ ℂ : TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p)) u := by
    refine isHolomorphicDisk_of_strip (fun s _ q (w : ℂ) => ?_) huv
      (hv.contMDiffOn.mono fun z hz => ⟨mem_univ z, Ioo_subset_Icc_self hz.1, hz.2⟩) fun z hz => ?_
    · show Complex.I * (Complex.I * w) = -w
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    · obtain ⟨w, hw, hwv⟩ : ∃ w : ℂ, |w.im| ≤ h ∧ AngleTorus.proj w = v z := by
        rw [← huv z ⟨Ioo_subset_Icc_self hz.1, hz.2⟩, StripDisc.stripForm_eq, diskExtension]
        split_ifs
        exacts [hub _, hub _]
      refine Eq.trans (congrArg _ ?_) (hv.equation z ⟨mem_univ z, hz⟩)
      rw [← hwv]
      exact (hI w hw _).symm
  have hd := (TorusDisk.isHolomorphicDisk_iff (fun _ _ _ => rfl) hL).1 hhol
  exact ⟨u, hu, fun z hz => mdifferentiableAt_proj_comp (Ψ := diskExtension L)
    (fun z => by rw [diskExtension, dif_pos z.2]; exact (hL z).symm) hz
      (hd.differentiableAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt, hub, huv⟩

end FurtherProofs.FloerNaturality
