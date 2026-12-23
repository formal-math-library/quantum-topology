/-
The page off the bands of a basis of arcs as a smooth disc.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.PageStretch
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.ConformalChart
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.PageType
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.Proofs.DiscCut
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables

/-!
# The page off the bands of a basis of arcs is a smooth disc

The page off open bands about the arcs of a basis is a closed disc.  The double of the page is a
Riemann surface, so the disc has a parameter that is conformal inside.  Its centre is any point of
the page off the binding and the closed bands.

## Main results

* `FurtherProofs.ContactClass.exists_pageDisc`: the smooth disc.
-/

open Set Function Metric Topology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- **The page off the bands is a smooth disc** with a given centre. -/
theorem exists_pageDisc (o : Manifold.Orientation (𝓡 3) M) (hn : 0 < n)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {d : ℕ}
    {F : Fin d → ℝ × ℝ → M} {δ : ℝ} {Q : ℂ → M} {a : Fin d × Bool → ℝ → ℂ}
    (hF : IsStripSystem π T δ F)
    (hQ : IsPageCut (⋃ i, range (L i)) π Q a fun i σ => F i ((σ + 1) / 2, 0)) {η : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) 1) {w : M} (hw : π w = -1)
    (hwF : w ∉ (⋃ i, range (L i)) ∪ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-η) η)) :
    ∃ G : ℂ → M, ContinuousOn G (closedBall 0 1) ∧ InjOn G (closedBall 0 1) ∧
      G '' closedBall 0 1 = ((⋃ i, range (L i)) ∪ {q | π q = -1}) \
        ⋃ i, F i '' (Icc 0 1 ×ˢ Ioo (-η) η) ∧
      G '' ball 0 1 = ((⋃ i, range (L i)) ∪ {q | π q = -1}) \
        ((⋃ i, range (L i)) ∪ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-η) η)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ G z ∧
        Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) G z)) ∧ G 0 = w := by
  set B := ⋃ i, range (L i) with hB
  -- the double of the page as a Riemann surface
  obtain ⟨H, -, -, hH, -⟩ := exists_pageTurn hsm hπ
  obtain ⟨g, hd, hg⟩ := exists_isOfType_of_isPageCut o hn hsm hπ hF hQ
  obtain ⟨X, _, _, _, _, _, ι, -, ⟨oX⟩, hι, hιs, hιi, hιr, -⟩ := exists_doubleSurface o hsm hπ
  obtain ⟨-, hX⟩ := isOfType_double o hn hsm hπ hH hg hd oX hι hιr
  obtain ⟨S, _, _, _, _, _, _, _, -, Φ, -⟩ :=
    FloerAnalysis.Diag.exists_generic_complexStructure hX oX (P := ∅) finite_empty
  have hθ : IsEmbedding (ι ∘ Φ) := hι.comp Φ.toHomeomorph.isEmbedding
  have hθr : range (ι ∘ Φ) = {q | q ∈ B ∨ π q = 1 ∨ π q = -1} := by
    rw [← hιr]
    exact Φ.surjective.range_comp ι
  -- the disc in the page, lifted to the double
  have hK : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F i p ∈ B ∪ {q | π q = -1} :=
    fun i p hp => by
      by_cases h : p.1 = 0 ∨ p.1 = 1
      · exact Or.inl ((strip_mem_binding_iff hF i hp).2 h)
      · push Not at h
        exact Or.inr (hF.mem_page i p ⟨⟨hp.1.1.lt_of_ne' h.1, hp.1.2.lt_of_ne h.2⟩, hp.2⟩).1
  obtain ⟨D, hDc, hDi, hDK, hDb⟩ := FarFloer.LensSpace.exists_stretchedDisc hQ hF.continuousOn
    (fun hp hq => hF.eq_of_apply_eq hp hq) hK (fun i p hp => by
      obtain ⟨O, hO, hOF⟩ := exists_isOpen_strip_of_isStripSystem o hsm hπ hF i
      exact ⟨O, hO, (hOF.ge (mem_image_of_mem _ hp)).1, hOF.le⟩)
    (fun i p hp => strip_mem_binding_iff hF i hp) hη
  have hDθ : ∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ range (ι ∘ Φ) := fun z hz => by
    rw [hθr]
    exact (hDK.le (mem_image_of_mem D hz)).1.imp_right Or.inr
  let e : ℂ → S := fun z => invFun (ι ∘ Φ) (D z)
  have hθe : ∀ z ∈ closedBall (0 : ℂ) 1, (ι ∘ Φ) (e z) = D z := fun z hz => invFun_eq (hDθ z hz)
  have hec : ContinuousOn e (closedBall 0 1) := hθ.continuousOn_iff.2 (hDc.congr hθe)
  have hei : InjOn e (closedBall 0 1) := fun z hz z' hz' h =>
    hDi hz hz' (by rw [← hθe z hz, ← hθe z' hz', h])
  have hθi : ∀ A ⊆ closedBall (0 : ℂ) 1, (ι ∘ Φ) '' (e '' A) = D '' A := fun A hA => by
    rw [← image_comp]
    exact image_congr fun z hz => hθe z (hA hz)
  -- the conformal parameter
  obtain ⟨ho, hne⟩ := FloerAnalysis.isOpen_image_ball_and_ne_univ hec hei
  obtain ⟨C, hCK, hCb, -⟩ := FloerAnalysis.exists_discChart hec hei ho hne
  obtain ⟨b, hb, hbw⟩ : w ∈ (fun z => (ι ∘ Φ) (C.param z)) '' ball 0 1 := by
    rw [← image_image (ι ∘ Φ) C.param, hCb.image_eq, hθi _ ball_subset_closedBall, hDb]
    exact ⟨Or.inr hw, hwF⟩
  obtain ⟨φ, hφ, hφb, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓘(ℝ, ℂ)) (isOpen_ball (x := (0 : ℂ)) (ε := 1)) (convex_ball 0 1).isPreconnected
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (mem_ball_self one_pos) hb
  have hφi : ∀ z, φ z ∈ ball (0 : ℂ) 1 ↔ z ∈ ball (0 : ℂ) 1 := fun z => by
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · refine iff_of_true (not_not.1 fun h => ?_) hz
      have h1 : φ z = z := φ.injective (hφb _ h)
      exact h (h1.symm ▸ hz)
    · rw [show φ z = z from hφb z hz]
  have hφb' : φ '' ball 0 1 = ball 0 1 := by
    conv_lhs => rw [← show φ ⁻¹' ball 0 1 = ball 0 1 from ext hφi]
    exact image_preimage_eq _ φ.surjective
  have hφK : φ '' closedBall 0 1 = closedBall 0 1 := by
    rw [← ball_union_sphere, image_union, hφb']
    refine congrArg _ ((image_congr fun z hz => hφb z fun h => ?_).trans (image_id _))
    exact (mem_ball.1 h).ne hz
  have himg : ∀ A ⊆ closedBall (0 : ℂ) 1, φ '' A = A → C.param '' A = e '' A →
      (fun z => (ι ∘ Φ) (C.param (φ z))) '' A = D '' A := fun A hA h1 h2 => by
    rw [← hθi A hA, ← h2, image_image]
    conv_rhs => rw [← h1, image_image]
  refine ⟨fun z => (ι ∘ Φ) (C.param (φ z)),
    (hθ.continuous.comp (C.continuous_param.comp φ.contMDiff.continuous)).continuousOn,
    fun z hz z' hz' h => φ.injective (hCK.injOn (hφK.le (mem_image_of_mem φ hz))
      (hφK.le (mem_image_of_mem φ hz')) (hθ.injective h)),
    (himg _ Subset.rfl hφK hCK.image_eq).trans hDK,
    (himg _ ball_subset_closedBall hφb' hCb.image_eq).trans hDb, fun z hz => ?_, ?_⟩
  · have hz' : φ z ∈ ball (0 : ℂ) 1 := (hφi z).2 hz
    have hp := (StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn isOpen_ball
      C.mdifferentiableOn_param).contMDiffAt (isOpen_ball.mem_nhds hz')
    have hc := (StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn C.isOpen_image
      C.mdifferentiableOn_coord).contMDiffAt (C.isOpen_image.mem_nhds (mem_image_of_mem _ hz'))
    let f : ℂ → X := fun z => Φ (C.param (φ z))
    have hf : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ f z :=
      Φ.contMDiff.contMDiffAt.comp z (hp.comp z φ.contMDiff.contMDiffAt)
    have hfz : Φ.symm (f z) = C.param (φ z) := Φ.symm_apply_apply _
    have hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (fun x => φ.symm (C.coord (Φ.symm x))) (f z) :=
      (φ.symm.contMDiff.contMDiffAt.comp (f z) (ContMDiffAt.comp (f z) (hfz ▸ hc)
        Φ.symm.contMDiff.contMDiffAt)).mdifferentiableAt (by simp)
    have hfi := Manifold.bijective_mfderiv_of_leftInverse (hf.mdifferentiableAt (by simp)) hg
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hz) fun y hy => by
        show φ.symm (C.coord (Φ.symm (Φ (C.param (φ y))))) = y
        rw [Φ.symm_apply_apply, C.coord_param _ (ball_subset_closedBall ((hφi y).2 hy)),
          φ.symm_apply_apply]) (by simp)
    refine ⟨hιs.contMDiffAt.comp z hf, ?_⟩
    rw [show mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun z => (ι ∘ Φ) (C.param (φ z))) z = _ from
      mfderiv_comp z (hιs.mdifferentiable (by simp) _) (hf.mdifferentiableAt (by simp))]
    exact (hιi _).comp hfi.1
  · show (ι ∘ Φ) (C.param (φ 0)) = w
    rw [hφ]
    exact hbw

end FurtherProofs.ContactClass
