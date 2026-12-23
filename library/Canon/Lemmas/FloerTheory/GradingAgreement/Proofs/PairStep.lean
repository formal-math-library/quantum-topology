/-
The step along a dual pair on a pointed surface.
-/
import Canon.Lemmas.FloerTheory.CorrectionTerm.Proofs.TowerBottoms
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.DualStep
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.RealisationHomology
import Canon.Lemmas.FloerTheory.GradingAgreement.Realised
import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.GenericSurface
import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.Relocation
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.SURG.FarTransport

/-!
# The step on a pointed surface

Let the systems `b` and `c` be dual and have no common point with a third system `a`.  A defect
that is zero at one realisation of `(a, b)` is zero at every realisation of `(a, c)` of the same
orientation sign: the two diagrams are read on one complex structure generic for the crossings of
both, with the systems numbered as the dual pair.

## Main results

* `FloerTheory.GradingAgreement.isTransversePair_diffeomorph_comp`: transversality of moved systems.
* `FloerTheory.GradingAgreement.IsDualPair.diffeomorph_comp`: duality of moved systems.
* `FloerTheory.GradingAgreement.vanishesAt_of_dualPair`: the step.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Function HeegaardFloer FloerAnalysis Manifold3 FloerTheory.GradingDefect

noncomputable section

namespace FloerTheory.GradingAgreement

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] {d : ℕ}

/-- A diffeomorphism of either orientation sign carries transverse systems to transverse
systems. -/
theorem isTransversePair_diffeomorph_comp (F : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
    {a b : Fin d → Circle → S} (ha : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hb : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i)) (h : IsTransversePair a b) :
    IsTransversePair (fun i => F ∘ a i) (fun i => F ∘ b i) := fun i j s t hst => by
  have hst' : a i s = b j t := F.injective hst
  have h0 := h i j s t hst'
  have key : ∀ (L : ℂ →L[ℝ] ℂ) (v w : ℂ), Injective L →
      (SignType.sign (conj v * w).im : ℤ) ≠ 0 →
        (SignType.sign (conj (L v) * L w).im : ℤ) ≠ 0 := fun L v w hL hvw => by
    have hdet : L.det ≠ 0 := fun h0 =>
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne' (LinearMap.ker_eq_bot.2 hL)
    have hs : ∀ x : ℝ, (SignType.sign x : ℤ) = 0 ↔ x = 0 := fun x => by
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · simp [sign_neg hx, hx.ne]
      · simp
      · simp [sign_pos hx, hx.ne']
    rw [MOV.im_conj_mul_apply, ne_eq, hs, mul_eq_zero]
    exact not_or_intro hdet fun h1 => hvw ((hs _).2 h1)
  unfold crossingSign at h0 ⊢
  rw [MOV.velocity_comp (ha i) F.contMDiff, MOV.velocity_comp (hb j) F.contMDiff, hst']
  refine key _ _ _ ?_ h0
  rw [← F.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (F.mfderivToContinuousLinearEquiv (by simp) (b j t)).injective

/-- A diffeomorphism of either orientation sign carries dual systems to dual systems. -/
theorem IsDualPair.diffeomorph_comp {b c : Fin d → Circle → S} (h : IsDualPair b c)
    (hb : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i)) (hc : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (F : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T) : IsDualPair (fun i => F ∘ b i) (fun i => F ∘ c i) where
  disjoint i j hij := by
    simp only [range_comp]
    exact disjoint_image_of_injective F.injective (h.disjoint i j hij)
  meet_once i := (h.meet_once i).elim fun p hp => ⟨F p, by
    rw [range_comp, range_comp, ← image_inter (f := ⇑F) F.injective, hp, image_singleton]⟩
  transverse := isTransversePair_diffeomorph_comp F hb hc h.transverse

variable {f : DegreeFamily} {g : ℕ} {a b c : Fin g → Circle → S} {z : S} {ε : ℝ}

/-- **The step along a dual pair.**  A defect that vanishes at one realisation of `(a, b)` vanishes
at all realisations of `(a, c)` of the same sign, when `b` and `c` are dual in some numbering and
the three systems have no common point. -/
theorem vanishesAt_of_dualPair [RiemannSurface S] (hf : IsDefect f) (hg : 2 ≤ g)
    (hab : IsAdmissiblePair a b z) (hac : IsAdmissiblePair a c z) {σ : Equiv.Perm (Fin g)}
    (hdual : IsDualPair b fun i => c (σ i))
    (htriple : circleSet a ∩ circleSet b ∩ circleSet c = ∅)
    (h : VanishesSomewhere f a b z ε) : VanishesAt f a c z ε := by
  intro Y' _ _ _ _ _ o' hY' D' hD' t' y' hy'
  obtain ⟨Y, _, _, _, _, _, o, D, hY, ⟨hgen, u, hu, hul, huu, huz⟩, hzero⟩ := h
  obtain ⟨hgen', u', hu', hul', huu', huz'⟩ := hD'
  subst hgen
  -- the map between the two surfaces keeps the orientation
  set w := u.symm.trans u' with hwdef
  have hwu : ⇑w ∘ u = u' := funext fun x => by simp [hwdef]
  have hw : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) w p : ℂ →L[ℝ] ℂ).det := fun p => by
    obtain ⟨x, rfl⟩ := u.surjective p
    have h1 := hu' x
    rw [← hwu, FloerAnalysis.det_mfderiv_comp (w.mdifferentiable (by simp) _)
      (u.mdifferentiable (by simp) x), mul_left_comm] at h1
    exact pos_of_mul_pos_left h1 (hu x).le
  -- a complex structure generic for the crossings of both
  obtain ⟨hA, hB, hAB⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨hA', hB', hAB'⟩ := DiagramClasses.isCurveFamily_and_crosses D'.isDiagram
    (a := D'.lower) (b := D'.upper) fun _ _ => ⟨rfl, rfl⟩
  set P : Set D.Surface := ((⋃ i, range (D.lower i)) ∩ ⋃ j, range (D.upper j)) ∪
    w ⁻¹' ((⋃ i, range (D'.lower i)) ∩ ⋃ j, range (D'.upper j)) with hP
  obtain ⟨T₁, tT, cT, rT, nT, φ, hφ, hsphere⟩ := exists_diffeomorph_generic D (P := P)
    ((finite_curves_inter hA hB hAB).union
      ((finite_curves_inter hA' hB' hAB').preimage w.injective.injOn))
  set F : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T₁ := u.trans φ with hFdef
  have hsm : ∀ {γ : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ →
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (φ ∘ u ∘ γ) := fun hγ =>
    isSmoothEmbedding_comp_surfaceDiffeomorph φ (isSmoothEmbedding_comp_surfaceDiffeomorph u hγ)
  have hdis : Pairwise (Disjoint on (range ∘ fun i => u ∘ a i)) := fun i j hij => by
    simp only [onFun, comp_apply, range_comp]
    exact disjoint_image_of_injective u.injective (hab.lower.2.1 hij)
  have hmem : ∀ {U : Type} {γ : Fin D.genus → Circle → U} {δ : Fin (D.genus + 1 - 1) → Circle → U}
      (_ : range (fun i => range (γ i)) = range (range ∘ δ)) (i : Fin D.genus),
      range (γ i) ⊆ ⋃ j, range (δ j) := fun {U γ δ} hr i => by
    obtain ⟨j, hj⟩ := hr.subset ⟨i, rfl⟩
    exact hj.symm.subset.trans (subset_iUnion (fun j => range (δ j)) j)
  have h₁ : IsRelocation (g := D.genus) D φ.symm (fun i => φ ∘ u ∘ a i)
      (fun i => φ ∘ u ∘ b i) (φ (u z)) :=
    { genus_eq := rfl
      det_pos := BP.det_mfderiv_symm_pos φ hφ
      lower_isSmoothEmbedding := fun i => hsm (hab.lower.1 i)
      upper_isSmoothEmbedding := fun i => hsm (hab.upper.1 i)
      lower_range := by simpa [comp_def] using hul
      upper_range := by simpa [comp_def] using huu
      basepoint_eq := by simp [huz]
      sphere_eq_const := hsphere (fun i => u ∘ a i) (fun i => u ∘ b i) hdis fun i j x hx =>
        Or.inl ⟨hmem hul i hx.1, hmem huu j hx.2⟩ }
  have hσu : range (fun i => range (u' ∘ c (σ i))) = range (range ∘ D'.upper) :=
    (σ.surjective.range_comp fun i => range (u' ∘ c i)).trans huu'
  have hmem' : ∀ {γ : Fin D.genus → Circle → S} {δ : Fin (D'.genus + 1 - 1) → Circle → D'.Surface}
      (_ : range (fun i => range (u' ∘ γ i)) = range (range ∘ δ)) (i : Fin D.genus) (x : D.Surface),
      x ∈ range (u ∘ γ i) → w x ∈ ⋃ j, range (δ j) := fun {γ δ} hr i x hx => by
    obtain ⟨j, hj⟩ := hr.subset ⟨i, rfl⟩
    obtain ⟨s, rfl⟩ := hx
    refine mem_iUnion.2 ⟨j, hj.symm.subset ⟨s, ?_⟩⟩
    simp [hwdef]
  have h₂ : IsRelocation (g := D.genus) D' (φ.symm.trans w) (fun i => φ ∘ u ∘ a i)
      (fun i => φ ∘ u ∘ c (σ i)) (φ (u z)) :=
    { genus_eq := hgen'
      det_pos := fun x => BP.det_mfderiv_comp_pos (f := φ.symm) (g := w)
        (φ.symm.mdifferentiable (by simp) x) (w.mdifferentiable (by simp) _)
        (BP.det_mfderiv_symm_pos φ hφ x) (hw _)
      lower_isSmoothEmbedding := fun i => hsm (hab.lower.1 i)
      upper_isSmoothEmbedding := fun i => hsm (hac.upper.1 _)
      lower_range := by simpa [comp_def, hwdef] using hul'
      upper_range := by simpa [comp_def, hwdef] using hσu
      basepoint_eq := by simp [hwdef, huz']
      sphere_eq_const := hsphere (fun i => u ∘ a i) (fun i => u ∘ c (σ i)) hdis fun i j x hx =>
        Or.inr ⟨hmem' hul' i x hx.1, hmem' hσu j x hx.2⟩ }
  have h0 : ∀ t, ∀ x ∈ h₁.diagram.spinGenerators t, f h₁.diagram x = 0 := fun t =>
    hf.transport (Diffeomorph.refl (𝓡 3) Y ∞) t t D h₁.diagram hY hY
      o.preserves_diffeomorph_refl (CorrectionTerm.isCarriedBy_refl t) (by omega)
      (show 0 < D.genus by omega) (hzero t)
  refine hf.transport (Diffeomorph.refl (𝓡 3) Y' ∞) t' t' h₂.diagram D' hY' hY'
    o'.preserves_diffeomorph_refl (CorrectionTerm.isCarriedBy_refl t')
        (show 0 < D.genus by omega) (by omega)
    ?_ y' hy'
  obtain ⟨-, hA₁, hB₁, hAB₁⟩ := isAttachingFamily_diagram h₁.diagram
  obtain ⟨-, hA₂, hC₂, hAC₂⟩ := isAttachingFamily_diagram h₂.diagram
  refine eq_zero_of_dualPair hf hY hY' (D := h₁.diagram) (D' := h₂.diagram) hg rfl
    (e := Diffeomorph.refl 𝓘(ℝ, ℂ) T₁ ∞) ⟨fun x => ?_, rfl, rfl⟩ mdifferentiable_id
    (hdual.diffeomorph_comp (fun i => (hab.upper.1 i).contMDiff)
      (fun i => (hac.upper.1 _).contMDiff) F) hAC₂ ?_
    ((isRationalHomologySphere_iff_det_ne_zero h₁.diagram rfl (Homeomorph.refl T₁) hA₁ hB₁ hAB₁
      (fun i => rfl) fun i => rfl).1 hY)
    ((isRationalHomologySphere_iff_det_ne_zero h₂.diagram rfl (Homeomorph.refl T₁) hA₂ hC₂ hAC₂
      (fun i => rfl) fun i => rfl).1 hY') h0 t'
  · simp [mfderiv_id, ContinuousLinearMap.det]
  · show circleSet (fun i => F ∘ a i) ∩ circleSet (fun i => F ∘ b i) ∩
      circleSet (fun i => F ∘ c (σ i)) = ∅
    rw [HS.circleSet_diffeomorph_comp, HS.circleSet_diffeomorph_comp,
      HS.circleSet_diffeomorph_comp, ← image_inter (f := ⇑F) F.injective,
      ← image_inter (f := ⇑F) F.injective,
      show circleSet (fun i => c (σ i)) = circleSet c from
        σ.surjective.iUnion_comp fun i => range (c i), htriple, image_empty]

end FloerTheory.GradingAgreement

end
