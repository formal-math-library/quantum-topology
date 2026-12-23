/-
A framing which is moved where its Heegaard diagram is not.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseFanSide
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseScalar
import Canon.Lemmas.FurtherProofs.KuperbergFramed.MetricPath
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalWinding

/-!
# Framings moved off the diagram

A framing which is presented by a Heegaard diagram may be moved on a closed set off the circles and
off the ball around the singular point of the combing, as long as the combing gets no zeros there.
The diagram presents the new framing with the same numbers.

## Main results

* `FurtherProofs.KuperbergFramed.isZeroChart_frameMul`: the index of a zero of the combing stays.
* `FurtherProofs.KuperbergFramed.IsLooseElement.frameMul_of_path`: the diagram keeps its scalar.
-/

open CategoryTheory MonoidalCategory Set Filter Kuperberg Manifold Manifold3.KKT Metric
open scoped Manifold ContDiff Topology

universe v u

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {g : ℕ}
  {α β γ : Fin g → Circle → M} {χ : VecThree → M} {σ δ : ℝ}

/-- The coordinates of a vector in a changed frame. -/
theorem frameMul_symm_apply {m : M → EndThree} {p : M} (hm : 0 < (m p).det)
    (w : TangentSpace (𝓡 3) p) :
    (frameMul F m p).symm w = Ring.inverse (m p) ((F p).symm w) := by
  rw [LinearEquiv.symm_apply_eq, frameMul_apply F m (bijective_of_det_pos hm)]
  have e : m p (Ring.inverse (m p) ((F p).symm w)) = (F p).symm w :=
    congrArg (fun T : EndThree => T ((F p).symm w))
      (Ring.mul_inverse_cancel (m p) (isUnit_of_det_pos hm))
  rw [e, LinearEquiv.apply_symm_apply]

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The index of a zero of the combing** stays as long as no other zeros come into its disc. -/
theorem isZeroChart_frameMul {w : ℤ} (hχ : IsZeroChart o F h χ w) (hF : IsFraming o F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {m : unitInterval × M → EndThree} (hm : Continuous m)
    (hdet : ∀ q, 0 < (m q).det) (h0 : ∀ p, m (0, p) = 1)
    (hz : ∀ t, ∀ v ∈ unitDisc, IsCombingZero (frameMul F fun p => m (t, p)) h (χ v) → v = 0) :
    IsZeroChart o (frameMul F fun p => m (1, p)) h χ w := by
  obtain ⟨hS, -, a, ha, hper, hang⟩ := hχ
  have hmt : ∀ t, IsFraming o (frameMul F fun p => m (t, p)) := fun t =>
    isFraming_frameMul hF (hm.comp (Continuous.prodMk_right t)) fun p => hdet (t, p)
  have hpt : ∀ s : ℝ, planePoint (Circle.exp s) = !₂[Real.cos s, Real.sin s, 0] := fun s => by
    rw [planePoint_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  let H : unitInterval → ℂ → ℂ := fun t z =>
    ⟨frameColumn (frameMul F fun p => m (t, p)) χ 0 (planePoint z) 0,
      frameColumn (frameMul F fun p => m (t, p)) χ 1 (planePoint z) 0⟩
  have hc (k : Fin 3) : Continuous fun q : unitInterval × ℂ =>
      frameColumn (frameMul F fun p => m (q.1, p)) χ k (planePoint q.2) 0 := by
    have h1 : Continuous fun q : unitInterval × ℂ =>
        Ring.inverse (m (q.1, χ (planePoint q.2))) (frameColumn F χ k (planePoint q.2)) :=
      ((continuous_ringInverse hm hdet).comp (continuous_fst.prodMk (hS.1.continuous.comp
        (planePoint.continuous.comp continuous_snd)))).clm_apply
        ((continuous_frameColumn hF hS.1 k).comp (planePoint.continuous.comp continuous_snd))
    refine ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp h1).congr fun q => ?_
    exact congrArg (fun u : VecThree => u 0)
      (frameMul_symm_apply (m := fun p => m (q.1, p)) (hdet _) _).symm
  have hne : ∀ t, ∀ z ∈ sphere (0 : ℂ) 1, H t z ≠ 0 := fun t z hz' h1 => by
    have h2 := hz t (planePoint z) ⟨planePoint_apply_two z, by
      rw [norm_planePoint, mem_sphere_zero_iff_norm.1 hz']⟩ (isCombingZero_of_frameColumn_eq_zero
        (hmt t) hh hS (planePoint_apply_two z) (congrArg Complex.re h1) (congrArg Complex.im h1))
    rw [← norm_eq_zero, norm_planePoint, mem_sphere_zero_iff_norm.1 hz'] at h2
    exact one_ne_zero h2
  have hw : HasWinding (H 0) w := .of_isAngle ha hper fun s => by
    have e : frameMul F (fun p => m (0, p)) = F := funext fun p => frameMul_eq_self (h0 p)
    simp only [H, e, hpt]
    exact hang s
  obtain ⟨a', ha', hper', hang'⟩ := (hw.homotopy (continuous_complex_mk (hc 0) (hc 1)).continuousOn
    hne).exists_isAngle (hne 1)
  refine ⟨hS, hz 1, a', ha', hper', fun s => ?_⟩
  have := hang' s
  simp only [H, hpt] at this
  exact this

/-- **A framing moved off the zeros of one side** is joined to the old one. -/
theorem isSideHomotopic_frameMul (hF : IsFraming o F) (hδ : 0 < δ) (hp : IsSidePinned h σ γ χ δ F)
    (hγ : ∀ j, Continuous (γ j)) {m : unitInterval × M → EndThree} (hm : Continuous m)
    (hdet : ∀ q, 0 < (m q).det) (h0 : ∀ p, m (0, p) = 1) {S : Set M} (hS : IsClosed S)
    (hout : ∀ t, ∀ p ∉ S, m (t, p) = 1)
    (hzero : ∀ t, ∀ p ∈ S, h p = 0 → ¬ IsCombingZero (frameMul F fun p => m (t, p)) h p)
    (hoff : ∀ p ∈ sideZeros γ χ σ, p ∉ S) :
    IsSideHomotopic o h σ γ χ (frameMul F fun p => m (1, p)) F := by
  obtain ⟨δ', hδ', hnear⟩ := exists_pos_forall_mem_of_sideZeros hS.isOpen_compl hoff hγ
  have hK : ∀ t, ∀ p ∉ S, frameMul F (fun p => m (t, p)) p = F p := fun t p hp' =>
    frameMul_eq_self (hout t p hp')
  refine ⟨min δ δ', lt_min hδ hδ', fun t => frameMul F fun p => m (unitInterval.symm t, p),
    continuous_frameMul_family (k := fun t p => m (unitInterval.symm t, p)) hF
      (hm.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
      fun t p => hdet _, by simp only [unitInterval.symm_zero], ?_, fun t => ⟨isFraming_frameMul hF
        (hm.comp (Continuous.prodMk_right _)) fun p => hdet _, hp.congr hδ'
        (fun j τ hτ => ⟨rfl, hK _ _ (hnear j τ hτ)⟩)
        (fun v hv => hK _ _ (hoff _ (.inr (mem_image_of_mem _ hv)))) fun p h1 h2 h3 => ?_⟩⟩
  · simp only [unitInterval.symm_one]
    exact funext fun p => frameMul_eq_self (h0 p)
  · have h4 : p ∉ S := fun h4 => hzero _ p h4 h1 h2
    simp only [IsCombingZero, frameGradient, hK _ p h4] at h2 h3
    exact hp.mem p h1 h2 h3

omit [IsManifold (𝓡 3) ∞ M] in
/-- The rotation and the twist along a circle depend on the framing at its points only. -/
theorem isCircleRotation_congr_frame {F' : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {c : Circle → M} {ϑ ψ : ℝ → ℝ} {θ ψ₀ : ℝ} (hr : IsCircleRotation F h c σ ϑ ψ θ ψ₀)
    (hc : ∀ z, F' (c z) = F (c z)) : IsCircleRotation F' h c σ ϑ ψ θ ψ₀ := by
  have hv τ : frameVelocity F' c τ = frameVelocity F c τ := frameVelocity_congr .rfl (hc _)
  have hg z i : frameGradient F' h (c z) i = frameGradient F h (c z) i := by
    rw [frameGradient, frameGradient, hc]
  unfold IsCircleRotation
  simp only [hv, hg]
  exact hr

variable [T2Space M] {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L} {z : End (𝟙_ C)}

/-- **A framing may be moved off the diagram.** On a closed set off the circles and off the ball
around the singular point the framing moves without zeros of the combing there. Then the diagram
presents the new framing, with the same scalar. -/
theorem IsLooseElement.frameMul_of_path (hz : IsLooseElement P o F h α β χ z)
    {m : unitInterval × M → EndThree} (hm : Continuous m) (hdet : ∀ q, 0 < (m q).det)
    (h0 : ∀ p, m (0, p) = 1) {S : Set M} (hS : IsClosed S) (hout : ∀ t, ∀ p ∉ S, m (t, p) = 1)
    (hzero : ∀ t, ∀ p ∈ S, h p = 0 → ¬ IsCombingZero (frameMul F fun p => m (t, p)) h p)
    (hα : ∀ i, Disjoint S (range (α i))) (hβ : ∀ j, Disjoint S (range (β j)))
    (hχ : Disjoint S (χ '' closedBall 0 1)) :
    IsLooseElement P o (frameMul F fun p => m (1, p)) h α β χ z := by
  obtain ⟨⟨h1, h2, h3, h4⟩, θl, ϑl, ψl, θu, ϑu, ψu, hc, hr⟩ := hz
  have hfan {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {γ : Fin g → Circle → M} (hγ : ∀ j, Continuous (γ j))
      (hγS : ∀ j, Disjoint S (range (γ j))) (hf : HasLooseFan o h σ γ χ F) :
      HasLooseFan o h σ γ χ (frameMul F fun p => m (1, p)) := by
    obtain ⟨G, Θ, hFG, hΘ⟩ := hf
    obtain ⟨δ, hδ, hp⟩ : ∃ δ > 0, IsSidePinned h σ γ χ δ F := by
      obtain ⟨δ, hδ, K, -, rfl, -, hK⟩ := hFG
      exact ⟨δ, hδ, (hK 0).2⟩
    refine ⟨G, Θ, (isSideHomotopic_frameMul hc.isFraming hδ hp hγ hm hdet h0 hS hout hzero
      ?_).trans hFG, hΘ⟩
    rintro p (⟨j, rfl⟩ | ⟨v, hv, rfl⟩) hpS
    · exact disjoint_left.1 (hγS j) hpS (mem_range_self 1)
    · exact disjoint_left.1 hχ hpS (mem_image_of_mem _ (mem_closedBall_zero_iff.2
        (norm_le_one_of_mem_startBall hσ hv)))
  have hK : ∀ t, ∀ p ∉ S, frameMul F (fun p => m (t, p)) p = F p := fun t p hp' =>
    frameMul_eq_self (hout t p hp')
  have hbase {c : Circle → M} (hb : ∃ χ, IsBaseChart o F h χ ∧ χ 0 = c 1) :
      ∃ χ, IsBaseChart o (frameMul F fun p => m (1, p)) h χ ∧ χ 0 = c 1 := by
    obtain ⟨ξ, hξ, h5⟩ := hb
    refine ⟨ξ, isZeroChart_frameMul hξ hc.isFraming hc.contMDiff hm hdet h0 fun t v hv h6 => ?_, h5⟩
    have h7 : ξ v ∉ S := fun h7 => hzero t _ h7 (sign_eq_zero_iff.1 (by
      rw [hξ.1.2.2.2, hv.1, sign_zero])) h6
    simp only [IsCombingZero, frameGradient, hK t _ h7] at h6
    exact hξ.2.1 v hv h6
  refine ⟨⟨h1, h2, hfan (.inr rfl) (fun i => (hc.isHeegaardDiagram.lower_isEmbedding i).continuous)
    hα h3, hfan (.inl rfl) (fun j => (hc.isHeegaardDiagram.upper_isEmbedding j).continuous) hβ h4⟩,
    θl, ϑl, ψl, θu, ϑu, ψu, ⟨isFraming_frameMul hc.isFraming (hm.comp (Continuous.prodMk_right 1))
      fun p => hdet _, hc.isHeegaardDiagram, hc.contMDiff, hc.eq_lower, hc.eq_upper, fun p hp => ?_,
      fun i => ?_, fun j => ?_⟩, hr⟩
  · by_contra h5
    push Not at h5
    obtain ⟨i, hi⟩ := hc.regular p hp
    refine hi ((mfderiv_eq_sum_frameGradient (frameMul F fun p => m (1, p)) h p _).trans ?_)
    simp only [h5, mul_zero, Finset.sum_const_zero]
    rfl
  · obtain ⟨ψ₀, h5, h6, h7, h8⟩ := hc.lower i
    exact ⟨ψ₀, h5, isCircleRotation_congr_frame h6 fun w => hK 1 _ fun h9 =>
      disjoint_left.1 (hα i) h9 (mem_range_self w), h7, hbase h8⟩
  · obtain ⟨ψ₀, h5, h6, h7, h8⟩ := hc.upper j
    exact ⟨ψ₀, h5, isCircleRotation_congr_frame h6 fun w => hK 1 _ fun h9 =>
      disjoint_left.1 (hβ j) h9 (mem_range_self w), h7, hbase h8⟩

end FurtherProofs.KuperbergFramed

end
