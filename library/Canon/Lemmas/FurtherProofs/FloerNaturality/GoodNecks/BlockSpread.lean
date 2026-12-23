/-
Functionals that kill an invariant block of the linearised equation near one point kill it near all.
-/
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.BlockEquation

/-!
# Invariant blocks of the linearised equation

Where the path is a product `K₁ × i` in coordinates `E₁ × ℂ`, the linearised equation leaves the
variations in `E₁` invariant.  So a functional that annihilates its range and kills these variations
near one point does so near all points of a neighbourhood.
-/

open MeasureTheory Set Filter Metric Topology HeegaardFloer
open FloerAnalysis FloerAnalysis.GLUB FloerAnalysis.TR
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The product of a family of endomorphisms with multiplication by `i`. -/
def blockPath {G E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] (K₁ : G → E₁ →L[ℝ] E₁)
    (z : G) : E₁ × ℂ →L[ℝ] E₁ × ℂ :=
  (ContinuousLinearMap.inl ℝ E₁ ℂ).comp ((K₁ z).comp (ContinuousLinearMap.fst ℝ E₁ ℂ)) +
    (ContinuousLinearMap.inr ℝ E₁ ℂ).comp ((Scaling.mulI ℂ).comp (ContinuousLinearMap.snd ℝ E₁ ℂ))

/-- The product is smooth where the family is. -/
theorem contDiffAt_blockPath {G E₁ : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {K₁ : G → E₁ →L[ℝ] E₁} {z : G} {n : WithTop ℕ∞}
    (h : ContDiffAt ℝ n K₁ z) : ContDiffAt ℝ n (blockPath K₁) z :=
  (contDiffAt_const.clm_comp (h.clm_comp contDiffAt_const)).add contDiffAt_const

/-- The frame of the block. -/
def blockFrame {d : ℕ} {E₁ X : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (Ψ : (ℝ × ℝ) × X → Fin d → ℂ) (θ : E₁ × ℂ → X) (w : ℝ × ℝ → E₁ × ℂ) (q : ℝ × ℝ) :
    E₁ →L[ℝ] (Fin d → ℂ) :=
  (readingFrame Ψ θ w q).comp (ContinuousLinearMap.inl ℝ E₁ ℂ)

variable {D : PointedDiagram} {A : AnalyticData D} {J : A.PathsOf} {x y : D.Generator}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {E₁ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {θ : E₁ × ℂ → SymmetricProductSpace D.Surface D.d} {w : ℝ × ℝ → E₁ × ℂ}
  {K₁ : ℝ × (E₁ × ℂ) → E₁ →L[ℝ] E₁}
  {O : Set (ℝ × ℝ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
  {ρ R : ℝ} {ξ : StripSections D.d p}

/-- **A functional that annihilates the range of the linearised equation** annihilates the images of
the linearised equations of the test maps with values in the block. -/
theorem IsDiscReading.block_eq_zero (hp : 2 < p) (hp' : p ≠ ⊤) (hu : IsDisc A J x y u)
    (hΦ : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    (hsec : IsSectionOf Φ ρ ξ u) {l : Lp (Fin D.d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}
    (hl : ∀ ξ', l (linearisation Φ J.1 ξ ξ') = 0)
    (h : IsDiscReading J.1 (stripForm u) θ w (blockPath K₁) O)
    (hK₁ : ∀ q ∈ O, ContDiffAt ℝ ∞ K₁ (q.1, w q))
    {η : ℝ × ℝ → E₁} (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ O)
    (hm : MemLp (fun q => ((readingFrame Ψ θ w q).comp (ContinuousLinearMap.inl ℝ E₁ ℂ))
      (fderiv ℝ η q (1, 0) + K₁ (q.1, w q) (fderiv ℝ η q (0, 1)) +
        fderiv ℝ K₁ (q.1, w q) (0, (η q, 0)) (fderiv ℝ w q (0, 1)).1)) p
      (volume.restrict strip)) : l (hm.toLp _) = 0 := by
  set ι := ContinuousLinearMap.inl ℝ E₁ ℂ with hι
  have hd : ∀ q v, fderiv ℝ (fun q => ι (η q)) q v = ι (fderiv ℝ η q v) := fun q v => by
    have h1 := ι.hasFDerivAt.comp q (hη.differentiable one_ne_zero q).hasFDerivAt
    rw [show (fun q => ι (η q)) = ι ∘ η from rfl, h1.fderiv]
    rfl
  have hts : tsupport (fun q => ι (η q)) ⊆ tsupport η := tsupport_comp_subset (map_zero ι) η
  have heq : (fun q => readingFrame Ψ θ w q (fderiv ℝ (fun q => ι (η q)) q (1, 0) +
      blockPath K₁ (q.1, w q) (fderiv ℝ (fun q => ι (η q)) q (0, 1)) +
      fderiv ℝ (blockPath K₁) (q.1, w q) (0, ι (η q)) (fderiv ℝ w q (0, 1)))) =
      fun q => ((readingFrame Ψ θ w q).comp ι) (fderiv ℝ η q (1, 0) +
        K₁ (q.1, w q) (fderiv ℝ η q (0, 1)) +
        fderiv ℝ K₁ (q.1, w q) (0, (η q, 0)) (fderiv ℝ w q (0, 1)).1) := funext fun q => by
    refine congrArg (readingFrame Ψ θ w q) ?_
    rw [map_add, map_add, hd, hd]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · simp [blockPath, hι]
    by_cases hq : q ∈ O
    · have h1 : HasFDerivAt (blockPath K₁) _ (q.1, w q) :=
        ((hasFDerivAt_const ι (q.1, w q)).clm_comp (((hK₁ q hq).differentiableAt
          (by simp)).hasFDerivAt.clm_comp (hasFDerivAt_const (ContinuousLinearMap.fst ℝ E₁ ℂ)
            (q.1, w q)))).add_const _
      rw [h1.fderiv]
      simp [hι]
    · have h0 : η q = 0 := image_eq_zero_of_notMem_tsupport fun h => hq (hs h)
      simp only [h0, map_zero, Prod.mk_zero_zero, zero_apply]
  have hm' := heq ▸ hm
  rw [MemLp.toLp_congr hm hm' (.of_forall fun q => (congrFun heq q).symm)]
  exact h.apply_eq_zero hp hp' hu hΦ hsec hl (ι.contDiff.comp hη) (hc.comp_left (map_zero ι))
    (hts.trans hs) hm'

/-- The term of order zero of the linearised equation on a block. -/
def blockZero (K₁ : ℝ × (E₁ × ℂ) → E₁ →L[ℝ] E₁) (w : ℝ × ℝ → E₁ × ℂ) (q : ℝ × ℝ) : E₁ →L[ℝ] E₁ :=
  ((ContinuousLinearMap.apply ℝ E₁ (fderiv ℝ w q (0, 1)).1).comp (fderiv ℝ K₁ (q.1, w q))).comp
    ((ContinuousLinearMap.inr ℝ ℝ (E₁ × ℂ)).comp (ContinuousLinearMap.inl ℝ E₁ ℂ))

/-- The coefficients of the linearised equation on a block are smooth enough. -/
theorem IsDiscReading.block_coefficients (h : IsDiscReading J.1 (stripForm u) θ w (blockPath K₁) O)
    (hK₁ : ∀ q ∈ O, ContDiffAt ℝ ∞ K₁ (q.1, w q)) :
    ContDiffOn ℝ 1 (fun q => K₁ (q.1, w q)) O ∧
      (∀ q ∈ O, ∀ v, K₁ (q.1, w q) (K₁ (q.1, w q) v) = -v) ∧
        ContinuousOn (blockZero K₁ w) O := by
  have hpair : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (q.1, w q)) O := contDiffOn_fst.prodMk h.contDiffOn
  refine ⟨fun q hq => ?_, fun q hq v => ?_, fun q hq => ?_⟩
  · exact (((hK₁ q hq).comp q
      (hpair.contDiffAt (h.isOpen.mem_nhds hq))).of_le (by simp)).contDiffWithinAt
  · have h1 := h.apply_apply hq
      (fun v => J.2.1.1 q.1 (Ioo_subset_Icc_self (h.subset hq).1) _ v) (v, 0)
    simpa [blockPath] using congrArg Prod.fst h1
  · have h1 : ContinuousAt (fderiv ℝ K₁) (q.1, w q) :=
      (((hK₁ q hq).fderiv_right (m := 0) (by simp))).continuousAt
    have h2 := (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hq))
    have h3 : ContinuousAt (fun q => (fderiv ℝ w q (0, 1)).1) q :=
      continuousAt_fst.comp ((h2.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
        continuousAt_const)
    have h4 : ContinuousAt (fun q => fderiv ℝ K₁ (q.1, w q)) q :=
      h1.comp (f := fun q : ℝ × ℝ => (q.1, w q)) (continuousAt_fst.prodMk h2.continuousAt)
    have h5 : ContinuousAt (fun q => ContinuousLinearMap.apply ℝ E₁ (fderiv ℝ w q (0, 1)).1) q :=
      (ContinuousLinearMap.apply ℝ E₁ (E := E₁)).continuous.continuousAt.comp h3
    exact ((h5.clm_comp h4).clm_comp continuousAt_const).continuousWithinAt

/-- **The zeros on a block spread.** -/
theorem IsDiscReading.eventually_killsBlock_iff [FiniteDimensional ℝ E₁] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu : IsDisc A J x y u)
    (hΦ : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    (hsec : IsSectionOf Φ ρ ξ u) {l : Lp (Fin D.d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}
    (hl : ∀ ξ', l (linearisation Φ J.1 ξ ξ') = 0)
    (h : IsDiscReading J.1 (stripForm u) θ w (blockPath K₁) O)
    (hK₁ : ∀ q ∈ O, ContDiffAt ℝ ∞ K₁ (q.1, w q)) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ O) :
    ∃ B ∈ 𝓝 q₀, ∀ q₁ ∈ B, ∀ q₂ ∈ B, KillsBlock l (blockFrame Ψ θ w) q₁ →
      KillsBlock l (blockFrame Ψ θ w) q₂ := by
  obtain ⟨r, hr, hrO⟩ := nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds hq₀)
  have hF : ContinuousOn (blockFrame Ψ θ w) O :=
    (h.contDiffOn_readingFrame hΦ hsec).continuousOn.clm_comp continuousOn_const
  obtain ⟨C, hC⟩ := (isCompact_closedBall q₀ r).exists_bound_of_continuousOn (hF.mono hrO)
  have hsub : ball q₀ r ⊆ O := ball_subset_closedBall.trans hrO
  obtain ⟨ha, ha2, hB⟩ := h.block_coefficients hK₁
  exact ⟨ball q₀ r, ball_mem_nhds q₀ hr, fun q₁ hq₁ q₂ hq₂ h₁ => killsBlock_of_isPreconnected hp.le
    hp' isOpen_ball (convex_ball q₀ r).isPreconnected (hF.mono hsub)
    (fun q hq => hC q (ball_subset_closedBall hq)) (ha.mono hsub) (fun q hq => ha2 q (hsub hq))
    (hB.mono hsub) (fun η hη hc hs hm => h.block_eq_zero hp hp' hu hΦ hsec hl hK₁ hη hc
      (hs.trans hsub) hm) hq₁ h₁ hq₂⟩

end FurtherProofs.FloerNaturality

end
