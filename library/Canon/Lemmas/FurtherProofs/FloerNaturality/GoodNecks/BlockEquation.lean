/-
The linearised equation at a disc, in coordinates of the manifold on a part of the strip.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.DiscInChart
import Canon.Lemmas.FloerAnalysis.TR.AugmentedChart
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.BlockFunctional
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.ChartChange

/-!
# Readings of a disc

On an open part `O` of the strip a disc `u` is read by coordinates `θ` of the manifold as a map `w`
to a vector space, and the path `J` as a family `K` of endomorphisms.  A functional that annihilates
the range of the linearised equation of `u` in a chart family annihilates the images of the
linearised equations `∂η/∂s + K ∂η/∂t + (dK η) ∂w/∂t` of the test maps on `O`.
-/

open MeasureTheory Set Filter Metric Topology HeegaardFloer
open FloerAnalysis FloerAnalysis.GLUB FloerAnalysis.TR
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Reading

variable {E E' X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace X] [ChartedSpace E X]

/-- The coordinates `θ` read the map `u` on the open part `O` of the strip as `w`, and the path `J`
as the family `K`. -/
structure IsDiscReading
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (u : ℝ × ℝ → X)
    (θ : E' → X) (w : ℝ × ℝ → E') (K : ℝ × E' → E' →L[ℝ] E') (O : Set (ℝ × ℝ)) : Prop where
  isOpen : IsOpen O
  subset : O ⊆ openStrip
  contDiffOn : ContDiffOn ℝ ∞ w O
  eventually_contMDiffAt : ∀ q ∈ O, ∀ᶠ e in 𝓝 (w q), ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ θ e
  injective : ∀ q ∈ O, Function.Injective (flatDeriv (E := E) θ (w q))
  apply_eq : ∀ q ∈ O, θ (w q) = u q
  contDiffAt_path : ∀ q ∈ O, ContDiffAt ℝ ∞ K (q.1, w q)
  intertwines : ∀ q ∈ O, ∀ᶠ e in 𝓝 (w q), ∀ η,
    flatPath J q.1 (θ e) (flatDeriv θ e η) = flatDeriv θ e (K (q.1, e) η)

namespace IsDiscReading

variable {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {u : ℝ × ℝ → X}
  {θ : E' → X} {w : ℝ × ℝ → E'} {K : ℝ × E' → E' →L[ℝ] E'} {O : Set (ℝ × ℝ)}

/-- The coordinates are smooth at the values. -/
theorem contMDiffAt (h : IsDiscReading J u θ w K O) {q : ℝ × ℝ} (hq : q ∈ O) :
    ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ θ (w q) :=
  (h.eventually_contMDiffAt q hq).self_of_nhds

/-- The derivative of the disc through that of its reading. -/
theorem flatDeriv_eq (h : IsDiscReading J u θ w K O) {q : ℝ × ℝ} (hq : q ∈ O) (v : ℝ × ℝ) :
    flatDeriv (E := E) u q v = flatDeriv θ (w q) (fderiv ℝ w q v) := by
  have hw : DifferentiableAt ℝ w q :=
    (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hq)).differentiableAt (by simp)
  have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, E')) (I'' := 𝓘(ℝ, E)) q
    ((h.contMDiffAt hq).mdifferentiableAt (by simp)) hw.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at h1
  have h2 : u =ᶠ[𝓝 q] θ ∘ w := eventually_of_mem (h.isOpen.mem_nhds hq) fun y hy =>
    (h.apply_eq y hy).symm
  exact ContinuousLinearMap.ext_iff.1 (h2.mfderiv_eq.trans h1) v

/-- The reading of a disc of the path solves the equation of the family. -/
theorem equation (h : IsDiscReading J u θ w K O) {q : ℝ × ℝ} (hq : q ∈ O)
    (hu : flatDeriv (E := E) u q (1, 0) + flatPath J q.1 (u q) (flatDeriv u q (0, 1)) = 0) :
    fderiv ℝ w q (1, 0) + K (q.1, w q) (fderiv ℝ w q (0, 1)) = 0 := by
  refine h.injective q hq ?_
  rw [map_add, ← (h.intertwines q hq).self_of_nhds, map_zero, h.apply_eq q hq, ← h.flatDeriv_eq hq,
    ← h.flatDeriv_eq hq]
  exact hu

/-- The family of a reading of an almost complex path is one of complex structures. -/
theorem apply_apply (h : IsDiscReading J u θ w K O) {q : ℝ × ℝ} (hq : q ∈ O)
    (hJ : ∀ v : E, flatPath J q.1 (u q) (flatPath J q.1 (u q) v) = -v) (η : E') :
    K (q.1, w q) (K (q.1, w q) η) = -η := by
  refine h.injective q hq ?_
  have hi := (h.intertwines q hq).self_of_nhds
  rw [map_neg, ← hi, ← hi, h.apply_eq q hq]
  exact hJ _

end IsDiscReading

end Reading

section Chart

variable {d : ℕ} {E' X : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {u : C(closedBall (0 : ℂ) 1, X)}
  {θ : E' → X} {w : ℝ × ℝ → E'} {K : ℝ × E' → E' →L[ℝ] E'} {O : Set (ℝ × ℝ)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Tα Tβ : Set X} {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {ξ : StripSections d p}

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The derivative of the coordinates of the manifold, read in the chart family. -/
def readingFrame (Ψ : (ℝ × ℝ) × X → Fin d → ℂ) (θ : E' → X) (w : ℝ × ℝ → E') (q : ℝ × ℝ) :
    E' →L[ℝ] (Fin d → ℂ) :=
  (fderiv ℝ (fun r : (ℝ × ℝ) × E' => Ψ (r.1, θ r.2)) (q, w q)).comp
    (ContinuousLinearMap.inr ℝ (ℝ × ℝ) E')

namespace IsDiscReading

variable (h : IsDiscReading J (stripForm u) θ w K O)
  (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hsec : IsSectionOf Φ ρ ξ u)
include h hΦ hsec

/-- The values of the disc are in the target of the chart family. -/
theorem mem_target {q : ℝ × ℝ} (hq : q ∈ O) :
    (q, θ (w q)) ∈ W ∧ Ψ (q, θ (w q)) = CR.rep ξ q := by
  have hqs := openStrip_subset_strip (h.subset hq)
  rw [h.apply_eq q hq, hsec.2 q hqs]
  exact hΦ.left_inv _ (hΦ.rep_mem_source hsec hqs)

/-- The change of coordinates is smooth. -/
theorem contDiffAt_change {q : ℝ × ℝ} (hq : q ∈ O) :
    ContDiffAt ℝ ∞ (fun r : (ℝ × ℝ) × E' => Ψ (r.1, θ r.2)) (q, w q) := by
  have h1 : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × E') (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞
      (fun r : (ℝ × ℝ) × E' => (r.1, θ r.2)) (q, w q) :=
    contDiffAt_fst.contMDiffAt.prodMk
      (ContMDiffAt.comp (q, w q) (h.contMDiffAt hq) contDiffAt_snd.contMDiffAt)
  exact ((hΦ.contMDiffOn_inverse.contMDiffAt
    (hΦ.isOpen_target.mem_nhds (h.mem_target hΦ hsec hq).1)).comp (q, w q) h1).contDiffAt

/-- The chart family takes the change of coordinates back. -/
theorem eventually_change {q : ℝ × ℝ} (hq : q ∈ O) :
    ∀ᶠ r in 𝓝 (q, w q), Φ (r.1, Ψ (r.1, θ r.2)) = θ r.2 := by
  have hc : ContinuousAt (fun r : (ℝ × ℝ) × E' => (r.1, θ r.2)) (q, w q) :=
    continuousAt_fst.prodMk
      (ContinuousAt.comp (h.contMDiffAt hq).continuousAt continuousAt_snd)
  filter_upwards [hc.preimage_mem_nhds
    (hΦ.isOpen_target.mem_nhds (h.mem_target hΦ hsec hq).1)] with r hr
  exact (hΦ.right_inv _ hr).2

/-- The derivative of the section through the reading. -/
theorem fderiv_rep {q : ℝ × ℝ} (hq : q ∈ O) (v : ℝ × ℝ) :
    fderiv ℝ (CR.rep ξ) q v =
      fderiv ℝ (fun r : (ℝ × ℝ) × E' => Ψ (r.1, θ r.2)) (q, w q) (v, fderiv ℝ w q v) := by
  have hw : DifferentiableAt ℝ w q :=
    (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hq)).differentiableAt (by simp)
  have hg := ((h.contDiffAt_change hΦ hsec hq).differentiableAt (by simp)).hasFDerivAt
  have h1 := hg.comp (f := fun q => (q, w q)) q ((hasFDerivAt_id q).prodMk hw.hasFDerivAt)
  have h2 : CR.rep ξ =ᶠ[𝓝 q] fun q => Ψ (q, θ (w q)) :=
    eventually_of_mem (h.isOpen.mem_nhds hq) fun y hy => (h.mem_target hΦ hsec hy).2.symm
  rw [(h1.congr_of_eventuallyEq h2).fderiv]
  rfl

/-- The derivative of the section of a variation of the reading. -/
theorem fderiv_readingFrame {q : ℝ × ℝ} (hq : q ∈ O) {η : ℝ × ℝ → E'}
    (hη : DifferentiableAt ℝ η q) (v : ℝ × ℝ) :
    fderiv ℝ (fun q => readingFrame Ψ θ w q (η q)) q v =
      fderiv ℝ (fderiv ℝ (fun r : (ℝ × ℝ) × E' => Ψ (r.1, θ r.2))) (q, w q)
          (v, fderiv ℝ w q v) (0, η q) +
        fderiv ℝ (fun r : (ℝ × ℝ) × E' => Ψ (r.1, θ r.2)) (q, w q) (0, fderiv ℝ η q v) := by
  have hw : DifferentiableAt ℝ w q :=
    (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hq)).differentiableAt (by simp)
  have hg := (((h.contDiffAt_change hΦ hsec hq).fderiv_right (m := 1)
    (by norm_cast)).differentiableAt one_ne_zero).hasFDerivAt
  have h1 := (hg.comp (f := fun q => (q, w q)) q
    ((hasFDerivAt_id q).prodMk hw.hasFDerivAt)).clm_apply
      ((hasFDerivAt_const (0 : ℝ × ℝ) q).prodMk hη.hasFDerivAt)
  have h2 : HasFDerivAt (fun q => readingFrame Ψ θ w q (η q)) _ q := h1
  rw [h2.fderiv]
  exact add_comm _ _

/-- The chart family takes the frame of the reading to the derivative of the coordinates. -/
theorem fibreDeriv_readingFrame {q : ℝ × ℝ} (hq : q ∈ O) (η : E') :
    fibreDeriv Φ (q, CR.rep ξ q) (readingFrame Ψ θ w q η) = flatDeriv θ (w q) η := by
  have h0 := (h.mem_target hΦ hsec hq).2
  have h1 := hΦ.rep_mem_source hsec (openStrip_subset_strip (h.subset hq))
  rw [← h0] at h1 ⊢
  have h2 := baseDeriv_add_fibreDeriv (g := fun r : (ℝ × ℝ) × E' => Ψ (r.1, θ r.2))
    ((hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen_source.mem_nhds h1)).mdifferentiableAt (by simp))
    ((h.contDiffAt_change hΦ hsec hq).differentiableAt (by simp)) (h.eventually_change hΦ hsec hq)
    ((h.contMDiffAt hq).mdifferentiableAt (by simp)) 0 η
  rwa [map_zero, zero_add] at h2

/-- The frame of the reading is smooth. -/
theorem contDiffOn_readingFrame : ContDiffOn ℝ ∞ (readingFrame Ψ θ w) O := fun q hq =>
  ((((h.contDiffAt_change hΦ hsec hq).fderiv_right (m := ∞) le_rfl).comp (f := fun q => (q, w q)) q
    (contDiffAt_id.prodMk (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hq)))).clm_comp
      contDiffAt_const).contDiffWithinAt

/-- **The linearised equation on a variation of the reading.** -/
theorem fderiv_frameExpr {q : ℝ × ℝ} (hq : q ∈ O) {η : ℝ × ℝ → E'} (hη : DifferentiableAt ℝ η q)
    (h0 : fderiv ℝ w q (1, 0) + K (q.1, w q) (fderiv ℝ w q (0, 1)) = 0)
    (hG : DifferentiableAt ℝ (frameExpr Φ J q)
      (CR.rep ξ q, fderiv ℝ (CR.rep ξ) q (1, 0), fderiv ℝ (CR.rep ξ) q (0, 1))) :
    fderiv ℝ (frameExpr Φ J q)
        (CR.rep ξ q, fderiv ℝ (CR.rep ξ) q (1, 0), fderiv ℝ (CR.rep ξ) q (0, 1))
        (readingFrame Ψ θ w q (η q),
          fderiv ℝ (fun q => readingFrame Ψ θ w q (η q)) q (1, 0),
          fderiv ℝ (fun q => readingFrame Ψ θ w q (η q)) q (0, 1)) =
      readingFrame Ψ θ w q (fderiv ℝ η q (1, 0) + K (q.1, w q) (fderiv ℝ η q (0, 1)) +
        fderiv ℝ K (q.1, w q) (0, η q) (fderiv ℝ w q (0, 1))) := by
  set g : (ℝ × ℝ) × E' → Fin d → ℂ := fun r => Ψ (r.1, θ r.2) with hg
  have hgs : ContDiffAt ℝ ∞ g (q, w q) := h.contDiffAt_change hΦ hsec hq
  have hK := h.contDiffAt_path q hq
  have hpair : Continuous fun e : E' => (q, e) := by fun_prop
  have hmem : (q, g (q, w q)) ∈ V := by
    rw [show g (q, w q) = _ from (h.mem_target hΦ hsec hq).2]
    exact hΦ.rep_mem_source hsec (openStrip_subset_strip (h.subset hq))
  have hid : ∀ᶠ e in 𝓝 (w q), ∀ a b : E', frameExpr Φ J q (g (q, e),
      fderiv ℝ g (q, e) ((1, 0), a), fderiv ℝ g (q, e) ((0, 1), b)) =
      fderiv ℝ g (q, e) (0, a + K (q.1, e) b) := by
    have h1 := (h.eventually_change hΦ hsec hq).eventually_nhds
    have h2 := (hgs.of_le (m := 1) (by simp)).eventually (by simp)
    have h3 := (hgs.continuousAt.comp_of_eq hpair.continuousAt rfl).eventually
      ((hΦ.isOpen_source.preimage (Continuous.prodMk_right q)).mem_nhds hmem)
    filter_upwards [hpair.tendsto _ |>.eventually h1, hpair.tendsto _ |>.eventually h2, h3,
      h.eventually_contMDiffAt q hq,
      h.intertwines q hq] with e e₁ e₂ e₃ e₄ e₅ a b
    exact frameExpr_comp ((hΦ.contMDiffOn.contMDiffAt
      (hΦ.isOpen_source.mem_nhds e₃)).mdifferentiableAt (by simp)) (hΦ.isInvertible _ e₃)
      (e₂.differentiableAt one_ne_zero) e₁ (e₄.mdifferentiableAt (by simp)) e₅ a b
  rw [← (h.mem_target hΦ hsec hq).2, h.fderiv_rep hΦ hsec hq, h.fderiv_rep hΦ hsec hq] at hG ⊢
  rw [h.fderiv_readingFrame hΦ hsec hq hη, h.fderiv_readingFrame hΦ hsec hq hη]
  have hKe : HasFDerivAt (fun e => K (q.1, e)) _ (w q) :=
    ((hK.differentiableAt (by simp)).hasFDerivAt).comp (w q) (hasFDerivAt_prodMk_right q.1 (w q))
  refine (FurtherProofs.FloerNaturality.fderiv_frameExpr (K := fun e => K (q.1, e))
    (hgs.of_le (WithTop.coe_le_coe.2 le_top)) hKe.differentiableAt h0 hid hG (η q) _ _).trans ?_
  rw [hKe.fderiv]
  rfl

end IsDiscReading

end Chart

section Diagram

variable {D : PointedDiagram} {A : AnalyticData D} {J : A.PathsOf} {x y : D.Generator}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {θ : E' → SymmetricProductSpace D.Surface D.d} {w : ℝ × ℝ → E'} {K : ℝ × E' → E' →L[ℝ] E'}
  {O : Set (ℝ × ℝ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
  {ρ R : ℝ} {ξ : StripSections D.d p}

/-- The equation in a chart family is differentiable at the jets of a section of a disc. -/
theorem hasFDerivAt_frameExpr
    (hΦ : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    (hsec : IsSectionOf Φ ρ ξ u) {q : ℝ × ℝ} (hq : q ∈ openStrip)
    (b : (Fin D.d → ℂ) × (Fin D.d → ℂ)) :
    HasFDerivAt (frameExpr Φ J.1 q) ((fderiv ℝ (jetExpr
      (chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J.1)
      (chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J.1) q) (0, (CR.rep ξ q, b))).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) (Jet D.d))) (CR.rep ξ q, b) := by
  obtain ⟨r, hr, hb⟩ := hsec.1
  exact (differentiableAt_jetExpr (isStripCoeff_const hΦ (EuclideanSpace ℝ (Fin 0)) J) hq
    (z := (0, (CR.rep ξ q, b))) (mem_univ _)
    (mem_ball_zero_iff.2 ((hb q).trans_lt hr))).hasFDerivAt.comp (CR.rep ξ q, b)
      (hasFDerivAt_prodMk_right (0 : EuclideanSpace ℝ (Fin 0)) (CR.rep ξ q, b))

/-- The linearised equation at a disc is the derivative of the equation at the jet. -/
theorem linearisation_ae (hp : 2 < p) (hp' : p ≠ ⊤) (hu : IsDisc A J x y u)
    (hΦ : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    (hsec : IsSectionOf Φ ρ ξ u) (η : StripSections D.d p) :
    linearisation Φ J.1 ξ η =ᵐ[volume.restrict strip] fun q =>
      fderiv ℝ (frameExpr Φ J.1 q)
        (CR.rep ξ q, fderiv ℝ (CR.rep ξ) q (1, 0), fderiv ℝ (CR.rep ξ) q (0, 1)) (CR.jet η q) := by
  have hs := IsOpenStripSolution.of_isHolomorphicDisk J.2.1 hu.1 hu.2
  have hξ : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip := contDiffOn_rep hΦ hsec hs.smooth
  have hab := isStripCoeff_const hΦ (EuclideanSpace ℝ (Fin 0)) J
  refine (fderiv_stripMap_ae hp hp' hab (z := (0, ξ)) ⟨mem_univ _, hsec.1⟩ (0, η)).trans ?_
  filter_upwards [jet_ae_eq_fderiv (hξ.of_le (by simp)), ae_mem_openStrip] with q e₁ hq
  rw [e₁, (hasFDerivAt_frameExpr hΦ hsec hq _).fderiv]
  rfl

/-- **A functional that annihilates the range of the linearised equation** annihilates the images of
the linearised equations of the test maps of a reading. -/
theorem IsDiscReading.apply_eq_zero (hp : 2 < p) (hp' : p ≠ ⊤) (hu : IsDisc A J x y u)
    (hΦ : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    (hsec : IsSectionOf Φ ρ ξ u) {l : Lp (Fin D.d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}
    (hl : ∀ ξ', l (linearisation Φ J.1 ξ ξ') = 0) (h : IsDiscReading J.1 (stripForm u) θ w K O)
    {η : ℝ × ℝ → E'} (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ O)
    (hm : MemLp (fun q => readingFrame Ψ θ w q (fderiv ℝ η q (1, 0) +
      K (q.1, w q) (fderiv ℝ η q (0, 1)) + fderiv ℝ K (q.1, w q) (0, η q) (fderiv ℝ w q (0, 1)))) p
      (volume.restrict strip)) : l (hm.toLp _) = 0 := by
  set f : ℝ × ℝ → Fin D.d → ℂ := fun q => readingFrame Ψ θ w q (η q) with hf
  have hf0 : ∀ q ∉ tsupport η, f =ᶠ[𝓝 q] 0 := fun q hq => by
    filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hq] with y hy
    simp [hf, image_eq_zero_of_notMem_tsupport hy]
  have hfd : ContDiff ℝ 1 f := contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : q ∈ tsupport η
    · exact (((h.contDiffOn_readingFrame hΦ hsec).contDiffAt (h.isOpen.mem_nhds (hs hq))).of_le
        (by simp)).clm_apply hη.contDiffAt
    · exact (contDiffAt_const (c := (0 : Fin D.d → ℂ))).congr_of_eventuallyEq (hf0 q hq)
  have hfs : tsupport f ⊆ tsupport η := closure_minimal (fun q hq => by
    by_contra hn
    exact hq (hf0 q hn).self_of_nhds) (isClosed_tsupport η)
  obtain ⟨ζ, hζ⟩ := exists_testSection (p := p) hp' hfd (hc.of_isClosed_subset
    (isClosed_tsupport f) hfs) (hfs.trans (hs.trans h.subset))
  refine (congrArg l (Lp.ext (hm.coeFn_toLp.trans (EventuallyEq.trans ?_
    (linearisation_ae hp hp' hu hΦ hsec ζ).symm)))).trans (hl ζ)
  filter_upwards [hζ, ae_mem_openStrip] with q e₁ hq
  rw [e₁]
  by_cases hqη : q ∈ tsupport η
  · have hqO := hs hqη
    exact (h.fderiv_frameExpr hΦ hsec hqO (hη.differentiable one_ne_zero q)
      (h.equation hqO (flat_equation_of_isHolomorphicDisk J.2.1.1 hu.2 hq.1))
      (hasFDerivAt_frameExpr hΦ hsec hq _).differentiableAt).symm
  · have h1 : η =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.1 hqη
    have h2 := hf0 q hqη
    rw [h2.fderiv_eq, h1.fderiv_eq, h1.self_of_nhds, h2.self_of_nhds]
    have h3 : ((0 : ℝ), (0 : ℝ × ℝ → E') q) = 0 := rfl
    have h4 : ((0 : ℝ × ℝ → Fin D.d → ℂ) q, (fderiv ℝ (0 : ℝ × ℝ → Fin D.d → ℂ) q) (1, 0),
      (fderiv ℝ (0 : ℝ × ℝ → Fin D.d → ℂ) q) (0, 1)) = 0 := by simp
    rw [h3, h4]
    simp

end Diagram

end FurtherProofs.FloerNaturality

end
