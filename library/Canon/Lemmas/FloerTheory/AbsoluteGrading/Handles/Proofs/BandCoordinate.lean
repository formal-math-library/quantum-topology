/-
Embedded circles that lie on a fibre or on a graph in a band.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.HS.Proofs.WedgeRegion
import Canon.Lemmas.FloerAnalysis.SURG.BandVelocity

/-!
# Circles in band coordinates

Near a point of a band an embedded circle has coordinates with a non-zero velocity.  Where the
circle lies on one fibre that velocity is vertical, where it lies on the graph of a height it is
tangent to the graph, whatever the parametrisation.  Circles with independent velocities cross
transversally.

## Main definitions

* `FloerTheory.AbsoluteGrading.RunsInBand G c p v`: the circle runs along a vector at a point.

## Main results

* `FloerTheory.AbsoluteGrading.exists_coordinate`: the coordinates.
* `FloerTheory.AbsoluteGrading.runsInBand_of_fibre`, `runsInBand_of_graph`: the two directions.
* `FloerTheory.AbsoluteGrading.RunsInBand.crossingSign_ne_zero`: transverse crossings.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer FloerAnalysis
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S} {c : Circle → S}

/-- The circle `c` runs at its point `G p` along the vector `v` of the band, with a velocity that
is a non-zero multiple of the image of `v`. -/
def RunsInBand (G : ℝ × ℝ → S) (c : Circle → S) (p v : ℝ × ℝ) : Prop :=
  HS.RunsAlong G c p v ∧
    ∀ u, c u = G p → ∃ μ : ℝ, μ ≠ 0 ∧ velocity c u = bandDeriv G p (μ • v)

variable [RiemannSurface S]

/-- **The coordinates of an embedded circle** near a point of a band. -/
theorem exists_coordinate (hG : IsBand G) (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    {u : Circle} {p : ℝ × ℝ} (hp : |p.2| < 1) (hu : c u = G p) :
    ∃ (r : ℝ → ℝ × ℝ) (v : ℝ × ℝ), v ≠ 0 ∧ HasDerivAt r v 0 ∧ r 0 = p ∧
      (fun φ => c (u * Circle.exp φ)) =ᶠ[𝓝 0] G ∘ r ∧ velocity c u = bandDeriv G p v := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  have hcf := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => c) (fun _ => hc)
    fun i j h => absurd (Subsingleton.elim i j) h
  have hloc := hG.isLocalDiffeomorphAt p hp
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun φ : ℝ => c (Circle.exp φ) :=
    hc.contMDiff.comp contMDiff_circleExp
  set L : ℝ → ℝ × ℝ := fun φ => hloc.localInverse (c (Circle.exp φ)) with hLdef
  have hsrc : c (Circle.exp θ) ∈ hloc.localInverse.source := hu ▸ hloc.localInverse_mem_source
  have hd : HasDerivAt L (deriv L θ) θ :=
    ((contMDiffAt_iff_contDiffAt.1 ((hloc.contmdiffOn_localInverse.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hsrc)).comp θ (hsm θ))).differentiableAt
        (by simp)).hasDerivAt
  have hL : L θ = p := by
    simp only [hLdef, hu]
    exact hloc.localInverse_eqOn_left hloc.localInverse_mem_target
  have hnear : ∀ᶠ φ in 𝓝 θ, c (Circle.exp φ) = G (L φ) := by
    filter_upwards [hsm.continuous.continuousAt.preimage_mem_nhds
      (hloc.localInverse_open_source.mem_nhds hsrc)] with φ hφ
    exact (hloc.localInverse_right_inv hφ).symm
  have hvel : velocity c (Circle.exp θ) = bandDeriv G p (deriv L θ) :=
    hL ▸ hG.velocity_eq (hsm.of_le (by simp)) hd hnear
  refine ⟨fun φ => L (θ + φ), deriv L θ,
    fun h0 => hcf.velocity_ne_zero 0 _ (by rw [hvel, h0, map_zero]), ?_, by simpa using hL, ?_,
    hvel⟩
  · refine HasDerivAt.comp_const_add θ 0 ?_
    rwa [add_zero]
  · have hcont : Tendsto (fun φ : ℝ => θ + φ) (𝓝 0) (𝓝 θ) := by
      simpa using (continuous_const_add θ).tendsto (0 : ℝ)
    filter_upwards [hcont.eventually hnear] with φ hφ
    rw [← Circle.exp_add]
    exact hφ

/-- A circle whose coordinates all move along `v` runs along it. -/
theorem runsInBand_of_forall (hG : IsBand G) (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    {u : Circle} {p v : ℝ × ℝ} (hp : |p.2| < 1) (hu : c u = G p)
    (h : ∀ (r : ℝ → ℝ × ℝ) (w : ℝ × ℝ), HasDerivAt r w 0 → r 0 = p →
      (∀ᶠ φ in 𝓝 0, G (r φ) ∈ range c) → ∃ μ : ℝ, w = μ • v) : RunsInBand G c p v := by
  have key : ∀ u, c u = G p → ∃ q : ℝ → ℝ × ℝ, ∃ μ : ℝ, μ ≠ 0 ∧ HasDerivAt q (μ • v) 0 ∧
      q 0 = p ∧ (fun φ => c (u * Circle.exp φ)) =ᶠ[𝓝 0] G ∘ q ∧
      velocity c u = bandDeriv G p (μ • v) := fun u hu => by
    obtain ⟨r, w, hw, hd, hr, he, hvel⟩ := exists_coordinate hG hc hp hu
    obtain ⟨μ, rfl⟩ := h r w hd hr (he.mono fun φ hφ => ⟨_, hφ⟩)
    exact ⟨r, μ, fun h0 => hw (by rw [h0, zero_smul]), hd, hr, he, hvel⟩
  obtain ⟨q, μ, hμ, hd, hq, he, -⟩ := key u hu
  refine ⟨⟨u, hu, q, μ, hμ, hd, hq, he⟩, fun u hu => ?_⟩
  obtain ⟨-, μ, hμ, -, -, -, hv⟩ := key u hu
  exact ⟨μ, hμ, hv⟩

/-- **On a fibre**: a circle that meets the band near a point on its fibre only runs vertically. -/
theorem runsInBand_of_fibre (hG : IsBand G) (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    {p : ℝ × ℝ} (hp : |p.2| < 1) (hpc : G p ∈ range c)
    (hfib : ∀ᶠ q in 𝓝 p, G q ∈ range c → q.1 = p.1) : RunsInBand G c p (0, 1) := by
  obtain ⟨u, hu⟩ := hpc
  refine runsInBand_of_forall hG hc hp hu fun r w hd hr hev => ⟨w.2, Prod.ext ?_ (by simp)⟩
  have h1 : HasDerivAt (fun φ => (r φ).1) w.1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have hev1 : (fun φ => (r φ).1) =ᶠ[𝓝 0] fun _ => p.1 := by
    filter_upwards [hev, hd.continuousAt.eventually
      (show ∀ᶠ q in 𝓝 (r 0), G q ∈ range c → q.1 = p.1 by rwa [hr])] with φ h2 h3
    exact h3 h2
  simpa using h1.unique ((hasDerivAt_const (0 : ℝ) p.1).congr_of_eventuallyEq hev1)

/-- **On a graph**: a circle that meets the band near a point on a graph only runs along it. -/
theorem runsInBand_of_graph (hG : IsBand G) (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    {p : ℝ × ℝ} {w : ℝ → ℝ} {w' : ℝ} (hp : |p.2| < 1) (hpc : G p ∈ range c)
    (hgraph : ∀ᶠ q in 𝓝 p, G q ∈ range c → q.2 = w q.1) (hw : HasDerivAt w w' p.1) :
    RunsInBand G c p (1, w') := by
  obtain ⟨u, hu⟩ := hpc
  refine runsInBand_of_forall hG hc hp hu fun r v hd hr hev => ⟨v.1, Prod.ext (by simp) ?_⟩
  have h2 : HasDerivAt (fun φ => (r φ).2) v.2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have h1 : HasDerivAt (fun φ => w (r φ).1) (w' * v.1) 0 :=
    hw.comp_of_eq 0 ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd)
      (by simp [hr])
  have hev2 : (fun φ => (r φ).2) =ᶠ[𝓝 0] fun φ => w (r φ).1 := by
    filter_upwards [hev, hd.continuousAt.eventually
      (show ∀ᶠ q in 𝓝 (r 0), G q ∈ range c → q.2 = w q.1 by rwa [hr])] with φ h3 h4
    exact h4 h3
  simp [h2.unique (h1.congr_of_eventuallyEq hev2), mul_comm]

/-- **Transverse crossings.**  Circles that run along independent vectors cross transversally. -/
theorem RunsInBand.crossingSign_ne_zero {c' : Circle → S} {p v w : ℝ × ℝ} (hG : IsBand G)
    (hp : |p.2| < 1) (hv : RunsInBand G c p v) (hw : RunsInBand G c' p w)
    (hvw : v.1 * w.2 - v.2 * w.1 ≠ 0) {s t : Circle} (hs : c s = G p) (ht : c' t = G p) :
    crossingSign c c' s t ≠ 0 := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨μ, hμ, hμv⟩ := hv.2 s hs
  obtain ⟨ν, hν, hνw⟩ := hw.2 t ht
  have h := hG.im_conj_mul_ne_zero hp (v := μ • v) (w := ν • w) (by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [show μ * v.1 * (ν * w.2) - μ * v.2 * (ν * w.1) = μ * ν * (v.1 * w.2 - v.2 * w.1) by ring]
    exact mul_ne_zero (mul_ne_zero hμ hν) hvw)
  rw [← hμv, ← hνw] at h
  rw [crossingSign]
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [sign_neg h']; decide
  · rw [sign_pos h']; decide

end FloerTheory.AbsoluteGrading

end
