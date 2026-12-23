/-
Segments in coordinates of a framed manifold as paths of a path system.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.Segment
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.TransportFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Paths
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Pullback
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Segments in coordinates

Let `p` be a local diffeomorphism from an open set of a vector space to a framed manifold.  The
segments from a point `c` to the points of an open set on which `p` is injective are a path system,
and the transports along them are the transports in coordinates.

## Main definitions and results

* `FurtherProofs.PropertyP.PathSystem.ofSegments`
* `FurtherProofs.PropertyP.exists_isTransportFunction_segment`
* `FurtherProofs.PropertyP.exists_holonomy_eq`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {x₀ : M}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P → M} {W : Set P} {c : P}

/-- The components in the frame of the images of vectors are smooth. -/
theorem contMDiffAt_coeff_mfderiv (he : IsLocalFrameOn I E ∞ e univ) (hW : IsOpen W)
    (hp : ContMDiffOn 𝓘(ℝ, P) I ∞ p W) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] {σ v : N → P} {z : N}
    (hσ : ContMDiffAt J 𝓘(ℝ, P) ∞ σ z) (hv : ContMDiffAt J 𝓘(ℝ, P) ∞ v z) (hz : σ z ∈ W) (i : ι) :
    ContMDiffAt J 𝓘(ℝ, ℝ) ∞
      (fun z => he.coeff i (p (σ z)) (mfderiv 𝓘(ℝ, P) I p (σ z) (v z))) z := by
  classical
  have h1 := ((contDiffOn_formPullback (he := he) hW hp
    (A := fun k _ => if k = i then (1 : ℍ[ℝ]) else 0)
      fun k => contMDiff_const).contDiffAt (hW.mem_nhds hz)).contMDiffAt.comp z hσ
  refine (realPart.contMDiff.contMDiffAt.comp z (h1.clm_apply hv)).congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)
  show _ = realPart (formPullback he p (fun k _ => if k = i then (1 : ℍ[ℝ]) else 0) (σ z) (v z))
  rw [formPullback_apply]
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_smul]
  simp

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The velocity of a segment in coordinates. -/
theorem hasVelocityAt_segment (he : IsLocalFrameOn I E ∞ e univ) {x : P} {s : ℝ}
    (hp : MDifferentiableAt 𝓘(ℝ, P) I p (c + Real.smoothTransition s • (x - c))) :
    HasVelocityAt e (fun r => p (c + Real.smoothTransition r • (x - c)))
      (fun i => he.coeff i (p (c + Real.smoothTransition s • (x - c)))
        (mfderiv 𝓘(ℝ, P) I p (c + Real.smoothTransition s • (x - c))
          (deriv Real.smoothTransition s • (x - c)))) s := by
  have h1 : HasDerivAt (fun r => c + Real.smoothTransition r • (x - c))
      (deriv Real.smoothTransition s • (x - c)) s :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) s).hasDerivAt.smul_const
      (x - c)).const_add c
  refine (HasMFDerivAt.comp s hp.hasMFDerivAt h1.hasFDerivAt.hasMFDerivAt).congr_mfderiv
    (ContinuousLinearMap.ext_ring ?_)
  refine (congrArg (mfderiv 𝓘(ℝ, P) I p (c + Real.smoothTransition s • (x - c)))
    (one_smul ℝ _)).trans ((eq_sum_coeff he _).trans (one_smul ℝ _).symm)

section Smooth

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [IsManifold I ∞ M]

/-- Segments to points that depend smoothly on parameters. -/
theorem contMDiffAt_segment {φ : M → P} {z : ℝ × M} (hφ : ContMDiffAt I 𝓘(ℝ, P) ∞ φ z.2) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, P) ∞
        (fun z : ℝ × M => c + Real.smoothTransition z.1 • (φ z.2 - c)) z ∧
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, P) ∞
        (fun z : ℝ × M => deriv Real.smoothTransition z.1 • (φ z.2 - c)) z := by
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, P) ∞ (fun z : ℝ × M => φ z.2 - c) z :=
    (hφ.comp z contMDiffAt_snd).sub contMDiffAt_const
  exact ⟨contMDiffAt_const.add ((Real.smoothTransition.contDiff.contMDiff.comp
    contMDiff_fst).contMDiffAt.smul h1),
    (Real.smoothTransition.contDiff.deriv'.contMDiff.comp contMDiff_fst).contMDiffAt.smul h1⟩

end Smooth

namespace PathSystem

/-- The segments in the coordinates `p` from `c` to the points with coordinates `φ`. -/
def ofSegments (he : IsLocalFrameOn I E ∞ e univ) (hW : IsOpen W)
    (hp : ContMDiffOn 𝓘(ℝ, P) I ∞ p W) {S : Set M} (hS : IsOpen S) {φ : M → P}
    (hφ : ContMDiffOn I 𝓘(ℝ, P) ∞ φ S) (hc : ∀ x ∈ S, segment ℝ c (φ x) ⊆ W) {g : G}
    (hg : ∀ x ∈ S, p (φ x) = g • x) : PathSystem e G (p c) where
  source := S
  element := g
  point z := p (c + Real.smoothTransition z.1 • (φ z.2 - c))
  velocity i z := he.coeff i (p (c + Real.smoothTransition z.1 • (φ z.2 - c)))
    (mfderiv 𝓘(ℝ, P) I p (c + Real.smoothTransition z.1 • (φ z.2 - c))
      (deriv Real.smoothTransition z.1 • (φ z.2 - c)))
  isOpen_source := hS
  contMDiffOn_point z hz := (ContMDiffAt.comp z (hp.contMDiffAt (hW.mem_nhds (hc _ hz.2
    (add_smoothTransition_smul_mem_segment _ _ _)))) (contMDiffAt_segment
      (hφ.contMDiffAt (hS.mem_nhds hz.2))).1).contMDiffWithinAt
  contMDiffOn_velocity i z hz := by
    have h1 := contMDiffAt_segment (c := c) (hφ.contMDiffAt (hS.mem_nhds hz.2))
    exact (contMDiffAt_coeff_mfderiv he hW hp h1.1 h1.2
      (hc _ hz.2 (add_smoothTransition_smul_mem_segment _ _ _)) i).contMDiffWithinAt
  hasVelocityAt {x} hx s := hasVelocityAt_segment he ((hp.contMDiffAt (hW.mem_nhds
    (hc x hx (add_smoothTransition_smul_mem_segment _ _ s)))).mdifferentiableAt (by simp))
  point_zero hx := by simp
  point_one hx := by simp [hg _ hx]

end PathSystem

/-- **A segment in coordinates** as a path. -/
theorem exists_holonomy_eq (he : IsLocalFrameOn I E ∞ e univ) (hW : IsOpen W)
    (hp : ContMDiffOn 𝓘(ℝ, P) I ∞ p W) {x : P} (hc : segment ℝ c x ⊆ W) {g : G}
    (hx : p x = g • p c) : ∃ δ : SmoothPath e (p c) (g • p c), ∀ A : ι → M → ℍ[ℝ],
      δ.holonomy q A = (q g)⁻¹ * segmentTransport (formPullback he p A) c x := by
  have h1 : ∀ s, c + Real.smoothTransition s • (x - c) ∈ W := fun s =>
    hc (add_smoothTransition_smul_mem_segment _ _ s)
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, P) ∞ fun s => c + Real.smoothTransition s • (x - c) :=
    (contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)).contMDiff
  have h3 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, P) ∞ fun s => deriv Real.smoothTransition s • (x - c) :=
    (Real.smoothTransition.contDiff.deriv'.smul contDiff_const).contMDiff
  exact ⟨{  point s := p (c + Real.smoothTransition s • (x - c))
            velocity i s := he.coeff i (p (c + Real.smoothTransition s • (x - c)))
              (mfderiv 𝓘(ℝ, P) I p (c + Real.smoothTransition s • (x - c))
                (deriv Real.smoothTransition s • (x - c)))
            contMDiff_point := hp.comp_contMDiff h2 h1
            contDiff_velocity i := (show ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ _ from fun s =>
              contMDiffAt_coeff_mfderiv he hW hp (h2 s) (h3 s) (h1 s) i).contDiff
            hasVelocityAt s := hasVelocityAt_segment he
              ((hp.contMDiffAt (hW.mem_nhds (h1 s))).mdifferentiableAt (by simp))
            point_zero := by simp
            point_one := by simp [hx] }, fun A => rfl⟩

/-- **The segments from a point to the points of a part of the coordinates.** -/
theorem exists_isTransportFunction_segment (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hW : IsOpen W) (hp : ∀ x ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, P) I ∞ p x) {K : Set P}
    (hK : IsOpen K) (hpK : InjOn p K) (hc : ∀ x ∈ K, segment ℝ c x ⊆ W) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) (hρK : tsupport ρ ⊆ p '' K) {f : P → ℝ}
    (hf : ContDiffOn ℝ ∞ f K) :
    ∃ s, IsTransportFunction e q (p c) s ∧ ∀ A, IsConnection I q A →
      (∀ x ∈ K, s A (p x) = (ρ (p x) * f x) • segmentTransport (formPullback he p A) c x) ∧
      ∀ y ∉ p '' K, s A y = 0 := by
  have hpK' : ∀ x ∈ K, IsLocalDiffeomorphAt 𝓘(ℝ, P) I ∞ p x := fun x hx =>
    hp x (hc x hx (right_mem_segment ℝ c x))
  have hS : IsOpen (p '' K) := isOpen_image_of_isLocalDiffeomorphAt hK hpK'
  set φ : M → P := Function.invFunOn p K
  have hφ : ∀ x ∈ K, φ (p x) = x := fun x hx => hpK.leftInvOn_invFunOn hx
  have hφs : ContMDiffOn I 𝓘(ℝ, P) ∞ φ (p '' K) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (isLocalDiffeomorphAt_invFunOn hK hpK hx (hpK' x hx)).contMDiffAt.contMDiffWithinAt
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ • (q 1)⁻¹ = 1 := by
    rcases ht.apply_one with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  let γ : PathSystem e G (p c) := PathSystem.ofSegments he hW
    (fun x hx => (hp x hx).contMDiffAt.contMDiffWithinAt) hS hφs (g := 1)
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [hφ x hx]
      exact hc x hx)
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [hφ x hx, one_smul])
  let w : M → ℝ := fun y => σ * (ρ y * f (φ y))
  have hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w := fun y => by
    by_cases hy : y ∈ p '' K
    · refine contMDiffAt_const.mul ((hρ y).mul (ContMDiffAt.comp y (ContDiffAt.contMDiffAt ?_)
        (hφs.contMDiffAt (hS.mem_nhds hy))))
      obtain ⟨x, hx, rfl⟩ := hy
      rw [hφ x hx]
      exact hf.contDiffAt (hK.mem_nhds hx)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds fun h => hy (hρK h)] with z hz
      simp only [w, image_eq_zero_of_notMem_tsupport hz, zero_mul, mul_zero]
  refine ⟨transportSum q (fun _ : Unit => γ) fun _ => w, ⟨Unit, inferInstance, _, _,
    ⟨fun _ => hw, fun _ => ?_⟩, fun _ _ _ => rfl⟩, fun A hA => ⟨fun x hx => ?_, fun y hy => ?_⟩⟩
  · exact ((tsupport_mul_subset_right).trans (tsupport_mul_subset_left)).trans hρK
  · have h1 : γ.holonomy q A (p x) = (q 1)⁻¹ * segmentTransport (formPullback he p A) c x := by
      have h2 : γ.holonomy q A (p x) =
        (q 1)⁻¹ * segmentTransport (formPullback he p A) c (φ (p x)) := rfl
      rw [h2, hφ x hx]
    simp only [transportSum, Finset.univ_unique, Finset.sum_singleton, w, hφ x hx, h1]
    rw [mul_comm σ, mul_smul, ← smul_mul_assoc, hσ, one_mul]
  · have h1 : ρ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hρK h)
    simp [transportSum, w, h1]

end FurtherProofs.PropertyP
