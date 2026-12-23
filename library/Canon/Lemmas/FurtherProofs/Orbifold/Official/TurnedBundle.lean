/-
Bifold bundles with other frames.
-/
import Canon.Lemmas.TopologicalTheories.Excision.FrameHolonomy
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FrameChange

/-!
# Turning the frames of a bifold bundle

Smooth rotations of the frames of a bifold bundle are an isomorphism to another one.

## Main result

* `InstantonWeb.BifoldBundle.exists_isBundleIso`
-/

open scoped ContDiff Manifold
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation isRotation_star)
open FurtherProofs.Orbifold.Official (exists_isFrameChange)

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- **Rotations of the frames** are an isomorphism to a bundle. -/
theorem InstantonWeb.BifoldBundle.exists_isBundleIso (P : BifoldBundle A) {τ : FrameZeroForm A}
    (hτ : ∀ i, ContDiffOn ℝ ∞ (τ i) (A.domain i)) (hr : ∀ i, ∀ x ∈ A.domain i, IsRotation (τ i x)) :
    ∃ Q, P.IsBundleIso Q τ := by
  have h1 {i x} (hx : x ∈ A.domain i) := mul_star_of_isRotation (hr i x hx)
  refine ⟨{
    transition i j x y := τ j y * P.transition i j x y * star (τ i x)
    isRotation := fun i j x y hx hy e => isRotation_mul (isRotation_mul (hr j y hy.1)
      (P.isRotation i j x y hx hy e)) (isRotation_star (hr i x hx.1))
    transition_self := fun i x hx => by rw [P.transition_self i x hx, mul_one, h1 hx.1]
    transition_comp := fun i j l x y z hx hy hz e e' => by
      rw [← P.transition_comp i j l x y z hx hy hz e e']
      simp only [mul_assoc]
      rw [← mul_assoc (star (τ j y)), (hr j y hy.1).1, one_mul]
    exists_extension := fun i j U ψ hl => ?_
    nontrivial_action := fun i x hx s hs hs1 hsx hst U h hU hxU hh he h2 => ?_ }, hτ, hr,
      fun i j x y hx hy e => ?_⟩
  · obtain ⟨h, H⟩ := exists_isFrameChange P hl
    exact ⟨fun r => τ j (ψ r) * h r * star (τ i r), (((hτ j).comp hl.2.2.2.1 hl.2.2.1).clm_comp
      H.contDiffOn).clm_comp (contDiff_star.comp_contDiffOn ((hτ i).mono hl.2.1)), fun r hr' hf =>
        congrArg (τ j (ψ r) * · * star (τ i r)) (H.apply_eq hr' hf)⟩
  · have h3 : ContinuousOn (fun r => star (τ i (signAct s r)) * h r * τ i r) (U ∩ A.domain i) :=
      ((contDiff_star.continuous.comp_continuousOn ((hτ i).continuousOn.comp
        (contDiff_signAct s).continuous.continuousOn fun r hr => A.stable_domain i s hs hr.2)).mul
          (hh.mono inter_subset_left)).mul ((hτ i).continuousOn.mono inter_subset_right)
    refine P.nontrivial_action i x hx s hs hs1 hsx hst _ _ (hU.inter (A.isOpen_domain i)) ⟨hxU, hx⟩
      h3 (fun r hr' hreg => ?_) ?_
    · beta_reduce
      rw [he r hr'.1 hreg]
      simp only [mul_assoc]
      rw [(hr i r hr'.2).1, mul_one, ← mul_assoc, (hr i _ (A.stable_domain i s hs hr'.2)).1,
        one_mul]
    · beta_reduce
      rw [h2, hsx, mul_one, (hr i x hx).1]
  · show τ j y * P.transition i j x y * star (τ i x) * τ i x = _
    rw [mul_assoc, (hr i x hx.1).1, mul_one]
