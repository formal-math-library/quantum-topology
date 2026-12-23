/-
Smoothness of the full twists in a solid cylinder.
-/
import Canon.Published2.CylinderTwist
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Full twists in a solid cylinder: smoothness

A twist in a smoothly embedded cylinder is a local diffeomorphism off the wall of the cylinder.

## Main results

* `Published2.CylinderTwist.twistMap_injective`: a twist is injective.
* `Published2.CylinderTwist.isLocalDiffeomorphAt_twistMap`: smoothness off the wall.
-/

open Metric Set Topology
open scoped Manifold ContDiff

namespace Published2.CylinderTwist

variable {X : Type*} [TopologicalSpace X] {c : ℂ × ℝ → X} {φ : ℝ → ℝ} {k l : ℤ} {p : ℂ × ℝ}

/-- The turning is a diffeomorphism of `ℂ × ℝ`. -/
noncomputable def turnDiffeomorph (hφ : ContDiff ℝ ∞ φ) (k : ℤ) :
    (ℂ × ℝ) ≃ₘ⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) :=
  have h (k : ℤ) : ContDiff ℝ ∞ (turn φ k) := by
    have h1 : ContDiff ℝ ∞ fun p : ℂ × ℝ => ((2 * Real.pi * (k * φ p.2) : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (contDiff_const.mul (hφ.comp contDiff_snd)))
    have h2 : ContDiff ℝ ∞ fun p : ℂ × ℝ =>
        Complex.exp (((2 * Real.pi * (k * φ p.2) : ℝ) : ℂ) * Complex.I) :=
      (h1.mul contDiff_const).cexp
    exact (h2.mul contDiff_fst).prodMk contDiff_snd
  { toFun := turn φ k
    invFun := turn φ (-k)
    left_inv := fun p => by rw [turn_turn, neg_add_cancel, turn_zero]
    right_inv := fun p => by rw [turn_turn, add_neg_cancel, turn_zero]
    contMDiff_toFun := (h k).contMDiff
    contMDiff_invFun := (h (-k)).contMDiff }

variable (hc : IsOpenEmbedding c)

/-- A twist is injective. -/
theorem twistMap_injective : Function.Injective (twistMap hc φ k) :=
  Function.LeftInverse.injective (g := twistMap hc φ (-k)) fun y => by
    rw [twistMap_twistMap, neg_add_cancel, twistMap_zero]

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H X]

/-- Two maps that agree near a point are local diffeomorphisms there together. -/
theorem isLocalDiffeomorphAt_congr {f g : X → X} {x : X} (hf : IsLocalDiffeomorphAt I I ∞ f x)
    (h : g =ᶠ[𝓝 x] f) : IsLocalDiffeomorphAt I I ∞ g x := by
  obtain ⟨Φ, hx, hΦ⟩ := hf
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 h
  have hV : IsOpen (Φ.source ∩ U) := Φ.open_source.inter hUo
  have hW : IsOpen (Φ '' (Φ.source ∩ U)) :=
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hV inter_subset_left
  refine ⟨{
    toFun := Φ
    invFun := Φ.invFun
    source := Φ.source ∩ U
    target := Φ '' (Φ.source ∩ U)
    map_source' := fun y hy => mem_image_of_mem _ hy
    map_target' := by
      rintro _ ⟨y, hy, rfl⟩
      rwa [show Φ.invFun (Φ y) = y from Φ.left_inv' hy.1]
    left_inv' := fun y hy => Φ.left_inv' hy.1
    right_inv' := by
      rintro _ ⟨y, hy, rfl⟩
      exact Φ.right_inv' (Φ.map_source' hy.1)
    open_source := hV
    open_target := hW
    contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono inter_subset_left
    contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono (by
      rintro _ ⟨y, hy, rfl⟩
      exact Φ.map_source' hy.1) }, ⟨hx, hxU⟩, fun y hy => (hU y hy.2).trans (hΦ hy.1)⟩

/-- Near a point of the open cylinder a twist is given by a smooth inverse of the embedding. -/
theorem eventually_twistMap_eq (hs : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) I ∞ c p) (hp : ‖p.1‖ < 1) :
    ∀ᶠ z in 𝓝 (c p), ∀ φ k, twistMap hc φ k z = c (turn φ k (hs.localInverse z)) := by
  have hcont : ContinuousAt hs.localInverse (c p) := hs.localInverse_contMDiffAt.continuousAt
  have hb : ∀ᶠ z in 𝓝 (c p), ‖(hs.localInverse z).1‖ < 1 := by
    refine (hcont.fst.norm).eventually_lt continuousAt_const ?_
    rwa [hs.localInverse_left_inv hs.localInverse_mem_target]
  filter_upwards [hb, hs.localInverse_eventuallyEq_right] with z hz hz' φ k
  have hz'' : c (hs.localInverse z) = z := hz'
  conv_lhs => rw [← hz'']
  exact twistMap_apply hc hz

/-- A twist with a smooth profile in a smoothly embedded cylinder is a local diffeomorphism off the
wall. -/
theorem isLocalDiffeomorphAt_twistMap [T2Space X] (hs : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) I ∞ c)
    (hφ : IsProfile φ) {y : X}
    (hy : y ∉ c '' (sphere 0 1 ×ˢ Icc 0 1)) : IsLocalDiffeomorphAt I I ∞ (twistMap hc φ k) y := by
  by_cases h : y ∈ c '' (ball 0 1 ×ˢ univ)
  · obtain ⟨p, ⟨hp, -⟩, rfl⟩ := h
    have ht : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (turn φ k)
        ((hs p).localInverse (c p)) := (turnDiffeomorph hφ.1 k).isLocalDiffeomorph _
    exact isLocalDiffeomorphAt_congr
      (((hs p).localInverse_isLocalDiffeomorphAt.comp _ _ ht).comp _ _ (hs _))
      ((eventually_twistMap_eq hc (hs p) (mem_ball_zero_iff.1 hp)).mono fun _ hz => hz φ k)
  · exact isLocalDiffeomorphAt_congr ((Diffeomorph.refl I X ∞).isLocalDiffeomorph y)
      ((eventually_twistMap_eq_self hc h hy).mono fun _ hz => hz φ hφ k)

/-- The velocity of a curve does not vanish after a local diffeomorphism if it did not before. -/
theorem mfderiv_comp_ne_zero {f : X → X} {γ : ℝ → X} {t : ℝ}
    (hf : IsLocalDiffeomorphAt I I ∞ f (γ t)) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (h : mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) : mfderiv 𝓘(ℝ, ℝ) I (fun t => f (γ t)) t ≠ 0 := by
  have h' : mfderiv 𝓘(ℝ, ℝ) I (fun t => f (γ t)) t =
      (mfderiv I I f (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) I γ t) :=
    mfderiv_comp t (hf.mdifferentiableAt (by simp)) hγ
  rw [h']
  refine fun h0 => h (ContinuousLinearMap.ext fun v =>
    (hf.mfderivToContinuousLinearEquiv (by simp)).injective ?_)
  exact (DFunLike.congr_fun h0 v).trans (map_zero _).symm

end Smooth

end Published2.CylinderTwist
