/-
The plane over a torus with marked loop classes.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.LatticeCell
import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.Manifold.CircleExp
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Instances.Sphere
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Topology.Homotopy.Lifting

/-!
# The plane over a torus

Coordinates of a torus and a unimodular change of basis give a covering of it by the plane whose
fibres are the translates of the Gaussian integers.  A regular path of the torus lifts to a regular
path of the plane.

## Main results

* `FloerTheory.BorderedUniqueness.Baer.exists_torusCover`: the covering.
* `FloerTheory.BorderedUniqueness.Baer.exists_smoothLift`: lifts of paths.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace FloerTheory.BorderedUniqueness.Baer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- The plane as a product of two lines. -/
private def planeProd : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ (ℝ × ℝ) where
  toEquiv := Complex.equivRealProd
  contMDiff_toFun := Complex.reCLM.contDiff.contMDiff.prodMk Complex.imCLM.contDiff.contMDiff
  contMDiff_invFun := Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
    (contMDiff_fst.prodMk_space contMDiff_snd)

/-- **The covering.** -/
theorem exists_torusCover (ψ : Y ≃ₘ^∞⟮𝓘(ℝ, ℂ), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle)) (P : Y)
    (L : ℂ ≃L[ℝ] ℂ) (hL : ∀ z, L z ∈ lattice ↔ z ∈ lattice) :
    ∃ π : ℂ → Y, IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ π ∧ IsCoveringMap π ∧ π 0 = P ∧
      (∀ a b, π a = π b ↔ a - b ∈ lattice) ∧
      ∀ z, ψ (π z) = (Circle.exp (2 * Real.pi * (L z).re) * (ψ P).1,
        Circle.exp (2 * Real.pi * (L z).im) * (ψ P).2) := by
  have h2π : 2 * Real.pi ≠ 0 := by positivity
  let R : Circle → Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle := fun a =>
    { toEquiv := Equiv.mulRight a
      contMDiff_toFun := contMDiff_mul_right
      contMDiff_invFun := contMDiff_mul_right }
  let T : (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle) :=
    (R (ψ P).1).prodCongr (R (ψ P).2)
  let Ld : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ := L.toDiffeomorph
  let E : ℝ × ℝ → Circle × Circle :=
    Prod.map (fun t => Circle.exp (2 * Real.pi * t)) fun t => Circle.exp (2 * Real.pi * t)
  have hE : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) ∞ E :=
    (Manifold.isLocalDiffeomorph_circleExp_mul h2π).prodMap
      (Manifold.isLocalDiffeomorph_circleExp_mul h2π)
  let a : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ (ℝ × ℝ) := Ld.trans planeProd
  let b := T.trans ψ.symm
  refine ⟨b ∘ E ∘ a, fun z => ?_, ?_, ?_, fun z w => ?_, fun z => ?_⟩
  · exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) Y
      (IsLocalDiffeomorphAt.comp ((𝓡 1).prod (𝓡 1)) (Circle × Circle)
        (a.isLocalDiffeomorph z) (hE (a z))) (b.isLocalDiffeomorph _)
  · have hexp : IsCoveringMap fun t : ℝ => Circle.exp (2 * Real.pi * t) :=
      Circle.isCoveringMap_exp.comp_homeomorph (Homeomorph.mulLeft₀ _ h2π)
    exact ((hexp.prodMap hexp).comp_homeomorph a.toHomeomorph).homeomorph_comp b.toHomeomorph
  · show ψ.symm (T (E (a 0))) = P
    have h0 : a 0 = (0, 0) := Prod.ext (by show (L 0).re = 0; simp) (by show (L 0).im = 0; simp)
    rw [h0]
    have h1 : T (E (0, 0)) = ψ P := Prod.ext (by show Circle.exp _ * _ = _; simp)
      (by show Circle.exp _ * _ = _; simp)
    rw [h1, ψ.symm_apply_apply]
  · have hre : ∀ z, E (a z) = (Circle.exp (2 * Real.pi * (L z).re),
      Circle.exp (2 * Real.pi * (L z).im)) := fun z => rfl
    have hint : ∀ x y : ℝ, Circle.exp (2 * Real.pi * x) = Circle.exp (2 * Real.pi * y) ↔
        ∃ m : ℤ, (m : ℝ) = x - y := fun x y => by
      rw [Circle.exp_eq_exp]
      refine exists_congr fun m => ⟨fun h => ?_, fun h => ?_⟩
      · refine mul_left_cancel₀ h2π ?_
        linarith
      · rw [h]; ring
    show b (E (a z)) = b (E (a w)) ↔ _
    have hb : b (E (a z)) = b (E (a w)) ↔ E (a z) = E (a w) :=
      ⟨fun h => b.injective h, congrArg _⟩
    rw [hb, hre, hre, Prod.ext_iff, hint, hint, ← hL, map_sub]
    exact Iff.rfl
  · show ψ (ψ.symm (T (E (a z)))) = _
    rw [ψ.apply_symm_apply]
    rfl

/-- A regular path lifts to a regular path. -/
theorem exists_smoothLift [IsManifold 𝓘(ℝ, ℂ) ∞ Y] {π : ℂ → Y}
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ π) (hcov : IsCoveringMap π) {ε : ℝ} (hε : 0 < ε)
    {Γ : ℝ → Y} (hΓ : ∀ t ∈ Ioo (-ε) (1 + ε), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ Γ t ∧
      mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) Γ t ≠ 0) (h0 : Γ 0 = π 0) :
    ∃ θ : ℝ → ℂ, θ 0 = 0 ∧ ∀ t ∈ Ioo (-(ε / 2)) (1 + ε / 2),
      π (θ t) = Γ t ∧ ContDiffAt ℝ ∞ θ t ∧ deriv θ t ≠ 0 := by
  have hle : -(ε / 2) ≤ 1 + ε / 2 := by linarith
  set p : ℝ → ℝ := fun t => (projIcc (-(ε / 2)) (1 + ε / 2) hle t : ℝ)
  have hp : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hpm : ∀ t, p t ∈ Ioo (-ε) (1 + ε) := fun t => by
    obtain ⟨h1, h2⟩ := (projIcc (-(ε / 2)) (1 + ε / 2) hle t).2
    exact ⟨by linarith, by linarith⟩
  have hc : Continuous (Γ ∘ p) := continuous_iff_continuousAt.2 fun t =>
    ((hΓ _ (hpm t)).1.continuousAt).comp hp.continuousAt
  obtain ⟨θ, ⟨hθ0, hθ⟩, -⟩ := hcov.existsUnique_continuousMap_lifts ⟨Γ ∘ p, hc⟩ (0 : ℝ) (0 : ℂ)
    (by
      show π 0 = Γ (projIcc (-(ε / 2)) (1 + ε / 2) hle 0 : ℝ)
      rw [projIcc_of_mem hle ⟨by linarith, by linarith⟩]
      exact h0.symm)
  refine ⟨θ, hθ0, fun t ht => ?_⟩
  have hid : ∀ u ∈ Ioo (-(ε / 2)) (1 + ε / 2), π (θ u) = Γ u := fun u hu => by
    refine (congrFun hθ u).trans ?_
    show Γ (projIcc (-(ε / 2)) (1 + ε / 2) hle u : ℝ) = Γ u
    rw [projIcc_of_mem hle (Ioo_subset_Icc_self hu)]
  obtain ⟨hs, hd⟩ := hΓ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨Φ, hθt, hΦ⟩ := hπ (θ t)
  have hev : (θ : ℝ → ℂ) =ᶠ[𝓝 t] fun u => Φ.symm (Γ u) := by
    filter_upwards [θ.continuous.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hθt),
      Ioo_mem_nhds ht.1 ht.2] with u hu hu'
    rw [← hid u hu', hΦ hu]
    exact (Φ.left_inv' hu).symm
  have htgt : Γ t ∈ Φ.target := by
    rw [← hid t ht, hΦ hθt]
    exact Φ.map_source' hθt
  have hθs : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ θ t :=
    ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds htgt)).comp t
      hs).congr_of_eventuallyEq hev
  have hsm := contMDiffAt_iff_contDiffAt.1 hθs
  refine ⟨hid t ht, hsm, fun h => hd ?_⟩
  have he : Γ =ᶠ[𝓝 t] π ∘ θ :=
    mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun u hu => (hid u hu).symm
  have h0' : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) θ t = 0 := by
    rw [mfderiv_eq_fderiv]
    have hh := (hsm.differentiableAt (by simp)).hasDerivAt
    rw [h] at hh
    rw [hh.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.ext_ring (by simp; rfl)
  rw [he.mfderiv_eq, mfderiv_comp t ((hπ.contMDiff _).mdifferentiableAt (by simp))
    (hθs.mdifferentiableAt (by simp)), h0']
  exact ContinuousLinearMap.comp_zero _

end FloerTheory.BorderedUniqueness.Baer

end
