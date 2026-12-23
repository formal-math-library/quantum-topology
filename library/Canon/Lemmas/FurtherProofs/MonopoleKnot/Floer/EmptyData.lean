/-
Data of the product of a surface and the circle without critical points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Oriented
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Structures
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.ProductSlice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.ProductDatum

/-!
# The product of a surface and the circle above the top degree

One metric of the product of a closed surface and the circle has data without critical points for
each spin-c structure whose first Chern class is greater on the surface than the negative Euler
characteristic.

## Main result

* `FurtherProofs.MonopoleKnot.exists_emptyData`
-/

open scoped Manifold ContDiff
open Set Manifold SeibergWitten MonopoleFloer
open Manifold3 (IsMappingTorusMap)
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- **The product of a surface and the circle above the top degree.** -/
theorem exists_emptyData {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) {h : ℕ}
    (hS : Surface.IsOfType S h 0 0) (hh : 1 ≤ h) :
    ∃ (K : FramedSlice) (oK : Manifold.Orientation (𝓡 3) K.Slice) (q : S × ℝ → K.Slice)
      (e : K.Slice ≃ₜ S × Circle) (θ : K.Slice → ℂ), K.metric.IsOriented oK ∧
      IsMappingTorusMap oS (Diffeomorph.refl (𝓡 2) S ∞) oK q ∧
      (∀ s x, e (q (s, x)) = (s, Circle.exp (-(2 * Real.pi * x)))) ∧ IsCircleMap θ ∧
      (∀ s x, θ (q (s, x)) = Complex.exp (2 * Real.pi * x * .I)) ∧
      ∀ v : (y : K.Slice) → TangentSpace (𝓡 3) y,
        ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
          (fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) K.Slice)) → (∀ y, v y ≠ 0) →
        h - 1 < |IsTuraevClass.degree oK K.isLocalFrameOn θ v| →
        ∃ D : K.FloerData, D.field = v ∧ IsEmpty D.CriticalClass := by
  obtain ⟨M, q, e, θ, hM, hq, he, hθ, hθq⟩ := exists_productSlice oS hS
  have h1 : BijOn q (univ ×ˢ Ico 0 1) univ := by
    convert hq.isPresentation.bijOn_Ico 0
    ext a
    simp
  borelize M.carrier
  obtain ⟨f, hf, N, ho, hN, hNθ, h2, -⟩ := exists_parallel_frame M.orientation hS hθ
    hq.isLocalDiffeomorph hq.apply_apply_add_one h1 hθq
  let K : FramedSlice := ⟨M.carrier, f, hf⟩
  have hK : K.metric.IsOriented M.orientation :=
    ⟨finrank_euclideanSpace_fin, fun x => if_pos ⟨_, funext fun i => by
      rw [Module.Basis.reindex_apply, IsLocalFrameOn.toBasisAt_coe]
      rfl, ho x⟩⟩
  refine ⟨K, M.orientation, q, e, θ, hK, hq, he, hθ, hθq, fun v hv h0 hd => ?_⟩
  have h3 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h4 := chernFlux_eq ho hθ.contMDiff hNθ hN.contMDiff_fieldOf hN.fieldOf_ne_zero
  obtain ⟨ξ, hξ, hp⟩ := hN.exists_not_isCriticalPoint hv h0 (by
    rw [h4, h2]
    exact mul_nonneg (by positivity) (sub_nonneg.2 h3)) (by
    rw [h4, h2, chernFlux_eq ho hθ.contMDiff hNθ hv h0, abs_mul, abs_of_pos (by positivity)]
    exact mul_lt_mul_of_pos_left hd (by positivity))
  have hE : IsEmpty (CriticalClass hf v (exactPerturbation hf ξ)) :=
    ⟨fun a => a.exists_rep.elim fun p _ => hp p.1 p.2⟩
  exact ⟨{
    field := v
    contMDiff_field := hv
    field_ne_zero := h0
    perturbation := exactPerturbation hf ξ
    isTame := isTame_exactPerturbation hξ
    isAdmissiblePerturbation := ⟨fun p h => (hp p h).elim, hE.elim, fun _ p h => (hp p h).elim⟩
    isIrreducible := fun p h => (hp p h).elim
    orientation := ⟨hv, h0, hE.elim, hE.elim, hE.elim⟩ }, rfl, ⟨fun a => hE.elim a.1⟩⟩

end FurtherProofs.MonopoleKnot
