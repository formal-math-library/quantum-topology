/-
Data of the product of a surface and the circle with one critical class.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FloerData
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.ProductSlice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.ProductDatum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.TopFamilies

/-!
# The ends of the tubes

The product of a surface and the circle has a metric for which one spin-c structure of top degree
has data with one critical class, and all others have data without critical points.

## Main results

* `FurtherProofs.MonopoleKnot.exists_isTubeDatum`
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- **The product of a surface and the circle** has data with one critical class. -/
theorem exists_isTubeDatum {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (oS : Manifold.Orientation (𝓡 2) S) {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) :
    ∃ (K : FramedSlice) (D : K.FloerData), IsTubeDatum oS ((2 * g - 2 : ℤ) / 2) D := by
  obtain ⟨M, q, e, θ, hM, hq, he, hθ, hθq⟩ := exists_productSlice oS hS
  have h1 : BijOn q (univ ×ˢ Ico 0 1) univ := by
    convert hq.isPresentation.bijOn_Ico 0
    ext a
    simp
  borelize M.carrier
  obtain ⟨f, hf, ξ, v, hv, ho, hξ, hvs, hvθ, -, hne, hall⟩ :=
    exists_exactPerturbation_of_product hS (o := M.orientation) hθ hq.isLocalDiffeomorph
      hq.apply_apply_add_one h1 hθq hg
  let K : FramedSlice := ⟨M.carrier, f, hf⟩
  have hg0 : (2 * g - 2 : ℤ) ≠ 0 := by omega
  -- the data of each structure for this metric
  have hdata {w : (y : K.Slice) → TangentSpace (𝓡 3) y}
      (hw : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) w)
      (hws : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun y => (⟨y, w y⟩ : TangentBundle (𝓡 3) K.Slice)))
      (h : HasChernValue M.orientation (Manifold.VectorFieldClass.mk w hw) θ (2 * g - 2)) :
      ∃ N : K.FloerData, N.field = w ∧
        Nonempty (N.CriticalClass ≃ CriticalClass hf w (exactPerturbation hf ξ)) := by
    refine exists_floerData_of_exact (K := K) ho hws hw.2.1 hθ.contMDiff hθ.norm_eq_one
      (fun h0 => hg0 ?_) hξ fun p hp =>
        ⟨((hall w hw hws h).2 p hp).1, ((hall w hw hws h).2 p hp).2.1⟩
    have h1 := hasChernValue_eq_degree h hf ho hw rfl hws
    rw [h0, mul_zero] at h1
    exact_mod_cast h1
  obtain ⟨D, hDv, ⟨ψ⟩⟩ := hdata hv hvs hvθ
  have := (hall v hv hvs hvθ).1
  refine ⟨K, D, ⟨ψ.symm hne.some, fun b => ψ.injective (Subsingleton.elim _ _)⟩, M.orientation, q,
    e, θ, FramedSlice.isOriented_of_orientation_eq ho, hq, he, hθ, hθq, fun w hws h0 hw => ?_⟩
  have hw' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) w :=
    ⟨hws.continuous, h0, fun x hx => by
      simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx⟩
  have h2 : HasChernValue M.orientation (Manifold.VectorFieldClass.mk w hw') θ (2 * g - 2) :=
    ⟨f, hf, w, hw', ho, rfl, hws, hθ.contMDiff, hθ.norm_eq_one, by
      change _ = 2 * IsTuraevClass.degree M.orientation K.isLocalFrameOn θ w
      rw [hw]
      ring⟩
  by_cases h3 : Manifold.VectorFieldClass.mk w hw' = .mk v hv
  · exact .inl (hDv ▸ Quotient.exact h3)
  · obtain ⟨D', rfl, ⟨φ⟩⟩ := hdata hw' hws h2
    exact .inr ⟨D', (SmoothEulerStructure.relativeVectorFieldSetoid (𝓡 3) K.Slice).refl ⟨_, hw'⟩,
      ⟨fun a => (φ a).exists_rep.elim fun p _ => h3 ((hall _ hw' hws h2).2 p.1 p.2).2.2⟩⟩

end FurtherProofs.MonopoleKnot
