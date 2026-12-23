/-
Regularity of holomorphic curves for generic structures.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.CriticalFrames
import Canon.Lemmas.FloerApplications.Taubes.Regularity.CurveIndex
import Canon.Lemmas.FloerApplications.Taubes.Regularity.FramedFunctions
import Canon.Lemmas.FloerApplications.Taubes.Regularity.GenericParameters
import Canon.Lemmas.FloerApplications.Taubes.Regularity.LocalAddition
import Canon.Lemmas.FloerApplications.Taubes.Regularity.NearCurves
import Canon.Lemmas.FloerApplications.Taubes.Regularity.SecondCountable
import Canon.Lemmas.FloerApplications.Taubes.Regularity.TwoSolutions

/-!
# Regularity for generic structures

For a nondegenerate contact form and a generic compatible structure, every holomorphic curve that is
not a cylinder over a closed orbit has positive index, and if it is immersed and has index one, then
its normal operator is onto.

## Main results

* `FarFloer.Taubes.exists_isGδ_regular`: the generic structures.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold3 Metric Set
open SingularInstanton (Border)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M}

/-- **Regularity**: for generic structures curves that are not cylinders have positive index, and
the normal operators of the immersed ones of index one are onto. -/
theorem exists_isGδ_regular [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) :
    ∃ G : Set {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}, IsGδ G ∧ Dense G ∧
      ∀ J ∈ G, ∀ v : Parametrisation M, v.IsCurve α J.1 → ¬ IsOrbitCylinder α v →
        (∀ m, HasCurveIndex α J.1 v m → 1 ≤ m) ∧
        ((∀ z ∈ v.interior, Function.Injective (curveDeriv v z)) →
          ∀ f : Border (SectionAlong fun _ : Unit => v) (FormAlong fun _ : Unit => v),
            f.IsFraming (normalOperator α J.1 (fun _ : Unit => v) 0)
              (normalSections α J.1 fun _ : Unit => v) (normalTargets α J.1 fun _ : Unit => v)
              (normalForms fun _ : Unit => v) → f.n = f.m + 1 →
            ∀ g ∈ normalTargets α J.1 fun _ : Unit => v,
              ∃ ξ ∈ normalSections α J.1 fun _ : Unit => v,
                normalOperator α J.1 (fun _ : Unit => v) 0 ξ = g) := by
  have := GaugeAnalysis.CompatibleStructure.baireSpace (α := α)
  have := secondCountableTopology_compatibleStructures (α := α)
  obtain ⟨E, hE⟩ := exists_isLocalAddition (M := M)
  obtain ⟨N, ι, hι, hι1, hι2⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  obtain ⟨t, ht2, ht⟩ := exists_nearTopology hα hn hι hι2
  obtain ⟨G₁, hG₁, hGd₁, h1⟩ := exists_isGδ_of_nhds_iUnion (f := Prod.fst)
    (C := {s : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J} ×
      {v : Parametrisation M // ∃ J, IsCompatibleStructure α J ∧ v.IsCurve α J} |
        s.2.1.IsCurve α s.1.1 ∧ ¬ IsOrbitCylinder α s.2.1 ∧
          ∃ m ≤ 0, HasCurveIndex α s.1.1 s.2.1 m}) <| by
    rintro ⟨J, v, hv'⟩ ⟨hvJ, h0, m, hm0, hm⟩
    change v.IsCurve α J.1 at hvJ
    change HasCurveIndex α J.1 v m at hm
    obtain ⟨σ, l, e, X, T, A, hv⟩ := exists_isTransverseFrame hα hn hvJ
    obtain ⟨τ, hτ⟩ := hv.exists_isCriticalFamily hα hn
    have := hvJ.1
    have := hvJ.2.1
    have := hvJ.2.2.2.1
    obtain ⟨n, hn'⟩ := exists_hasSurfaceIndex (hX := hv.isSurfaceField) hv.isSurfacePotential
    have hnm := hv.add_two_mul_le hα hn hn' hm
    obtain ⟨N, hN, h1⟩ := hv.exists_nhds_nowhereDense hα hn hE hι hι1.injective hι2 ht hτ h0 hn'
      (by push_cast; omega)
    exact ⟨N, hN, fun _ => _, fun _ => h1, subset_iUnion_of_subset 0
      (image_mono fun s hs => ⟨hs.1, hs.2.1⟩)⟩
  obtain ⟨G₂, hG₂, hGd₂, h2⟩ := exists_isGδ_of_nhds_iUnion (f := Prod.fst)
    (C := {s : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J} ×
      {v : Parametrisation M // ∃ J, IsCompatibleStructure α J ∧ v.IsCurve α J} |
        s.2.1.IsCurve α s.1.1 ∧ ¬ IsOrbitCylinder α s.2.1 ∧ HasTwoSolutions α s.1.1 s.2.1 ∧
          ∃ σ l e X T A, IsFramedCurve α s.1.1 s.2.1 σ l e X T A ∧
            HasSurfaceIndex s.2.1 σ X T 1}) <| by
    rintro ⟨J, v, hv'⟩ ⟨hvJ, h0, -, σ, l, e, X, T, A, hv, hi⟩
    obtain ⟨N, hN, D, hD, h2⟩ := IsFramedCurve.exists_nhds_meagre (J := J) (v := v) hα hn hE hι
      hι1.injective hι2 ht hv h0 hi
    exact ⟨N, hN, D, hD, fun _ ⟨s, hs, hs'⟩ => h2 ⟨s, ⟨hs.1, hs.2.1, hs.2.2.2.1⟩, hs'⟩⟩
  refine ⟨G₁ ∩ G₂, hG₁.inter hG₂, hGd₁.inter_of_Gδ hG₁ hG₂ hGd₂, fun J hJ v hv h0 =>
    ⟨fun m hm => ?_, fun hi f hf hfn => ?_⟩⟩
  · by_contra! h
    exact h1 (J, ⟨v, J.1, J.2, hv⟩) ⟨hv, h0, m, by omega, hm⟩ hJ.1
  · by_contra hon
    obtain ⟨σ, l, e, X, T, A, hF⟩ := exists_isFramedCurve hα hn J.2 hv hi
    have := hv.2.1
    obtain ⟨h3, h4, h5⟩ := hF.bijOn hα hn J.2
    have h6 := hasSurfaceIndex_of_isFraming hα J.2 hF.ne_zero hF.isSurfaceField.ne_zero
      (fun f hf => hF.normalOperator_eq f hf.2.1) h3 h4 h5 hf
    rw [hfn, Nat.cast_add, Nat.cast_one, add_sub_cancel_left] at h6
    exact h2 (J, ⟨v, J.1, J.2, hv⟩) ⟨hv, h0, exists_pair_of_hasSurfaceIndex hα J.2 hF.ne_zero
      (fun f hf => hF.normalOperator_eq f hf.2.1) h3 h4 h6 hon, σ, l, e, X, T, A, hF, h6⟩ hJ.2

end FarFloer.Taubes
