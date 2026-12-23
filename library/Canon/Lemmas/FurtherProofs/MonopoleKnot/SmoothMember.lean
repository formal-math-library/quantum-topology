/-
Classes of vector fields have smooth members.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.ChernExists

/-!
# Classes of vector fields have smooth members

* `FurtherProofs.MonopoleKnot.exists_contMDiff_mk_eq`: the smooth member.
-/

open scoped Manifold ContDiff
open Set
namespace FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {θ : Y → ℂ}

/-- Each class of fields has a smooth member. -/
theorem exists_contMDiff_mk_eq {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    ∃ (u : (x : Y) → TangentSpace (𝓡 3) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧ Manifold.VectorFieldClass.mk u hu = s := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quotient.exists_rep s
  exact FloerAnalysis.SpinAdmissible.exists_contMDiff_field he hu

end FurtherProofs.MonopoleKnot
