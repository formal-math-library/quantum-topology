/-
Values of the first Chern class exist.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.ChernExists
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.TwiceDegree
import Canon.Lemmas.HeegaardFloer.ChernPairingUnique
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame
import Canon.MonopoleFloer.SuturedHomology

/-!
# Values of the first Chern class exist

A closed connected oriented three-manifold has a positive frame, and each class of fields has a
smooth member, so the first Chern class of each spin-c structure has a value on the surface dual to
any smooth map to the circle.  It is zero for the exponential of a real function.

## Main results

* `FurtherProofs.MonopoleKnot.exists_hasChernValue`, `hasChernValue_exp`
-/

open scoped Manifold ContDiff Real
open Set MonopoleFloer SeibergWitten
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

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

/-- **The first Chern class has a value on each surface dual to a map to the circle.** -/
theorem exists_hasChernValue [ConnectedSpace Y] (o : Manifold.Orientation (𝓡 3) Y)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) (hθ : IsCircleMap θ) : ∃ k, HasChernValue o s θ k := by
  obtain ⟨e⟩ := SurgeryFrame.nonempty_orientedFrame o
  obtain ⟨u, hu, hus, hs⟩ := exists_contMDiff_mk_eq e.isFrame s
  obtain ⟨k, hk⟩ := FloerAnalysis.SpinAdmissible.exists_int_two_mul_degree o e.isFrame e.positive
    hθ.contMDiff hθ.norm_eq_one hus hu.2.1
  exact ⟨k, e.toFun, e.isFrame, u, hu, e.positive, hs, hus, hθ.contMDiff, hθ.norm_eq_one, hk⟩

/-- **The value is zero on the surface dual to the exponential of a real function.** -/
theorem hasChernValue_exp [ConnectedSpace Y] (o : Manifold.Orientation (𝓡 3) Y)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) {F : Y → ℝ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ F) :
    HasChernValue o s (fun y => Complex.exp (F y * .I)) 0 := by
  obtain ⟨e⟩ := SurgeryFrame.nonempty_orientedFrame o
  obtain ⟨u, hu, hus, hs⟩ := exists_contMDiff_mk_eq e.isFrame s
  have h := IsCircleMap.exp hF
  have h2 : (fun y => Complex.exp (F y * .I)) =
      fun y => Complex.exp (2 * π * (F y / (2 * π) : ℝ) * Complex.I) := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    funext y
    congr 2
    push_cast
    field_simp
  refine ⟨e.toFun, e.isFrame, u, hu, e.positive, hs, hus, h.contMDiff, h.norm_eq_one, ?_⟩
  rw [h2, degree_exp_eq_zero o e.isFrame e.positive (hF.div_const _) (h2 ▸ h.contMDiff) hus hu.2.1]
  simp

end FurtherProofs.MonopoleKnot
