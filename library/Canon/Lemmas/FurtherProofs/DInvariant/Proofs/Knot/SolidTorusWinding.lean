import Canon.Knot.Tube
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.Concordance
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-!
# Knots that wind around an axis

Let `M` be a 3-manifold with a continuous map `f : M → ℂ` that misses `0`, and let `K₀` be a knot
of `M` that `f` carries to the circle `t ↦ e^{it}`: the knot winds once around the axis `f = 0`.
The winding number around the axis gives two obstructions.

* A knot that is the image under a tube of a closed curve of the coordinates `ℝ × ℂ` is contractible
  in `M`, so it is not isotopic to `K₀`
  (`FurtherProofs.DInvariant.Knot.Tube.not_isotopic_of_winding`).
* No tube around a knot isotopic to `K₀` is zero-framed: the parallel of the tube is freely
  homotopic to `K₀`, so it winds once around the axis and is not null-homologous in the complement
  of the knot (`FurtherProofs.DInvariant.Knot.Tube.not_isZeroFramed_of_winding`).

The example is the open solid torus `FurtherProofs.DInvariant.Knot.SphereTube.solidTorus`, the
3-sphere without the great circle `z₁ = 0`, with `f` the first complex coordinate. Its core
`FurtherProofs.DInvariant.Knot.SphereTube.solidTorusCore` is the great circle `z₂ = 0`, and the
standard tube of the great circle lies in it
(`FurtherProofs.DInvariant.Knot.SphereTube.solidTorusTube`).

The file also has `FurtherProofs.DInvariant.Knot.Tube.restrict`: a tube all of whose points lie in
an open subset `U`, as a tube in the manifold `U`. -/

open scoped Manifold ContDiff unitInterval

open Metric

noncomputable section

namespace FurtherProofs.DInvariant.Knot

open _root_.Knot

open FurtherProofs.DInvariant

namespace Tube

open _root_.Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- A tube of a link of `M` all of whose points lie in the open subset `U`, as a tube of the
restricted link in the manifold `U`. -/
def restrict (T : Tube L) (U : TopologicalSpace.Opens M) (hL : ∀ i t, L i t ∈ U)
    (hT : ∀ i p, T i p ∈ U) : Tube (L.restrict U hL) where
  toFun i p := ⟨T i p, hT i p⟩
  contMDiff' i :=
    (ContMDiff.subtypeVal_comp_iff U fun p => (⟨T i p, hT i p⟩ : U)).1 (T.contMDiff i)
  periodic' i t w := Subtype.ext (T.periodic i t w)
  mfderiv_injective' i p := by
    have hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ fun p => (⟨T i p, hT i p⟩ : U) :=
      (ContMDiff.subtypeVal_comp_iff U fun p => (⟨T i p, hT i p⟩ : U)).1 (T.contMDiff i)
    have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3)
        (fun p => (⟨T i p, hT i p⟩ : U)) p := (hf.mdifferentiable (by simp)) p
    have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : U → M) ⟨T i p, hT i p⟩ :=
      ((contMDiff_subtype_val (n := ∞) (U := U)).mdifferentiable (by simp)) _
    have h3 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3)
        ((Subtype.val : U → M) ∘ fun p => (⟨T i p, hT i p⟩ : U)) p =
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) ⟨T i p, hT i p⟩).comp
          (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun p => (⟨T i p, hT i p⟩ : U)) p) :=
      mfderiv_comp p h2 h1
    have h4 : ((Subtype.val : U → M) ∘ fun p => (⟨T i p, hT i p⟩ : U)) = T i := rfl
    rw [h4] at h3
    intro v w hvw
    apply T.mfderiv_injective i p
    rw [h3]
    show (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) ⟨T i p, hT i p⟩)
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun p => (⟨T i p, hT i p⟩ : U)) p v) =
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) ⟨T i p, hT i p⟩)
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun p => (⟨T i p, hT i p⟩ : U)) p w)
    rw [hvw]
  injective' i j s t w w' h := T.injective (congrArg Subtype.val h)
  core' i t := Subtype.ext (T.core i t)

end Tube

end FurtherProofs.DInvariant.Knot
