/-
Systems of orientations in a crossed section.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedSection

/-!
# Systems of orientations in a crossed section

A system of orientations for two subsets of a manifold gives signs to the strips in a crossed
section: that of a strip with a frame is the sign of the same strip in the manifold.

## Main definitions

* `SeidelSmith.IsCrossedSection.point`: a common point, in the manifold.
* `SeidelSmith.IsCrossedSection.IsRestriction`: the system of the section is that of the manifold.
-/

open Set HeegaardFloer FarFloer.Signs FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d n m : ℕ} {e : FibreSplitting d n m} {Z X : Type*} [TopologicalSpace Z]
  [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) X] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] {c : Fin n → ℝ} {j : C(Z, X)}
  {N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X} {Aα Aβ : Set Z} {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X)}

/-- A common point of the subsets of a crossed section, in the manifold. -/
def IsCrossedSection.point (h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ) (x : ↥(Aα ∩ Aβ)) :
    ↥(Tα ∩ Tβ) :=
  ⟨j x, h.mapsTo_fst x.2.1, h.mapsTo_snd x.2.2⟩

/-- The system `o'` of orientations in the section is that of the manifold, `o`. -/
def IsCrossedSection.IsRestriction (h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ)
    (o : CoherentOrientation 𝒥 Tα Tβ)
    (o' : CoherentOrientation ({J'} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)) Aα Aβ) : Prop :=
  ∀ (x y : ↥(Aα ∩ Aβ)) (φ : WhitneyClass Aα Aβ x.1 y) (r : StripRep d Z) (b : StripBorder d),
    o'.sign φ J' r b = o.sign (x := h.point x) (y := h.point y)
      (crossedClass h.mapsTo_fst h.mapsTo_snd φ) J (crossedRep e c j N r) (liftBorder e b)

end SeidelSmith
