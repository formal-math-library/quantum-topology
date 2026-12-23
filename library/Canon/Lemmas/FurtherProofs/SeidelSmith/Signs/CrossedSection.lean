/-
Strips in a submanifold along which two subsets cross in the normal directions.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockField
import Canon.Lemmas.FloerApplications.Sutured.OpenSubsetReps
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.DiscsInSubmanifold

/-!
# Crossed sections

A submanifold `Z` of `X` meets two subsets of `X` in subsets of `Z`.  Its normal bundle has a
complex frame in which the tangent spaces of the two subsets are, in the normal directions, `ℝ^n`
and `ℝ^n` turned by constant angles, none a multiple of `π`.  A strip in `Z` with a frame along it is then one
in `X`, and its operator is that in `Z` with a constant invertible operator added.

## Main definitions

* `SeidelSmith.crossedFrame`: the frames of the tangent spaces of `X` at the points of `Z`.
* `SeidelSmith.IsCrossedSection`: the submanifold and its normal frame.
* `SeidelSmith.crossedClass`, `SeidelSmith.crossedRep`: classes and representatives in `X`.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d n m : ℕ} (e : FibreSplitting d n m) {Z X : Type*} [TopologicalSpace Z]
  [ChartedSpace (Fin d → ℂ) Z] [TopologicalSpace X] [ChartedSpace (Fin m → ℂ) X]

/-- The tangent space of `X` at the point `j z` in the frame made of the differential of `j` and the
normal frame `N z`. -/
def crossedFrame (j : Z → X) (N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)) (z : Z) :
    (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
  let D : (Fin d → ℂ) →L[ℝ] (Fin m → ℂ) := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) j z
  D.comp e.fst + (N z).comp e.snd

omit [ChartedSpace (Fin d → ℂ) Z] [ChartedSpace (Fin m → ℂ) X] in
/-- The class in `X` of a class of discs in `Z`. -/
def crossedClass {j : C(Z, X)} {Aα Aβ : Set Z} {Tα Tβ : Set X} (hα : MapsTo j Aα Tα)
    (hβ : MapsTo j Aβ Tβ) {x y : Z} (φ : WhitneyClass Aα Aβ x y) :
    WhitneyClass Tα Tβ (j x) (j y) :=
  Quot.map (fun u : {u : C(closedBall (0 : ℂ) 1, Z) // IsWhitneyDisk Aα Aβ x y u} =>
      ⟨j.comp u.1, MaslovTransport.isWhitneyDisk_comp j hα hβ rfl rfl u.2⟩)
    (fun _ _ h => MaslovTransport.homotopicWith_comp j hα hβ rfl rfl h) φ

/-- The representative in `X` of a representative in `Z`: the normal frame turns by the angles from
the one edge to the other. -/
def crossedRep (c : Fin n → ℝ) (j : Z → X) (N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ))
    (r : StripRep d Z) : StripRep m X :=
  (fun p => j (r.map p),
    fun p => (crossedFrame e j N (r.map p)).comp
      (blockMap e (r.frame p) (TR.endRotation c p.1)),
    fun p => (blockMap e (r.coframe p) (TR.endRotation c (-p.1))).comp
      (Ring.inverse (crossedFrame e j N (r.map p))),
    fun p => blockMap e (r.potential p) (diagI c))

variable [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X]

/-- The map `j` with the normal frame `N` is a crossed section with the angles `c`: it carries the
structures `J'` to `J`, the frame is complex linear, and the tangent spaces of `Tα` and `Tβ` are
those of `Aα` and `Aβ` with real normal vectors, for `Tα` turned by the angles. -/
structure IsCrossedSection (c : Fin n → ℝ) (j : C(Z, X)) (N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ))
    (J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z) (J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X)
    (Aα Aβ : Set Z) (Tα Tβ : Set X) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ j
  contMDiff_normal : ContMDiff (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin m → ℂ).tangent ∞
    fun a : Z × (Fin n → ℂ) => (⟨j a.1, N a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin m → ℂ) X)
  isUnit : ∀ z, IsUnit (crossedFrame e j N z)
  isGeneric : IsGeneric c
  mapsTo_fst : MapsTo j Aα Tα
  mapsTo_snd : MapsTo j Aβ Tβ
  intertwinesPaths : IntertwinesPaths j J' J
  normal_smul_I : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z w, N z (Complex.I • w) = J s (j z) (N z w)
  tangent_fst : ∀ z ∈ Aα, tangentVectors Tα (j z) = crossedFrame e j N z ''
    {u | e.fst u ∈ tangentVectors Aα z ∧ e.snd u ∈ TR.endRotation c 1 '' realVectors n}
  tangent_snd : ∀ z ∈ Aβ, tangentVectors Tβ (j z) = crossedFrame e j N z ''
    {u | e.fst u ∈ tangentVectors Aβ z ∧ e.snd u ∈ realVectors n}

end SeidelSmith
