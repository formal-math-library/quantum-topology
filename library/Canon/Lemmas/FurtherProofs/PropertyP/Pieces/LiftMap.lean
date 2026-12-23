/-
Maps to coverings of open parts of framed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.RootSpace
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.OpenCover

/-!
# Maps to coverings

A point of the covering on which two functions have square roots is a point of the manifold with
square roots of the functions at this point.  So a smooth map to the manifold with continuous square
roots of the functions along it is a smooth map to the covering.

## Main definitions

* `FurtherProofs.PropertyP.IsLabelling.root`: the square roots on the covering.

## Main results

* `FurtherProofs.PropertyP.IsLabelling.exists_lift`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.IsLabelling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] {e : Fin 4 → (w : W) → TangentSpace I w}
  {A : Fin 2 → W → ℂ} {U : Opens W}

variable (hA : IsLabelling I A U) (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ)

/-- The square root of the function `i` on the covering. -/
def root (i : Fin 2) (x : hA.piece hE he) : ℂ :=
  haveI := sigmaCompactSpace_opens I U
  hA.rootData.root i ((hA.rootData.toPiece hE (isLocalFrameOn_restrict he U)).symm x)

variable {hA hE he}

theorem root_sq (i : Fin 2) (x : hA.piece hE he) :
    hA.root hE he i x ^ 2 = A i (hA.base hE he x) :=
  haveI := sigmaCompactSpace_opens I U
  RootData.root_sq i _

theorem root_ne_zero (i : Fin 2) (x : hA.piece hE he) : hA.root hE he i x ≠ 0 :=
  haveI := sigmaCompactSpace_opens I U
  RootData.root_ne_zero i _

theorem continuous_root (i : Fin 2) : Continuous (hA.root hE he i) :=
  haveI := sigmaCompactSpace_opens I U
  (RootData.continuous_root i).comp
    (hA.rootData.toPiece hE (isLocalFrameOn_restrict he U)).symm.continuous

theorem root_smul (g : Fin 2 → ℤˣ) (i : Fin 2) (x : hA.piece hE he) :
    hA.root hE he i (g • x) = (g i : ℤ) * hA.root hE he i x :=
  haveI := sigmaCompactSpace_opens I U
  (congrArg (hA.rootData.root i) (RootData.toPiece_symm_smul g x)).trans (RootData.root_smul g i _)

/-- A point of the covering is given by a point of the manifold and square roots. -/
theorem ext {x y : hA.piece hE he} (h : hA.base hE he x = hA.base hE he y)
    (h' : ∀ i, hA.root hE he i x = hA.root hE he i y) : x = y :=
  haveI := sigmaCompactSpace_opens I U
  (hA.rootData.toPiece hE (isLocalFrameOn_restrict he U)).symm.injective
    (RootData.Cover.ext (Subtype.ext h) h')

variable (hA hE he) in
/-- Every choice of square roots gives a point. -/
theorem exists_root_eq {w : W} (hw : w ∈ U) {r : Fin 2 → ℂ} (h : ∀ i, r i ^ 2 = A i w) :
    ∃ x, hA.base hE he x = w ∧ ∀ i, hA.root hE he i x = r i := by
  have := sigmaCompactSpace_opens I U
  let p : hA.rootData.Cover := ⟨(⟨w, hw⟩, r), h⟩
  have h1 := (hA.rootData.toPiece hE (isLocalFrameOn_restrict he U)).symm_apply_apply p
  exact ⟨hA.rootData.toPiece hE (isLocalFrameOn_restrict he U) p, congrArg (fun p =>
    (hA.rootData.proj p : W)) h1, fun i => congrArg (hA.rootData.root i) h1⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- A map to the covering is smooth if the map to the manifold is smooth and the square roots are
continuous. -/
theorem contMDiffOn_of_root {S : Set M} (hS : IsOpen S) {F : M → hA.piece hE he}
    (hF : ContMDiffOn J I ∞ (fun x => hA.base hE he (F x)) S)
    (hr : ∀ i, ContinuousOn (fun x => hA.root hE he i (F x)) S) : ContMDiffOn J (𝓡 4) ∞ F S := by
  have := sigmaCompactSpace_opens I U
  let t := hA.rootData.toPiece hE (isLocalFrameOn_restrict he U)
  have h1 : ContinuousOn (fun x => t.symm (F x)) S :=
    RootData.isClosedEmbedding_val.isInducing.continuousOn_iff.2 (ContinuousOn.prodMk
      (Topology.IsInducing.subtypeVal.continuousOn_iff.2 hF.continuousOn) (continuousOn_pi.2 hr))
  refine fun x hx => ((isLocalDiffeomorph_base (F x)).contMDiffAt_lift ?_
    (hF.contMDiffAt (hS.mem_nhds hx))).contMDiffWithinAt
  refine (t.continuous.continuousAt.comp (h1.continuousAt (hS.mem_nhds hx))).congr ?_
  exact Filter.Eventually.of_forall fun y => t.apply_symm_apply _

/-- **Maps to the covering** are smooth maps to the manifold with continuous square roots. -/
theorem exists_lift [Nonempty (hA.piece hE he)] {S : Set M} (hS : IsOpen S) {g : M → W}
    (hg : ContMDiffOn J I ∞ g S) (hgU : MapsTo g S U) {ρ : Fin 2 → M → ℂ}
    (hρ : ∀ i, ContinuousOn (ρ i) S) (h : ∀ i, ∀ x ∈ S, ρ i x ^ 2 = A i (g x)) :
    ∃ F : M → hA.piece hE he, ContMDiffOn J (𝓡 4) ∞ F S ∧
      ∀ x ∈ S, hA.base hE he (F x) = g x ∧ ∀ i, hA.root hE he i (F x) = ρ i x := by
  have h0 (x) : ∃ y, x ∈ S → hA.base hE he y = g x ∧ ∀ i, hA.root hE he i y = ρ i x := by
    by_cases hx : x ∈ S
    · obtain ⟨y, hy⟩ := exists_root_eq hA hE he (hgU hx) (h · x hx)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hx⟩
  choose F hF using h0
  exact ⟨F, contMDiffOn_of_root hS (hg.congr fun x hx => (hF x hx).1) fun i =>
    (hρ i).congr fun x hx => (hF x hx).2 i, hF⟩

end FurtherProofs.PropertyP.IsLabelling
