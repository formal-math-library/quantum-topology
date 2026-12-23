/-
Doubly pointed diagrams of the mirror image of a knot.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.Dual
import Canon.Lemmas.FloerAnalysis.MINUS.MoveChain
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.ValidDiagram
import Canon.Lemmas.FloerAnalysis.MINUS.RelativeGradings
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SmallUnknotSingly
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.HeegaardFloer.Reversal.Diagram
import Canon.Lemmas.Knot.SphereReflection

/-!
# Diagrams of the mirror image of a knot

With its two handlebodies exchanged a doubly pointed diagram of a knot in the three-sphere is one
of the reversed knot in the sphere with the opposite orientation.  A reflection of the sphere
carries it to a diagram of the mirror image.  Its minus complex is the transposed one.

## Main definitions

* `GraphManifold.mirrorDiagram D`: the diagram of the mirror image.

## Main results

* `GraphManifold.isDiagramOfKnot_mirrorDiagram`: its knot.
* `GraphManifold.knotDifferential_mirrorDiagram`: its minus differential.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff
open Metric (sphere)

noncomputable section

namespace FurtherProofs.GraphManifold

/-- With its handlebodies exchanged a diagram of a knot is one of the reversed knot. -/
theorem isKnotDiagram_exchange {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] {g k : ℕ} {H₁ H₂ : Set M}
    {α β : Fin (g + k - 1) → Circle → M} {w z : Fin k → M} {K : Knot.Link I M 1}
    (h : Manifold3.IsKnotDiagram g k H₁ H₂ α β w z K) :
    Manifold3.IsKnotDiagram g k H₂ H₁ β α w z K.reverse where
  isPointed := ⟨Conjugation.isPointedHeegaardDiagram_exchange h.isPointed.1,
    Conjugation.isPointedHeegaardDiagram_exchange h.isPointed.2⟩
  crosses i := by
    obtain ⟨s, t, ε, hε, hs, ht, hu⟩ := h.crosses i
    refine ⟨-s, -t, ε, hε, by simpa using hs, by simpa using ht, fun u hu' => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hu u hu'
    simp only [Knot.Link.reverse_apply, neg_sub, neg_add_rev, neg_neg]
    exact ⟨by simpa [sub_eq_add_neg, add_comm] using h₂,
      by simpa [sub_eq_add_neg, add_comm] using h₁,
      by simpa [sub_eq_add_neg, add_comm] using h₄,
      by simpa [sub_eq_add_neg, add_comm] using h₃⟩
  disjoint_basepoints := h.disjoint_basepoints
  carrier_inter := by rw [Knot.Link.carrier_reverse, inter_comm H₂, h.carrier_inter]
  lower_arcs := by simpa only [Knot.Link.carrier_reverse] using h.upper_arcs
  upper_arcs := by simpa only [Knot.Link.carrier_reverse] using h.lower_arcs

/-- The reflection of the sphere preserves orientation from the opposite orientation. -/
theorem preserves_reflectDiffeomorph :
    (-Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      Braid.reflectDiffeomorph := fun x => by
  have h := (Braid.reflectDiffeomorph_reverses x).neg_neg
  rwa [Manifold.Orientation.neg_neg] at h

/-- **The diagram of the mirror image**: the same surface with the handlebodies exchanged, carried
by the reflection of the sphere. -/
@[reducible]
def mirrorDiagram (D : MinusLaws.SphereDiagram) : MinusLaws.SphereDiagram where
  genus := D.genus
  lowerBody := Braid.reflectDiffeomorph '' D.upperBody
  upperBody := Braid.reflectDiffeomorph '' D.lowerBody
  Surface := D.Surface
  inclusion := Braid.reflectDiffeomorph ∘ D.inclusion
  lower := D.upper
  upper := D.lower
  basepoint := D.basepoint
  isDiagram := D.isDiagram.exchange.map_diffeomorph
    Braid.reflectDiffeomorph preserves_reflectDiffeomorph
  sphere_eq_const := (Reversal.reversedDiagram D).sphere_eq_const
  marked := D.marked
  nearDiagonal := D.nearDiagonal
  metric := D.metric
  exists_isNearlySymmetric := (Reversal.reversedDiagram D).exists_isNearlySymmetric
  meetsEveryRegion := (Reversal.reversedDiagram D).meetsEveryRegion
  basepoint_mem_marked := D.basepoint_mem_marked
  disjoint_closure := (Reversal.reversedDiagram D).disjoint_closure

variable {D : MinusLaws.SphereDiagram} {z : D.Surface}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The mirror diagram is one of the mirror image of the reversed knot. -/
theorem isDiagramOfKnot_mirrorDiagram (h : MinusLaws.IsDiagramOfKnot D z K) :
    MinusLaws.IsDiagramOfKnot (mirrorDiagram D) z
      (K.reverse.mapDiffeo Braid.reflectDiffeomorph) :=
  isKnotDiagram_image Braid.reflectDiffeomorph.toHomeomorph (fun _ => rfl)
    (isKnotDiagram_exchange h)

/-- A path of structures of a diagram and its reverse may have properties which hold for generic
paths of the diagram and of the mirror diagram. -/
theorem exists_path_mirrorDiagram {P : D.StructurePath → Prop}
    {P' : (mirrorDiagram D).StructurePath → Prop} (hP : D.HoldsForGenericPath P)
    (hP' : (mirrorDiagram D).HoldsForGenericPath P') :
    ∃ J, P J ∧ P' (Duality.reversePath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J) := by
  obtain ⟨_, ⟨J, hJ, rfl⟩, hJ'⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and (Reversal.holdsForGenericPath_reversed D
      (P' := fun J' => ∃ J, P J ∧ Duality.reversePath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J = J')
      (fun J hJ => ⟨J, hJ, rfl⟩) hP) hP')
  exact ⟨J, hJ, hJ'⟩

/-- **The minus differential of the mirror diagram** for the reversed path is the transposed
one. -/
theorem knotDifferential_mirrorDiagram (hg : 0 < D.genus) (J : D.StructurePath)
    (x y : (mirrorDiagram D).Generator) :
    MinusLaws.knotDifferential (mirrorDiagram D)
        (Duality.reversePath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J) (Finsupp.single x 1) y =
      MinusLaws.knotDifferential D J (Finsupp.single (Reversal.reversedGenerator D y) 1)
        (Reversal.reversedGenerator D x) :=
  (DoublyPointed.ofAnalytic D (by omega) D.basepoint).differential_dual_apply J x y

/-- **The Alexander grading of the mirror diagram** is the opposite one, up to a constant. -/
theorem exists_alexander_mirrorDiagram (hg : 0 < D.genus) (hK : MinusLaws.IsDiagramOfKnot D z K)
    {J : D.StructurePath} {J' : (mirrorDiagram D).StructurePath} {M : D.Generator → ℤ}
    {A : D.Generator → ℤ} {M' : (mirrorDiagram D).Generator → ℤ}
    {A' : (mirrorDiagram D).Generator → ℤ}
    (h : MinusLaws.IsKnotGrading D z J M fun x _ => A x)
    (h' : MinusLaws.IsKnotGrading (mirrorDiagram D) z J' M' fun x _ => A' x) :
    ∃ c : ℤ, ∀ x, A' x = c - A (Reversal.reversedGenerator D x) := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  have hv : (DoublyPointed.ofAnalytic (mirrorDiagram D) hd z).IsValid :=
    MinusLaws.isValid_of_isDoublyPointedDiagramOf
      (AnalyticBridge.isKnotDiagramOf_pointed (mirrorDiagram D) hd
        (isDiagramOfKnot_mirrorDiagram hK))
  let P := DoublyPointed.ofAnalytic D hd z
  have hr : P.IsRelativeGrading M fun x _ => A x := DoublyPointed.IsKnotGrading.isRelativeGrading h
  have hr' : (DoublyPointed.ofAnalytic (mirrorDiagram D) hd z).IsRelativeGrading M'
      fun x _ => A' x := DoublyPointed.IsKnotGrading.isRelativeGrading h'
  obtain ⟨-, b, -, hb⟩ := DoublyPointed.IsRelativeGrading.exists_eq_shift hv
    ((P.isRelativeGrading_dual_iff M _).2 hr) hr'
  have hb' : ∀ x, (A' x : ℚ) = -A (Reversal.reversedGenerator D x) - b 0 := fun x =>
    congrFun (congrFun hb x) 0
  rcases isEmpty_or_nonempty (mirrorDiagram D).Generator with _ | ⟨⟨y⟩⟩
  · exact ⟨0, isEmptyElim⟩
  refine ⟨A' y + A (Reversal.reversedGenerator D y), fun x => ?_⟩
  have h₁ := hb' x
  have h₂ := hb' y
  have h₃ : (A' x : ℚ) = A' y + A (Reversal.reversedGenerator D y) -
      A (Reversal.reversedGenerator D x) := by linarith
  exact_mod_cast h₃

end FurtherProofs.GraphManifold

end
