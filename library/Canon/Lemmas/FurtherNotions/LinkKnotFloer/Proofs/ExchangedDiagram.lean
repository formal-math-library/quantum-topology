/-
Lemmas only: a diagram of a knot with its handlebodies and basepoints exchanged.
-/
import Canon.Lemmas.FloerAnalysis.BP.MoveChain
import Canon.Lemmas.FloerAnalysis.Grid.SurfaceDiagram
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeChain
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.Multi.CrossingTransfer
import Canon.Lemmas.HeegaardFloer.Conjugation.Diagram

/-!
# The exchanged diagram of a knot

A diagram `(Σ, α, β, w, z)` of a knot gives the diagram `(-Σ, β, α, z, w)` of the same knot: the
two handlebodies, the two families of circles and the two basepoints change places.  It is
admissible when the diagram is and its second basepoint filters.

## Main results

* `FurtherNotions.LinkKnotFloer.isKnotDiagram_exchange`: the exchanged diagram in the manifold.
* `FurtherNotions.LinkKnotFloer.exchanged`: the exchanged diagram on the conjugate surface, with
  `FurtherNotions.LinkKnotFloer.isKnotDiagramOf_exchanged` and
  `FurtherNotions.LinkKnotFloer.isAdmissible_exchanged`.
* `FurtherNotions.LinkKnotFloer.exchangedData`: its data for nearly symmetric paths.

This file contains lemmas and two auxiliary definitions.
-/

open Set HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.LinkKnotFloer

/-- **Exchange.**  A diagram of a knot with the handlebodies, the families of circles and the
basepoints exchanged is a diagram of the same knot. -/
theorem isKnotDiagram_exchange {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {g k : ℕ} {H₁ H₂ : Set M}
    {α β : Fin (g + k - 1) → Circle → M} {w z : Fin k → M} {K : Knot.Link (𝓡 3) M 1}
    (h : Manifold3.IsKnotDiagram g k H₁ H₂ α β w z K) :
    Manifold3.IsKnotDiagram g k H₂ H₁ β α z w K where
  isPointed := ⟨isPointedHeegaardDiagram_exchange h.isPointed.2,
    isPointedHeegaardDiagram_exchange h.isPointed.1⟩
  crosses i := by
    obtain ⟨s, t, ε, hε, hs, ht, h⟩ := h.crosses i
    exact ⟨t, s, ε, hε, ht, hs, fun u hu =>
      ⟨(h u hu).2.2.1, (h u hu).2.2.2, (h u hu).1, (h u hu).2.1⟩⟩
  disjoint_basepoints := h.disjoint_basepoints.symm
  carrier_inter := by
    rw [inter_comm H₂ H₁, union_comm]
    exact h.carrier_inter
  lower_arcs := h.upper_arcs
  upper_arcs := h.lower_arcs

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {z : D.Surface}
  {K : Knot.Link (𝓡 3) Y 1}
  (hK : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
    (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
    (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K)

include hK in
/-- The exchanged diagram on the conjugate surface, with the second basepoint. -/
theorem isComplexHeegaardDiagram_exchanged :
    IsComplexHeegaardDiagram o D.genus 1 D.upperBody D.lowerBody
      (fun i => (D.inclusion ∘ (toConj D.Surface).symm) ∘ (toConj D.Surface ∘ D.upper i))
      (fun i => (D.inclusion ∘ (toConj D.Surface).symm) ∘ (toConj D.Surface ∘ D.lower i))
      (fun _ => (D.inclusion ∘ (toConj D.Surface).symm) (toConj D.Surface z))
      (D.inclusion ∘ (toConj D.Surface).symm) :=
  { isComplexHeegaardDiagram_conjugate D with
    isPointed := isPointedHeegaardDiagram_exchange hK.isPointed.2 }

/-- The **exchanged diagram** of the knot as a pointed diagram. -/
abbrev exchanged (hd : 0 < D.genus + 1 - 1) : PointedDiagram :=
  PointedDiagram.ofComplex (S := ConjSurface D.Surface) (a := fun i => toConj D.Surface ∘ D.upper i)
    (b := fun i => toConj D.Surface ∘ D.lower i) (w' := fun _ : Fin 1 => toConj D.Surface z)
    (isComplexHeegaardDiagram_exchanged hK) hd (fun _ _ => ⟨rfl, rfl⟩) fun _ => rfl

/-- The exchanged diagram, with the first basepoint as further point, presents the same knot. -/
theorem isKnotDiagramOf_exchanged (hd : 0 < D.genus + 1 - 1) :
    (exchanged hK hd).IsKnotDiagramOf o (fun _ => toConj D.Surface D.basepoint) K :=
  Grid.isKnotDiagramOf_ofComplex (isComplexHeegaardDiagram_exchanged hK) hd
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl) (isKnotDiagram_exchange hK)

/-- The exchanged diagram is admissible when the diagram is and its second basepoint filters. -/
theorem isAdmissible_exchanged (hd : 0 < D.genus + 1 - 1)
    (h : BP.IsFiltered ⟨AnalyticBridge.pointed D hd, {z}⟩) : (exchanged hK hd).IsAdmissible := by
  have hz : IsAdmissibleDiagram (univ : Set D.Surface) D.upper D.lower {z} := by
    intro φ hφ h0 y hy
    have hs := isPeriodicDomain_swap hφ
    rw [union_comm] at h0 hy
    -- less its value at the first basepoint, the domain vanishes at the second
    have hw := h.2 _ (Link.LinkPointed.isPeriodicDomain_add_const (b := range fun _ => D.basepoint)
      (s := -φ D.basepoint) ⟨hs.1, fun _ h => h.elim, hs.2.2⟩ (by simp))
    rw [Finset.sum_singleton, hφ.2.1 _ rfl, zero_add, neg_eq_zero] at hw
    exact h.1 φ ⟨hs.1, by rintro _ ⟨-, rfl⟩; exact hw, hs.2.2⟩ h0 y hy
  have := (isAdmissibleDiagram_image_iff (toConj D.Surface).isEmbedding).2 hz
  rwa [image_univ, (toConj D.Surface).surjective.range_eq, image_singleton,
    ← range_const (ι := Fin 1)] at this

/-- The data of the conjugate diagram, on the exchanged diagram of the knot. -/
def exchangedData (hd : 0 < D.genus + 1 - 1) : NearlySymmetricData (exchanged hK hd) where
  marked := (conjugateDiagram D).marked
  nearDiagonal := (conjugateDiagram D).nearDiagonal
  metric := (conjugateDiagram D).metric
  isData := (conjugateDiagram D).exists_isNearlySymmetric.elim fun _ h => h.1
  meetsEveryRegion := (conjugateDiagram D).meetsEveryRegion

end FurtherNotions.LinkKnotFloer

end
