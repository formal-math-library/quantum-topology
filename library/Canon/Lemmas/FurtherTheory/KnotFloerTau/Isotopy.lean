/-
The τ-invariant does not change under isotopy of the knot.
-/
import Canon.KnotFloer.Tau
import Canon.Lemmas.FloerAnalysis.Grid.DiagramDiffeomorph
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.GreatCircleFix

/-!
# `τ` and isotopy

An isotopy of knots of the three-sphere extends to diffeomorphisms of the sphere which begin at
the identity, so preserve the orientation.  They carry a diagram of the first knot to one of the
second, with the same surface, curves and basepoints, so every value of `τ` of the first knot is
one of the second.

## Main results

* `FurtherTheory.isDiagramOf_map_diffeomorph`: diagrams carried along diffeomorphisms.
* `FurtherTheory.isTau_of_isotopicB`: `τ` is kept by isotopies.
-/

open Set HeegaardFloer
open Metric (sphere)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

/-- An orientation-preserving diffeomorphism of the sphere carries the diagrams of a knot to
diagrams of the image knot, with the same curves and basepoints on the same Riemann surface. -/
theorem isDiagramOf_map_diffeomorph {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] {d : ℕ} {a b : Fin d → Set S} {w z : S}
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsKnotFilteredComplex.IsDiagramOf a b w z K)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hφ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) φ)
    (hK : ∀ t, φ (K 0 t) = K' 0 t) :
    IsKnotFilteredComplex.IsDiagramOf a b w z K' := by
  obtain ⟨H₁, H₂, α, β, ι, hd, hc, ha, hb⟩ := h
  have hl : Manifold3.IsLinkDiagram d 1 H₁ H₂ α β ![ι w] ![ι z] K :=
    ⟨hd.isPointed, fun i => by
        obtain ⟨s, t, ε, hε, hs, ht, hu⟩ := hd.crosses i
        exact ⟨0, 0, s, t, ε, hε, hs, ht, hu⟩,
      hd.disjoint_basepoints, hd.carrier_inter, hd.lower_arcs, hd.upper_arcs⟩
  have hl' := hl.map_homeomorph φ.toHomeomorph (L' := K') fun i t => by
    rw [Subsingleton.elim i 0]
    exact hK t
  have hw : (φ : _ → _) ∘ ![ι w] = ![φ (ι w)] := funext fun i => by fin_cases i; rfl
  have hz : (φ : _ → _) ∘ ![ι z] = ![φ (ι z)] := funext fun i => by fin_cases i; rfl
  have hinj : Function.Injective ⇑φ := φ.injective
  have hc' := hc.map_diffeomorph φ hφ
  rw [hw] at hc'
  refine ⟨φ '' H₁, φ '' H₂, fun i => φ ∘ α i, fun j => φ ∘ β j, φ ∘ ι, ?_, hc',
    fun k => ?_, fun k => ?_⟩
  · refine ⟨?_, fun i => ?_, ?_, ?_, hl'.lower_arcs, hl'.upper_arcs⟩
    · have := hl'.isPointed
      rwa [show (φ.toHomeomorph : _ → _) = φ from rfl, hw, hz] at this
    · obtain ⟨c, e, s, t, ε, hε, hs, ht, hu⟩ := hl'.crosses i
      obtain rfl := Subsingleton.elim c 0
      obtain rfl := Subsingleton.elim e 0
      exact ⟨s, t, ε, hε, hs.trans (congrFun hw i), ht.trans (congrFun hz i), hu⟩
    · have := hl'.disjoint_basepoints
      rwa [show (φ.toHomeomorph : _ → _) = φ from rfl, hw, hz] at this
    · have := hl'.carrier_inter
      rwa [show (φ.toHomeomorph : _ → _) = φ from rfl, hw, hz] at this
  · show a k = (φ ∘ ι) ⁻¹' range (φ ∘ α k)
    rw [ha k, range_comp φ (α k), preimage_comp, hinj.preimage_image]
  · show b k = (φ ∘ ι) ⁻¹' range (φ ∘ β k)
    rw [hb k, range_comp φ (β k), preimage_comp, hinj.preimage_image]

/-- Isotopic knots of the three-sphere have the same values of `τ`. -/
theorem isTau_of_isotopicB
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n : ℤ}
    (h : K.IsotopicB K') (hn : KnotFloer.IsTau K n) : KnotFloer.IsTau K' n := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := h.exists_diffeomorph_family_sphere
  obtain ⟨S, i₁, i₂, i₃, i₄, d, a, b, w, z, B, V, η, hD, hrest⟩ := hn
  exact ⟨S, i₁, i₂, i₃, i₄, d, a, b, w, z, B, V, η,
    isDiagramOf_map_diffeomorph hD (ψ 1)
      (Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1) (hψ1 0), hrest⟩

end FurtherTheory
