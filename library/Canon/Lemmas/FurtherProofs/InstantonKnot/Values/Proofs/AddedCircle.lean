/-
Odd surfaces after a circle is added to the curve of the bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.CurveParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.OddSurfaces
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Collar
import Canon.Lemmas.Surface.TypeCompact

/-!
# Adding a circle to the curve of a bundle

A circle is added to the closed curve that gives a bundle on a 3-manifold.  If a map to the circle
is odd on it, then a fibre becomes odd.

## Main result

* `InstantonKnot.exists_isOddSurface_union`: a fibre becomes odd.
-/

open scoped Manifold ContDiff
open Set Function Topology InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {w v : Set N} {E τ : N → ℂ} {g : ℕ} {k : ℤ}

/-- **Odd surfaces next to a regular fibre.** -/
theorem IsOdd.exists_isOddSurface_of_isOfType (h : IsOdd w E) (hE : IsCircleMap E)
    (hr : ∀ y, E y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E y ≠ 0)
    (ht : Surface.IsOfType {y | E y = 1} g 0 0) :
    ∃ α : ℝ, IsOddSurface w (fun y => Complex.exp (-α * Complex.I) * E y) g := by
  have := ht.connectedSpace
  obtain ⟨S, _, _, _, _, _, _, J, ρ, hJ, hρ⟩ := exists_isCollar hE.contMDiff hE.norm_eq_one hr
    (isConnected_iff_connectedSpace.2 inferInstance)
  obtain ⟨e⟩ := hJ.nonempty_homeomorph
  exact h.exists_isOddSurface hE hJ hρ (ht.of_homeomorph e.symm)

/-- **A fibre becomes odd when a circle is added** on which the map is odd. -/
theorem exists_isOddSurface_union (hw : IsTransverseCurve (𝓡 3) E w) (hτ : IsCircleMap τ)
    (hr : ∀ y, τ y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) τ y ≠ 0)
    (ht : Surface.IsOfType {y | τ y = 1} g 0 0)
    (hα : ∀ α : ℝ, ¬IsOddSurface w (fun y => Complex.exp (-α * Complex.I) * τ y) g)
    {e : C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯} (he : IsCircles v fun _ : Fin 1 => e) (hd : Disjoint w v)
    (hk : Odd k) (hek : HasDegree τ (fun t => e (Circle.exp (2 * Real.pi * t))) k) :
    ∃ α : ℝ, IsOddSurface (w ∪ v) (fun y => Complex.exp (-α * Complex.I) * τ y) g := by
  obtain ⟨n, c, h1, h2, h3, h4⟩ := hw
  have hc : IsCircles w c := ⟨h1, h2, h3, fun k t => (h4 k t).1⟩
  choose m hm using fun k => exists_hasDegree_circle hτ (c k)
  have hv : IsOdd v τ := ⟨1, fun _ => e, fun _ => k, he, fun _ => hek, by simpa using hk⟩
  refine union_comm w v ▸ (hv.union hc hm ?_ hd.symm).exists_isOddSurface_of_isOfType hτ hr ht
  refine Int.not_odd_iff_even.1 fun ho => ?_
  obtain ⟨α, h⟩ := IsOdd.exists_isOddSurface_of_isOfType ⟨n, c, m, hc, hm, ho⟩ hτ hr ht
  exact hα α h

end FurtherProofs.InstantonKnot
