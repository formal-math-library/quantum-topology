/-
Smooth links are ambient isotopic to polygonal links.
-/
import Canon.Lemmas.Knot.PolygonalApproximation
import Canon.Lemmas.Knot.Polygonal
import Canon.Lemmas.Topology.RelativeFamily

/-!
# Smooth links are ambient isotopic to polygonal links

The components of a smooth link are replaced by inscribed polygons one after the other, each
time by an ambient isotopy with bounded support that moves no point of the other components
(`Knot.exists_family_image_range_eq_polygonPath_of_isClosed`, with the closed set formed by the
other components, polygonal or not yet).

* `Knot.Link.exists_isPolygonalLink_ambientIsotopic_toSphere`: the image in the 3-sphere of a
  smooth link of `ℝ³` with `l` components is ambient isotopic to the image of a polygonal link
  with `l` components.
* `Knot.Link.exists_isPolygonalLink_ambientIsotopic`: the statement for a smooth link of the
  3-sphere.
-/

open scoped Manifold
open Metric

namespace Knot

/-- The image in the 3-sphere of a smooth link of Euclidean 3-space with `l` components is
ambient isotopic to the image of a polygonal link with `l` components: each component is
replaced by a polygon inscribed in it. -/
theorem Link.exists_isPolygonalLink_ambientIsotopic_toSphere {l : ℕ}
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l) :
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolygonalLink P l ∧
      AmbientIsotopic K.toSphere.carrier (stereoInv '' P) := by
  -- the components, as ranges of closed curves, are treated one after the other
  obtain ⟨Ψ, hc, h0, ⟨R, hR⟩, hq⟩ := Homeomorph.exists_family_forall_image_of_relative
    (fun A : Set (EuclideanSpace ℝ (Fin 3)) => ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ 1 γ ∧ Function.Periodic γ (2 * Real.pi) ∧ (∀ t, deriv γ t ≠ 0) ∧
      (∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧ A = Set.range γ)
    (fun B => IsPolygonal B)
    (by
      rintro A ⟨γ, hγ, hper, -, -, rfl⟩
      exact (hper.compact_of_continuous Real.two_pi_pos.ne' hγ.continuous).isClosed)
    (fun B hB => hB.isClosed)
    (by
      rintro A ⟨γ, hγ, hper, hd, hinj, rfl⟩ F hF hFA
      obtain ⟨n, v, Ψ, hv, hc, h0, hR, hfix, himg⟩ :=
        exists_family_image_range_eq_polygonPath_of_isClosed Real.two_pi_pos hγ hper hd hinj hF
          hFA
      exact ⟨Ψ, hc, h0, hR, hfix, n, v, hv, himg.symm⟩)
    (fun i => Set.range (K i))
    (fun i => ⟨K i, (K.contDiff i).of_le (by simp), K.periodic i, K.deriv_ne_zero i,
      fun s t h => (K.injective h).2, rfl⟩)
    (by
      intro i j hij
      refine Set.disjoint_left.2 ?_
      rintro x ⟨s, rfl⟩ ⟨t, h⟩
      exact hij (K.injective h).1.symm)
  refine ⟨Ψ 1 '' K.carrier, ⟨fun i => Ψ 1 '' Set.range (K i), hq, ?_, ?_⟩, ?_⟩
  · intro i j hij
    refine (Set.disjoint_image_iff (Ψ 1).injective).2 (Set.disjoint_left.2 ?_)
    rintro x ⟨s, rfl⟩ ⟨t, h⟩
    exact hij (K.injective h).1.symm
  · rw [Link.carrier, Set.image_iUnion]
  · rw [Link.carrier_toSphere]
    exact ambientIsotopic_stereoInv_image_of_family Ψ hc h0 R hR _

/-- A smooth link of the 3-sphere with `l` components is ambient isotopic to the image of a
polygonal link of Euclidean 3-space with `l` components under the inverse stereographic
projection. -/
theorem Link.exists_isPolygonalLink_ambientIsotopic {l : ℕ}
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) :
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolygonalLink P l ∧
      AmbientIsotopic K.carrier (stereoInv '' P) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨k, hk⟩ := K.exists_isotopic_toSphere
  obtain ⟨P, hP, h⟩ := k.exists_isPolygonalLink_ambientIsotopic_toSphere
  exact ⟨P, hP, hk.ambientIsotopic_carrier_sphere.trans h⟩

end Knot
