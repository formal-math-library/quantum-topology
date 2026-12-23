/-
Rounding the corners of a polygonal link of 3-space by an ambient isotopy.
-/
import Canon.Knot.Ambient
import Canon.Knot.Complement
import Canon.Knot.Polygonal
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.LinkOfKnots
import Canon.Lemmas.Knot.Polygonal
import Canon.Lemmas.Knot.PolygonRounding
import Canon.Lemmas.Topology.RelativeFamily

/-!
# Polygonal links are ambient isotopic to smooth links

The corners of a polygonal link are rounded one component after the other, each time by an
ambient isotopy with compact support that moves no point of the other components.

* `Knot.IsPolygonalLink.exists_link_ambientIsotopic`: the image in the 3-sphere of a polygonal
  link of `ℝ³` with `l` components is ambient isotopic to the image of a smooth link of `ℝ³`
  with `l` components.
-/

open scoped Manifold

namespace Knot

/-- The image in the 3-sphere of a polygonal link of `ℝ³` with `l` components is ambient isotopic
to the image of a smooth link of `ℝ³` with `l` components. -/
theorem IsPolygonalLink.exists_link_ambientIsotopic {P : Set (EuclideanSpace ℝ (Fin 3))} {l : ℕ}
    (hP : IsPolygonalLink P l) :
    ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
      AmbientIsotopic (stereoInv '' P) K.toSphere.carrier := by
  obtain ⟨A, hA, hdisj, rfl⟩ := hP
  -- the corners of one polygon are rounded while a closed set away from it is not moved
  have step : ∀ B : Set (EuclideanSpace ℝ (Fin 3)), IsPolygonal B →
      ∀ F : Set (EuclideanSpace ℝ (Fin 3)), IsClosed F → Disjoint F B →
      ∃ Ψ : unitInterval → EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
        Continuous (fun x : unitInterval × EuclideanSpace ℝ (Fin 3) => Ψ x.1 x.2) ∧
        Ψ 0 = Homeomorph.refl _ ∧ (∃ R : ℝ, ∀ t x, R ≤ ‖x‖ → Ψ t x = x) ∧
        (∀ t, ∀ x ∈ F, Ψ t x = x) ∧
        ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, K.carrier = Ψ 1 '' B := by
    rintro _ ⟨n, v, hinj, rfl⟩ F hF hFB
    obtain ⟨K, Ψ, hc, h0, hR, hfix, hK⟩ := exists_family_round_of_injOn_polygonPath v hinj hF hFB
    exact ⟨Ψ, hc, h0, hR, hfix, K, hK⟩
  -- the polygons are rounded one after the other
  obtain ⟨Ψ, hc, h0, ⟨R, hR⟩, hq⟩ := Homeomorph.exists_family_forall_image_of_relative
    IsPolygonal (fun B => ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, K.carrier = B)
    (fun _ h => h.isClosed) (fun _ ⟨K, hK⟩ => hK ▸ K.isClosed_carrier) step A hA hdisj
  choose K hK using hq
  -- the smooth knots so obtained have pairwise disjoint images and form a link
  have hdisjK : Pairwise (Function.onFun Disjoint fun i => (K i).carrier) := by
    intro i j hij
    change Disjoint (K i).carrier (K j).carrier
    rw [hK i, hK j]
    exact (Set.disjoint_image_iff (Ψ 1).injective).2 (hdisj hij)
  refine ⟨Link.ofKnots K hdisjK, ?_⟩
  have hcar : (Link.ofKnots K hdisjK).toSphere.carrier = stereoInv '' (Ψ 1 '' ⋃ i, A i) := by
    rw [Link.carrier_toSphere, Link.carrier_ofKnots, Set.image_iUnion, Set.image_iUnion,
      Set.image_iUnion]
    exact Set.iUnion_congr fun i => by rw [hK i]
  rw [hcar]
  exact ambientIsotopic_stereoInv_image_of_family Ψ hc h0 R hR _

end Knot
