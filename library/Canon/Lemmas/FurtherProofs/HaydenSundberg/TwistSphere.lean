/-
Twists of three-space and of the 3-sphere.
-/
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.HaydenSundberg.RingLink

/-!
# Twists of the 3-sphere

An injective local diffeomorphism carries sites to sites and commutes with the twists.  So sites in
three-space give sites in the 3-sphere, and the twisted knots correspond.

## Main results

* `FurtherProofs.HaydenSundberg.toSphere_twistedLink`
* `FurtherProofs.HaydenSundberg.toSphere_ringLink`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

section Transfer

variable {M M' ι : Type*} {κ : ι → ℂ × ℝ → M} {f : M → M'}

/-- The circles of sites that are carried by a map. -/
theorem twistCircles_comp : twistCircles (fun i => f ∘ κ i) = f '' twistCircles κ := by
  simp only [twistCircles, image_iUnion, image_comp]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  (hκ : IsTwistSites I κ) (hf : IsLocalDiffeomorph I I' ∞ f) (hi : Injective f)
include hκ hf hi

/-- Sites carried by an injective local diffeomorphism. -/
theorem IsTwistSites.comp : IsTwistSites I' fun i => f ∘ κ i where
  isLocalDiffeomorph i x := (hκ.isLocalDiffeomorph i x).comp _ _ (hf _)
  injective i := hi.comp (hκ.injective i)
  disjoint i j hij := by
    simp only [onFun, image_comp]
    exact (disjoint_image_iff hi).2 (hκ.disjoint hij)

/-- The twist commutes with the map. -/
theorem twist_comp (n : ι → ℤ) (x : M) : twist (fun i => f ∘ κ i) n (f x) = f (twist κ n x) := by
  rcases exists_mem_twistCylinder_or κ x with ⟨i, p, hp, rfl⟩ | h
  · rw [hκ.twist_apply n i hp]
    exact (hκ.comp hf hi).twist_apply n i hp
  · rw [twist_of_notMem n h, twist_of_notMem]
    rintro i ⟨p, hp, e⟩
    exact h i ⟨p, hp, hi e⟩

end Transfer

open Knot (stereoInv)

/-- The inverse stereographic projection is a local diffeomorphism. -/
theorem isLocalDiffeomorph_stereoInv : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ stereoInv := fun x =>
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint (I := 𝓡 3))
    (.of_forall fun y => Knot.contMDiff_stereoInv y) (Knot.mfderiv_stereoInv_bijective x)

variable {r : ℕ} {κ : Fin r → ℂ × ℝ → EuclideanSpace ℝ (Fin 3)} (hκ : IsTwistSites (𝓡 3) κ)
include hκ

/-- Sites in space as sites in the 3-sphere. -/
theorem IsTwistSites.toSphere : IsTwistSites (𝓡 3) fun i => stereoInv ∘ κ i :=
  hκ.comp isLocalDiffeomorph_stereoInv Knot.stereoInv_injective

omit hκ in
/-- A link in space that avoids the circles does so in the 3-sphere. -/
theorem disjoint_carrier_toSphere {m : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : Disjoint L.carrier (twistCircles κ)) :
    Disjoint L.toSphere.carrier (twistCircles fun i => stereoInv ∘ κ i) := by
  rw [twistCircles_comp, L.carrier_toSphere]
  exact (disjoint_image_iff Knot.stereoInv_injective).2 hL

/-- **Twists in the 3-sphere.**  A twisted link, seen in the 3-sphere, is a twisted link there. -/
theorem toSphere_twistedLink {m : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : Disjoint L.carrier (twistCircles κ)) (n : Fin r → ℤ) :
    (twistedLink hκ hL n).toSphere =
      twistedLink hκ.toSphere (disjoint_carrier_toSphere hL) n :=
  Knot.Link.ext fun j t =>
    (twist_comp hκ isLocalDiffeomorph_stereoInv Knot.stereoInv_injective n (L j t)).symm

/-- The image in the 3-sphere of a knot with its rings. -/
theorem toSphere_ringLink {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : Disjoint K.carrier (twistCircles κ)) :
    (ringLink hκ hK).toSphere = ringLink hκ.toSphere (disjoint_carrier_toSphere hK) :=
  Knot.Link.ext (Fin.cases (fun _ => rfl) fun _ _ => rfl)

end FurtherProofs.HaydenSundberg

end
