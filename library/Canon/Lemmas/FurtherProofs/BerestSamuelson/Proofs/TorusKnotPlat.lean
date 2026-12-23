/-
The torus knots `T(2, 2p + 1)` as plats of full twists.
-/
import Canon.Bridge.Proofs.Skein.TorusKnotMeridianFinite
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.EvenPlat

/-!
# The torus knots `T(2, 2p + 1)` as plats of full twists

For `p ≥ 0` the torus knot `T(2, 2p + 1)` lies on the plat of one twisted band.  The reflection of
space in the plane `y = 0` turns the band into the opposite one and the knot into its mirror image,
so the same holds for all `p`.  The denominator of the word is odd, so there is also a word of full
twists.

## Main results

* `Knot.exists_diffeomorph_torusKnot_plat_even`
-/

open scoped Manifold ContDiff
open Metric Canon.PlatModel

noncomputable section

/-- A link on the plat of a twist word is drawn by the denominator closure of the rational
tangle. -/
theorem Canon.PlatModel.represents_of_image_eq {l : List ℤ} {L : Canon.Link}
    (hL : L.image = platSet (twistWord true l)) (h1 : (continuedFractionPair l).1 ≠ 0)
    (h2 : (continuedFractionPair l).2 ≠ 0) :
    (UnorientedVirtualTangleDiagram.denominatorClosure
      (UnorientedVirtualTangleDiagram.rationalTangle l)).Represents L := by
  set Φ := pictureMap true l
  obtain ⟨ψ, hψ⟩ := AmbientIsotopy.exists_eq_of_det_pos Φ.contDiff Φ.symm.contDiff
    Φ.symm_apply_apply Φ.apply_symm_apply (det_fderiv_pictureMap_pos true l)
  have himg : (L.move ψ).image = viewSet true l := by
    rw [viewSet, ← hL, Link.image, Link.image, Set.image_iUnion]
    refine Set.iUnion_congr fun i => ?_
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun t => hψ _)
  obtain ⟨D, hD, hiso⟩ := exists_isProjectionOf_viewSet l (L.move ψ) himg
    ((Published2.Links.TwoBridge.numFreeCircles_eq_zero_or h2).resolve_right fun h => h1 h.2)
  exact ((UnorientedDiagram.Represents.of_linkDiagram ⟨_, L.isIsotopic_move ψ, hD⟩
    (UnorientedDiagram.isIso_refl _)).of_isIso hiso)

namespace Knot

/-- A link of space whose image in the sphere is that of a knot under a homeomorphism has one
component. -/
theorem numComponents_eq_one {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {L : Canon.Link}
    {h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hi : h '' K.carrier = stereoInv '' L.image) : L.numComponents = 1 := by
  set B := (Link.ofPeriodOne L (Equiv.refl _)).toSphere
  have hB : B.carrier = h '' K.carrier := by
    rw [hi, Link.carrier_toSphere, Link.carrier_ofPeriodOne]
  have hK : K.carrier = Set.range (K 0) := by
    ext x
    simp [Link.mem_carrier]
  have hc : IsConnected B.carrier := by
    rw [hB, hK]
    exact (isConnected_range (K.contMDiff 0).continuous).image _ h.continuous.continuousOn
  obtain ⟨i, hi⟩ := B.exists_subset_range_of_subset_carrier hc.isPreconnected hc.nonempty subset_rfl
  have hs : Subsingleton (Fin L.numComponents) := by
    refine subsingleton_of_forall_eq i fun j => ?_
    obtain ⟨t, ht⟩ := hi (Link.apply_mem_carrier B j 0)
    exact (B.injective ht).1.symm
  exact le_antisymm (Fin.subsingleton_iff_le_one.1 hs) i.pos

/-- The reflection of the plane in the line `y = 0` turns a twisted band into the opposite one. -/
theorem twistWord_reflect (k : ℤ) (p : ℝ × ℝ) : twistWord true [0, -k] (p.1, -p.2) =
    ((twistWord true [0, k] p).1, -(twistWord true [0, k] p).2) := by
  ext <;> simp [twistWord, baseTurn, bandCentre, bandPower, planeTwist_apply, twistFun, add_comm]

/-- The reflection of space in the plane `y = 0` carries the plat of a twisted band onto the plat of
the opposite band. -/
theorem image_reflect_platSet (k : ℤ) :
    (fun q : EuclideanSpace ℝ (Fin 3) => !₂[q 0, -q 1, q 2]) '' platSet (twistWord true [0, k]) =
      platSet (twistWord true [0, -k]) := by
  set r := fun q : EuclideanSpace ℝ (Fin 3) => !₂[q 0, -q 1, q 2] with hr
  have hmem : ∀ q ∈ cups, r q ∈ cups := fun q hq => ⟨hq.1, (neg_sq (q 1)).trans hq.2⟩
  have hcups : ∀ P : ℝ → Prop, r '' (cups ∩ {q | P (q 2)}) = cups ∩ {q | P (q 2)} := fun P => by
    refine Set.Subset.antisymm ?_ fun q hq => ⟨r q, ⟨hmem q hq.1, hq.2⟩, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨hmem q hq.1, hq.2⟩
    · ext i
      fin_cases i <;> simp [hr]
  have hs : ∀ q, r (Canon.PlatModel.straighten q) = Canon.PlatModel.straighten (r q) := fun q => rfl
  have hl : ∀ q, r (lowerMap (twistWord true [0, k]) q) = lowerMap (twistWord true [0, -k]) (r q) :=
    fun q => by
      rw [lowerMap_apply, lowerMap_apply, ← hs, planeLift_apply, planeLift_apply]
      exact congrArg (fun p : ℝ × ℝ => (!₂[p.1, p.2, q 2] : EuclideanSpace ℝ (Fin 3)))
        (twistWord_reflect k _).symm
  rw [platSet, platSet, Set.image_union, Set.image_image, Set.image_image]
  simp only [hs, hl]
  rw [← Set.image_image Canon.PlatModel.straighten r, ← Set.image_image (lowerMap _) r,
    hcups (0 ≤ ·), hcups (· ≤ 0)]

/-- The torus knot `T(2, 2p + 1)` is, up to an orientation preserving diffeomorphism of the sphere,
the plat of one twisted band. -/
theorem exists_diffeomorph_image_torusKnot (p : ℤ) (h : Int.gcd 2 (2 * p + 1) = 1) :
    ∃ g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
        g '' (torusKnot 2 (2 * p + 1) h).carrier =
          stereoInv '' platSet (twistWord true [0, 2 * p + 1]) := by
  have key : ∀ (n : ℕ) (h : Int.gcd 2 (2 * (n : ℤ) + 1) = 1),
      ∃ g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
          g '' (torusKnot 2 (2 * (n : ℤ) + 1) h).carrier =
            stereoInv '' platSet (twistWord true [0, 2 * (n : ℤ) + 1]) := fun n h => by
    obtain ⟨g, K', hg, hi, hK'⟩ := Skein.OtherBridge.exists_diffeomorph_torusKnot_plat n h
    refine ⟨g, hg, ?_⟩
    rw [hi, ← hK', Link.sphereImage_eq_carrier_toSphere K'.1 (finCongr K'.2.symm),
      Link.carrier_toSphere, Link.carrier_ofPeriodOne]
  obtain ⟨n, rfl | hn⟩ : ∃ n : ℕ, p = n ∨ p = -(n : ℤ) - 1 := by
    rcases le_or_gt 0 p with hp | hp
    · exact ⟨p.toNat, .inl (by omega)⟩
    · exact ⟨(-p - 1).toNat, .inr (by omega)⟩
  · exact key n h
  · obtain ⟨m, hm, hm'⟩ : ∃ m, 2 * (n : ℤ) + 1 = m ∧ 2 * p + 1 = -m := ⟨_, rfl, by omega⟩
    have hgcd : Int.gcd 2 m = 1 := by rw [hm', Int.gcd_neg] at h; exact h
    revert h
    rw [hm']
    intro h
    obtain ⟨D, hD, hDs, hDt⟩ := exists_reflection_torusKnot 2 m hgcd h
    subst hm
    obtain ⟨g, hg, hi⟩ := key n hgcd
    have hDK : torusKnot 2 (-(2 * (n : ℤ) + 1)) h =
        (torusKnot 2 (2 * (n : ℤ) + 1) hgcd).mapDiffeo D := Link.ext hDt
    refine ⟨(D.symm.trans g).trans D, Manifold.Orientation.preserves_neg_neg_iff.1 (hD.comp
      (hg.comp hD.diffeomorph_symm (g.contMDiff.mdifferentiable (by simp))
        (D.symm.contMDiff.mdifferentiable (by simp)))
      (D.contMDiff.mdifferentiable (by simp))
      ((g.contMDiff.comp D.symm.contMDiff).mdifferentiable (by simp))), ?_⟩
    rw [hDK, Link.carrier_mapDiffeo, Diffeomorph.coe_trans, Diffeomorph.coe_trans, Set.image_comp,
      Set.image_comp, Set.image_image D.symm]
    simp only [Diffeomorph.symm_apply_apply, Set.image_id', hi, Set.image_image, hDs]
    rw [← Set.image_image stereoInv, image_reflect_platSet]

/-- **The plat of `T(2, 2p + 1)`**: the torus knot is, up to an orientation preserving
diffeomorphism of the sphere, a knot on the plat of a word of full twists. -/
theorem exists_diffeomorph_torusKnot_plat_even (p : ℤ) (h : Int.gcd 2 (2 * p + 1) = 1) :
    ∃ (l : List ℤ) (g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (K' : Canon.Knot),
      (∀ a ∈ l, Even a) ∧ Odd l.length ∧
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
        g '' (torusKnot 2 (2 * p + 1) h).carrier = K'.1.sphereImage ∧
        K'.1.image = platSet (twistWord true l) := by
  obtain ⟨g, hg, hi⟩ := exists_diffeomorph_image_torusKnot p h
  obtain ⟨L, hL⟩ := exists_link_image_platSet (twistWord_image true [0, 2 * p + 1])
  rw [← hL] at hi
  have hn := numComponents_eq_one (h := g.toHomeomorph) hi
  have hodd : Odd (Canon.continuedFractionPair [0, 2 * p + 1]).2 := by
    simp [Canon.continuedFractionPair]
  refine exists_diffeomorph_plat_even hg (K₀ := Link.ofPeriodOne L (finCongr hn.symm))
    (by rw [hi, Link.carrier_toSphere, Link.carrier_ofPeriodOne]) (l₀ := [0, 2 * p + 1])
    (Canon.PlatModel.represents_of_image_eq ?_ ?_ fun h => by simp [h] at hodd) ?_ hodd
  · rw [Link.image_toPeriodOne, Link.carrier_ofPeriodOne, hL]
  all_goals simp [Canon.continuedFractionPair]

end Knot
