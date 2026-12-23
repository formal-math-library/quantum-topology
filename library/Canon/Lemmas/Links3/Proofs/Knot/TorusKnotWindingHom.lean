import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.PositiveTube
import Canon.Lemmas.Knot.SatelliteFramedTube
import Canon.Lemmas.Knot.SpaceComplementGroup
import Canon.Lemmas.Knot.TorusKnotFraming
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Canon.Lemmas.Knot.TrefoilLongitude
import Canon.Published3.Knot.LinkingHom

/-!
# The winding homomorphism of a torus knot

The winding homomorphism `Knot.TorusKnotTube.windingHom` of a torus knot in the 3-sphere counts how
often Milnor's function of the knot winds around the origin along a loop. The official linking
homomorphism `Published3.componentLinkingHom` is defined for links of `ℝ³`. The torus knot misses
the pole, so it is the image of a knot of `ℝ³` under the inverse stereographic projection, and the
groups of the two knots are isomorphic. Under this isomorphism the two homomorphisms agree.

## Main results

* `Published3.Links.TorusKnotWinding.exists_toSphere_eq_torusKnot`: the knot of `ℝ³`.
* `Published3.Links.TorusKnotWinding.map_inSphere_bijective`: the isomorphism of the groups.
* `Published3.Links.TorusKnotWinding.windingHom_map_inSphere`: the homomorphisms agree.
-/

open scoped Manifold ContDiff unitInterval
open Metric Set Knot FundamentalGroup

noncomputable section

namespace Published3.Links.TorusKnotWinding

/-- Each torus knot is the image of a knot of `ℝ³` under the inverse stereographic projection. -/
theorem exists_toSphere_eq_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, L.toSphere = torusKnot p q h := by
  obtain ⟨L, hL, -⟩ := (torusKnot p q h).exists_toSphere_eq fun i t e => by
    obtain rfl := Subsingleton.elim i 0
    have h3 : ((torusKnot p q h 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) 3 = 1 := by
      rw [e]
      simp [spherePole]
    rw [TorusKnotTube.coe_torusKnot, torusPoint.apply_three] at h3
    have h2 : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h4 : 1 / √2 < 1 := (div_lt_one (by positivity)).2 h2
    have h5 : 1 / √2 * Real.sin (p * t) ≤ 1 / √2 :=
      mul_le_of_le_one_right (by positivity) (Real.sin_le_one _)
    linarith
  exact ⟨L, hL⟩

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A point of `ℝ³` off a knot goes to a point of the 3-sphere off the image of the knot. -/
private theorem stereoInv_notMem (hL : L.toSphere = K) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ range (L 0)) : stereoInv x ∈ (range (K 0))ᶜ := by
  subst hL
  rintro ⟨t, ht⟩
  exact hx ⟨t, stereoInv_injective ht⟩

/-- The complement of the image of a component in `ℝ³` as a part of the complement in the
3-sphere. -/
private def rangeInSphere (hL : L.toSphere = K) : C(↥(range (L 0))ᶜ, ↥(range (K 0))ᶜ) where
  toFun x := ⟨stereoInv x, stereoInv_notMem hL x.2⟩
  continuous_toFun := (continuous_stereoInv.comp continuous_subtype_val).subtype_mk _

/-- The complement of a knot of `ℝ³` as a part of the complement of its image in the 3-sphere. -/
def inSphere (hL : L.toSphere = K) : C(L.complement, ↥(range (K 0))ᶜ) where
  toFun x := ⟨stereoInv x, stereoInv_notMem hL (L.complementInclusion 0 x).2⟩
  continuous_toFun := (continuous_stereoInv.comp continuous_subtype_val).subtype_mk _

/-- The group of a knot of `ℝ³` is the group of its image in the 3-sphere. -/
theorem map_inSphere_bijective (hL : L.toSphere = K) (x : L.complement) :
    Function.Bijective (FundamentalGroup.map (inSphere hL) x) := by
  have hA : IsClosed (range (K 0)) := (K.isCompact_range_component 0).isClosed
  have : PathConnectedSpace ↥(range (K 0))ᶜ := by
    have h := K.isPathConnected_compl_carrier_sphere
    rw [show K.carrierᶜ = (range (K 0))ᶜ from Tube.coe_complement_knot K] at h
    exact isPathConnected_iff_pathConnectedSpace.1 h
  have hC : (L.complement : Set (EuclideanSpace ℝ (Fin 3))) = (range (L 0))ᶜ :=
    Tube.coe_complement_knot L
  refine map_bijective_of_coe_eq_stereoInv (C := L.carrier) hA ?_ (fun y => ?_) (inSphere hL)
    (fun _ => rfl) x
  · subst hL
    rintro ⟨t, ht⟩
    exact stereoInv_ne_spherePole (L 0 t) ht
  · rw [← not_iff_not]
    change _ ↔ y ∈ (L.complement : Set (EuclideanSpace ℝ (Fin 3)))
    rw [hC]
    subst hL
    exact not_congr ⟨fun ⟨t, ht⟩ => ⟨t, stereoInv_injective ht⟩,
      fun ⟨t, ht⟩ => ⟨t, congrArg stereoInv ht⟩⟩

/-- A map to the circle winds equally often along the meridians of two tubes that preserve
orientation. -/
private theorem windingHom_meridianClass_eq (T T' : Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3))
    (d : C(↥(range (K 0))ᶜ, Circle)) :
    windingHom (d.comp (K.complementInclusion 0)) (T.basePoint 0) (T.meridianClass 0) =
      windingHom d (T'.framingBase 0)
        (fromPath (Path.Homotopic.Quotient.mk (T'.meridianLoop 0))) := by
  obtain ⟨k, γ, h, -⟩ := T.exists_path_meridian_parallel T' hT hT' 0 (T.torusLoop 0 1 0)
    (T.torusLoop 0 0 1) (T'.torusLoop 0 1 0) (T'.torusLoop 0 0 1)
    (fun s => by simp [Tube.torusLoop]) (fun s => by simp [Tube.torusLoop])
    (fun s => by simp [Tube.torusLoop]) (fun s => by simp [Tube.torusLoop])
  have key := windingHom_fundamentalGroupMulEquivOfPath (d.comp (K.complementInclusion 0)) γ
    (fromPath (Path.Homotopic.Quotient.mk (T'.torusLoop 0 1 0)))
  rw [h] at key
  have e : (T'.torusLoop 0 1 0).map (K.complementInclusion 0).continuous = T'.meridianLoop 0 :=
    Path.ext (funext fun s => Subtype.ext (by
      change T' 0 (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
        Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) = T' 0 (0, _)
      simp))
  rw [← e]
  exact key

/-- A map to the circle on the complement of a knot in the 3-sphere that winds once along the
meridian of a tube that preserves orientation winds along a loop of `ℝ³` as often as this loop
links the knot. -/
theorem windingHom_eq_componentLinkingHom (hL : L.toSphere = K) (T : Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (d : C(↥(range (K 0))ᶜ, Circle))
    (hd : windingHom d (T.framingBase 0)
      (fromPath (Path.Homotopic.Quotient.mk (T.meridianLoop 0))) = Multiplicative.ofAdd 1)
    (x : L.complement) (g : FundamentalGroup L.complement x) :
    windingHom d (inSphere hL x) (FundamentalGroup.map (inSphere hL) x g) =
      componentLinkingHom L 0 x g := by
  -- the official homomorphism is that of the solid angle
  let φ : FundamentalGroup L.complement x →* Multiplicative (Fin 1 → ℤ) :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd fun i =>
      Multiplicative.toAdd (L.componentLinkingHom i x g)) fun a b => by
        simp only [map_mul]
        rfl
  have hφ : IsLinkingHom φ := fun γ ℓ hγ hp hℓ =>
    congrArg Multiplicative.ofAdd (funext fun i =>
      LinkingVector.toAdd_componentLinkingHom L x i (hγ.of_le (by exact_mod_cast le_top)) hp hℓ)
  have h1 : componentLinkingHom L 0 x g = L.componentLinkingHom 0 x g := by
    have e : linkingHom L x = φ :=
      (existsUnique_isLinkingHom L x).unique (existsUnique_isLinkingHom L x).choose_spec.1 hφ
    rw [componentLinkingHom, e]
    rfl
  rw [h1]
  -- both are homomorphisms of the group of the image of the component
  obtain ⟨A, hA⟩ := Tube.exists_forall_coreFrameDet_pos L
  have : PathConnectedSpace ↥(range (L 0))ᶜ := pathConnectedSpace_compl_range L
  let b := L.complementInclusion 0 (A.basePoint 0)
  let μ : Path b b := (A.torusLoop 0 1 0).map (L.complementInclusion 0).continuous
  let δ := PathConnectedSpace.somePath (L.complementInclusion 0 x) b
  have hδ := windingHom_fundamentalGroupMulEquivOfPath (d.comp (rangeInSphere hL)) δ
    (FundamentalGroup.map (L.complementInclusion 0) x g)
  have hδ' := linkingHom_mulEquivOfPath ((L.contDiff 0).of_le ENat.LEInfty.out) (L.periodic 0) δ
    (FundamentalGroup.map (L.complementInclusion 0) x g)
  have e1 : windingHom d (inSphere hL x) (FundamentalGroup.map (inSphere hL) x g) =
      windingHom (d.comp (rangeInSphere hL)) (L.complementInclusion 0 x)
        (FundamentalGroup.map (L.complementInclusion 0) x g) := by
    obtain ⟨γ, rfl⟩ := exists_eq_fromPath_mk g
    rfl
  rw [e1, ← hδ]
  refine Eq.trans ?_ hδ'
  generalize fundamentalGroupMulEquivOfPath δ
    (FundamentalGroup.map (L.complementInclusion 0) x g) = G
  -- the meridian generates the abelianised group
  have hgen := A.zpowers_abelianization_meridian 0 μ fun s => by
    change A 0 (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
      Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) = A 0 (0, _)
    simp
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hgen.ge (Subgroup.mem_top (Abelianization.of G)))
  have hlift (φ : FundamentalGroup ↥(range (L 0))ᶜ b →* Multiplicative ℤ) :
      φ G = φ (fromPath (Path.Homotopic.Quotient.mk μ)) ^ k := by
    rw [← Abelianization.lift_apply_of φ, ← hk, map_zpow, Abelianization.lift_apply_of]
  rw [hlift, hlift]
  congr 1
  -- both take the value one on the meridian
  trans Multiplicative.ofAdd 1
  · subst hL
    rw [← hd, ← windingHom_meridianClass_eq A.toSphere T
      (A.preservesOrientation_toSphere_iff.2 (hA 0)) hT d]
    rfl
  · have hm := Knot.Link.toAdd_componentLinkingHom_meridianClass A 0
    rw [Real.sign_of_pos (hA 0)] at hm
    have hm' : L.componentLinkingHom 0 (A.basePoint 0) (A.meridianClass 0) =
        Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective (by exact_mod_cast hm)
    rw [← hm']
    rfl

/-- **The winding homomorphism of a torus knot.** On the class of a loop of `ℝ³`, the winding
homomorphism of a torus knot of the 3-sphere has the value of the official linking homomorphism of
the same knot in `ℝ³`. -/
theorem windingHom_map_inSphere {p q : ℤ} {h : Int.gcd p q = 1}
    (hL : L.toSphere = torusKnot p q h) (x : L.complement)
    (g : FundamentalGroup L.complement x) :
    TorusKnotTube.windingHom p q h (inSphere hL x) (FundamentalGroup.map (inSphere hL) x g) =
      componentLinkingHom L 0 x g :=
  windingHom_eq_componentLinkingHom hL (TorusKnotTube.tube p q h 0)
    (TorusKnotTube.preservesOrientation_tube p q h 0) (TorusKnotTube.windingMap p q h)
    (TorusKnotTube.windingHom_meridianLoop p q h 0) x g

end Published3.Links.TorusKnotWinding
