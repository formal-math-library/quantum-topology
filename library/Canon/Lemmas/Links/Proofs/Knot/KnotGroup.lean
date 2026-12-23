import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.CircleMap
import Canon.Other.Proofs.Lemmas.Knot.SmoothKnotInSpace
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.PointAtInfinity
import Canon.Topology.Knot.Invariant.Symmetry.KnotGroup
import Mathlib.Topology.Separation.Connected

/-!
# The knot group in space and in the sphere

`ParametrizedKnot.knotGroup` is the fundamental group of the complement in `ℝ³` of a parametrized
knot, and `Canon.knotGroup` that of the complement in the 3-sphere of a subset of it. Inverse
stereographic projection takes the first complement into the second and misses only the north pole.
The induced map of fundamental groups is an isomorphism.

## Main results

* `Published.Links.KnotGroup.knotGroupEquiv`: the group of a knot `k` of `ℝ³` is that of its image
  in the sphere, by composing loops with inverse stereographic projection.
* `Published.Links.KnotGroup.exists_knotGroupEquiv`: the group of a smooth knot of the sphere, at
  any base point, is that of a knot of `ℝ³` to which a turn of the sphere takes it.
-/

noncomputable section

open Set

namespace Published.Links.KnotGroup

/-- The image in the 3-sphere of a parametrized knot of `ℝ³`, under inverse stereographic
projection. -/
def sphereImage (k : ParametrizedKnot) : Set Canon.SphereThree :=
  Canon.toSphereThree '' range k

/-- Inverse stereographic projection, from the complement of a knot in `ℝ³` to the complement of
its image in the sphere. -/
def complementMap (k : ParametrizedKnot) : C(k.complement, ↥(sphereImage k)ᶜ) where
  toFun p := ⟨Canon.toSphereThree p, fun ⟨_, hq, e⟩ =>
    p.2 (Canon.toSphereThree_injective e ▸ hq)⟩
  continuous_toFun := (Canon.continuous_toSphereThree.comp continuous_subtype_val).subtype_mk _

/-- The image of a map of the circle is the image of its curve of period one. -/
theorem image_toPeriodOne_toLink (k : ParametrizedKnot) : k.toLink.toPeriodOne.image = range k := by
  rw [Knot.Link.image_toPeriodOne]
  ext p
  simp only [Knot.Link.carrier, mem_iUnion, mem_range, ParametrizedKnot.toLink_apply,
    exists_const]
  exact ⟨fun ⟨t, h⟩ => ⟨_, h⟩, fun ⟨z, h⟩ => ⟨Complex.arg z, by rw [Circle.exp_arg, h]⟩⟩

/-- Inverse stereographic projection induces an isomorphism of fundamental groups of the
complements of a knot. -/
theorem bijective_map_complementMap (k : ParametrizedKnot) (x : k.complement) :
    Function.Bijective (FundamentalGroup.map (complementMap k) x) := by
  have key : ∀ (S : Set (EuclideanSpace ℝ (Fin 3))) (hS : k.toLink.toPeriodOne.image = S)
      (f : C(↥Sᶜ, ↥(Canon.toSphereThree '' S)ᶜ)) (_ : ∀ p, (f p).1 = Canon.toSphereThree p.1)
      (x : ↥Sᶜ), Function.Bijective (FundamentalGroup.map f x) := by
    rintro _ rfl f hf x
    obtain rfl : f = k.toLink.toPeriodOne.complementMap :=
      ContinuousMap.ext fun p => Subtype.ext (hf p)
    exact k.toLink.toPeriodOne.bijective_map_complementMap x
  exact key _ (image_toPeriodOne_toLink k) (complementMap k) (fun _ => rfl) x

/-- **The knot groups `ParametrizedKnot.knotGroup` and `Canon.knotGroup` agree.** The group of a
parametrized knot `k` of `ℝ³` at a base point `x` is the group of the image of `k` in the 3-sphere
at the image of `x`: the isomorphism composes loops with inverse stereographic projection. -/
def knotGroupEquiv (k : ParametrizedKnot) (x : k.complement) :
    k.knotGroup x ≃* Canon.knotGroup (sphereImage k) (complementMap k x) :=
  MulEquiv.ofBijective (FundamentalGroup.map (complementMap k) x) (bijective_map_complementMap k x)

/-- The complement of a smooth knot of the sphere is open. -/
theorem isOpen_compl_of_isSmoothKnot {K : Set Canon.SphereThree} (hK : Canon.IsSmoothKnot K) :
    IsOpen Kᶜ := by
  obtain ⟨γ, hs, hp, -, -, hKγ⟩ := hK
  have hc : IsClosed (range γ) := by
    rw [← hp.image_Icc zero_lt_one 0]
    exact (isCompact_Icc.image hs.continuous).isClosed
  rw [isOpen_compl_iff, ← preimage_image_eq K Subtype.val_injective, hKγ]
  exact hc.preimage continuous_subtype_val

/-- A smooth knot of the sphere and a point off it are taken, by a homeomorphism of the sphere
isotopic to the identity, to the image of a knot of `ℝ³` and a point off it. -/
theorem exists_image_eq_sphereImage {K : Set Canon.SphereThree} (hK : Canon.IsSmoothKnot K)
    {x : Canon.SphereThree} (hx : x ∉ K) :
    ∃ (h : Canon.SphereThree ≃ₜ Canon.SphereThree) (k : ParametrizedKnot) (p : k.complement),
      Canon.AreIsotopic (Homeomorph.refl Canon.SphereThree) h ∧ h '' K = sphereImage k ∧
        h x = complementMap k p := by
  have hconn : ConnectedSpace Canon.SphereThree := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have : Nontrivial Canon.SphereThree :=
    ⟨_, _, Canon.toSphereThree_ne_northPole 0⟩
  have hne : (nhdsWithin x {x}ᶜ).NeBot := inferInstance
  obtain ⟨y, hyK, hyx⟩ := hne.nonempty_of_mem (Filter.inter_mem
    (mem_nhdsWithin_of_mem_nhds ((isOpen_compl_of_isSmoothKnot hK).mem_nhds hx))
    self_mem_nhdsWithin)
  obtain ⟨R, h, hh, hR, hyN⟩ :=
    Canon.exists_linear_areIsotopic_apply_eq y Canon.SphereThree.northPole
  obtain ⟨L, hL, hLK⟩ := (hK.image_linear R hR).exists_link_sphereImage_eq
    fun ⟨z, hz, e⟩ => hyK (h.injective (e.trans hyN.symm) ▸ hz)
  obtain ⟨k, hk⟩ : ∃ k : ParametrizedKnot, L.image = range k := by
    obtain ⟨n, c, h₁, h₂, h₃, h₄⟩ := L
    obtain rfl : n = 1 := hL
    refine ⟨(Knot.Link.ofPeriodOne ⟨1, c, h₁, h₂, h₃, h₄⟩ (Equiv.refl _)).toParametrizedKnot, ?_⟩
    rw [← image_toPeriodOne_toLink, Knot.Link.toParametrizedKnot_toLink,
      Knot.Link.toPeriodOne_ofPeriodOne]
  have hKk : h '' K = sphereImage k := by rw [← hLK, sphereImage, ← hk, Canon.Link.sphereImage]
  obtain ⟨p, hp⟩ : h x ∈ range Canon.toSphereThree := by
    rw [Canon.range_toSphereThree]
    exact fun e => hyx (h.injective (hyN.trans e.symm))
  refine ⟨h, k, ⟨p, fun hpk => hx ?_⟩, hh, hKk, hp.symm⟩
  obtain ⟨z, hz, e⟩ : h x ∈ h '' K := hKk ▸ ⟨p, hpk, hp⟩
  exact h.injective e ▸ hz

/-- **The group of a smooth knot of the sphere is the group of a knot of space.** For every smooth
knot `K` of the 3-sphere and every base point `x` off it, `Canon.knotGroup K x` is isomorphic to
`ParametrizedKnot.knotGroup k p` for a knot `k` of `ℝ³` and a base point `p` to whose images a
homeomorphism of the sphere isotopic to the identity takes `K` and `x`. -/
theorem exists_knotGroupEquiv {K : Set Canon.SphereThree} (hK : Canon.IsSmoothKnot K) (x : ↥Kᶜ) :
    ∃ (h : Canon.SphereThree ≃ₜ Canon.SphereThree) (k : ParametrizedKnot) (p : k.complement),
      Canon.AreIsotopic (Homeomorph.refl Canon.SphereThree) h ∧ h '' K = sphereImage k ∧
        h x = complementMap k p ∧ Nonempty (Canon.knotGroup K x ≃* k.knotGroup p) := by
  obtain ⟨h, k, p, hh, hK, hx⟩ := exists_image_eq_sphereImage hK x.2
  refine ⟨h, k, p, hh, hK, hx, ⟨?_⟩⟩
  let e : ↥Kᶜ ≃ₜ ↥(sphereImage k)ᶜ := h.subtype fun z => by
    rw [← hK, mem_compl_iff, mem_compl_iff, h.injective.mem_set_image]
  have hex : e x = complementMap k p := Subtype.ext hx
  exact (MulEquiv.ofBijective (FundamentalGroup.map (e : C(_, _)) x)
    (FundamentalGroup.map_homeomorph_bijective e x)).trans
      (hex ▸ (knotGroupEquiv k p).symm)

end Published.Links.KnotGroup
