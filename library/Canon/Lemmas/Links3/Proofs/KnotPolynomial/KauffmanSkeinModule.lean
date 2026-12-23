import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Skein.ClassEquiv
import Canon.Bridge.Proofs.Skein.LinkClassMap
import Canon.Bridge.Proofs.Skein.SpaceBracket
import Canon.Lemmas.Links3.Proofs.KnotPolynomial.KauffmanLambda
import Canon.Lemmas.Skein.Kauffman.EmptyLinkRelations
import Canon.Lemmas.Skein.KauffmanFraming
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanSkein.Value
import Canon.Other.Proofs.Manifold.SphereOrientation

/-!
# The Kauffman skein module of the three-sphere, by diagrams and by pictures in balls

A proof in the library writes the Kauffman skein module of the three-sphere
(`Canon.SphereKauffmanSkeinModule`) with the types of unoriented framed links of space and with
relations between diagrams.  The official module `Skein.KauffmanSkeinModule` is the one of an
oriented manifold: its links are swept out by annuli, and its relations are between links that
differ inside a ball.  On the three-sphere, and on space, the two agree.

## Main definitions

In the namespace `Published3.Links.KauffmanSkein`:

* `spaceTypeEquiv`, `sphereTypeEquiv`: the types of unoriented framed links are the official isotopy
  classes of framed links of space and of the three-sphere.

## Main results

* `spaceTypeEquiv_linkClass`: the class of a framed link is that of thin annuli along it.
* `exists_linearEquiv_sphere`: the Kauffman skein modules of the three-sphere agree.
* `exists_linearEquiv_euclidean`: the official module of space is the same.
-/

open Diagram Skein.OtherBridge
open scoped Manifold ContDiff Real

noncomputable section

namespace Published3.Links.KauffmanSkein

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### Types of unoriented framed links -/

/-- **The types agree in space**: the types of unoriented framed links are the official isotopy
classes of framed links of space.  A framed link goes to the class of thin annuli along it. -/
def spaceTypeEquiv : Canon.UnorientedFramedLinkType ≃ Skein.LinkClass (𝓡 3) E3 :=
  Equiv.ofBijective
    (Quot.lift (fun F => linkClass F.toFramedLink) fun _ _ h => linkClass_eq_of_isIsotopic
      (Canon.SpatialFramedLink.isIsotopic_toFramedLink_of_isIsotopicUnoriented h))
    ⟨by
      rintro ⟨F⟩ ⟨G⟩ h
      exact Quot.sound (Canon.SpatialFramedLink.isIsotopicUnoriented_of_toFramedLink_isIsotopic
        (isIsotopic_of_linkClass_eq (Canon.standardOrientation 3) finrank_euclideanSpace_fin h)),
    fun c => by
      obtain ⟨L, rfl⟩ := exists_linkClass_eq c
      exact ⟨Quot.mk _ (Canon.Skein.WritheForm.toSpatial L), rfl⟩⟩

/-- The class of a framed link of space is that of the annuli of any admissible width along it. -/
theorem spaceTypeEquiv_linkClass (F : Canon.SpatialFramedLink) {w : ℝ} (hw : 0 < w)
    (h : Skein.IsBandFamily (𝓡 3)
      ((Knot.FramedLink.ofPeriodOneFramed F (Equiv.refl _)).bandOfWidth w)) :
    spaceTypeEquiv (Canon.SphereKauffmanSkeinModule.linkClass F) =
      Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) E3)
        ((Knot.FramedLink.ofPeriodOneFramed F (Equiv.refl _)).bandLink w h) :=
  linkClass_toFramedLink_eq_bandLink F hw h

/-- **The types agree on the three-sphere**: the types of unoriented framed links of space are the
official isotopy classes of framed links of the three-sphere. -/
def sphereTypeEquiv : Canon.UnorientedFramedLinkType ≃ Skein.LinkClass (𝓡 3) Canon.SphereThree :=
  Equiv.ofBijective
    (Quot.lift (fun F => linkClass F.toSphereLink) fun _ _ h =>
      linkClass_eq_of_isIsotopic (Canon.SpatialFramedLink.isIsotopic_toSphereLink h))
    ⟨by
      rintro ⟨F⟩ ⟨G⟩ h
      exact Quot.sound (Canon.SpatialFramedLink.isIsotopic_toSphereLink_iff.1
        (isIsotopic_of_linkClass_eq (Canon.ManifoldOrientation.sphere 3)
          finrank_euclideanSpace_fin h)),
    fun c => by
      obtain ⟨L, rfl⟩ := exists_linkClass_eq c
      obtain ⟨F, hF⟩ := Canon.SpatialFramedLink.exists_isIsotopic_toSphereLink L
      exact ⟨Quot.mk _ F, (linkClass_eq_of_isIsotopic hF).symm⟩⟩

/-- Inverse stereographic projection preserves the orientation. -/
theorem preserves_toSphereThree : (Manifold.Orientation.euclidean 3).Preserves
    (Manifold.sphereOrientation 3) Canon.toSphereThree :=
  Knot.toSphereThree_eq_stereoInv ▸ Knot.preserves_stereoInv

/-- The class of a framed link on the three-sphere is that of the image under inverse stereographic
projection of annuli along it in space. -/
theorem sphereTypeEquiv_linkClass {F : Canon.SpatialFramedLink} {K : Skein.FramedLink (𝓡 3) E3}
    (hK : spaceTypeEquiv (Canon.SphereKauffmanSkeinModule.linkClass F) =
      Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) E3) K) :
    sphereTypeEquiv (Canon.SphereKauffmanSkeinModule.linkClass F) =
      Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) Canon.SphereThree)
        (K.map Canon.toSphereThree) :=
  linkClass_map Canon.contMDiff_toSphereThree Canon.toSphereThree_injective preserves_toSphereThree
    Canon.mfderiv_toSphereThree_injective (fun _ _ => BoundarylessManifold.isInteriorPoint) hK

/-! ### The skein modules -/

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R} {Λ : PD → R}

/-- The value of Kauffman's polynomial on a framed link is the value of `Λ` on its diagrams. -/
theorem kauffman_eq_toPlanarCodes (hΛ : LinkPoly.IsKauffmanLambda a z Λ)
    {F : Canon.SpatialFramedLink} (hF : F.numComponents ≠ 0) {D : Canon.UnorientedDiagram}
    (hD : D.RepresentsFramed F) {K : Skein.FramedLink (𝓡 3) E3}
    (hK : linkClass F.toFramedLink = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) E3) K) :
    Skein.FramedLink.kauffman a Λ K = KauffmanLambda.toPlanarCodes Λ D := by
  obtain ⟨D₀, M, hM, hMF⟩ := F.exists_representsFramed
  set K₂ := Knot.FramedLink.ofPeriodOneFramed (M.blackboard hM.1.immersed) (Equiv.refl _) with hK₂
  have hL : K₂.toLink.toPeriodOne = M := Knot.Link.toPeriodOne_ofPeriodOne M
  obtain ⟨D', hD'⟩ := exists_isProjectionOf_of_isGeneric_toPeriodOne (L := K₂.toLink)
    (hL.symm ▸ hM.1)
  obtain ⟨P, o, hP⟩ := PD.exists_presents D'
  have hor : ∀ i t, K₂.framing i t 2 = 0 ∧
      inner ℝ (K₂.framing i t) (deriv (K₂.toFun i) t) = 0 := by
    intro i t
    have hd : deriv (K₂.toFun i) t = (2 * π)⁻¹ • deriv (M.curve i) ((2 * π)⁻¹ * t) :=
      Knot.Link.deriv_curve_comp_const_mul (M.curve i) (2 * π)⁻¹ t
    refine ⟨rfl, ?_⟩
    rw [hd, inner_smul_right]
    show _ * inner ℝ (Canon.blackboardField (M.curve i) ((2 * π)⁻¹ * t)) _ = 0
    simp [Canon.blackboardField, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  obtain ⟨w, hw, hband⟩ := K₂.exists_pos_isBandFamily
  have hfam := hband w hw le_rfl
  have hiso : K.IsotopicB (K₂.bandLink w hfam) := by
    refine Quotient.exact (s := Skein.FramedLink.isotopySetoid (𝓡 3) E3) ?_
    rw [← hK, ← linkClass_toFramedLink_eq_bandLink _ hw hfam]
    exact (linkClass_eq_of_isIsotopic
      (Canon.SpatialFramedLink.isIsotopic_toFramedLink_of_isIsotopicUnoriented
        hMF.isIsotopicUnoriented)).symm
  have hrep : (P.toLinkDiagram o).RepresentsFramed F :=
    ⟨M, hL ▸ hP.isProjectionOf_toLinkDiagram hD', hMF⟩
  have hn : M.numComponents ≠ 0 := by
    obtain ⟨e, -⟩ := hMF
    rwa [show M.numComponents = F.numComponents from Fin.equiv_iff_eq.1 ⟨e⟩]
  have hrep' : (P.toLinkDiagram o).toUnorientedDiagram.RepresentsFramed F :=
    .of_linkDiagram hrep (Canon.UnorientedDiagram.isIso_refl _)
  rw [hiso.kauffman_eq hΛ, K₂.kauffman_bandLink_of_horizontal hΛ hn hD' hor hP hfam hw,
    (KauffmanLambda.isKauffmanLambda_toPlanarCodes hΛ).eq_of_representsFramed hD hrep'
      (Canon.SpatialFramedLink.isIsotopicUnoriented_refl F),
    KauffmanLambda.toPlanarCodes_of_isPlanar Λ (P.toLinkDiagram_isPlanar o)
      (by rwa [hrep'.numComponents_eq])]
  exact (hΛ.1 _ _ (PD.planar _).out P.planar.out
    (.inl (PD.isoCarrying_ofUnoriented_toLinkDiagram P o).iso)).symm

/-- A framed link without components thickens to the empty link only. -/
theorem eq_empty_iff {F : Canon.SpatialFramedLink} {K : Skein.FramedLink (𝓡 3) E3}
    (hK : linkClass F.toFramedLink = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) E3) K) :
    K = ∅ ↔ F.numComponents = 0 := by
  set K₂ := Knot.FramedLink.ofPeriodOneFramed F (Equiv.refl _)
  obtain ⟨w, hw, hband⟩ := K₂.exists_pos_isBandFamily
  have hfam := hband w hw le_rfl
  have hiso : K.IsotopicB (K₂.bandLink w hfam) :=
    Quotient.exact (s := Skein.FramedLink.isotopySetoid (𝓡 3) E3)
      (hK.symm.trans (linkClass_toFramedLink_eq_bandLink F hw hfam))
  rw [hiso.eq_empty_iff, Skein.FramedLink.eq_empty_iff]
  exact Skein.bandSet_eq_empty_iff _

/-- Two modules which are free of rank one, on given elements, are isomorphic. -/
theorem exists_linearEquiv_of_basis {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {m : M} {φ : M →ₗ[R] R} (hφ : φ m = 1) (hm : ∀ y : M, ∃ r : R, r • m = y)
    (b : Module.Basis (Fin 1) R N) : ∃ e : M ≃ₗ[R] N, e m = b 0 := by
  have hbij : Function.Bijective φ := by
    refine ⟨(injective_iff_map_eq_zero φ).2 fun y hy => ?_, fun r => ⟨r • m, ?_⟩⟩
    · obtain ⟨r, rfl⟩ := hm y
      rw [map_smul, hφ, smul_eq_mul, mul_one] at hy
      rw [hy, zero_smul]
    · rw [map_smul, hφ, smul_eq_mul, mul_one]
  refine ⟨(LinearEquiv.ofBijective φ hbij).trans
    ((LinearEquiv.funUnique (Fin 1) R R).symm.trans b.equivFun.symm), ?_⟩
  simp [hφ, Module.Basis.equivFun_symm_apply]

open Canon.SphereKauffmanSkeinModule in
/-- **The Kauffman skein modules agree in space**: the skein module by diagrams is isomorphic to the
official one of space, and every framed link goes to the annuli of its class. -/
theorem exists_linearEquiv_euclidean (a x : Rˣ) :
    ∃ e : Canon.SphereKauffmanSkeinModule a x ≃ₗ[R]
        Skein.KauffmanSkeinModule (Manifold.Orientation.euclidean 3) R a x,
      ∀ (F : Canon.SpatialFramedLink) (K : Skein.FramedLink (𝓡 3) E3),
        spaceTypeEquiv (Canon.SphereKauffmanSkeinModule.linkClass F) =
            Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) E3) K →
          e (mk a x F) =
            kauffmanSkeinModule.toReduced (Manifold.Orientation.euclidean 3) R a x K := by
  obtain ⟨-, ⟨b, hb⟩, hT, P, hP, -, hL⟩ := Skein.KauffmanSkeinModule.kauffman_euclidean a x
  obtain ⟨Λ, hΛ, -⟩ := Skein.KauffmanSphere.exists_isKauffmanLambda_addLoop a (x : R)
    (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1)
    (by rw [sub_add_cancel, mul_comm, mul_assoc, Units.inv_mul, mul_one])
  have hΦ := KauffmanLambda.isKauffmanLambda_toPlanarCodes hΛ
  obtain ⟨φ, hφ⟩ := exists_functional hΦ fun D F hD hF =>
    (addCircle_and_exists_mk_eq hΦ hD.represents (hD.numComponents_eq ▸ hF)).1
  obtain ⟨e, he⟩ := exists_linearEquiv_of_basis hφ
    (span_flatUnlink_zero fun D F hD hF => mk_eq_smul_flatUnlink hΦ hD hF) b
  refine ⟨e, fun F K hK => ?_⟩
  by_cases hF : F.numComponents = 0
  · obtain rfl := (eq_empty_iff hK).2 hF
    rw [← hb, ← he]
    refine congrArg e (mk_eq_mk_of_isIsotopicUnoriented
      (Canon.SpatialFramedLink.IsIsotopic.isIsotopicUnoriented ?_)).symm
    exact ⟨Equiv.cast (congrArg Fin hF.symm), .refl, fun _ => .id, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i⟩
  · obtain ⟨D, hD⟩ := F.exists_representsFramed
    have hD' : D.toUnorientedDiagram.RepresentsFramed F :=
      .of_linkDiagram hD (Canon.UnorientedDiagram.isIso_refl _)
    have hK0 : K ≠ ∅ := fun h => hF ((eq_empty_iff hK).1 h)
    have hT₁ := Skein.KauffmanSphere.isTrivialKnot_annulusLink_one
    rw [hL K _ hK0 hT₁, hT _ hT₁,
      hP.eq_of_ne_empty_euclidean (Skein.KauffmanSphere.isKauffmanPolynomial_kauffman hΛ) hK0,
      kauffman_eq_toPlanarCodes hΛ hF hD' hK, mk_eq_smul_flatUnlink hΦ hD' hF,
      mk_addCircle (circles_representsFramed 0) (circles_representsFramed 1), map_smul, map_smul,
      he, hb]
    congr 2
    have hx : (x : R) * ((x⁻¹ : Rˣ) : R) = 1 := x.mul_inv
    linear_combination hx

section Map

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [T2Space M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- A smooth injective orientation-preserving map carries framed links to framed links and induces a
linear map of the Kauffman skein modules. -/
theorem exists_map_toReduced (a x : Rˣ) {j : M → M'} (hj : ContMDiff I I' ∞ j)
    (hinj : Function.Injective j) (ho : o.Preserves o' j) :
    ∃ f : Skein.KauffmanSkeinModule o R a x →ₗ[R] Skein.KauffmanSkeinModule o' R a x,
      ∀ L : Skein.FramedLink I M, f (kauffmanSkeinModule.toReduced o R a x L) =
        kauffmanSkeinModule.toReduced o' R a x (L.map j) := by
  obtain ⟨f, hf⟩ := Skein.KauffmanLinkModule.exists_map R a x hj hinj ho
  have h : Skein.KauffmanLinkModule.emptyLinkRelations o R a x ≤
      (Skein.KauffmanLinkModule.emptyLinkRelations o' R a x).comap f := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨T, hT, rfl⟩
    refine Submodule.subset_span ⟨T.map j, Skein.isTrivialUnion_empty_iff.1
      ((Skein.isTrivialUnion_empty_iff.2 hT).of_image_union hj hinj ho (U := ∅)
        (Set.disjoint_empty _) ?_ ?_), ?_⟩
    · rw [Skein.FramedLink.coe_empty, Skein.FramedLink.coe_empty, Set.image_empty, Set.union_empty]
    · rw [Skein.FramedLink.coe_map hj hinj ho, Set.union_empty]
    · rw [map_sub, map_smul, map_smul, hf, hf, Skein.FramedLink.map_empty]
  exact ⟨Submodule.mapQ _ _ f h, fun L => congrArg Submodule.Quotient.mk (hf L)⟩

end Map

open Canon.SphereKauffmanSkeinModule in
/-- **The Kauffman skein modules of the three-sphere agree**: the skein module by diagrams is
isomorphic to the official one of the three-sphere, and every framed link goes to the annuli of its
class. -/
theorem exists_linearEquiv_sphere (a x : Rˣ) :
    ∃ e : Canon.SphereKauffmanSkeinModule a x ≃ₗ[R]
        Skein.KauffmanSkeinModule (Manifold.sphereOrientation 3) R a x,
      ∀ (F : Canon.SpatialFramedLink) (K : Skein.FramedLink (𝓡 3) Canon.SphereThree),
        sphereTypeEquiv (Canon.SphereKauffmanSkeinModule.linkClass F) =
            Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) Canon.SphereThree) K →
          e (mk a x F) =
            kauffmanSkeinModule.toReduced (Manifold.sphereOrientation 3) R a x K := by
  obtain ⟨e, he⟩ := exists_linearEquiv_euclidean a x
  obtain ⟨f, hf⟩ := exists_map_toReduced (R := R) a x Canon.contMDiff_toSphereThree
    Canon.toSphereThree_injective preserves_toSphereThree
  obtain ⟨-, ⟨b, hb⟩, -⟩ := Skein.KauffmanSkeinModule.kauffman_euclidean a x
  obtain ⟨-, ⟨b', hb'⟩, -⟩ :=
    Skein.KauffmanSkeinModule.kauffman_sphere a x (Manifold.sphereOrientation 3)
  set g := b.equiv b' (Equiv.refl _)
  have hg : (g : _ →ₗ[R] _) = f := b.ext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, hb, hf, hb',
      Skein.FramedLink.map_empty]
  refine ⟨e.trans g, fun F K hK => ?_⟩
  obtain ⟨K₀, hK₀⟩ := Quotient.exists_rep
    (spaceTypeEquiv (Canon.SphereKauffmanSkeinModule.linkClass F))
  have hiso : K.IsotopicB (K₀.map Canon.toSphereThree) :=
    Quotient.exact (s := Skein.FramedLink.isotopySetoid (𝓡 3) Canon.SphereThree)
      (hK.symm.trans (sphereTypeEquiv_linkClass hK₀.symm))
  rw [LinearEquiv.trans_apply, he F K₀ hK₀.symm]
  refine (DFunLike.congr_fun hg _).trans ((hf K₀).trans ?_)
  exact congrArg Submodule.Quotient.mk
    (Skein.KauffmanLinkModule.mk_eq_mk_of_isotopic _ R a x hiso).symm

end Published3.Links.KauffmanSkein
