import Canon.Lemmas.Links2.LinkHomology.Cochain
import Canon.Lemmas.Links2.LinkHomology.Values
import Canon.Lemmas.Links2.Proofs.Alexander.SymmetrizedLink
import Canon.Lemmas.Links2.Proofs.SingularHomology.Hurewicz
import Canon.Other.Proofs.Lemmas.Manifold.Link.LinkingCocycle

/-!
# Linking numbers on the homology of a link complement

`Canon.Link.linkingEquiv` identifies the first homology group of the complement of a link in the
3-sphere with `ℤⁿ` by the turns of the solid angles of the components, and
`Canon.Link.linkingCocycle` counts these turns along a singular simplex closed up at the point at
infinity. The official `Published2.LinkHomology.linkingEquiv` is the isomorphism that sends the
meridians to the standard vectors, and `Published2.LinkHomology.linkingCochain` its value on a
simplex closed up by any system of paths. The two agree for every link.

The links of the proofs have period one and the official ones period `2π`; `Knot.Link.toPeriodOne`
is a bijection between the two, by `Knot.Link.toPeriodOne_ofPeriodOne`.

## Main definitions

* `Published2.Links.LinkComplement.complementHomology`: the homology of the complement in both
  forms.
* `Published2.Links.LinkComplement.closingPath`: the paths that close up the simplices.

## Main results

* `Published2.Links.LinkComplement.linkingEquiv_toPeriodOne`: the coordinates agree.
* `Published2.Links.LinkComplement.linkingCocycle_toPeriodOne`: the cocycles agree.
-/

open scoped Manifold Simplicial
open AlgebraicTopology FundamentalGroup Metric

noncomputable section

namespace Published2.Links.LinkComplement

/-- The coordinates of the homology class of a loop are the turns of the solid angles of the
components along the loop. -/
theorem linkingEquiv_hurewiczMap (M : Canon.Link) {x : ↥M.sphereImageᶜ}
    (g : FundamentalGroup ↥M.sphereImageᶜ x) :
    M.linkingEquiv (otherHomologyEquiv 1 _ (Homology.hurewiczMap x g).toAdd) =
      (M.angleHom x g).toAdd := by
  have := M.pathConnectedSpace_compl_sphereImage
  let δ := PathConnectedSpace.somePath x M.farPoint
  have h : (Homology.hurewiczMap x g).toAdd =
      (Homology.hurewiczMap M.farPoint (fundamentalGroupMulEquivOfPath δ g)).toAdd := by
    refine (Homology.toAdd_hurewiczMap x g).trans ?_
    rw [← Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ δ]
    exact (Homology.toAdd_hurewiczMap _ _).symm
  have h2 : otherHomologyEquiv 1 _
      (Homology.hurewiczMap M.farPoint (fundamentalGroupMulEquivOfPath δ g)).toAdd =
      (Canon.Hurewicz.hurewiczIso M.farPoint).toLinearEquiv.toAddEquiv
        (Canon.abelianizedClass (fundamentalGroupMulEquivOfPath δ g)) :=
    (Links.Hurewicz.hurewiczIso_eq M.farPoint
      (Abelianization.of (fundamentalGroupMulEquivOfPath δ g))).symm
  rw [h, h2]
  refine (congrArg (M.abelianAngles M.farPoint) (AddEquiv.symm_apply_apply _ _)).trans ?_
  exact congrArg Multiplicative.toAdd (M.angleHom_conj _ g)

variable {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The complement in the 3-sphere of a link, read in period `2π` and in period one. -/
abbrev complementEquiv : K.toSphere.complement ≃ₜ ↥K.toPeriodOne.sphereImageᶜ :=
  Alexander.complementOfEq K.sphereImage_toPeriodOne

/-- The first homology group of the complement of a link, in the form of the official notions and in
that of the proofs. -/
def complementHomology : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of K.toSphere.complement) →ₗ[ℤ]
      Canon.singularHomology 1 ↥K.toPeriodOne.sphereImageᶜ :=
  (otherHomologyEquiv 1 _).toLinearMap.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (complementEquiv K : C(_, _)))).hom

/-- The coordinates of the homology class of a loop, carried over to the proofs. -/
theorem linkingEquiv_complementHomology {x : K.toSphere.complement}
    (g : FundamentalGroup K.toSphere.complement x) :
    K.toPeriodOne.linkingEquiv (complementHomology K (Homology.hurewiczMap x g).toAdd) =
      (K.toPeriodOne.angleHom (complementEquiv K x)
        (FundamentalGroup.map
          (complementEquiv K : C(K.toSphere.complement, ↥K.toPeriodOne.sphereImageᶜ)) x
            g)).toAdd := by
  rw [← linkingEquiv_hurewiczMap]
  refine congrArg (fun a => K.toPeriodOne.linkingEquiv (otherHomologyEquiv 1 _ a)) ?_
  rw [Homology.toAdd_hurewiczMap, Homology.toAdd_hurewiczMap]
  exact _root_.Hurewicz.loopClass_map _ _ _ _

/-- **Linking numbers of homology classes.** For every link in the 3-sphere the isomorphism of the
first homology group of the complement with `ℤⁿ` is the official one. -/
theorem linkingEquiv_toPeriodOne (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of K.toSphere.complement)) :
    K.toPeriodOne.linkingEquiv (complementHomology K c) =
      LinkHomology.linkingEquiv K.toSphere c := by
  choose x g hg using LinkHomology.exists_isMeridian K.toSphere
  conv_lhs => rw [LinkHomology.eq_sum_meridian K.toSphere hg c, map_sum, map_sum]
  have h : ∀ i, K.toPeriodOne.linkingEquiv (complementHomology K
      (LinkHomology.linkingEquiv K.toSphere c i • (Homology.hurewiczMap (x i) (g i)).toAdd)) =
      LinkHomology.linkingEquiv K.toSphere c i • (Pi.single i 1 : Fin n → ℤ) := by
    intro i
    rw [map_zsmul, map_zsmul, linkingEquiv_complementHomology,
      Alexander.angleHom_of_isMeridian K (hg i)]
    rfl
  have hv : ∀ v : Fin n → ℤ, ∑ i, v i • (Pi.single i 1 : Fin n → ℤ) = v := fun v => by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  exact (Finset.sum_congr rfl fun i _ => h i).trans (hv _)

/-- The paths in the complement from the point at infinity that close up the singular simplices in
the proofs. -/
def closingPath (y : K.toSphere.complement) :
    Path ((complementEquiv K).symm K.toPeriodOne.farPoint) y :=
  have := K.toPeriodOne.pathConnectedSpace_compl_sphereImage
  (PathConnectedSpace.somePath K.toPeriodOne.farPoint (complementEquiv K y)).map
    (complementEquiv K).symm.continuous

/-- **Linking cocycles.** For every link in the 3-sphere and every singular simplex of the
complement, the cocycle of a component has the value of the official linking cochain with the paths
`closingPath`. -/
theorem linkingCocycle_toPeriodOne (i : Fin n)
    (s : Canon.SingularSimplex ↥K.toSphere.complement 1) :
    K.toPeriodOne.linkingCocycle i ((complementEquiv K : C(_, _)).comp s) =
      LinkHomology.linkingCochain K.toSphere i (closingPath K) (SingularSimplex.ofMap s) := by
  have := K.toPeriodOne.pathConnectedSpace_compl_sphereImage
  let E := complementEquiv K
  let f : C(unitInterval, K.toSphere.complement) :=
    s.comp (stdSimplexHomeomorphUnitInterval.symm : C(_, _))
  let γ : Path (f 0) (f 1) := ⟨f, rfl, rfl⟩
  have h₁ : LinkHomology.linkingCochain K.toSphere i (closingPath K) (SingularSimplex.ofMap s) =
      LinkHomology.linkingEquiv K.toSphere (Homology.hurewiczMap _ (fromPath
        (Path.Homotopic.Quotient.mk (((closingPath K (f 0)).trans γ).trans
          (closingPath K (f 1)).symm)))).toAdd i := rfl
  have h₂ : K.toPeriodOne.linkingCocycle i ((E : C(_, _)).comp s) =
      K.toPeriodOne.abelianAngles K.toPeriodOne.farPoint
        (Canon.Hurewicz.closeUpMap K.toPeriodOne.farPoint ((E : C(_, _)).comp f)) i :=
    congrArg (fun a => K.toPeriodOne.abelianAngles K.toPeriodOne.farPoint a i)
      (Canon.Hurewicz.fromChains_chain _ _)
  rw [h₁, h₂, ← linkingEquiv_toPeriodOne, linkingEquiv_complementHomology]
  let a := PathConnectedSpace.somePath K.toPeriodOne.farPoint (E (f 0))
  let b := PathConnectedSpace.somePath K.toPeriodOne.farPoint (E (f 1))
  have h₃ : fromPath ((Path.Homotopic.Quotient.mk a).trans
      ((Path.Homotopic.Quotient.mk (γ.map E.continuous)).trans
        (Path.Homotopic.Quotient.mk b).symm)) =
      fromPath (Path.Homotopic.Quotient.mk ((a.trans (γ.map E.continuous)).trans b.symm)) := by
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  refine congrArg (fun g => (K.toPeriodOne.angleHom K.toPeriodOne.farPoint g).toAdd i)
    (h₃.trans ?_)
  refine congrArg (fun q => fromPath (Path.Homotopic.Quotient.mk q)) (?_ : _ =
    (((closingPath K (f 0)).trans γ).trans (closingPath K (f 1)).symm).map E.continuous)
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  rfl

end Published2.Links.LinkComplement
