/-
The homology class of a loop as the class of a singular simplex, and the first homology of link
complements in the 3-sphere.
-/
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.CWComplex.CircleReal
import Canon.Lemmas.Knot.GreatCircleGroup

/-!
# Homology classes of loops in link complements

The class in first homology of the singular 1-simplex that runs through a loop is the image of the
loop under the Hurewicz homomorphism.  For the great circle of the 3-sphere this makes the first
homology of the complement infinite cyclic, with an explicit value on every loop.

## Main results

* `Published3.cycleClass_loop`: the class of the 1-simplex of a loop.
* `Published3.exists_addEquiv_greatCircle_complement`: the first homology of the complement of the
  great circle.
-/

open scoped Manifold
open AlgebraicTopology FundamentalGroup

noncomputable section

namespace Published3

/-- The homology class of the singular 1-simplex that runs through a loop is the image of the class
of the loop under the Hurewicz homomorphism. -/
theorem cycleClass_loop {X : Type} [TopologicalSpace X] {x : X} (γ : Path x x)
    (h : Continuous fun z => γ (stdSimplexHomeomorphUnitInterval z)) :
    cycleClass ℤ (singularChainComplexB ℤ X) 1
        (singularChainComplexB.ofSimplex ℤ 1 ⟨fun z => γ (stdSimplexHomeomorphUnitInterval z), h⟩) =
      Hurewicz.loopClass (coeffEquiv.{0} ℤ) x
        (Additive.ofMul (fromPath (Path.Homotopic.Quotient.mk γ))) := by
  have hs : (⟨fun z => γ (stdSimplexHomeomorphUnitInterval z), h⟩ : C(stdSimplex ℝ (Fin 2), X))
      (stdSimplex.vertex 1) = (⟨fun z => γ (stdSimplexHomeomorphUnitInterval z), h⟩ :
        C(stdSimplex ℝ (Fin 2), X)) (stdSimplex.vertex 0) := by
    simp
  have hc := isCycle_ofSimplex_one ℤ _ hs
  apply (ModuleCat.mono_iff_injective ((Hurewicz.chains X
    (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyι 1)).1 inferInstance
  rw [Hurewicz.homologyι_loopClass_mk, cycleClass_of_isCycle ℤ 1 _ hc]
  refine (congrArg (fun f => f.hom (((singularChainComplexB ℤ X).sc 1).moduleCatCyclesIso.inv.hom
      ⟨_, hc⟩)) ((Hurewicz.chains X (ModuleCat.of ℤ (ULift.{0} ℤ))).homology_π_ι 1)).trans ?_
  exact congrArg ((Hurewicz.chains X (ModuleCat.of ℤ (ULift.{0} ℤ))).pOpcycles 1).hom
    (iCycles_moduleCatCyclesIso_inv ℤ 1 _ hc)

/-- The first homology of the complement of the great circle of the 3-sphere is infinite cyclic: the
class of a loop is the number of times that it winds around the circle. -/
theorem exists_addEquiv_greatCircle_complement :
    ∃ e : (singularChainComplexB ℤ Knot.SphereTube.greatCircle.complement).homology 1 ≃+ ℤ,
      ∀ (x : Knot.SphereTube.greatCircle.complement) (g : FundamentalGroup _ x),
        e (Hurewicz.loopClass (coeffEquiv.{0} ℤ) x (Additive.ofMul g)) =
          (Knot.SphereTube.groupEquiv x g).toAdd := by
  obtain ⟨x₀⟩ : Nonempty Knot.SphereTube.greatCircle.complement := inferInstance
  let a : Abelianization (FundamentalGroup _ x₀) ≃* Multiplicative ℤ :=
    (Knot.SphereTube.groupEquiv x₀).abelianizationCongr.trans
      (Abelianization.equivOfComm (H := Multiplicative ℤ)).symm
  refine ⟨(Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) x₀).symm.trans
    (MulEquiv.toAdditiveLeft a), fun x g => ?_⟩
  let P : Path x x₀ := PathConnectedSpace.somePath _ _
  rw [← Knot.SphereTube.groupEquiv_transport P g]
  have h := Hurewicz.loopClass_fundamentalGroupMulEquivOfPath (coeffEquiv.{0} ℤ) P
    (Additive.ofMul g)
  rw [← h, ← Hurewicz.hurewiczAddEquiv_apply]
  show MulEquiv.toAdditiveLeft a ((Hurewicz.hurewiczAddEquiv _ x₀).symm _) = _
  rw [AddEquiv.symm_apply_apply]
  rfl

/-- The first homology of the complement of a link of the 3-sphere is free on the classes of the
meridians, and the classes of the parallels of a tube are given by the linking matrix. -/
theorem exists_addEquiv_complement_sphere {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ e : (singularChainComplexB ℤ L.complement).homology 1 ≃+ (Fin n → ℤ),
      (∀ i, e (Hurewicz.loopClass (coeffEquiv.{0} ℤ) (T.basePoint i)
        (Additive.ofMul (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i 1 0))))) =
          Pi.single i 1) ∧
      ∀ j, e (Hurewicz.loopClass (coeffEquiv.{0} ℤ) (T.basePoint j)
        (Additive.ofMul (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop j 0 1))))) =
          L.linkingMatrix (fun i => (T.corePair i).sphereLinkingNumber 0 1) j := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PathConnectedSpace L.complement := L.pathConnectedSpace_complement_sphere
  obtain ⟨y₀⟩ : Nonempty L.complement := inferInstance
  let P : ∀ i, Path (T.basePoint i) y₀ := fun i => PathConnectedSpace.somePath _ _
  let ℓ : ∀ (i : Fin n) (p q : ℤ), (singularChainComplexB ℤ L.complement).homology 1 :=
    fun i p q => Hurewicz.loopClass (coeffEquiv.{0} ℤ) (T.basePoint i)
      (Additive.ofMul (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i p q))))
  have hℓ : ∀ i p q, ℓ i p q = Hurewicz.loopClass (coeffEquiv.{0} ℤ) y₀ (Additive.ofMul
      (fundamentalGroupMulEquivOfPath (P i)
        (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i p q))))) := fun i p q =>
    (Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ (P i) _).symm
  obtain ⟨ξ, hξm, hξp⟩ := T.exists_monoidHom_linkingMatrix hT P fun i : Fin n =>
    (Pi.single i 1 : Fin n → ℤ)
  let H := Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) y₀
  let c : (singularChainComplexB ℤ L.complement).homology 1 →+ (Fin n → ℤ) :=
    (MonoidHom.toAdditiveLeft (Abelianization.lift ξ)).comp H.symm.toAddMonoidHom
  have hc : ∀ u, c (Hurewicz.loopClass (coeffEquiv.{0} ℤ) y₀ (Additive.ofMul u)) =
      Multiplicative.toAdd (ξ u) := fun u => by
    show MonoidHom.toAdditiveLeft (Abelianization.lift ξ) (H.symm _) = _
    rw [← Hurewicz.hurewiczAddEquiv_apply, AddEquiv.symm_apply_apply]
    exact congrArg Multiplicative.toAdd (Abelianization.lift_apply_of ξ u)
  have hcm : ∀ i, c (ℓ i 1 0) = Pi.single i 1 := fun i => by
    rw [hℓ, hc, hξm]
    rfl
  let d : (Fin n → ℤ) →+ (singularChainComplexB ℤ L.complement).homology 1 :=
    (Fintype.linearCombination ℤ fun i => ℓ i 1 0).toAddMonoidHom
  have hd : ∀ i, d (Pi.single i 1) = ℓ i 1 0 := fun i => by
    show Fintype.linearCombination ℤ (fun i => ℓ i 1 0) (Pi.single i 1) = _
    rw [Fintype.linearCombination_apply_single]
    exact @one_smul ℤ _ _
      ((singularChainComplexB ℤ L.complement).homology 1).isModule.toMulAction (ℓ i 1 0)
  let f : (singularChainComplexB ℤ L.complement).homology 1 →+
      (singularChainComplexB ℤ L.complement).homology 1 := d.comp c - AddMonoidHom.id _
  let δ : FundamentalGroup L.complement y₀ →*
      Multiplicative ((singularChainComplexB ℤ L.complement).homology 1) :=
    AddMonoidHom.toMultiplicativeRight (f.comp (Hurewicz.loopClass (coeffEquiv.{0} ℤ) y₀))
  have hδ := T.eq_one_of_forall_torusLoop δ P fun i => by
    refine (congrArg (fun v => Multiplicative.ofAdd (f v)) (hℓ i 1 0).symm).trans ?_
    show Multiplicative.ofAdd (d (c (ℓ i 1 0)) - ℓ i 1 0) = 1
    rw [hcm, hd, sub_self, ofAdd_zero]
  have hdc : ∀ x, d (c x) = x := fun x => by
    obtain ⟨u, rfl⟩ := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ) y₀ x
    exact sub_eq_zero.1 (congrArg Multiplicative.toAdd (hδ u.toMul))
  have hcd : ∀ v, c (d v) = v := fun v => by
    have h : (c.comp d).toIntLinearMap = LinearMap.id := LinearMap.pi_ext' fun i =>
      LinearMap.ext_ring (by
        show c (d (Pi.single i 1)) = Pi.single i 1
        rw [hd, hcm])
    exact congrArg (fun f => f v) h
  refine ⟨{ c with invFun := d, left_inv := hdc, right_inv := hcd }, hcm, fun j => ?_⟩
  show c (ℓ j 0 1) = _
  rw [hℓ, hc, hξp]
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

end Published3

end
