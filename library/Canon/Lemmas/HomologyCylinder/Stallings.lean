import Canon.HomologyCylinder.Johnson
import Canon.Lemmas.FundamentalGroup.StallingsMap
import Canon.Lemmas.SingularHomology.ZerothHomologyMap
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# Stallings' theorem for the two ends of a homology cylinder

A homology cylinder over a surface with one boundary circle is path connected, its second
homology vanishes with that of the surface, and so, the fundamental group of the surface being
free, both of its embeddings induce isomorphisms of all the nilpotent quotients of the
fundamental groups.

## Main results

* `HomologyCylinder.pathConnectedSpace_carrier`: the cylinder is path connected.
* `HomologyCylinder.bijective_piPlus_piMinus`: the isomorphisms of nilpotent quotients.
-/

open CategoryTheory AlgebraicTopology TopManifold

namespace FundamentalGroup

/-- With the trivial equation of base points `mapOfEq` is `map`. -/
theorem mapOfEq_rfl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (x : X) :
    mapOfEq f (rfl : f x = f x) = map f x := by
  refine MonoidHom.ext fun p => ?_
  simp [mapOfEq, Iso.conj, Iso.homCongr]

end FundamentalGroup

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g} (M : HomologyCylinder S)

/-- A homology cylinder is path connected: every path component meets the image of the
connected surface, because an embedding is onto in degree zero homology. -/
theorem pathConnectedSpace_carrier : PathConnectedSpace M.carrier := by
  have := Surface.IsOfType.pathConnectedSpace S.isOfType
  let A : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hmk : ∀ m : M.carrier,
      ZerothHomotopy.mk m = ZerothHomotopy.mk (M.plus S.basepoint) := by
    intro m
    have hsurj : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj A).map
        (TopCat.ofHom M.plus)).hom := by
      have := M.isIso_plus 0
      exact (ConcreteCategory.bijective_of_isIso _).2
    obtain ⟨z, hz⟩ := hsurj ((singularHomologyZeroLinearEquiv A M.carrier).symm
      (Finsupp.single (ZerothHomotopy.mk m) (ULift.up 1)))
    have h := mapDomain_singularHomologyZeroLinearEquiv_map A M.plus
      (fun c => c = ZerothHomotopy.mk (M.plus S.basepoint)) (fun _ => True)
      (fun x => eq_true (Quotient.sound ((PathConnectedSpace.joined x S.basepoint).map
        M.plus.continuous))) z
    rw [hz, LinearEquiv.apply_symm_apply, Finsupp.mapDomain_single] at h
    by_contra hne
    have h0 := congrArg (fun v => v False) h
    simp only [Finsupp.single_apply, hne, if_true] at h0
    rw [Finsupp.mapDomain_of_notMem_range] at h0
    · exact one_ne_zero (congrArg ULift.down h0)
    · simp
  exact ⟨⟨M.plus S.basepoint⟩, fun x y => Quotient.exact ((hmk x).trans (hmk y).symm)⟩

/-- The second homology of a homology cylinder vanishes when that of the surface does. -/
theorem subsingleton_homology_two
    (h2 : Subsingleton ((singularChainsOver ℤ S.carrier).homology 2)) :
    Subsingleton ((singularChainsOver ℤ M.carrier).homology 2) := by
  have := M.isIso_plus 2
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S.carrier)) := h2
  exact (ConcreteCategory.bijective_of_isIso
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom M.plus))).2.subsingleton

/-- **Stallings' theorem for a homology cylinder**: when the fundamental group of the surface is
free and its second homology vanishes, both embeddings induce isomorphisms of every nilpotent
quotient of the fundamental groups. -/
theorem bijective_piPlus_piMinus {α : Type}
    (e : FreeGroup α ≃* FundamentalGroup S.carrier S.basepoint)
    (h2 : Subsingleton ((singularChainsOver ℤ S.carrier).homology 2)) (k : ℕ) :
    Function.Bijective (QuotientGroup.map _ _ M.piPlus (Group.lowerCentralSeries_le_comap _ k)) ∧
      Function.Bijective (QuotientGroup.map _ _ M.piMinus
          (Group.lowerCentralSeries_le_comap _ k)) := by
  have := Surface.IsOfType.pathConnectedSpace S.isOfType
  have := M.pathConnectedSpace_carrier
  have h2' := M.subsingleton_homology_two h2
  refine ⟨(FundamentalGroup.bijective_quotient_map_of_isIso M.plus S.basepoint e
    (M.isIso_plus 1) h2' k).2, ?_⟩
  have key : ∀ (z : M.carrier) (hz : M.minus S.basepoint = z),
      Function.Bijective (QuotientGroup.map _ _ (FundamentalGroup.mapOfEq M.minus hz)
          (Group.lowerCentralSeries_le_comap _ k)) := by
    rintro z rfl
    rw [FundamentalGroup.mapOfEq_rfl]
    exact (FundamentalGroup.bijective_quotient_map_of_isIso M.minus S.basepoint e
      (M.isIso_minus 1) h2' k).2
  exact key _ _

end HomologyCylinder
