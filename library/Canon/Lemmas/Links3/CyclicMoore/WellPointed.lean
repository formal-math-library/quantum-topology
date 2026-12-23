/-
The Moore spaces of cyclic groups as summands of wedges.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Links3.CyclicMoore.Boxes
import Canon.Lemmas.Links3.CyclicMoore.Homology
import Canon.Lemmas.Links3.CyclicMoore.Sphere
import Canon.Lemmas.Topology.CWComplex.WellPointed
import Canon.Lemmas.Topology.FormalSuspensionWedge
import Canon.Lemmas.Topology.MooreWedge

/-!
# The Moore spaces of cyclic groups as summands of wedges

The Moore spaces of cyclic groups are well-pointed, and the formal suspensions of the Moore space
of `ℤ` are told apart by their cohomology.

## Main results

* `Published3.CyclicMoore.isWellPointed`.
* `Published3.CyclicMoore.stablyEquivalent_zero_iff`: the dimension of a sphere is a stable
  invariant.
-/

open CategoryTheory Limits AlgebraicTopology Topology

universe u

noncomputable section

namespace Published3.CyclicMoore

/-- For `m = 0` the quotient of the disc is a Moore space `M(ℤ, 2)`. -/
theorem isMooreSpace_zero : IsMooreSpace ℤ 2 (Space 0) := by
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ Space 0 :=
    (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := Fin 2 → ℝ) (by simp)).symm.trans
      homeomorphSphere.symm
  obtain ⟨f⟩ := TopCat.nonempty_reducedSingularHomology_sphere_linearEquiv ℤ 2
  have hs := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  refine ⟨⟨proj 0 ⟨0, by simp⟩⟩, inferInstance,
    nonempty_cwComplex_of_homeomorph (EuclideanSpace.nonempty_cwComplex_sphere 2) e,
    ⟨((TopCat.reducedSingularHomologyLinearEquivOfHomeomorph ℤ e 2).symm.trans f).toAddEquiv⟩,
    fun k hk => ?_, fun _ => e.symm.toHomotopyEquiv.simplyConnectedSpace⟩
  have := TopCat.subsingleton_reducedSingularHomology_sphere ℤ hk
  exact (TopCat.reducedSingularHomologyLinearEquivOfHomeomorph ℤ e k).symm.toEquiv.subsingleton

/-- The Moore spaces of cyclic groups are Moore spaces. -/
theorem exists_isMooreSpace (m : ℕ) : ∃ (G : Type) (_ : AddCommGroup G) (n : ℕ),
    IsMooreSpace G n (cyclicMooreSpace m).right := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨ℤ, inferInstance, 2, isMooreSpace_zero⟩
  · have : NeZero m := ⟨hm.ne'⟩
    exact ⟨ZMod m, inferInstance, 1, isMooreSpace m⟩

/-- The Moore spaces of cyclic groups are well-pointed. -/
theorem isWellPointed (m : ℕ) : (cyclicMooreSpace m).IsWellPointed := by
  obtain ⟨G, _, n, h⟩ := exists_isMooreSpace m
  exact h.isWellPointed

/-- Isomorphic pointed spaces are homotopy equivalent as pointed spaces. -/
theorem nonempty_basedHomotopyEquiv_of_iso {X Y : PointedTopCat.{u}} (φ : X ≅ Y) :
    Nonempty (ContinuousMap.BasedHomotopyEquiv X.pt Y.pt) :=
  ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph
    (TopCat.homeoOfIso ((Under.forget _).mapIso φ))
    (ConcreteCategory.congr_hom (Under.w φ.hom) PUnit.unit)

/-- The wedge of one space is the space. -/
def iWedgeIso {J : Type u} [Unique J] (X : J → PointedTopCat.{u}) :
    PointedTopCat.iWedge X ≅ X default :=
  (PointedTopCat.iWedgeIsColimit X).coconePointUniqueUpToIso (colimitCoconeOfUnique X).isColimit

/-- The formal suspension of the wedge of one space is that of the space. -/
theorem stablyEquivalent_iWedge {J : Type u} [Unique J] (X : J → PointedTopCat.{u}) (n : ℤ) :
    (⟨PointedTopCat.iWedge X, n⟩ : FormalSuspension.{u}).StablyEquivalent ⟨X default, n⟩ :=
  FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv rfl
    (nonempty_basedHomotopyEquiv_of_iso (iWedgeIso X))

/-- For `m = 0` the Moore space is the sphere made of a box. -/
theorem exists_homeomorph_box : ∃ e : BoxMap.Wedge Unit 2 ≃ₜ (cyclicMooreSpace 0).right,
    e BoxMap.Wedge.base = (cyclicMooreSpace 0).pt := by
  obtain ⟨e, he⟩ := exists_homeomorph_wedge Unit
  let φ := iWedgeIso fun _ : Unit => cyclicMooreSpace 0
  refine ⟨e.symm.trans (TopCat.homeoOfIso ((Under.forget _).mapIso φ)), ?_⟩
  rw [← he, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  exact ConcreteCategory.congr_hom (Under.w φ.hom) PUnit.unit

/-- The cohomology of the formal suspensions of the Moore space of `ℤ` in the top degree. -/
theorem not_subsingleton_reducedCohomology (n : ℤ) : ¬ Subsingleton
    ((⟨cyclicMooreSpace 0, n⟩ : FormalSuspension.{0}).reducedCohomology ℤ ℤ (n + 2)) := by
  obtain ⟨e, he⟩ := exists_homeomorph_box
  obtain ⟨f⟩ := FormalSuspension.nonempty_reducedCohomology_of_homeomorph_sphere
    (⟨cyclicMooreSpace 0, n⟩ : FormalSuspension.{0}) e he ℤ ℤ (i := n + 2) rfl
  exact fun h => not_subsingleton ℤ f.symm.toEquiv.subsingleton

/-- **The dimension of a sphere is a stable invariant.** -/
theorem stablyEquivalent_zero_iff (a b : ℤ) :
    (⟨cyclicMooreSpace 0, a⟩ : FormalSuspension.{0}).StablyEquivalent ⟨cyclicMooreSpace 0, b⟩ ↔
      a = b := by
  refine ⟨fun h => by_contra fun hab => ?_, fun h => h ▸ FormalSuspension.StablyEquivalent.refl _⟩
  obtain ⟨e, he⟩ := exists_homeomorph_box
  obtain ⟨f⟩ := h.nonempty_reducedCohomology_linearEquiv ℤ ℤ (isWellPointed 0) (isWellPointed 0)
    (a + 2)
  have := FormalSuspension.subsingleton_reducedCohomology_of_homeomorph_sphere
    (⟨cyclicMooreSpace 0, b⟩ : FormalSuspension.{0}) e he ℤ ℤ (i := a + 2)
    (fun h' => hab (add_right_cancel h'))
  exact not_subsingleton_reducedCohomology a f.toEquiv.subsingleton

end Published3.CyclicMoore

end
