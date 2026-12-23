/-
The second cohomology of the two-sphere modulo 2, as a base for Thom isomorphisms.
-/
import Canon.Lemmas.RelativeCohomology.Discrete
import Canon.Lemmas.RelativeCohomology.Spheres
import Canon.Lemmas.RelativeCohomology.TripleExact

/-!
# A base with cohomology in positive degree

The double suspension of two points, a model of the two-sphere, is path-connected and has a class
of `H²(-; ℤ/2)` other than zero.  So it is a base over which the Thom isomorphism is tested in a
positive degree, where it cannot be the zero map.  This file does not use the Thom isomorphism,
so that examples and counterexamples for it can both import it.

## Main results

* `FoundationalLemmas.Thom.pathConnectedSpace_twoSphere`
* `FoundationalLemmas.Thom.exists_ne_zero_twoSphere`
-/

open AlgebraicTopology AlgebraicTopology.relativeCohomology CategoryTheory unitInterval

namespace FoundationalLemmas.Thom

/-- The double suspension of two points, a model of the two-sphere. -/
abbrev twoSphere : PointedTopCat.{0} :=
  (PointedTopCat.iteratedSuspension 2).obj (PointedTopCat.of Bool false)

/-- The model of the two-sphere is path-connected: each point slides to the bottom of the last
suspension. -/
theorem pathConnectedSpace_twoSphere : PathConnectedSpace twoSphere.right := by
  have key : ∀ q : twoSphere.right, Joined q twoSphere.pt := fun q => by
    induction q using Quot.ind with
    | mk p => exact ⟨{
        toFun := fun s => Quot.mk _ (p.1, p.2 * σ s)
        continuous_toFun := continuous_quot_mk.comp
          (continuous_const.prodMk (continuous_const.mul continuous_symm))
        source' := congrArg (Quot.mk _) (Prod.ext rfl (by simp))
        target' := Quot.sound ⟨Or.inr (Or.inl (by simp)), Or.inr (Or.inl rfl)⟩ }⟩
  exact ⟨⟨twoSphere.pt⟩, fun a b => (key a).trans (key b).symm⟩

/-- Some class of the two-sphere in degree two modulo 2 is not zero. -/
theorem exists_ne_zero_twoSphere :
    ∃ x : relativeCohomology (ZMod 2) twoSphere.right (ZMod 2) ∅ 2, x ≠ 0 := by
  have : DiscreteTopology (PointedTopCat.of Bool false).right :=
    inferInstanceAs (DiscreteTopology Bool)
  obtain ⟨e⟩ := relativeCohomology.nonempty_linearEquiv_iteratedSuspension_of_two_points
    (ZMod 2) (ZMod 2) (PointedTopCat.of Bool false) (b := true) Bool.false_ne_true
    (fun x => Bool.rec (Or.inl rfl) (Or.inr rfl) x) 2
  refine ⟨map (ZMod 2) (ZMod 2) 2 (ContinuousMap.id _) (Set.mapsTo_empty _ _) (e.symm 1),
    fun h0 => one_ne_zero (e.symm.injective ?_)⟩
  have := relativeCohomology.subsingleton_of_discreteTopology (ZMod 2) (ZMod 2)
    (Subtype.val ⁻¹' (∅ : Set twoSphere.right) : Set ↥({twoSphere.pt} : Set twoSphere.right))
    (one_ne_zero (α := ℕ))
  obtain ⟨c, hc⟩ := exists_connecting_eq_of_map_id_eq_zero (ZMod 2) (ZMod 2) 1
    (Set.mapsTo_empty _ _) (e.symm 1) h0
  rw [← hc, Subsingleton.elim c 0, map_zero, map_zero]

end FoundationalLemmas.Thom
