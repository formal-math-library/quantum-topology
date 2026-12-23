/-
The perverse sheaf of a pair in the derived category.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.Comparison
import Canon.Lemmas.FurtherTheory.LagrangianFloer.InverseImageIso

/-!
# The perverse sheaf of a pair as an object of the derived category

Whether a complex is the perverse sheaf of a pair of Lagrangians depends only on the object of the
derived category that it represents.  If one chart contains the intersection, then the perverse
sheaf is unique up to isomorphism.

## Main results

* `FurtherTheory.LagrangianFloer.IsPerverseSheafOfPair.of_iso`
* `FurtherTheory.LagrangianFloer.IsPerverseSheafOfPair.nonempty_iso`
-/

open CategoryTheory Limits TopologicalSpace Topology Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {k : Type} [CommRing k] {n : ℕ} {L : LagrangianPair n} {X : TopCat.{0}} {j : X → L.ambient}
  {hj : IsIntersection L j} {K K' : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))}

/-- **The perverse sheaf of a pair is an object of the derived category.** -/
theorem IsPerverseSheafOfPair.of_iso (h : IsPerverseSheafOfPair k hj K)
    (e : DerivedCategory.Q.obj K.obj ≅ DerivedCategory.Q.obj K'.obj) :
    IsPerverseSheafOfPair k hj K' := by
  obtain ⟨hX, θ, hθ⟩ := h
  exact ⟨hX, fun F => (θ F).of e, fun g => (hθ g).of e⟩

/-- A chart which contains the intersection identifies it with its critical points. -/
theorem LZeroChart.isIso_toIntersection (hj : IsIntersection L j) (c : LZeroChart L)
    (hc : ∀ x, j x ∈ c.toChart.source) : IsIso (c.toFamily.toIntersection hj) := by
  have hl : ∀ z : c.toFamily.critical, (0, (c.toChart (j (c.toFamily.toIntersection hj z))).1) =
      z.1.1 := fun z => by
    refine Prod.ext (Subsingleton.elim _ _) (congrArg Prod.fst ?_ : _ = (z.1.1.2, (0 : Coord n)).1)
    rw [c.toFamily.apply_toIntersection hj z]
    exact c.toChart.right_inv z.1.2
  let e : c.toFamily.critical ≃ X := Equiv.ofBijective (c.toFamily.toIntersection hj)
    ⟨fun z z' h => Subtype.ext (Subtype.ext ((hl z).symm.trans (Eq.trans (by rw [h]) (hl z')))),
      fun x => c.exists_toIntersection_eq hj (hc x)⟩
  have he : Continuous e.symm := by
    refine continuous_induced_rng.2 (continuous_induced_rng.2 (Continuous.congr (f := fun x =>
      ((0 : Coord 0), (c.toChart (j x)).1)) ?_ fun x => ?_))
    · exact continuous_const.prodMk (continuous_fst.comp
        (c.toChart.continuousOn.comp_continuous hj.isEmbedding.continuous hc))
    · rw [← e.apply_symm_apply x]
      exact (hl (e.symm x)).trans (by simp)
  exact (TopCat.isoOfHomeo (X := TopCat.of c.toFamily.critical) (Y := X) { e with
    continuous_toFun := (c.toFamily.toIntersection hj).hom.continuous
    continuous_invFun := he }).isIso_hom

/-- **Uniqueness**: if one chart contains the intersection, then it determines the perverse
sheaf. -/
theorem IsPerverseSheafOfPair.nonempty_iso (h : IsPerverseSheafOfPair k hj K)
    (h' : IsPerverseSheafOfPair k hj K') (c : LZeroChart L) (hc : ∀ x, j x ∈ c.toChart.source) :
    Nonempty (DerivedCategory.Q.obj K.obj ≅ DerivedCategory.Q.obj K'.obj) := by
  have := c.isIso_toIntersection hj hc
  exact h.2.elim fun θ _ => h'.2.elim fun θ' _ => (θ c.toFamily).nonempty_iso (θ' c.toFamily)

end FurtherTheory.LagrangianFloer

end
