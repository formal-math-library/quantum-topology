import Canon.Lemmas.InfinityCat.LeftAnodyneDescent
import Canon.Lemmas.InfinityCat.MarkedDescent.VanishingValues
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Initial
import Canon.Lemmas.InfinityCat.StronglyInitialContraction

/-!
# Sections are determined at a strongly initial vertex

The inclusion of a strongly initial vertex is left anodyne, so restriction of coCartesian sections
to that vertex is an equivalence.  A section whose value there vanishes on a set of vertices is
zero at every vertex of the set.

## Main results

* `InfinityCat.MarkedPair.isEquivalence_restriction_of_isStronglyInitial`.
* `InfinityCat.MarkedPair.isFibreZero_of_isStronglyInitial_mem_vanishingValues`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat.MarkedPair

/-- Restriction of coCartesian sections to a strongly initial vertex is an equivalence. -/
theorem isEquivalence_restriction_of_isStronglyInitial {X S K : SSet.{u}} [Quasicategory S]
    {q : X ⟶ S} (hq : IsCoCartesianFibration q) {v : K ⟶ S} {w : K _⦋0⦌}
    (hw : IsStronglyInitial w) {r : (Δ[0] : SSet.{u}) ⟶ K}
    (hr : r.app _ (stdSimplex.obj₀Equiv.symm 0) = w)
    {u : (Δ[0] : SSet.{u}) ⟶ S} (h : r ≫ v = u) : IsEquivalence (restriction q r h) := by
  obtain ⟨w', rfl⟩ := SSet.yonedaEquiv.symm.surjective r
  obtain rfl : w' = w := by
    rwa [SSet.yonedaEquiv_symm_zero, SSet.const_app_vertex] at hr
  subst h
  have := mono_of_point (SSet.yonedaEquiv.symm w')
  exact descends_of_leftAnodyne hq hw.leftAnodyne v

/-- A section whose value at a strongly initial vertex vanishes on `U` is zero at the vertices of
`U`. -/
theorem isFibreZero_of_isStronglyInitial_mem_vanishingValues {E S K : SSet.{u}} [Quasicategory S]
    [Quasicategory K]
    {q : E ⟶ S} (hq : IsCoCartesianFibration q) {v : K ⟶ S} {U : Set (K _⦋0⦌)} {σ : K ⟶ E}
    (hσ : σ ≫ q = v) (hc : ∀ g : K _⦋1⦌, IsCoCartesianEdge q (σ.app _ g)) {w : K _⦋0⦌}
    (hw : IsStronglyInitial w) (h : σ.app _ w ∈ vanishingValues q v U w) {b : K _⦋0⦌}
    (hb : b ∈ U) : IsFibreZero q (σ.app _ b) := by
  refine (forall_mem_vanishingValues_iff hq hσ hc).1 (fun y => ?_) b hb
  obtain ⟨g⟩ := hw.nonempty_edge y
  have h' := vanishingValues_coCartesian hq g.edge (σ.app _ g.edge) (hc g.edge)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋1⦌)) g.edge)
    (by rwa [← δ_naturality_apply, g.src_eq])
  rwa [← δ_naturality_apply, g.tgt_eq] at h'

end InfinityCat.MarkedPair

end
