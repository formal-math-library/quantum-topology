/-
Homotopy invariance of relative singular homology in every universe.
-/
import Canon.Lemmas.SingularHomology.PairExcision
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Equiv

/-!
# Homotopic maps of pairs, in every universe

The homotopy invariance of relative singular homology,
`AlgebraicTopology.relativeHomology.map_eq_of_homotopy`, is stated for spaces in `Type`; here it
is needed for surfaces in any universe.  A product with the unit interval stays in the universe of
the space, and the two ends of the cylinder are sections of the projection, which induces an
isomorphism of relative homology.

## Main results

* `relativeHomology_map_eq_of_homotopy`.
-/

open CategoryTheory Set AlgebraicTopology

universe u v

namespace GarsideBaxter.DonaldsonThomas

/-- Maps of pairs `(X, B) → (Y, B')`, the spaces in any universe, that are joined by a homotopy
through maps of pairs induce the same map of relative homology. -/
theorem relativeHomology_map_eq_of_homotopy (R : Type v) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)} {B : Set X} {B' : Set Y}
    (hf : MapsTo f B B') (hg : MapsTo g B B') (H : C(X × unitInterval, Y))
    (h0 : ∀ x, H (x, 0) = f x) (h1 : ∀ x, H (x, 1) = g x)
    (hH : ∀ x ∈ B, ∀ t, H (x, t) ∈ B') (n : ℕ) :
    relativeHomology.map R f (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hf n =
      relativeHomology.map R g (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hg n := by
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨c⟩ := ContractibleSpace.hequiv_unit unitInterval
  let P : Set (X × unitInterval) := B ×ˢ univ
  let pr : C(X × unitInterval, X) := ContinuousMap.fst
  have hpr : MapsTo pr P B := fun _ hp => hp.1
  have := relativeHomology.isIso_map_of_quasiIso R pr (subset_univ P) (subset_univ B)
    (mapsTo_univ _ _) hpr
    (quasiIso_singularChainMap_of_homotopyEquiv R _
      (((Homeomorph.Set.univ (X × unitInterval)).toHomotopyEquiv.trans
        (((ContinuousMap.HomotopyEquiv.refl X).prodCongr c).trans
          (Homeomorph.prodPUnit X).toHomotopyEquiv)).trans
        (Homeomorph.Set.univ X).symm.toHomotopyEquiv) fun _ => rfl)
    (quasiIso_singularChainMap_of_homotopyEquiv R _
      (((Homeomorph.Set.prod B (univ : Set unitInterval)).toHomotopyEquiv.trans
        ((ContinuousMap.HomotopyEquiv.refl B).prodCongr
          ((Homeomorph.Set.univ unitInterval).toHomotopyEquiv.trans c))).trans
        (Homeomorph.prodPUnit B).toHomotopyEquiv) fun _ => rfl) n
  -- every map factors through an end of the cylinder
  have key : ∀ (k : C(X, Y)) (hk : MapsTo k B B') (t : unitInterval),
      (∀ x, H (x, t) = k x) →
        relativeHomology.map R pr (subset_univ P) (subset_univ B) (mapsTo_univ _ _) hpr n ≫
            relativeHomology.map R k (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hk n =
          relativeHomology.map R H (subset_univ P) (subset_univ B') (mapsTo_univ _ _)
            (fun p hp => hH p.1 hp.1 p.2) n := by
    intro k hk t ht
    let i : C(X, X × unitInterval) := ⟨fun x => (x, t), continuous_id.prodMk continuous_const⟩
    have hi : MapsTo i B P := fun x hx => ⟨hx, mem_univ _⟩
    have hsec : relativeHomology.map R i (subset_univ B) (subset_univ P) (mapsTo_univ _ _) hi n ≫
        relativeHomology.map R pr (subset_univ P) (subset_univ B) (mapsTo_univ _ _) hpr n
          = 𝟙 _ := by
      rw [← relativeHomology.map_comp]
      exact (relativeHomology.map_congr R (g := ContinuousMap.id X) rfl _ _ _ _ _ _ n).trans
        (relativeHomology.map_id R _ (mapsTo_id _) (mapsTo_id _) n)
    rw [← IsIso.eq_inv_comp, IsIso.inv_eq_of_inv_hom_id hsec]
    exact (relativeHomology.map_congr R (ContinuousMap.ext fun x => (ht x).symm) _ _ _ _ _ _
      n).trans
      (relativeHomology.map_comp R i H (subset_univ B) (subset_univ P) (subset_univ B')
        (mapsTo_univ _ _) hi (mapsTo_univ _ _) (fun p hp => hH p.1 hp.1 p.2) n)
  exact (cancel_epi (relativeHomology.map R pr (subset_univ P) (subset_univ B)
    (mapsTo_univ _ _) hpr n)).1 ((key f hf 0 h0).trans (key g hg 1 h1).symm)

end GarsideBaxter.DonaldsonThomas
