/-
Cycles modulo two of degree two as images of closed surfaces.
-/
import Canon.Lemmas.InstantonFloer.Admissible.Dual.Proofs.FlagSurface
import Canon.Lemmas.InstantonFloer.Admissible.Dual.Proofs.GluedTriangles
import Canon.Lemmas.SingularHomology.ChainPush
import Canon.Lemmas.SingularHomology.PairedTriangles

/-!
# Closed surfaces represent the classes of degree two modulo two

The triangles of a singular cycle modulo two are glued in pairs to a closed surface, orientable or
not, and this surface has a smooth structure.  So every class of `H₂(X; ℤ/2)` is the image of the
fundamental class of a closed smooth surface.

## Main results

* `InstantonFloer.Admissible.exists_surface_of_isModTwoCycle`
-/

open AlgebraicTopology Finsupp Links5 Set SingularSubdivision
open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer.Admissible

/-- **Every cycle modulo two of degree two is the image of a closed surface**: up to a boundary and
an even chain it is the image of the fundamental class modulo two of a closed smooth surface. -/
theorem exists_surface_of_isModTwoCycle {X : Type} [TopologicalSpace X] {c : singularChain X 2}
    (hc : IsModTwoCycle (univᶜ : Set X) c) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
      (_ : IsManifold (𝓡 2) ∞ F) (_ : CompactSpace F) (_ : T2Space F) (g : C(F, X))
      (b : singularChain F 2), IsModTwoFundamentalChain b ∧
        ∃ (w : singularChain X 3) (d : singularChain X 2),
          singularChainPush 2 g b - c = singularChainBoundary X 3 w + (2 : ℤ) • d := by
  obtain ⟨e, he⟩ := isModTwoCycle_univ_compl_iff.1 hc
  let E := chainEquiv (TopCat.of X)
  have h0 : sbdry X 1 (E 2 c) = (2 : ℤ) • E 1 e := by
    rw [← map_smul, ← he]
    exact (chainEquiv_intBoundary (TopCat.of X) 1 c).symm
  obtain ⟨n, σ, p, b, hp, hne, hσ, h1⟩ := exists_pairing_of_sbdry_eq_two_smul h0
  have hF := GluedTriangles.isFlagSurface hp hne
  obtain ⟨cs, hcs⟩ := exists_isManifold_flagSpace hF
  obtain ⟨d, hd⟩ := GluedTriangles.exists_push_gluedMap_eq hp hσ
  refine ⟨FlagSpace _, inferInstance, cs, hcs, inferInstance, inferInstance,
    GluedTriangles.gluedMap hp hσ, _, isModTwoFundamentalChain_flagChain hF, ?_⟩
  set z : SChain X 2 := ∑ i, single (σ i) 1
  have h2 : sbdry X 1 z = (2 : ℤ) • (E 1 e - sbdry X 1 b) := by
    rw [smul_sub, ← h0, ← map_smul, ← map_sub, sub_eq_of_eq_add h1]
  have h3 : Sd X 2 z = z - sbdry X 2 (Th X 2 z) - (2 : ℤ) • Th X 1 (E 1 e - sbdry X 1 b) := by
    rw [← map_smul, ← h2, sub_sub, sbdry_Th, sub_sub_cancel]
  refine ⟨(E 3).symm (-Th X 2 z), (E 2).symm (d - b - Th X 1 (E 1 e - sbdry X 1 b)), ?_⟩
  apply (E 2).injective
  have h4 : E 2 (singularChainBoundary X 3 ((E 3).symm (-Th X 2 z))) = -sbdry X 2 (Th X 2 z) := by
    refine (chainEquiv_intBoundary (TopCat.of X) 2 _).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    exact map_neg _ _
  have h5 : ∀ s : Fin 3 → Equiv.Perm (Fin n × Fin 3 × Fin 2),
      chainEquiv (TopCat.of (FlagSpace s)) 2 (FlagSpace.flagChain s) =
        ∑ x, single (FlagSpace.simplex s x) 1 := fun s =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun x _ => chainEquiv_single _ _ _)
  rw [map_sub, map_add, map_smul, h4, LinearEquiv.apply_symm_apply, chainEquiv_singularChainPush,
    h5, hd, h1, h3]
  module

end InstantonFloer.Admissible
