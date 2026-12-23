/-
Homology with coefficients in a trivial system of rank one.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Push

/-!
# Homology with coefficients in a trivial system

For the trivial system of rank one over a ring the twisted homology of a space is its singular
homology over the ring, naturally in the space.

## Main definitions

* `Canon.EdgeTwist.trivialHomologyEquiv`: the isomorphism.
* `Canon.EdgeTwist.mapTrivial`: the map induced by a ring homomorphism.

## Main results

* `Canon.EdgeTwist.trivialHomologyEquiv_relClass`: its value on the class of a cycle.
* `Canon.EdgeTwist.trivialHomologyEquiv_pushHomology`: it is natural.
-/

open Set CategoryTheory AlgebraicTopology Simplicial Opposite Published2.Links.LocalCoefficients

noncomputable section

namespace Canon.EdgeTwist

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R S : Type} [CommRing R]
  [CommRing S] {k : ℕ}

variable (X R) in
/-- Chains as those of the singular chain complex. -/
def singularEquiv (k : ℕ) : TwistedChains X R k ≃ₗ[R] (singularChainComplexB R X).X k :=
  (Finsupp.domLCongr (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋k⦌)).symm).trans
    (singularChainLinearEquivFinsupp R X k).symm

/-- A simplex as a chain of the singular chain complex. -/
theorem singularEquiv_single (σ : SingularSimplex X k) :
    singularEquiv X R k (Finsupp.single σ 1) = singularChainComplexB.ofSimplex R k σ := by
  rw [singularEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq,
    singularChainComplexB.ofSimplex_eq_singularSimplexChain,
    singularChainLinearEquivFinsupp_singularSimplexChain]
  exact Finsupp.domLCongr_single _ _ _

/-- The boundary of the trivial system is the differential. -/
theorem singularEquiv_boundary (k : ℕ) (c : TwistedChains X R (k + 1)) :
    (singularEquiv X R k).toLinearMap ((EdgeTwist.trivial X R).boundary k c) =
      ((singularChainComplexB R X).d (k + 1) k).hom
        ((singularEquiv X R (k + 1)).toLinearMap c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ r =>
    rw [← Finsupp.smul_single_one]
    simp only [map_smul, LinearEquiv.coe_coe, singularEquiv_single,
      singularChainComplexB.d_ofSimplex, EdgeTwist.boundary, Finsupp.linearCombination_single,
      one_smul, map_sum]
    refine congrArg (r • ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [show (EdgeTwist.trivial X R).height σ (simplexVertex (i.succAbove 0)) = 1 from rfl,
      Units.val_one, mul_one, ← Int.cast_smul_eq_zsmul R]
    push_cast
    rfl

variable (X R) in
/-- **The homology of the trivial system** is singular homology. -/
def trivialHomologyEquiv (k : ℕ) :
    (EdgeTwist.trivial X R).Homology univ k ≃ₗ[R] (singularChainComplexB R X).homology k :=
  quotientHomologyEquiv (q := fun k => (singularEquiv X R k).toLinearMap)
    (fun k => (singularEquiv X R k).surjective) mem_twistedWithin_univ
    (fun k _ => (singularEquiv X R k).map_eq_zero_iff) singularEquiv_boundary k

/-- The isomorphism of chains is natural. -/
theorem singularEquiv_pushTwisted (f : C(X, Y)) (c : TwistedChains X R k) :
    singularEquiv Y R k (pushTwisted R f k c) =
      ((singularChainMap R f).f k).hom (singularEquiv X R k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ r =>
    rw [← Finsupp.smul_single_one]
    simp only [map_smul, pushTwisted_single, singularEquiv_single,
      singularChainComplexB.map_ofSimplex]

/-- The class of a cycle. -/
theorem trivialHomologyEquiv_relClass
    (z : relCycles (EdgeTwist.trivial X R).boundary (twistedWithin R univ) (fun _ => ⊥) k) :
    trivialHomologyEquiv X R k (relClass _ _ _ k z) =
      AlgebraicTopology.cycleClass R (singularChainComplexB R X) k (singularEquiv X R k z) :=
  quotientHomologyEquiv_relClass _ _ _ _ z

/-- The cycles are those of the singular chain complex. -/
theorem mem_relCycles_trivial_iff {c : TwistedChains X R k} :
    c ∈ relCycles (EdgeTwist.trivial X R).boundary (twistedWithin R univ) (fun _ => ⊥) k ↔
      IsCycle R (singularChainComplexB R X) k (singularEquiv X R k c) :=
  mem_relCycles_iff (q := fun k => (singularEquiv X R k).toLinearMap) mem_twistedWithin_univ
    (fun k _ => (singularEquiv X R k).map_eq_zero_iff) singularEquiv_boundary

/-- **The isomorphism is natural.** -/
theorem trivialHomologyEquiv_pushHomology (f : C(X, Y))
    (x : (EdgeTwist.trivial X R).Homology univ k) :
    trivialHomologyEquiv Y R k (pushHomology (EdgeTwist.trivial Y R) f k x) =
      (HomologicalComplex.homologyMap (singularChainMap R f) k).hom
        (trivialHomologyEquiv X R k x) := by
  obtain ⟨z, rfl⟩ := relClass_surjective x
  have h := mem_relCycles_trivial_iff.1 z.2
  have h' : pushTwisted R f k z ∈ relCycles (EdgeTwist.trivial Y R).boundary
      (twistedWithin R univ) (fun _ => ⊥) k := by
    rw [mem_relCycles_trivial_iff, singularEquiv_pushTwisted]
    exact isCycle_map R _ k _ h
  rw [trivialHomologyEquiv_relClass z, homologyMap_cycleClass R _ k _ h,
    ← singularEquiv_pushTwisted]
  exact trivialHomologyEquiv_relClass ⟨pushTwisted R f k z, h'⟩

/-- Chains with coefficients in another ring have the same boundary. -/
theorem mapCoeffs_trivial_boundary (ψ : R →+* S) (k : ℕ) (c : TwistedChains X R (k + 1)) :
    mapCoeffs ψ k ((EdgeTwist.trivial X R).boundary k c) =
      (EdgeTwist.trivial X S).boundary k (mapCoeffs ψ (k + 1) c) := by
  rw [boundary_mapCoeffs]
  congr 2
  simp [EdgeTwist.mapRing, EdgeTwist.trivial]

/-- The map on homology with trivial coefficients induced by a ring homomorphism. -/
def mapTrivial (ψ : R →+* S) (k : ℕ) :
    (EdgeTwist.trivial X R).Homology univ k →ₛₗ[ψ] (EdgeTwist.trivial X S).Homology univ k :=
  relMap (mapCoeffs ψ) (fun _ _ h => mapCoeffs_mem_within ψ h)
    (fun _ c hc => by rw [(Submodule.mem_bot R).1 hc, map_zero]; exact zero_mem _)
    (mapCoeffs_trivial_boundary ψ) k

/-- The two kinds of maps commute. -/
theorem mapTrivial_pushHomology (ψ : R →+* S) (f : C(X, Y))
    (x : (EdgeTwist.trivial X R).Homology univ k) :
    mapTrivial ψ k (pushHomology (EdgeTwist.trivial Y R) f k x) =
      pushHomology (EdgeTwist.trivial Y S) f k (mapTrivial ψ k x) := by
  obtain ⟨z, rfl⟩ := relClass_surjective x
  exact congrArg (relClass _ _ _ k)
    (Subtype.ext (Finsupp.mapDomain_mapRange _ z.1 ψ (map_zero ψ) (map_add ψ)).symm)

end Canon.EdgeTwist
