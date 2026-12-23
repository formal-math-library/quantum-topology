/-
A chain which represents the orientation at a point freely generates the local homology there.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.DiscreteChains
import Canon.Lemmas.Duality.OrientationGenerator

/-!
# The multiple of the local orientation class represented by a chain

A chain of the dimension of a manifold whose boundary misses a point is homologous, relative to the
complement of the point, to exactly one integer multiple of a chain which represents an orientation
there. Dimension zero is the case of a one-point space.

## Main results

* `Published2.SingularHomology.existsUnique_homologousRel_zsmul`: positive dimension.
* `Published2.SingularHomology.existsUnique_homologousRel_zsmul_of_subsingleton`: a one-point
  space.
-/

noncomputable section

namespace Published2.SingularHomology

open CategoryTheory Simplicial Opposite AlgebraicTopology

variable {M : Type} [TopologicalSpace M]

/-- In positive dimension a chain with boundary off `x` is homologous, relative to the complement
of `x`, to exactly one multiple of a chain which represents an orientation at `x`. -/
theorem existsUnique_homologousRel_zsmul [T2Space M] {n : ℕ} {π : M → EuclideanSpace ℝ (Fin n)}
    (hn : n ≠ 0) {σ : singularChain M n} {x : M} (hσ : IsOrientationCycleAt π σ x)
    {z : singularChain M n}
    (hz : singularChainBoundary M n z ∈ singularChainsIn M {x}ᶜ (n - 1)) :
    ∃! d : ℤ, HomologousRel {x}ᶜ z (d • σ) := by
  obtain ⟨d, hd⟩ := hσ.exists_homologousRel_zsmul hn z hz
  refine ⟨d, hd, fun k hk => ?_⟩
  have h := (hk.symm.trans hd).add (HomologousRel.refl _ (-(d • σ)))
  rw [add_neg_cancel, ← sub_eq_add_neg, ← sub_smul] at h
  exact sub_eq_zero.1 (hσ.eq_zero_of_homologousRel_zsmul hn h)

/-- On a one-point space every `0`-chain is homologous, relative to the empty set, to exactly one
multiple of the point. -/
theorem existsUnique_homologousRel_zsmul_of_subsingleton [Subsingleton M]
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋0⦌) (x : M) (z : singularChain M 0) :
    ∃! d : ℤ, HomologousRel {x}ᶜ z (d • Finsupp.single σ 1) := by
  have hσ : ∀ τ, τ = σ := fun τ => SingularSimplex.ext_toMap fun _ => Subsingleton.elim _ _
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, z = m • Finsupp.single σ 1 := by
    refine ⟨z σ, Finsupp.ext fun τ => ?_⟩
    rw [hσ τ, Finsupp.smul_single_one, Finsupp.single_eq_same]
  refine ⟨m, HomologousRel.refl _ _, fun k hk => ?_⟩
  have h := hk.symm.add (HomologousRel.refl _ (-(m • Finsupp.single σ 1)))
  rw [add_neg_cancel, ← sub_eq_add_neg, ← sub_smul, Finsupp.smul_single_one] at h
  have hx : SingularSimplex.toMap σ (Classical.arbitrary _) = x := Subsingleton.elim _ _
  exact sub_eq_zero.1 (DefectTQFT.eq_zero_of_homologousRel_zero_of_discrete hx h)

end Published2.SingularHomology

end
