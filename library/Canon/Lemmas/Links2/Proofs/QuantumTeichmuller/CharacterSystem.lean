/-
Irreducible Weyl systems of a skew-symmetric matrix and representations of Heisenberg algebras.
-/
import Canon.Lemmas.Links2.QuantumCluster.Dilog
import Canon.Lemmas.Links2.QuantumCluster.Representation
import Canon.Lemmas.QuantumTeichmuller.Projective.Intertwiners
import Canon.Published2.QuantumCluster.Radical

/-!
# Systems with a character

The proofs take a skew-symmetric matrix, which is a feed with all multipliers one.  Their
irreducible systems with a character are the official representations of the Heisenberg algebra of
the feed, and the isomorphism of the radicals of a matrix and a mutated matrix is the official one.

## Main results

* `Published2.Links.QuantumCluster.ker_latticeForm`: the radical of a feed.
* `Published2.Links.QuantumCluster.isCharacterSystem_iff`: the systems with a character.
* `Published2.Links.QuantumCluster.coe_radicalMutationEquiv`: the isomorphism of the radicals.
-/

noncomputable section

open Cluster

namespace Published2.Links.QuantumCluster

open Published2.QuantumCluster

variable {I : Type*} [DecidableEq I] [Fintype I] {f : RationalFeed I}

/-- The form of the commutators of a feed with all multipliers one. -/
theorem smul_latticeForm_of_eq_one (hd : ∀ i, f.d i = 1) (ħ : ℝ) :
    (2 * Real.pi * ħ) • latticeForm ℝ f = QuantumTeichmuller.xForm ħ f.ε fun _ => 1 := by
  simp only [smul_latticeForm, hd, Rat.cast_one]

/-- **The radical** of a feed with all multipliers one consists of the vectors that its exchange
matrix annihilates. -/
theorem ker_latticeForm (hd : ∀ i, f.d i = 1) :
    LinearMap.ker (latticeForm ℝ f) = QuantumTeichmuller.formRadical f.ε := by
  ext v
  rw [← QuantumTeichmuller.forall_xForm_eq_zero_iff one_ne_zero, ← smul_latticeForm_of_eq_one hd,
    LinearMap.mem_ker, LinearMap.ext_iff]
  simp [Real.pi_ne_zero]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Systems with a character** are the representations of the Heisenberg algebra of a feed with
all multipliers one whose central character is the restriction of the functional. -/
theorem isCharacterSystem_iff (hd : ∀ i, f.d i = 1) {ħ : ℝ} {θ : (I → ℝ) →ₗ[ℝ] ℝ}
    {W : (I → ℝ) → H →L[ℂ] H} :
    QuantumTeichmuller.IsCharacterSystem ħ f.ε θ W ↔
      IsHeisenbergRepresentation (latticeForm ℝ f) ħ (θ.domRestrict _) W := by
  rw [isHeisenbergRepresentation_iff, smul_latticeForm_of_eq_one hd]
  refine ⟨fun h => ⟨h.nontrivial, h.weyl, h.irreducible, fun z => ?_⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h3, fun r hr => ?_, h1⟩⟩
  · exact h.character z (ker_latticeForm hd ▸ z.2)
  · exact h4 ⟨r, ker_latticeForm hd ▸ hr⟩

omit [DecidableEq I] in
/-- The exchange matrix of a feed with all multipliers one is skew-symmetric. -/
theorem skew_of_eq_one (hd : ∀ i, f.d i = 1) (i j : I) : f.ε i j = -f.ε j i := by
  have h := f.skew i j
  rw [hd, hd, div_one, div_one] at h
  exact_mod_cast h

/-- The exchange matrix of a mutated feed. -/
theorem mutation_ε (f : RationalFeed I) (k : I) :
    (RationalFeed.ClusterTransformation.mutation f k).ε = matrixMutation id f.ε k := by
  ext i j
  simp [RationalFeed.ClusterTransformation.mutation,
    RationalFeed.ClusterTransformation.mutationMatrix, matrixMutation]

/-- **The isomorphism of the radicals** of a mutated feed and of the feed, with all multipliers one,
is the same. -/
theorem coe_radicalMutationEquiv (hd : ∀ i, f.d i = 1) {k : I}
    (v : LinearMap.ker (latticeForm ℝ (RationalFeed.ClusterTransformation.mutation f k))) :
    (QuantumTeichmuller.radicalMutationEquiv (skew_of_eq_one hd) (mutation_ε f k)
        ⟨v, (ker_latticeForm (f := RationalFeed.ClusterTransformation.mutation f k) hd).le v.2⟩ :
      I → ℝ) = radicalEquiv ℝ f k v :=
  rfl

end Published2.Links.QuantumCluster
