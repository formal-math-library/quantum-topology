/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Degree
import Canon.Lemmas.KTheory.Sections.Pieces

/-!
# Classes of the top stratum as classes of the whole base

The isomorphism of the twisted group with the cokernel of the complex of a filtration is given
through the inclusion of the top stratum in the top skeleton.  Read in the groups of the whole
base, it takes a coordinate to the extension by zero of a class of the top stratum with this
coordinate, and every coordinate occurs.

## Main results

* `KTheory.SkeletalTower.IsCellComplex.exists_proj_apply_empty_eq`: every coordinate occurs.
* `KTheory.CompactOperatorBundle.suspendedK0EquivRestrict_eq_pushK`: the class on the whole base.
-/

open Set Function Topology Verlinde.AlcoveComplex
open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap (mapValues)

noncomputable section

namespace KTheory

namespace SkeletalTower.IsCellComplex

universe u v

variable {A : ℕ → ℕ → Type u} {S : ℕ → ℕ → Type v} [∀ p j, AddCommGroup (A p j)]
  [∀ p j, AddCommGroup (S p j)] {ι Λ : Type*} [DecidableEq ι] [Fintype ι]
  {T : SkeletalTower A S} {N : ℕ} {M : Finset ι → Submodule ℤ (Λ →₀ ℤ)}
  {s : Finset ι → ι → ℤ} {proj : ∀ p j, S p j →+ (Finset ι → Λ →₀ ℤ)}

/-- **Every coordinate of the cell of the top dimension occurs.** -/
theorem exists_proj_apply_empty_eq (h : T.IsCellComplex N M s proj) {j : ℕ}
    (hj : Even (N + j)) {g : Λ →₀ ℤ} (hg : g ∈ M ∅) : ∃ y, proj N j y ∅ = g := by
  obtain ⟨y, hy⟩ := h.surjective (j := j) le_rfl hj (Pi.single ∅ g)
    (fun P => by
      rcases eq_or_ne P ∅ with rfl | hP
      · rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hP]
        exact zero_mem _)
    (fun P hP => by
      rcases eq_or_ne P ∅ with rfl | hne
      · simp
      · exact absurd (Pi.single_eq_of_ne hne _) hP)
  exact ⟨y, by rw [hy, Pi.single_eq_same]⟩

end SkeletalTower.IsCellComplex

namespace CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X] [LocallyCompactSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  {F : ℕ → SubMulAction G X}

omit [LocallyCompactSpace X] in
/-- Extension from a part that is the base to the base. -/
theorem pushK_suspendedK0EquivRestrict {S : SubMulAction G X} (hS : (S : Set X) = univ)
    (htop : ((⊤ : SubMulAction G X) : Set X) = univ)
    (h : (S : Set X) ⊆ (⊤ : SubMulAction G X)) (ho : IsOpenEmbedding (Set.inclusion h)) {d : ℕ}
    (z : (τ.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin d))).k0) :
    τ.isBundleMap_id.pushK h ho d
        (τ.suspendedK0EquivRestrict hS (EuclideanSpace ℝ (Fin d)) z) =
      τ.suspendedK0EquivRestrict htop (EuclideanSpace ℝ (Fin d)) z := by
  delta IsBundleMap.pushK suspendedK0EquivRestrict IsBundleMap.suspendedK0EquivOfHomeomorph
  refine (AlgAction.k0Map_k0Map _ _ z).trans (AlgAction.k0Map_congr _ _ (fun φ => ?_) z)
  refine ZeroAtInftyContinuousMap.ext fun y => Sections.ext fun q => ?_
  let q' : τ.frames S := ⟨q.1, show τ.proj q.1 ∈ (S : Set X) by rw [hS]; trivial⟩
  exact ((τ.isBundleMap_id.restrictParts (S := (⊤ : SubMulAction G X)) (S' := S) h).extend_apply_map
    ho _ q').trans rfl

/-- **The class on the whole base of a class of the top stratum.** -/
theorem suspendedK0EquivRestrict_eq_pushK (hclosed : ∀ p, IsClosed (F p : Set X))
    (hmono : ∀ p, (F p : Set X) ⊆ F (p + 1)) {N d : ℕ} (huniv : (F N : Set X) = univ)
    (htop : ((⊤ : SubMulAction G X) : Set X) = univ)
    (h : (stratum F N : Set X) ⊆ (⊤ : SubMulAction G X))
    (ho : IsOpenEmbedding (Set.inclusion h))
    (z : (τ.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin d))).k0)
    (y : τ.PartK (stratum F N) d)
    (hy : τ.suspendedK0EquivRestrict huniv (EuclideanSpace ℝ (Fin d)) z =
      (τ.skeletaTower hclosed hmono).inclusion N d y) :
    τ.suspendedK0EquivRestrict htop (EuclideanSpace ℝ (Fin d)) z =
      τ.isBundleMap_id.pushK h ho d y := by
  have h₁ : (F N : Set X) ⊆ (⊤ : SubMulAction G X) := fun _ _ => trivial
  have ho₁ : IsOpenEmbedding (Set.inclusion h₁) :=
    IsOpenEmbedding.inclusion h₁ (by rw [huniv]; exact isOpen_univ)
  refine (τ.pushK_suspendedK0EquivRestrict huniv htop h₁ ho₁ z).symm.trans ?_
  refine (congrArg (τ.isBundleMap_id.pushK h₁ ho₁ d) hy).trans ?_
  exact τ.isBundleMap_id.pushK_pushK τ.isBundleMap_id h₁ ho₁ (stratum_subset F N)
    (isOpenEmbedding_stratum hclosed N) ho d y

end CompactOperatorBundle

end KTheory
