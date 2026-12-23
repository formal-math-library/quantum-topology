import Canon.Lemmas.GarsideBaxter.DualBraid.BlockEmbedding
import Canon.Lemmas.GarsideBaxter.Orthoscheme.ClosedGap
import Canon.Lemmas.GarsideBaxter.Orthoscheme.Fan.Below
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The members compatible with a leaf pair

In a space of dimension at most one all weighted flags share a chamber, so a fan there is a part
of the flags and inherits their midpoint inequality. For a leaf pair of neighbours `i, j` this
is the factor of the line in the fan of the compatible members; the other factor is the fan of
the noncrossing partitions of the points other than `i`.

* `GarsideBaxter.DualBraid.finrank_leafLine`: the line of a pair is a line.
* `GarsideBaxter.Orthoscheme.Fan.isMidpointCN_of_finrank_le_one`: fans in dimension one.
* `GarsideBaxter.Orthoscheme.isMidpointCN_compatible`: the fan of the compatible members
  satisfies the midpoint inequality if the fan of one point fewer does.
-/

open Module

namespace GarsideBaxter.DualBraid

open Graph.Transfer (merge detach)

variable {K : Type*} [Field K] {n : ℕ}

/-- The subspace of a pair of points is a line. -/
theorem finrank_leafLine {i j : Fin n} (h : i ≠ j) :
    finrank K (blockSubspace K (merge (⊥ : Setoid (Fin n)) i j)) = 1 := by
  have h1 := finrank_blockSubspace_add (K := K) (merge (⊥ : Setoid (Fin n)) i j)
  have h2 := numClasses_merge (r := (⊥ : Setoid (Fin n))) (a := i) (b := j) fun e => h e
  have h3 := finrank_blockSubspace_add (K := K) (⊥ : Setoid (Fin n))
  rw [blockSubspace_bot, finrank_bot, zero_add] at h3
  omega

/-- The members inside the line of a pair of neighbours are zero and the line. -/
theorem sep_le_leafLine {i j : Fin n} (h : i ≠ j)
    (hij : (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val) :
    {W ∈ ncSubspaces K n | W ≤ blockSubspace K (merge ⊥ i j)} =
      {⊥, blockSubspace K (merge (⊥ : Setoid (Fin n)) i j)} := by
  refine Set.ext fun W => ⟨fun ⟨_, hW⟩ => ?_, ?_⟩
  · rcases eq_or_ne W ⊥ with rfl | hne
    · exact Or.inl rfl
    refine Or.inr (Submodule.eq_of_le_of_finrank_le hW ?_)
    rw [finrank_leafLine h]
    exact Submodule.one_le_finrank_iff.2 hne
  · rintro (rfl | rfl)
    · exact ⟨bot_top_mem_ncSubspaces.1, bot_le⟩
    · exact ⟨bot_sup_eq (blockSubspace K (merge (⊥ : Setoid (Fin n)) i j)) ▸
        sup_leaf_mem bot_top_mem_ncSubspaces.1 hij, le_rfl⟩

end GarsideBaxter.DualBraid

namespace GarsideBaxter.Orthoscheme.Fan

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite V]
  {P : Set (Submodule K V)}

/-- A fan in dimension at most one satisfies the midpoint inequality. -/
theorem isMidpointCN_of_finrank_le_one (h : finrank K V ≤ 1) :
    CATZero.IsMidpointCN (Fan P) := by
  have : Module.Finite K V := Module.Finite.of_finite
  have hc : ∀ p q : Fan P, p.flag.Comonotone q.flag := fun p q x y hxy => by
    rcases eq_or_ne x 0 with rfl | hx
    · exact absurd hxy (by simp [p.flag.map_zero'])
    rcases eq_or_ne y 0 with rfl | hy
    · simp [q.flag.map_zero']
    obtain ⟨v₀, hv₀⟩ := finrank_le_one_iff.1 h
    obtain ⟨a, rfl⟩ := hv₀ x
    obtain ⟨b, rfl⟩ := hv₀ y
    rw [p.flag.map_smul' a (left_ne_zero_of_smul hx), p.flag.map_smul' b (left_ne_zero_of_smul hy)]
      at hxy
    exact absurd hxy (lt_irrefl _)
  have hflag : Isometry (Fan.flag : Fan P → WeightedFlag K V) :=
    .of_dist_eq fun p q => (dist_eq_of_comonotone (hc p q)).symm
  intro z x y γ L hγ
  simpa only [hflag.edist_eq] using WeightedFlag.isMidpointCN z.flag x.flag y.flag
    (fun t => (γ t).flag) L ⟨hγ.1, congrArg flag hγ.2.1, congrArg flag hγ.2.2.1,
      fun s hs t ht => (hflag.edist_eq _ _).trans (hγ.2.2.2 s hs t ht)⟩

end GarsideBaxter.Orthoscheme.Fan

namespace GarsideBaxter.Orthoscheme

open DualBraid
open Graph.Transfer (merge detach)

variable {K : Type*} [Field K] [Finite K] {m : ℕ}

/-- The fan of the members compatible with a leaf pair satisfies the midpoint inequality if the
fan of the noncrossing partitions of the other points does. -/
theorem isMidpointCN_compatible {i j : Fin (m + 1)} (hne : i ≠ j)
    (hij : (i.val + 1) % (m + 1) = j.val ∨ (j.val + 1) % (m + 1) = i.val)
    (h : CATZero.IsMidpointCN (Fan (ncSubspaces K m))) :
    CATZero.IsMidpointCN (Fan {W ∈ ncSubspaces K (m + 1) |
      blockSubspace K (merge ⊥ i j) ≤ W ∨ W ≤ blockSubspace K (detach ⊤ i)}) := by
  have e : LinearMap.range (blockEmbed K (Fin.succAboveOrderEmb i)) =
      blockSubspace K (detach ⊤ i) := by rw [range_blockEmbed, pushSetoid_succAbove]
  rw [compatible_eq hne hij, ← sep_le_leafLine hne hij, image_ncSubspaces, e]
  exact isMidpointCN_sup (isCompl_leaf hne)
    (Fan.isMidpointCN_of_finrank_le_one (finrank_leafLine hne).le)
    (isMidpointCN_below (blockEmbed_injective _) e (by rw [image_ncSubspaces, e]) h)

end GarsideBaxter.Orthoscheme
