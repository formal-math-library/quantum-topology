/-
The nested punctual Hilbert scheme of the node which is two points.
-/
import Canon.Lemmas.FurtherTheory.DoublePointGenerators
import Canon.Lemmas.PlaneCurve.LowColength
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.NestedSum

/-!
# The scheme `C^{[2 ≤ 4]}` of the node

The colength of `𝔪 I` exceeds that of `I` by the number of generators of `I`.  For the node
`xy = 0` the ideals of colength two with two generators are `(y, x²)` and `(x, y²)`, so that
`C^{[2 ≤ 4]}` consists of the two pairs `(I, 𝔪 I)` with `I` one of them.

## Main results

* `FurtherTheory.TwoPoints.rank_quotient_maximalIdeal_mul`: the colength of `𝔪 I`.
* `FurtherTheory.TwoPoints.nestedPairs_node`: the two pairs.
* `FurtherTheory.TwoPoints.card_node`, `FurtherTheory.TwoPoints.discreteTopology_node`: the scheme
  is two isolated points.
-/

open Module PlaneCurve

set_option maxSynthPendingDepth 3

namespace FurtherTheory.TwoPoints

attribute [local instance] Grassmannian.classicalTopology

/-- The ring structure of the local ring of a germ, named for a shorter instance search. -/
noncomputable local instance localRingCommRingTwoPoints (f : convergentSeries) :
    CommRing (LocalRing f) :=
  Ideal.Quotient.commRing _

/-- The colength of `𝔪 I` exceeds that of `I` by the number of generators of `I`. -/
theorem rank_quotient_maximalIdeal_mul {f : convergentSeries} {l : ℕ} {I : Ideal (LocalRing f)}
    (hI : Module.rank ℂ (LocalRing f ⧸ I) = l) :
    Module.rank ℂ (LocalRing f ⧸ maximalIdeal f * I) = (l + generatorCount f I : ℕ) := by
  have := finite_truncation f (l + 1)
  have hmI : maximalIdeal f ^ (l + 1) ≤ maximalIdeal f * I :=
    (pow_succ' (maximalIdeal f) l).trans_le
      (Ideal.mul_mono le_rfl (maximalIdeal_pow_le_of_rank_eq hI))
  have h := SkeinStructure.Constructible.generatorCount_add_finrank_truncate hmI
  have h₁ := (truncate f (l + 1) I).finrank_quotient_add_finrank
  have h₂ := (truncate f (l + 1) (maximalIdeal f * I)).finrank_quotient_add_finrank
  rw [finrank_eq_of_rank_eq ((rank_quotient_truncate (hmI.trans Ideal.mul_le_right)).trans hI)]
    at h₁
  rw [← rank_quotient_truncate hmI, ← finrank_eq_rank]
  exact congrArg _ (by omega)

/-- The ideal of a direction in the local ring of the node. -/
noncomputable abbrev nodeIdeal (d : ℂ × ℂ) : Ideal (LocalRing (X 0 * X 1)) :=
  (directionIdeal d).map (Ideal.Quotient.mk (Ideal.span {X 0 * X 1}))

theorem node_mem : X 0 * X 1 ∈ origin ^ 2 := by
  rw [pow_two]
  exact Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inr rfl))

theorem span_node_le (d : ℂ × ℂ) : Ideal.span {X 0 * X 1} ≤ directionIdeal d :=
  (Ideal.span_singleton_le_iff_mem _).2 (sq_le_directionIdeal _ (pow_two origin ▸ node_mem))

/-- The pairs of `C^{[2 ≤ 4]}` of the node are the ideals of the two axes with their products by
`𝔪`. -/
theorem nestedPairs_node : nestedPairs (X 0 * X 1) 2 2 =
    {(nodeIdeal (1, 0), maximalIdeal _ * nodeIdeal (1, 0)),
      (nodeIdeal (0, 1), maximalIdeal _ * nodeIdeal (0, 1))} := by
  have hjet : ∀ d : ℂ × ℂ, secondJet d (X 0 * X 1) = d.1 * d.2 := fun d => by
    simpa using secondJet_linear_mul d 1 0 0 1
  have hr : ∀ d : Direction, Module.rank ℂ (LocalRing (X 0 * X 1) ⧸ nodeIdeal d.1) = (2 : ℕ) :=
    fun d => by
      rw [rank_quotient_map_eq (span_node_le _), rank_quotient_directionIdeal d.2]
      norm_num
  have hmem : ∀ d : Direction, d.1.1 * d.1.2 = 0 →
      (nodeIdeal d.1, maximalIdeal _ * nodeIdeal d.1) ∈ nestedPairs (X 0 * X 1) 2 2 := fun d hd =>
    ⟨Ideal.mul_le_right, le_rfl, hr d, by
      rw [rank_quotient_maximalIdeal_mul (hr d), generatorCount_directionIdeal node_mem, hjet,
        if_pos hd]⟩
  refine Set.Subset.antisymm ?_ (Set.pair_subset (hmem ⟨(1, 0), by simp⟩ (by simp))
    (hmem ⟨(0, 1), by simp⟩ (by simp)))
  rintro ⟨I, J⟩ ⟨-, hm, hI, hJ⟩
  obtain ⟨-, d, hd⟩ := exists_direction_of_mem (p := (I, I)) ⟨le_rfl, Ideal.mul_le_right, hI, hI⟩
  have hc := rank_quotient_maximalIdeal_mul hI
  have hle := rank_quotient_le_of_le hm
  dsimp only at hd hm hI hJ hc hle
  rw [hc, hJ, Nat.cast_le, hd, generatorCount_directionIdeal node_mem, hjet] at hle
  have h0 : d.1.1 * d.1.2 = 0 := by
    by_contra h
    rw [if_neg h] at hle
    omega
  rw [hd, generatorCount_directionIdeal node_mem, hjet, if_pos h0, ← hd] at hc
  obtain rfl : J = maximalIdeal _ * I := (eq_of_le_of_rank_quotient_eq hm hc hJ).symm
  have key : ∀ e : Direction, d.1.1 * e.1.2 = d.1.2 * e.1.1 → I = nodeIdeal e.1 := fun e he => by
    rw [hd, (directionIdeal_eq_iff d.2 e.2).2 he]
  rcases mul_eq_zero.1 h0 with h | h
  · right
    rw [key ⟨(0, 1), by simp⟩ (by simp [h])]
    rfl
  · left
    rw [key ⟨(1, 0), by simp⟩ (by simp [h])]

/-- The scheme `C^{[2 ≤ 4]}` of the node has two points. -/
theorem card_node : Nat.card (nestedHilbertSpace (X 0 * X 1) 2 2) = 2 := by
  obtain ⟨e, -⟩ := exists_nestedPairsEquiv (f := X 0 * X 1) (le_refl (2 + 2))
  refine (Nat.card_congr e).symm.trans ?_
  rw [Nat.card_coe_set_eq, nestedPairs_node, Set.ncard_pair]
  intro h
  have h' := congrArg (Ideal.comap (Ideal.Quotient.mk (Ideal.span {X 0 * X 1})))
    (congrArg Prod.fst h)
  dsimp only at h'
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_eq_left.2 (span_node_le _), sup_eq_left.2 (span_node_le _),
    directionIdeal_eq_iff (by simp) (by simp)] at h'
  simp at h'

/-- The two points of `C^{[2 ≤ 4]}` of the node are isolated. -/
theorem discreteTopology_node : DiscreteTopology (nestedHilbertSpace (X 0 * X 1) 2 2) := by
  have := finite_truncation (X 0 * X 1) (2 + 2)
  obtain ⟨n, _, -, ⟨e⟩⟩ := (isZariskiClosedPair_nestedHilbertImage (f := X 0 * X 1)
    (le_refl (2 + 2))).exists_homeomorph_zeroSet (Module.finBasis ℂ _)
  have : T2Space (nestedHilbertSpace (X 0 * X 1) 2 2) := e.isEmbedding.t2Space
  have := Nat.finite_of_card_ne_zero (card_node.trans_ne two_ne_zero)
  infer_instance

end FurtherTheory.TwoPoints
