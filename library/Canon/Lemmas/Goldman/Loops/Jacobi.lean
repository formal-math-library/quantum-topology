/-
The Jacobi identity for Goldman's bracket.
-/
import Canon.Lemmas.Goldman.Loops.Antisymmetry
import Canon.Lemmas.Goldman.Loops.ClosedCurves
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The Jacobi identity

For curves `α`, `β`, `γ` that cross pairwise transversally and have no triple point, the bracket
of `α` with the class of the product at a crossing of `β` and `γ` is a sum over the crossings of
`α` with either curve, and its terms are curves with two loops inserted.  In the cyclic sum each
of them occurs twice, with opposite signs.

* `Goldman.doubleInsertion`: the sum over one curve with the other two inserted.
* `Goldman.bracketWith`: the bracket with an immersed curve, extended linearly.
* `Goldman.bracketWith_jacobi`: the Jacobi identity for three curves.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- The curves cross transversally. -/
def AreTransverse (α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) : Prop :=
  ∀ s t, α s = β t → LinearIndependent ℝ ![circleVelocity α s, circleVelocity β t]

/-- The sum, over a crossing of `β` with `γ` and one of `β` with `α`, of the product of the signs
times the class of `β` with the two other curves inserted. -/
def doubleInsertion (o : Manifold.Orientation (𝓡 2) S) (β γ α : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) :
    FreeLoopClass S →₀ ℤ :=
  ∑ᶠ p : {st : Circle × Circle // β st.1 = γ st.2},
    ∑ᶠ q : {st : Circle × Circle // β st.1 = α st.2}, Finsupp.single
      (insertClass β p.1.1 q.1.1 (Path.Homotopic.Quotient.mk ((loopFrom γ p.1.2).cast p.2 p.2))
        (Path.Homotopic.Quotient.mk ((loopFrom α q.1.2).cast q.2 q.2)))
      (intersectionSign o β γ p.1.1 p.1.2 * intersectionSign o β α q.1.1 q.1.2)

omit [IsManifold (𝓡 2) ∞ S] in
/-- Transversality is symmetric. -/
theorem AreTransverse.symm {α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯} (h : AreTransverse α β) :
    AreTransverse β α := fun t s e => LinearIndependent.pair_symm_iff.1 (h s t e.symm)

/-- The bracket with a curve, extended linearly to sums of classes. -/
def bracketWith [PathConnectedSpace S] (o : Manifold.Orientation (𝓡 2) S)
    (α : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) :
    (FreeLoopClass S →₀ ℤ) →ₗ[ℤ] (FreeLoopClass S →₀ ℤ) :=
  Finsupp.linearCombination ℤ (classBracket o α)

variable [T2Space S]

/-- The two insertions can change places. -/
theorem doubleInsertion_swap (o : Manifold.Orientation (𝓡 2) S)
    {β γ α : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯} (hγ : ∀ t, circleVelocity γ t ≠ 0)
    (hα : ∀ t, circleVelocity α t ≠ 0) (hβγ : AreTransverse β γ) (hβα : AreTransverse β α) :
    doubleInsertion o β γ α = doubleInsertion o β α γ := by
  have h1 : Finite {st : Circle × Circle // β st.1 = γ st.2} :=
    (finite_crossingPairs o hγ hβγ).to_subtype
  have h2 : Finite {st : Circle × Circle // β st.1 = α st.2} :=
    (finite_crossingPairs o hα hβα).to_subtype
  have := Fintype.ofFinite {st : Circle × Circle // β st.1 = γ st.2}
  have := Fintype.ofFinite {st : Circle × Circle // β st.1 = α st.2}
  simp only [doubleInsertion, finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  rw [insertClass_swap, mul_comm]

variable [PathConnectedSpace S]

/-- **The bracket with the product at a crossing.** -/
theorem classBracket_productLoop (o : Manifold.Orientation (𝓡 2) S)
    {β γ α : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯} (hα : ∀ t, circleVelocity α t ≠ 0)
    (hβα : AreTransverse β α) (hγα : AreTransverse γ α) {t u : Circle} (h : β t = γ u)
    (ht : β t ∉ range α) :
    classBracket o α (FreeLoopClass.mk (productLoop β γ t u h)) =
      (∑ᶠ q : {st : Circle × Circle // β st.1 = α st.2}, Finsupp.single
          (insertClass β t q.1.1 (Path.Homotopic.Quotient.mk ((loopFrom γ u).cast h h))
            (Path.Homotopic.Quotient.mk ((loopFrom α q.1.2).cast q.2 q.2)))
          (intersectionSign o β α q.1.1 q.1.2)) +
        ∑ᶠ q : {st : Circle × Circle // γ st.1 = α st.2}, Finsupp.single
          (insertClass γ u q.1.1 (Path.Homotopic.Quotient.mk ((loopFrom β t).cast h.symm h.symm))
            (Path.Homotopic.Quotient.mk ((loopFrom α q.1.2).cast q.2 q.2)))
          (intersectionSign o γ α q.1.1 q.1.2) := by
  have hu : γ u ∉ range α := h ▸ ht
  have hδ : ((loopFrom γ u).cast h h).extend = (loopFrom γ u).extend := by
    ext x
    simp [Path.extend, Set.IccExtend]
  rw [show FreeLoopClass.mk (productLoop β γ t u h) = freeClassOf
      ((Path.Homotopic.Quotient.mk (loopFrom β t)).trans
        (Path.Homotopic.Quotient.mk ((loopFrom γ u).cast h h))) from rfl,
    classBracket_eq_pathCrossings_add o hα _ _ ht ht
      (fun τ hτ _ => isTransverseAt_loopFrom hβα t hτ)
      (fun τ hτ _ => hδ ▸ isTransverseAt_loopFrom hγα u hτ),
    pathCrossings_loopFrom o hα hβα ht, pathCrossings_cast,
    pathCrossings_loopFrom o hα hγα hu]
  congr 1
  · refine finsum_congr fun q => ?_
    have hne : q.1.1 ≠ t := fun e => ht ⟨q.1.2, by rw [← e]; exact q.2.symm⟩
    congr 1
    refine congrArg freeClassOf ?_
    simp only [Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc]
    rw [symm_arcTo_trans_loopFrom β hne]
  · refine finsum_congr fun q => ?_
    congr 1
    have key : ∀ {p : S} (e : p = γ u) (B : Path p p),
        freeClassOf (((((Path.Homotopic.Quotient.mk B).cast rfl e.symm).trans
            (Path.Homotopic.Quotient.mk (arcTo γ u q.1.1))).symm.trans
          (((Path.Homotopic.Quotient.mk B).trans
            (Path.Homotopic.Quotient.mk ((loopFrom γ u).cast e e))).trans
          (((Path.Homotopic.Quotient.mk B).cast rfl e.symm).trans
            (Path.Homotopic.Quotient.mk (arcTo γ u q.1.1))))).trans
          (Path.Homotopic.Quotient.mk ((loopFrom α q.1.2).cast q.2 q.2))) =
        insertClass γ u q.1.1 (Path.Homotopic.Quotient.mk (B.cast e.symm e.symm))
          (Path.Homotopic.Quotient.mk ((loopFrom α q.1.2).cast q.2 q.2)) := by
      intro p e B
      subst e
      have hne : q.1.1 ≠ u := fun e => hu ⟨q.1.2, by rw [← e]; exact q.2.symm⟩
      refine congrArg freeClassOf ?_
      simp only [Path.Homotopic.Quotient.cast_rfl_rfl, Path.cast_rfl_rfl, quotient_symm_trans,
        Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk B).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
        ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (arcTo γ u q.1.1)).symm,
        symm_arcTo_trans_loopFrom γ hne]
    exact key h (loopFrom β t)

/-- The bracket of a bracket of curves as sums over one curve with two insertions. -/
theorem bracketWith_loopBracket (o : Manifold.Orientation (𝓡 2) S)
    {β γ α : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯} (hγ : ∀ t, circleVelocity γ t ≠ 0)
    (hα : ∀ t, circleVelocity α t ≠ 0) (hβγ : AreTransverse β γ) (hβα : AreTransverse β α)
    (hγα : AreTransverse γ α) (h3 : ∀ t u, β t = γ u → β t ∉ range α) :
    bracketWith o α (loopBracket o β γ) =
      doubleInsertion o β γ α - doubleInsertion o γ β α := by
  have h1 : Finite {st : Circle × Circle // β st.1 = γ st.2} :=
    (finite_crossingPairs o hγ hβγ).to_subtype
  have h2 : Finite {st : Circle × Circle // β st.1 = α st.2} :=
    (finite_crossingPairs o hα hβα).to_subtype
  have h4 : Finite {st : Circle × Circle // γ st.1 = α st.2} :=
    (finite_crossingPairs o hα hγα).to_subtype
  rw [loopBracket, map_finsum _ (Set.toFinite _), sub_eq_add_neg, doubleInsertion, doubleInsertion,
    ← finsum_neg_distrib]
  let e : {st : Circle × Circle // β st.1 = γ st.2} ≃ {st : Circle × Circle // γ st.1 = β st.2} :=
    { toFun := fun st => ⟨(st.1.2, st.1.1), st.2.symm⟩
      invFun := fun st => ⟨(st.1.2, st.1.1), st.2.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← finsum_comp_equiv e (f := fun p : {st : Circle × Circle // γ st.1 = β st.2} =>
    -(∑ᶠ q : {st : Circle × Circle // γ st.1 = α st.2}, Finsupp.single
      (insertClass γ p.1.1 q.1.1 (Path.Homotopic.Quotient.mk ((loopFrom β p.1.2).cast p.2 p.2))
        (Path.Homotopic.Quotient.mk ((loopFrom α q.1.2).cast q.2 q.2)))
      (intersectionSign o γ β p.1.1 p.1.2 * intersectionSign o γ α q.1.1 q.1.2))),
    ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  refine finsum_congr fun p => ?_
  rw [bracketWith, Finsupp.linearCombination_single,
    classBracket_productLoop o hα hβα hγα p.2 (h3 _ _ p.2), smul_add, smul_finsum', smul_finsum',
    ← finsum_neg_distrib]
  · congr 1
    · exact finsum_congr fun q => by rw [Finsupp.smul_single, smul_eq_mul]
    · refine finsum_congr fun q => ?_
      show _ = -Finsupp.single (insertClass γ p.1.2 q.1.1
        (Path.Homotopic.Quotient.mk ((loopFrom β p.1.1).cast p.2.symm p.2.symm))
        (Path.Homotopic.Quotient.mk ((loopFrom α q.1.2).cast q.2 q.2)))
        (intersectionSign o γ β p.1.2 p.1.1 * intersectionSign o γ α q.1.1 q.1.2)
      rw [intersectionSign_swap o β γ p.2, ← Finsupp.single_neg, neg_mul, neg_neg,
        Finsupp.smul_single, smul_eq_mul]
  all_goals exact Set.toFinite _

/-- **The Jacobi identity for three curves.** -/
theorem bracketWith_jacobi (o : Manifold.Orientation (𝓡 2) S)
    {α β γ : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯} (hα : ∀ t, circleVelocity α t ≠ 0)
    (hβ : ∀ t, circleVelocity β t ≠ 0) (hγ : ∀ t, circleVelocity γ t ≠ 0)
    (hαβ : AreTransverse α β) (hβγ : AreTransverse β γ) (hγα : AreTransverse γ α)
    (h3 : ∀ s t u, α s = β t → β t ≠ γ u) :
    bracketWith o α (loopBracket o β γ) + bracketWith o β (loopBracket o γ α) +
      bracketWith o γ (loopBracket o α β) = 0 := by
  rw [bracketWith_loopBracket o hγ hα hβγ hαβ.symm hγα
      fun t u e ⟨s, hs⟩ => h3 s t u hs e,
    bracketWith_loopBracket o hα hβ hγα hβγ.symm hαβ
      fun u s e ⟨t, ht⟩ => h3 s t u (ht.trans e).symm ht,
    bracketWith_loopBracket o hβ hγ hαβ hγα.symm hβγ
      fun s t e ⟨u, hu⟩ => h3 s t u e (hu.trans e).symm,
    doubleInsertion_swap o hγ hα hβγ hαβ.symm, doubleInsertion_swap o hα hβ hγα hβγ.symm,
    doubleInsertion_swap o hβ hγ hαβ hγα.symm]
  abel

end Goldman

end
