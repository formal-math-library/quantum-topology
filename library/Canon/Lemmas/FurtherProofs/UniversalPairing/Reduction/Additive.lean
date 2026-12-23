/-
Additive functions of closed manifolds.
-/
import Canon.Lemmas.FieldTheoryResults.UniversalPairing.Connectivity
import Mathlib.Data.Finsupp.Weight

/-!
# Sums over the components

A function of connected closed manifolds gives an additive function of closed manifolds, the sum of
its values on the components.  The number of components is such a function.

## Main definitions and results

* `UniversalPairing.componentSum g`: the sum over the components.
* `UniversalPairing.componentSum_disjointUnion`, `UniversalPairing.componentSum_reverse`.
* `UniversalPairing.componentSum_one`: the number of components.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace BordismB FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

variable {n : ℕ}

/-- A part of the reversed manifold is the reversed part. -/
theorem restrictOpens_reverse (M : ClosedOrientedManifold n) (U : Opens M.carrier)
    (hU : IsClosed (U : Set M.carrier)) :
    M.reverse.restrictOpens U hU = (M.restrictOpens U hU).reverse := by
  have h : (-M.orientation).restrictOpens U = -(M.orientation.restrictOpens U) :=
    Manifold.Orientation.ext fun w => by
      rw [Manifold.Orientation.restrictOpens_toFun, Manifold.Orientation.neg_toFun,
        Manifold.Orientation.neg_toFun, Manifold.Orientation.restrictOpens_toFun]
      rfl
  exact congrArg (fun o => ({ carrier := U
                              compactSpace := isCompact_iff_compactSpace.1 hU.isCompact
                              orientation := o } : ClosedOrientedManifold n)) h

/-- The components of a reversed manifold are reversed. -/
theorem componentCount_reverse (P : DiffeoClass n) :
    P.reverse.componentCount = P.componentCount.mapDomain DiffeoClass.reverse := by
  induction P using Quotient.inductionOn with | _ M
  let := Fintype.ofFinite (ConnectedComponents M.carrier)
  change ∑ q : ConnectedComponents M.carrier, Finsupp.single (M.reverse.componentClassMap q) 1 =
    Finsupp.mapDomain DiffeoClass.reverse (∑ q : ConnectedComponents M.carrier,
      Finsupp.single (M.componentClassMap q) 1)
  rw [Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finsupp.mapDomain_single]
  induction q using Quotient.inductionOn with | _ x
  exact congrArg (fun N => Finsupp.single (DiffeoClass.mk N) 1)
    (restrictOpens_reverse M (M.componentOpens x) isClosed_connectedComponent)

/-- The sum of the values of a function on the components. -/
def componentSum (g : DiffeoClass n → ℝ) (P : DiffeoClass n) : ℝ :=
  P.componentCount.sum fun C k => k * g C

theorem componentSum_empty (g : DiffeoClass n → ℝ) :
    componentSum g (DiffeoClass.mk (.empty n)) = 0 := by
  rw [componentSum, show (DiffeoClass.mk (.empty n)).componentCount = 0 from
    ClosedOrientedManifold.componentCount_of_isEmpty, Finsupp.sum_zero_index]

theorem componentSum_disjointUnion (g : DiffeoClass n → ℝ) (P Q : DiffeoClass n) :
    componentSum g (P.disjointUnion Q) = componentSum g P + componentSum g Q := by
  classical
  rw [componentSum, DiffeoClass.componentCount_disjointUnion]
  exact Finsupp.sum_add_index' (by simp) fun C k k' => by push_cast; ring

theorem componentSum_reverse {g : DiffeoClass n → ℝ} (hg : ∀ P, g P.reverse = g P)
    (P : DiffeoClass n) : componentSum g P.reverse = componentSum g P := by
  classical
  rw [componentSum, componentCount_reverse, Finsupp.sum_mapDomain_index (by simp)
    fun C k k' => by push_cast; ring]
  exact Finset.sum_congr rfl fun C _ => congrArg (_ * ·) (hg C)

theorem componentSum_mk (g : DiffeoClass n → ℝ) (X : ClosedOrientedManifold n)
    [ConnectedSpace X.carrier] : componentSum g (DiffeoClass.mk X) = g (DiffeoClass.mk X) := by
  have h : (DiffeoClass.mk X).componentCount = Finsupp.single (DiffeoClass.mk X) 1 :=
    ClosedOrientedManifold.componentCount_of_connectedSpace X
  rw [componentSum, h, Finsupp.sum_single_index (by simp)]
  simp

/-- The number of components is the sum of ones. -/
theorem componentSum_one (P : DiffeoClass n) : componentSum (fun _ => 1) P = componentNumber P := by
  classical
  induction P using Quotient.inductionOn with | _ M
  let := Fintype.ofFinite (ConnectedComponents M.carrier)
  change (∑ q : ConnectedComponents M.carrier, Finsupp.single (M.componentClassMap q) 1).sum
    (fun _ (k : ℕ) => (k : ℝ) * 1) = Nat.card (ConnectedComponents M.carrier)
  rw [← Finsupp.sum_finsetSum_index (by simp) fun C k k' => by push_cast; ring]
  simp [Finsupp.sum_single_index, Nat.card_eq_fintype_card]

/-- An additive function vanishes on the empty manifold. -/
theorem additive_empty {M : Type*} [AddMonoid M] [IsLeftCancelAdd M] {F : DiffeoClass n → M}
    (hF : ∀ P Q, F (P.disjointUnion Q) = F P + F Q) : F (DiffeoClass.mk (.empty n)) = 0 := by
  have h : (DiffeoClass.mk (.empty n)).disjointUnion (DiffeoClass.mk (.empty n)) =
      DiffeoClass.mk (.empty n) := DiffeoClass.mk_eq_mk.2
    ⟨ClosedOrientedManifold.sumEmpty _, ClosedOrientedManifold.preserves_sumEmpty _⟩
  exact left_eq_add.1 ((congrArg F h).symm.trans (hF _ _))

theorem componentNumber_empty : componentNumber (DiffeoClass.mk (.empty n)) = 0 := by
  exact_mod_cast (componentSum_one (DiffeoClass.mk (.empty n))).symm.trans (componentSum_empty _)

theorem componentNumber_disjointUnion (P Q : DiffeoClass n) :
    componentNumber (P.disjointUnion Q) = componentNumber P + componentNumber Q := by
  have h := componentSum_disjointUnion (fun _ => 1) P Q
  rw [componentSum_one, componentSum_one, componentSum_one] at h
  exact_mod_cast h

theorem componentNumber_reverse (P : DiffeoClass n) :
    componentNumber P.reverse = componentNumber P := by
  have h := componentSum_reverse (g := fun _ => 1) (fun _ => rfl) P
  rw [componentSum_one, componentSum_one] at h
  exact_mod_cast h

end UniversalPairing
