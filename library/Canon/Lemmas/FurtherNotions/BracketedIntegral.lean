/-
The logarithm of the Kontsevich integral of a string link from a Drinfeld associator.
-/
import Canon.Lemmas.Kontsevich.Bracketed.MilnorInvariants
import Canon.Lemmas.Kontsevich.Bracketed.StringLinkIntegralLog
import Canon.Lemmas.Kontsevich.TreeReduction
import Canon.FurtherNotions.BracketedIntegral

/-!
# The logarithm of the integral of a string link

The logarithm of the Kontsevich integral of a string link is a series of connected diagrams, on the
strands and also with coloured legs.  The tree reductions of the logarithms of two string links
agree up to a degree exactly when their Milnor invariants agree up to a length.

## Main results

* `FurtherNotions.exists_connected_eq_component_log`: the logarithm is connected.
* `FurtherNotions.forall_treeReduction_log_eq_iff`: tree reductions and Milnor invariants.
-/

open FiniteTypeFoundations Jacobi Jacobi.Forest Kontsevich StrandChord
open FurtherNotions.BracketedIntegral
open GradedCompletion (component log)
open Supplements (existsUnique_bracketedIntegral)
open scoped TensorProduct

namespace FurtherNotions

variable {K : Type*} [Field K] {m : ℕ}

/-- The diagrams with coloured legs of a combination of connected diagrams on strands are
connected. -/
theorem strandSymm_symm_mem_connectedPart [CharZero K]
    {y : TangleSpace K (fun _ : Fin m => SiteKind.interval)}
    (hy : y ∈ FurtherTheory.connectedPart K _) :
    (strandSymm K m).symm y ∈ FurtherTheory.connectedPart K _ := by
  have : Fact (∀ s : Fin m, (fun _ : Fin m => SiteKind.asterisk) s = SiteKind.interval ∨
    (fun _ : Fin m => SiteKind.asterisk) s = SiteKind.asterisk) := ⟨fun _ => Or.inr rfl⟩
  have hno : ∀ s : Fin m, (fun _ : Fin m => SiteKind.interval) s ≠ SiteKind.circledAsterisk :=
    fun _ e => by cases e
  have h1 : (strandSymm K m).symm (TangleSpace.of K _ (.empty (Fin m))) = 1 :=
    (LinearEquiv.symm_apply_eq _).2 (symmetrization_of_of_numLegs_le_one K _ _ _
      (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (List.mem_finRange t) ht)
      (TangleDiagram.empty (Fin m)) fun _ _ => Nat.zero_le 1).symm
  have h2 : Strands.splitTensor K (Fin m) y = y ⊗ₜ TangleSpace.of K _ (.empty (Fin m)) +
      TangleSpace.of K _ (.empty (Fin m)) ⊗ₜ y := Checks.ConnectedElements.coproduct_of_mem hno hy
  refine Checks.ConnectedElements.mem_connectedPart_of_splitDouble (fun _ => rfl) ?_
  rw [splitDouble_strandSymm_symm, h2, map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
    two_smul]
  change (strandSymm K m).symm y * (strandSymm K m).symm _ +
    (strandSymm K m).symm _ * (strandSymm K m).symm y = _
  rw [h1, mul_one, one_mul]

variable [iK : Algebra ℚ K] {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
  (hφ : Associator.IsDrinfeldAssociator (1 : K) φ) {p : Fin m → ℝ} {T T' : TangleB m 0}
  (hT : T.IsStringLink p) (hT' : T'.IsStringLink p) {b : NonAssocWord Unit} (hb : b.length = m)

/-- The integral of a string link is that of any of its diagrams. -/
theorem bracketedIntegral_eq_diagramIntegral {w : Fin m → ℤ}
    {D : QTangleDecomposition (Fin m)} (hD : IsStringLinkDiagram b T w D) :
    bracketedIntegral hφ hT hb w = diagramIntegral (associatorOfSeries K φ) D := by
  refine (existsUnique_bracketedIntegral hφ hT hb w).unique
    (existsUnique_bracketedIntegral hφ hT hb w).choose_spec.1 fun L E hL hTL ht hb' hE hw d => ?_
  rw [qTangleIntegral_eq hφ (presents_of_isStringLinkDiagram hD hT hL hTL fun i =>
    (hE.framingNumber_eq_writhe i).trans (congrArg _ (hw i))) (hD.1.trans ht.symm)
      (hD.2.1.trans hb'.symm)]
  exact PowerSeries.coeff_mk d (completedChordsToJacobi K (fun _ => false)
    (D.withNu (associatorOfSeries K φ) D.numMinima)).1

/-- **The logarithm is connected**: the symmetrization of connected diagrams with coloured legs, and
a combination of connected diagrams on the strands. -/
theorem exists_connected_eq_component_log [CharZero K] (w : Fin m → ℤ) (n : ℕ) :
    ∃ x ∈ TangleSpace.degreePart K (fun _ : Fin m => SiteKind.asterisk) n,
      strandSymm K m x = component _ n (log (bracketedIntegral hφ hT hb w)) ∧
        x ∈ FurtherTheory.connectedPart K _ ∧
          strandSymm K m x ∈ FurtherTheory.connectedPart K _ := by
  obtain ⟨D, hD⟩ := exists_isStringLinkDiagram hT hb w
  have h := component_log_diagramIntegral_mem_connectedPart
    (isGroupLike_associatorOfSeries hφ.groupLike) D n
  rw [← bracketedIntegral_eq_diagramIntegral hφ hT hb hD] at h
  exact ⟨_, strandSymm_symm_mem_degreePart (GradedCompletion.component_mem n _),
    LinearEquiv.apply_symm_apply _ _, strandSymm_symm_mem_connectedPart h,
    ((strandSymm K m).apply_symm_apply _).symm ▸ h⟩

/-- **Tree reductions and Milnor invariants**: the tree reductions of the logarithms agree up to the
degree `k` exactly when the Milnor invariants of length at most `k + 1` agree. -/
theorem forall_treeReduction_log_eq_iff [CharZero K] {k : ℕ} :
    (∀ n ≤ k, treeReduction (log (bracketedIntegral hφ hT hb 0)) n =
        treeReduction (log (bracketedIntegral hφ hT' hb 0)) n) ↔
      ∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length ≤ k →
        ∀ μ : ℤ, hT.IsMilnorInvariant I j μ ↔ hT'.IsMilnorInvariant I j μ := by
  obtain rfl : iK = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨D, hD⟩ := exists_isStringLinkDiagram hT hb 0
  obtain ⟨D', hD'⟩ := exists_isStringLinkDiagram hT' hb 0
  simp only [treeReduction_eq_treeReduction_iff,
    bracketedIntegral_eq_diagramIntegral hφ hT hb hD,
    bracketedIntegral_eq_diagramIntegral hφ hT' hb hD']
  exact forall_component_log_diagramIntegral_sub_mem_cyclePart_iff hφ hT hT' hD hD'

end FurtherNotions
