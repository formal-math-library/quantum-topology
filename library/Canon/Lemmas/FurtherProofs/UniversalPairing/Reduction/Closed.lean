/-
Closed components in the universal pairing.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Counts
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Seam

/-!
# The last function: closed components

Let two manifolds bounded by `S` agree in the components which meet `S`.  The number of pairs of
components of a closed manifold which are the reverse of each other then has a defect which is not
positive, and it vanishes only if the manifolds agree.

## Main results

* `UniversalPairing.defect_componentProduct`.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace BordismB FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

variable {m : ℕ} {S : ClosedOrientedManifold m}

/-- A union with the two pieces exchanged is the reversed union. -/
theorem unionClass_reverse (P Q : SigmaManifold.Class S) :
    (unionClass P Q).reverse = unionClass Q P := by
  induction P using Quotient.inductionOn with | _ A
  induction Q using Quotient.inductionOn with | _ B
  obtain ⟨X, hX⟩ := SigmaManifold.exists_isUnion A B
  exact (congrArg DiffeoClass.reverse (unionClass_mk hX)).trans (unionClass_mk hX.symm_reverse).symm

/-- The number of pairs of components which are the reverse of each other. -/
def componentProduct {n : ℕ} (P : DiffeoClass n) : ℝ :=
  countProduct P.componentCount P.reverse.componentCount

/-- **The defect of the last function**, on manifolds which agree in the components that meet the
boundary. -/
theorem defect_componentProduct {A B : SigmaManifold S} (h : (seamPart A).Equiv (seamPart B)) :
    defect componentProduct (.mk A) (.mk B) ≤ 0 ∧
      (defect componentProduct (.mk A) (.mk B) = 0 → A.Equiv B) := by
  have h0 : (DiffeoClass.mk (.empty (m + 1))).componentCount = 0 :=
    ClosedOrientedManifold.componentCount_of_isEmpty
  have hs : SigmaManifold.Class.mk (seamPart A) = SigmaManifold.Class.mk (seamPart B) :=
    SigmaManifold.Class.mk_eq_mk.2 h
  have hadd := fun A B : SigmaManifold S => additive_unionClass_eq_add (A := A) (B := B) h0
    DiffeoClass.componentCount_disjointUnion
  set a := (DiffeoClass.mk (closedRest A)).componentCount
  set b := (DiffeoClass.mk (closedRest B)).componentCount
  set a' := (DiffeoClass.mk (closedRest A)).reverse.componentCount
  set b' := (DiffeoClass.mk (closedRest B)).reverse.componentCount
  have key := countProduct_defect
    (unionClass (.mk (seamPart A)) (.mk (seamPart A))).componentCount a a' b b'
  have hd : defect componentProduct (.mk A) (.mk B) =
      -(countProduct a a + countProduct b b - 2 * countProduct a b) -
        (countProduct a' a' + countProduct b' b' - 2 * countProduct a' b') := by
    rw [← key]
    simp only [defect, componentProduct, unionClass_reverse]
    rw [hadd A B, hadd B A, hadd A A, hadd B B, ← hs]
  have h1 := countProduct_sub a b
  have h2 := countProduct_sub a' b'
  refine ⟨by linarith [h1.1, h2.1], fun h3 => equiv_of_seamPart h
    (DiffeoClass.componentCount_injective (h1.2 (by linarith [h1.1, h2.1])))⟩

end UniversalPairing
