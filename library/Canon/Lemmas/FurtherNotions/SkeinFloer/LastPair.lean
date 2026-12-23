/-
Twisted representations with the fixed anticommuting last pair.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.FactoringTuples
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.TorusFamily

/-!
# Twisted representations with the fixed last pair

## Main results

* `FurtherNotions.matrices_eq_stabilise_iff`
* `FurtherNotions.exists_twistedRep`
-/

open FarTopology.SkeinFloer FurtherTheory.LagrangianFloer
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions

universe u

/-- The explicit representative of a tuple with `∏ [Aᵢ, Bᵢ] = 1` consists of the tuple and the
anticommuting pair `!![i, 0; 0, -i]`, `!![0, 1; -1, 0]`. -/
theorem matrices_eq_stabilise_iff {π : Type u} [Group π] {g : ℕ}
    {e : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) ≃* π} {x : SurfaceTuple g}
    (hx : commutatorProduct x = 1) (ρ : TwistedRep e) : ρ.matrices = stabilise x ↔
      (∀ s, (ρ.1 (e (.of (s.map Fin.castSucc Fin.castSucc)))).1 = matrixAt x s) ∧
        (ρ.1 (e (.of (.inl (Fin.last g))))).1 = pairFst ∧
        (ρ.1 (e (.of (.inr (Fin.last g))))).1 = pairSnd := by
  have h1 : stabilise x (.inl (Fin.last g)) = Matrix.of.symm pairFst := by
    simp [stabilise, hx, slice_one]
  have h2 : stabilise x (.inr (Fin.last g)) = Matrix.of.symm pairSnd := by
    simp [stabilise, hx, slice_one]
  refine ⟨fun h => ⟨fun s => (congrFun h _).trans (stabilise_castSucc x s),
    (congrFun h _).trans h1, (congrFun h _).trans h2⟩, fun ⟨h3, h4, h5⟩ => funext fun s => ?_⟩
  have h6 := fun s => (h3 s).trans (congrArg Matrix.of (stabilise_castSucc x s)).symm
  rcases s with s | s <;> induction s using Fin.lastCases with
  | last => first | exact h4.trans h1.symm | exact h5.trans h2.symm
  | cast s => first | exact h6 (.inl s) | exact h6 (.inr s)

/-- Every tuple with `∏ [Aᵢ, Bᵢ] = 1` belongs to a twisted representation with the anticommuting
pair `!![i, 0; 0, -i]`, `!![0, 1; -1, 0]` as its last pair. -/
theorem exists_twistedRep {π : Type u} [Group π] {g : ℕ}
    (e : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) ≃* π) {x : Fin g ⊕ Fin g → SL(2, ℂ)}
    (hx : FreeGroup.lift x (Surface.surfaceRelator g) = 1) :
    ∃ ρ : TwistedRep e, (∀ s, ρ.1 (e (.of (s.map Fin.castSucc Fin.castSucc))) = x s) ∧
      (ρ.1 (e (.of (.inl (Fin.last g))))).1 = !![Complex.I, 0; 0, -Complex.I] ∧
      (ρ.1 (e (.of (.inr (Fin.last g))))).1 = !![0, 1; -1, 0] := by
  have h := tupleArray_mem_twistedNeighbourhood hx
  obtain ⟨ρ, hρ⟩ := exists_matrices_eq e (stabilise_mem_twistedRepresentations h.1 h.2)
  have h1 : commutatorProduct (tupleArray x) = 1 :=
    (commutatorProduct_tupleArray x).trans (congrArg Subtype.val hx)
  obtain ⟨h2, h3⟩ := (matrices_eq_stabilise_iff h1 ρ).1 hρ
  exact ⟨ρ, fun s => Subtype.ext (h2 s), h3⟩

end FurtherNotions

end
