import Canon.LatticeConjectures.WalkerWang
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Slide
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Walk

/-!
# Cutting the string in lifted labels

For a pointed theory the labels of an edge before and after a string with label `s` is laid fix
the two junctions that cut the string there, so the sum over pairs of junctions in `B_p^s` has
one member.

## Main results

* `LatticeConjectures.PointedLift.sum_endWeight_mul`: the collapse of the sum over junctions.
* `LatticeConjectures.PointedLift.sum_endWeight_mul_of_isColumn`: its value for a monomial
  column.
-/

-- the sums over pairs of junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace LatticeConjectures.PointedLift

open FusionTheory CombinatorialMapB

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A] (K : PointedLift B A)

/-- The label before the string in the junction at which it is cut at the beginning. -/
def cutBefore (out : Bool) (s old : A) : A :=
  bif out then old - s else old

/-- The label before the string in the junction at which it is cut at the end. -/
def cutAfter (out : Bool) (s new : A) : A :=
  bif out then new else new - s

/-- The arm of the waiting junction when the end sets out from the dart `d` is the label at
which the string is cut at the beginning. -/
theorem waitingArm_start {D E : Type*} [DecidableEq D] (dir : E → D) (e₀ : E) (d : D) (ccw : Bool)
    (s : A) (ℓ : D → A) :
    waitingArm dir s e₀ ℓ (d, ccw) = cutBefore (decide (dir e₀ = d)) s (ℓ (dir e₀)) := by
  by_cases h : dir e₀ = d <;> simp [waitingArm, cutBefore, h, eq_comm (a := d)]

/-- The arm of the waiting junction when the end comes back to the other dart `d'` of the edge
from which it set out at `d` is the label at which the string is cut at the end. -/
theorem waitingArm_end {D E : Type*} [DecidableEq D] (dir : E → D) {e₀ : E} {d d' : D} (ccw : Bool)
    (hne : d' ≠ d) (hd : dir e₀ = d ∨ dir e₀ = d') (s : A) (ℓ : D → A) :
    waitingArm dir s e₀ ℓ (d', ccw) = cutAfter (decide (dir e₀ = d)) s (ℓ (dir e₀)) := by
  rcases hd with h | h <;> simp [waitingArm, cutAfter, h, hne]

/-- The junctions at which the labels let the string be cut have weight one. -/
theorem endWeight_cut (out : Bool) (s old new : A) :
    PlaquetteCurves.endWeight T (K.proj s) (K.proj old) (K.proj new) out
        (K.state s (cutBefore out s old)) (K.state s (cutAfter out s new)) = 1 := by
  cases out <;>
    simp [PlaquetteCurves.endWeight, state, cutBefore, cutAfter, K.qdim_eq_one]

/-- Only the junctions that the labels of the edge prescribe have a weight. -/
theorem eq_cut_of_endWeight_ne_zero {out : Bool} {s old new : A} {ψ ψ' : Σ a b c, T.V a b c}
    (h : PlaquetteCurves.endWeight T (K.proj s) (K.proj old) (K.proj new) out ψ ψ' ≠ 0) :
    ψ = K.state s (cutBefore out s old) ∧ ψ' = K.state s (cutAfter out s new) := by
  obtain ⟨a, b, c, χ⟩ := ψ
  obtain ⟨a', b', c', χ'⟩ := ψ'
  cases out <;>
    simp only [PlaquetteCurves.endWeight, Bool.false_eq_true, if_true, if_false, ne_eq,
      ite_eq_right_iff, Classical.not_imp] at h <;>
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, -⟩ := h
  · exact ⟨K.eq_state_of_labels rfl rfl,
      K.eq_state_of_labels rfl (K.eq_proj_sub_left ⟨χ'⟩)⟩
  · exact ⟨K.eq_state_of_labels rfl (K.eq_proj_sub_left ⟨χ⟩),
      K.eq_state_of_labels rfl rfl⟩

/-- The sum over the pairs of junctions that cut the string has one member. -/
theorem sum_endWeight_mul (out : Bool) (s old new : A)
    (g : (Σ a b c, T.V a b c) → (Σ a b c, T.V a b c) → ℂ) :
    ∑ ψ, ∑ ψ', PlaquetteCurves.endWeight T (K.proj s) (K.proj old) (K.proj new) out ψ ψ' *
        g ψ ψ' =
      g (K.state s (cutBefore out s old)) (K.state s (cutAfter out s new)) := by
  rw [Fintype.sum_eq_single (K.state s (cutBefore out s old)),
    Fintype.sum_eq_single (K.state s (cutAfter out s new)), endWeight_cut, one_mul]
  · exact fun ψ' hψ' => mul_eq_zero_of_left
      (not_imp_comm.1 (fun h => (K.eq_cut_of_endWeight_ne_zero h).2) hψ') _
  · exact fun ψ hψ => Finset.sum_eq_zero fun ψ' _ => mul_eq_zero_of_left
      (not_imp_comm.1 (fun h => (K.eq_cut_of_endWeight_ne_zero h).1) hψ) _

/-- The entry of a monomial column between cut strings, summed over the junctions that cut the
string: the coefficient, where the states of the vertices and the junction at the end are those
to which the column goes. -/
theorem sum_endWeight_mul_of_isColumn {ι : Type*} [DecidableEq ι] (out : Bool) (s old new : A)
    {Z : Matrix (ι × (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      (ι × (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ}
    {X X₁ : ι} {j : Σ a b c, T.V a b c} {k : ℂ}
    (h : IsColumn Z (X, (K.state s (cutBefore out s old), K.state s (cutBefore out s old)))
      (X₁, (j, j)) k) (X' : ι) :
    ∑ ψ, ∑ ψ', PlaquetteCurves.endWeight T (K.proj s) (K.proj old) (K.proj new) out ψ ψ' *
        Z (X', (ψ', ψ')) (X, (ψ, ψ)) =
      if X' = X₁ ∧ K.state s (cutAfter out s new) = j then k else 0 := by
  rw [sum_endWeight_mul K out s old new fun ψ ψ' => Z (X', (ψ', ψ')) (X, (ψ, ψ)), h]
  simp only [Prod.mk.injEq, and_self]

end LatticeConjectures.PointedLift
