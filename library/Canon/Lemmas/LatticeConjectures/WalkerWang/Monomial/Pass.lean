import Canon.LatticeConjectures.WalkerWang
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Slide
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Walk

/-!
# The passage of the waiting junction in lifted labels

For a pointed braided fusion theory with lifted data the moving end of a string passes the
waiting junction by a matrix that sends one pair of junctions to one pair. The associators
cancel and the self-exchange of the string remains.

## Main results

* `LatticeConjectures.PointedLift.passMatrix_apply_up`,
  `LatticeConjectures.PointedLift.passMatrix_apply_down`: the columns of a passage.
-/

namespace LatticeConjectures.PointedLift

open FusionTheory CombinatorialMapB

universe u

/-- An entry of a sum of matrices of which only one member is non-zero there. -/
theorem sum_apply_eq_single {ι n : Type*} [Fintype ι] {f : ι → Matrix n n ℂ} (i₀ : ι) {Z X : n}
    (h : ∀ i, i ≠ i₀ → f i Z X = 0) : (∑ i, f i) Z X = f i₀ Z X := by
  rw [Matrix.sum_apply, Fintype.sum_eq_single i₀ h]

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A] (K : PointedLift B A)

/-- The sum over the channels of the product of two strings in a passage is the self-exchange:
the two associators cancel. -/
theorem sum_channels (s x : A) {U W : M} (ψ : T.V (K.proj s) (K.proj x) U)
    (ψ₀ : T.V (K.proj s) (K.proj x) W) (ψ' : T.V (K.proj s) W (K.proj (s + s + x)))
    (ψ₀' : T.V (K.proj s) U (K.proj (s + s + x))) (above : Bool) :
    ∑ e : M, ∑ ξ : T.V (K.proj s) (K.proj s) e, ∑ ξ' : T.V (K.proj s) (K.proj s) e,
        ∑ η : T.V e (K.proj x) (K.proj (s + s + x)),
          star (T.F (K.proj s) (K.proj s) (K.proj x) (K.proj (s + s + x)) ⟨e, ξ, η⟩
              ⟨U, ψ₀', ψ⟩) *
            (if above then B.R (K.proj s) (K.proj s) e ξ ξ'
              else star (B.R (K.proj s) (K.proj s) e ξ' ξ)) *
            T.F (K.proj s) (K.proj s) (K.proj x) (K.proj (s + s + x)) ⟨e, ξ', η⟩ ⟨W, ψ', ψ₀⟩ =
      ((K.passPhase false above s : Circle) : ℂ) := by
  have := K.subsingleton_V
  rw [Fintype.sum_eq_single (K.proj (s + s)), Fintype.sum_subsingleton _ (K.vec rfl),
    Fintype.sum_subsingleton _ (K.vec rfl), Fintype.sum_subsingleton _ (K.vec rfl)]
  · simp only [K.F_eq, K.R_eq, star_coe]
    cases above <;> simp [passPhase, mul_comm] <;> field_simp
  · intro e he
    exact Finset.sum_eq_zero fun ξ _ => absurd (K.eq_proj_add s s e ⟨ξ⟩) he

/-- The column of a passage along the branching: both junctions move up by the label of the
string, with the self-exchange as the entry. -/
theorem passMatrix_apply_up (s x : A) (above : Bool)
    (Z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    passMatrix T B (K.proj s) false above Z (K.state s x, K.state s x) =
      if Z = (K.state s (s + x), K.state s (s + x)) then
        ((K.passPhase false above s : Circle) : ℂ)
      else 0 := by
  have := K.subsingleton_V
  rw [passMatrix, sum_apply_eq_single (K.proj (s + x)), sum_apply_eq_single (K.proj x),
    sum_apply_eq_single (K.proj (s + x)), sum_apply_eq_single (K.proj (s + s + x)),
    Fintype.sum_subsingleton _ (K.vec rfl), Fintype.sum_subsingleton _ (K.vec rfl),
    Fintype.sum_subsingleton _ (K.vec (add_assoc s s x).symm),
    Fintype.sum_subsingleton _ (K.vec (add_assoc s s x).symm)]
  · simp only [Bool.false_eq_true, if_false]
    rw [sum_channels, Matrix.single_apply]
    rw [K.eq_state_of_labels (X := ⟨K.proj s, K.proj (s + x), _⟩) (x := s) (y := s + x) rfl rfl,
      K.eq_state_of_labels (X := ⟨K.proj s, K.proj x, _⟩) (x := s) (y := x) rfl rfl]
    simp [eq_comm]
  · intro X' hX'
    simp only [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun ψ _ => Finset.sum_eq_zero fun ψ₀ _ =>
      Finset.sum_eq_zero fun ψ' _ => absurd ?_ hX'
    exact (K.eq_proj_add s (s + x) X' ⟨ψ'⟩).trans (congrArg K.proj (add_assoc s s x).symm)
  · intro W hW
    repeat (rw [Matrix.sum_apply]; refine Finset.sum_eq_zero fun _ _ => ?_)
    simp only [Bool.false_eq_true, if_false]
    rw [Matrix.single_apply, if_neg]
    exact fun h => hW (congrArg (fun z => z.2.2.2.1) h.2)
  · intro X hX
    repeat (rw [Matrix.sum_apply]; refine Finset.sum_eq_zero fun _ _ => ?_)
    simp only [Bool.false_eq_true, if_false]
    rw [Matrix.single_apply, if_neg]
    exact fun h => hX (congrArg (fun z => z.1.2.1) h.2)
  · intro U hU
    repeat (rw [Matrix.sum_apply]; refine Finset.sum_eq_zero fun _ _ => ?_)
    simp only [Bool.false_eq_true, if_false]
    rw [Matrix.single_apply, if_neg]
    exact fun h => hU (congrArg (fun z => z.1.2.2.1) h.2)

/-- The column of a passage against the branching: both junctions move down by the label of the
string, with the inverse of the self-exchange as the entry. -/
theorem passMatrix_apply_down (s x : A) (above : Bool)
    (Z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    passMatrix T B (K.proj s) true above Z (K.state s (s + x), K.state s (s + x)) =
      if Z = (K.state s x, K.state s x) then
        ((K.passPhase true above s : Circle) : ℂ)
      else 0 := by
  have := K.subsingleton_V
  rw [passMatrix, sum_apply_eq_single (K.proj (s + x)), sum_apply_eq_single (K.proj x),
    sum_apply_eq_single (K.proj (s + x)), sum_apply_eq_single (K.proj (s + s + x)),
    Fintype.sum_subsingleton _ (K.vec rfl), Fintype.sum_subsingleton _ (K.vec rfl),
    Fintype.sum_subsingleton _ (K.vec (add_assoc s s x).symm),
    Fintype.sum_subsingleton _ (K.vec (add_assoc s s x).symm)]
  · simp only [if_true]
    rw [sum_channels, Matrix.single_apply]
    rw [K.eq_state_of_labels (X := ⟨K.proj s, K.proj (s + x), _⟩) (x := s) (y := s + x) rfl rfl,
      K.eq_state_of_labels (X := ⟨K.proj s, K.proj x, _⟩) (x := s) (y := x) rfl rfl]
    cases above <;> simp [passPhase, K.qdim_eq_one, star_coe, eq_comm]
  · intro X' hX'
    simp only [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun ψ _ => Finset.sum_eq_zero fun ψ₀ _ =>
      Finset.sum_eq_zero fun ψ' _ => absurd ?_ hX'
    exact (K.eq_proj_add s (s + x) X' ⟨ψ'⟩).trans (congrArg K.proj (add_assoc s s x).symm)
  · intro W hW
    repeat (rw [Matrix.sum_apply]; refine Finset.sum_eq_zero fun _ _ => ?_)
    simp only [if_true]
    rw [Matrix.single_apply, if_neg]
    exact fun h => hW (congrArg (fun z => z.1.2.1) h.2)
  · intro X hX
    simp only [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun W _ => Finset.sum_eq_zero fun X' _ =>
      Finset.sum_eq_zero fun ψ _ => absurd ?_ hX
    exact (K.eq_proj_sub_left ⟨ψ⟩).trans (congrArg K.proj (add_sub_cancel_left s x))
  · intro U hU
    repeat (rw [Matrix.sum_apply]; refine Finset.sum_eq_zero fun _ _ => ?_)
    simp only [if_true]
    rw [Matrix.single_apply, if_neg]
    exact fun h => hU (congrArg (fun z => z.2.2.1) h.2)

/-- The scalar of a turn in lifted labels: the twist of the string, inverted in the top sheet. -/
theorem turn_scalar (top : Bool) (s : A) (h : T.topologicalSpin B (K.proj s) = K.c s s) :
    (if top then star (T.topologicalSpin B (K.proj s)) else T.topologicalSpin B (K.proj s)) =
      ((bif top then (K.c s s)⁻¹ else K.c s s : Circle) : ℂ) := by
  cases top <;> simp [h, star_coe]

end LatticeConjectures.PointedLift
