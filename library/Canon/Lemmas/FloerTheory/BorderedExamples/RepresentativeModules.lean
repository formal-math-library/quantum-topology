/-
Modules with one and with three generators for testing the bordered invariants.
-/
import Canon.Lemmas.BorderedFloer.CountModule.Constants
import Canon.Lemmas.BorderedFloer.ModuleCategory.TypeD
import Canon.Lemmas.FurtherProofs.BorderedSphere.Modules

/-!
# The simple modules and the enlarged ground field

Over any circle a set of pairs has a simple module, with one generator.  Over the circle without
points the ground field with an acyclic pair added is homotopy equivalent to the ground field, but
has three generators.

## Main definitions and results

* `BorderedFloer.RepresentativeModels.simpleModule`, `simpleStructure`: one generator.
* `BorderedFloer.RepresentativeModels.paddedModule_equivalent`,
  `paddedStructure_equivalent`: the enlarged modules of the ball.
-/

noncomputable section

namespace BorderedFloer.RepresentativeModels

open MatchedAlgebra DiagramModels FurtherNotions

variable {k : ℕ} (Z : PointedMatchedCircle k) (s : Finset (Fin (2 * k)))

/-- The coefficient of an idempotent is multiplicative and kills the differentials. -/
theorem coeffAt_empty (a b : MatchedAlgebra Z) :
    (a * b).coeffAt s ∅ = a.coeffAt s ∅ * b.coeffAt s ∅ ∧
      (differential a).coeffAt s ∅ = 0 := by
  classical
  refine ⟨?_, ?_⟩
  · rw [coeffAt_mul, Finset.sum_eq_single ∅, Finset.sum_eq_single ∅]
    · rw [pairsAfter_empty, mulConstant_empty_left]
      change _ * _ * (1 : MatchedAlgebra Z).coeffAt s ∅ = _
      rw [coeffAt_one, if_pos rfl, mul_one]
    · intro σ _ hσ
      rw [mulConstant_empty_result (Or.inr (Finset.nonempty_iff_ne_empty.2 hσ)), mul_zero]
    · simp
    · intro ρ _ hρ
      exact Finset.sum_eq_zero fun σ _ => by
        rw [mulConstant_empty_result (Or.inl (Finset.nonempty_iff_ne_empty.2 hρ)), mul_zero]
    · simp
  · rw [coeffAt_differential]
    exact Finset.sum_eq_zero fun ρ _ => by rw [diffConstant_empty_result, mul_zero]

/-- The module with one generator in the idempotent of `s` and no operation but the action of
that idempotent. -/
def simpleModule : AInfinityModule (borderedDGA Z) where
  Gen := Unit
  idem _ := s
  op as := matrixRows fun _ _ =>
    if h : as.length = 1 then (as[0]'(by omega)).coeffAt s ∅ else 0
  balanced :=
    { add := fun pre a b post => by
        ext _
        match pre, post with
        | [], [] => exact coeffAt_add a b s ∅
        | [], _ :: _ => simp
        | _ :: _, _ => simp
      middle := fun pre a i b post => by
        ext _
        show dite _ _ _ = dite _ _ _
        rw [dif_neg (by simp; omega), dif_neg (by simp; omega)]
      head := fun i a post x y => by
        show dite _ _ _ = if s = i then dite _ _ _ else 0
        rcases post with _ | ⟨b, post⟩
        · rw [dif_pos (by rfl), dif_pos (by rfl)]
          exact coeffAt_idempotent_mul a i s ∅
        · rw [dif_neg (by simp), dif_neg (by simp), ite_self]
      tail := fun pre a i x y => by
        show dite _ _ _ = if s = i then dite _ _ _ else 0
        rcases pre with _ | ⟨b, pre⟩
        · rw [dif_pos (by rfl), dif_pos (by rfl)]
          refine (coeffAt_mul_idempotent a i s ∅).trans ?_
          rw [Finset.image_empty, Finset.sdiff_empty, Finset.image_empty, Finset.union_empty]
          rfl
        · rw [dif_neg (by simp), dif_neg (by simp), ite_self]
      nil := fun _ _ h => absurd rfl h }
  op_one _ := by
    ext
    simp [coeffAt_one]
  op_one_mem as h _ := by
    ext _
    exact dif_neg (show ¬ as.length = 1 by omega)
  relation as := by
    ext _
    match as with
    | [] => simp [splitSum_apply, algebraTerms]
    | [a] =>
      simp [splitSum_apply, algebraTerms, Finset.sum_range_succ]
      exact (coeffAt_empty Z s a a).2
    | [a, b] =>
      simp [splitSum_apply, algebraTerms, Finset.sum_range_succ]
      rw [(coeffAt_empty Z s a b).1]
      exact CharTwo.add_self_eq_zero _
    | a :: b :: c :: rest =>
      simp only [Pi.add_apply, Finsupp.add_apply, Pi.zero_apply, Finsupp.zero_apply, splitSum_apply,
        algebraTerms, Finset.sum_apply, Finsupp.finsetSum_apply, matrixRows_apply]
      rw [Finset.sum_eq_zero (fun j hj => Finset.sum_eq_zero fun _ _ => ?_),
        Finset.sum_eq_zero (fun l _ => ?_), Finset.sum_eq_zero (fun l _ => ?_)]
      · simp
      · refine dif_neg ?_
        have := l.2
        simp at this ⊢
        omega
      · exact dif_neg (by simp)
      · simp
        intros
        omega

/-- The type D structure with one generator in the idempotent of `s` and `δ = 0`. -/
def simpleStructure : TypeDStructure (borderedDGA Z.reverse) where
  Gen := Unit
  idem _ := s
  δ := 0
  idem_mul_δ_mul_idem _ _ := by simp
  relation := by ext; simp

/-! ### The ball -/

/-- The matrix with a one from the second to the third of three generators. -/
def link {R : Type*} [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.single 1 2 1

/-- The map of the link. -/
def linkRow (x : Fin 3) : Fin 3 →₀ ZMod 2 := if x = 1 then .single 2 1 else 0

/-- The ground field with an acyclic pair. -/
def paddedModule : AInfinityModule (borderedDGA noPoints) where
  Gen := Fin 3
  idem _ := ∅
  op as := if as = [] then linkRow else
    if h : as.length = 1 then fun x => .single x ((as[0]'(by omega)).toStrands noStrand) else 0
  balanced :=
    { add := fun pre a b post => by
        match pre, post with
        | [], [] => exact funext fun x => Finsupp.single_add x _ _
        | [], _ :: _ => simp
        | _ :: _, _ => simp
      middle := fun pre a i b post => by rw [noPoints_ι, mul_one, one_mul]
      head := fun i a post x y => by
        rw [noPoints_ι, one_mul]
        exact (if_pos (Subsingleton.elim _ _)).symm
      tail := fun pre a i x y => by
        rw [noPoints_ι, mul_one]
        exact (if_pos (Subsingleton.elim _ _)).symm
      nil := fun _ _ _ => rfl }
  op_one := by simp [noPoints_one]
  op_one_mem as h _ := by
    rw [if_neg fun e => by simp [e] at h, dif_neg (by omega)]
  relation as := by
    match as with
    | [] =>
      funext x
      fin_cases x <;> simp [splitSum_eq_sum, algebraTerms, rowMul, linkRow]
    | [a] =>
      have h0 : (0 : MatchedAlgebra noPoints).toStrands noStrand = 0 := rfl
      funext x
      fin_cases x <;>
        simp [splitSum_eq_sum, algebraTerms, Finset.sum_range_succ, noPoints_d, rowMul, linkRow,
          ZModModule.add_self, h0]
    | [a, b] =>
      funext x
      simp [splitSum_eq_sum, algebraTerms, Finset.sum_range_succ, noPoints_mul, rowMul,
        ZModModule.add_self]
    | a :: b :: c :: rest =>
      rw [splitSum_eq_sum, algebraTerms, Finset.sum_eq_zero fun j hj => ?_,
        Finset.sum_eq_zero (fun l _ => ?_), Finset.sum_eq_zero (fun l _ => ?_)]
      · simp
      · have := l.2
        simp at this
        rw [if_neg (by simp), dif_neg ?_]
        simp
        omega
      · rw [if_neg (by simp), dif_neg (by simp)]
      · simp only [Finset.mem_range, List.length_cons] at hj
        rcases j with _ | _ | j
        · simp
        · simp
        · rw [if_neg (by simp), dif_neg (by simp [List.length_take]), zero_rowMul]

/-- The ground field with an acyclic pair, as a type D structure. -/
def paddedStructure : TypeDStructure (borderedDGA noPoints.reverse) where
  Gen := Fin 3
  idem _ := ∅
  δ := link
  idem_mul_δ_mul_idem x y := by
    have h : (borderedDGA noPoints.reverse).ι (∅ : Finset (Fin (2 * 0))) = 1 := by
      rw [← (borderedDGA noPoints.reverse).sum_ι, Fintype.sum_subsingleton _ ∅]
    rw [h, one_mul, mul_one]
  relation := by
    have hd : (borderedDGA noPoints.reverse).d 1 = 0 := by
      rw [← (borderedDGA noPoints.reverse).sum_ι, map_sum]
      exact Finset.sum_eq_zero fun i _ => (borderedDGA noPoints.reverse).d_ι i
    ext x y : 1
    simp [link, Matrix.single_mul_single_of_ne, hd]

/-- The inclusion of the first generator. -/
def first {R : Type*} [Zero R] [One R] : Matrix Unit (Fin 3) R := Matrix.single () 0 1

/-- The homotopy that inverts the link. -/
def unlink {R : Type*} [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R := Matrix.single 2 1 1

/-- **The enlarged module is homotopy equivalent to the ground field.** -/
theorem paddedModule_equivalent :
    paddedModule.IsHomotopyEquivalent groundModule := by
  let F : Fin 3 → Unit →₀ ZMod 2 := fun x => if x = 0 then .single () 1 else 0
  let G : Unit → Fin 3 →₀ ZMod 2 := fun _ => .single 0 1
  let K : Fin 3 → Fin 3 →₀ ZMod 2 := fun x => if x = 2 then .single 1 1 else 0
  let N : Unit → Unit →₀ ZMod 2 := 0
  have h₁ : groundModule.op [] = N := by ext; rfl
  have e₁ : rowMul F N = rowMul linkRow F := by
    funext x
    fin_cases x <;> simp [rowMul, F, N, linkRow]
  have e₂ : rowMul G linkRow = rowMul N G := by
    funext x
    simp [rowMul, G, N, linkRow]
  have e₃ : rowMul F G = rowOne + (rowMul K linkRow + rowMul linkRow K) := by
    funext x
    fin_cases x <;> simp [rowMul, rowOne, F, G, K, linkRow, ZModModule.add_self]
  have e₄ : rowMul G F = rowOne + (rowMul N N + rowMul N N) := by
    funext x
    simp [rowMul, rowOne, F, G, N]
  refine FurtherProofs.BorderedSphere.isHomotopyEquivalent_of_rows (F := F) (G := G) (h := K)
    (h' := N) ?_ ?_ e₃ ?_ <;> rw [h₁]
  exacts [e₁, e₂, e₄]

/-- **The enlarged structure is homotopy equivalent to the ground one.** -/
theorem paddedStructure_equivalent :
    paddedStructure.IsHomotopyEquivalent groundStructure := by
  classical
  have hι : ∀ s : Finset (Fin (2 * 0)), (borderedDGA noPoints.reverse).ι s = 1 := fun s => by
    rw [← (borderedDGA noPoints.reverse).sum_ι, Fintype.sum_subsingleton _ s]
  have hd : (borderedDGA noPoints.reverse).d (1 : MatchedAlgebra noPoints.reverse) = 0 := by
    rw [← hι ∅]
    exact (borderedDGA noPoints.reverse).d_ι ∅
  have hc : ∀ {N N' : TypeDStructure (borderedDGA noPoints.reverse)}
      (m : Matrix N.Gen N'.Gen (MatchedAlgebra noPoints.reverse)),
      TypeDStructure.IsCompatible N N' m := fun m x y => by rw [hι, hι, one_mul, mul_one]
  let P : Matrix (Fin 3) Unit (MatchedAlgebra noPoints.reverse) := first.transpose
  let Q : Matrix Unit (Fin 3) (MatchedAlgebra noPoints.reverse) := first
  let L : Matrix (Fin 3) (Fin 3) (MatchedAlgebra noPoints.reverse) := link
  let K : Matrix (Fin 3) (Fin 3) (MatchedAlgebra noPoints.reverse) := unlink
  let d := (borderedDGA noPoints.reverse).d
  have e₁ : L * P + P * (0 : Matrix Unit Unit (MatchedAlgebra noPoints.reverse)) + P.map d = 0 := by
    ext x y : 1
    fin_cases x <;>
      simp [L, P, d, link, first, hd]
  have e₂ : (0 : Matrix Unit Unit (MatchedAlgebra noPoints.reverse)) * Q + Q * L + Q.map d = 0 := by
    ext x y : 1
    fin_cases y <;>
      simp [L, Q, d, link, first, hd]
  have e₃ : P * Q - Matrix.diagonal (fun _ => (borderedDGA noPoints.reverse).ι ∅) =
      L * K + K * L + K.map d := by
    ext x y : 1
    fin_cases x <;> fin_cases y <;>
      simp [L, K, P, Q, d, link, first, unlink, hd, hι, ZModModule.neg_eq_self]
  have e₄ : Q * P - Matrix.diagonal (fun _ => (borderedDGA noPoints.reverse).ι ∅) =
      (0 : Matrix Unit Unit (MatchedAlgebra noPoints.reverse)) * 0 + 0 * 0 +
          (0 : Matrix Unit Unit (MatchedAlgebra noPoints.reverse)).map d := by
    ext x y : 1
    simp [P, Q, first, hι]
  exact ⟨P, Q, ⟨hc _, e₁⟩, ⟨hc _, e₂⟩, ⟨K, hc _, e₃⟩, ⟨0, hc _, e₄⟩⟩

end BorderedFloer.RepresentativeModels

end
