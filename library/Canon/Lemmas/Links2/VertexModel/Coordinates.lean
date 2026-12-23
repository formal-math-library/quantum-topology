/-
The moves of framed tangles in terms of the weights of a vertex model.
-/
import Canon.Lemmas.Links2.VertexModel.Bracket

/-!
# Regular vertex models in coordinates

* `Published2.VertexModel.isRegular_ofWeights_iff`: the equations between the weights of a vertex
  model that say that it is regular.
-/

namespace Published2.VertexModel

universe u v

open Diagram Matrix

variable {S : Type u} {k : Type v} [DecidableEq S] [CommSemiring k] [Fintype S]

section stateSum

variable (M : VertexModel S k)

/-- The state sum of a diagram whose first row has two ends at the bottom. -/
theorem stateSum_cons_two {s : List Elementary} (h : simpleEnds s false = 2)
    (w : List (List Elementary)) (x y : List S) :
    M.stateSum (s :: w) x y = ∑ a, ∑ b, M.rowWeight s x [a, b] * M.stateSum w [a, b] y := by
  rw [stateSum, h]
  exact sum_fin_two fun z => M.rowWeight s x (List.ofFn z) * M.stateSum w (List.ofFn z) y

/-- The state sum of a diagram whose first row has three ends at the bottom. -/
theorem stateSum_cons_three {s : List Elementary} (h : simpleEnds s false = 3)
    (w : List (List Elementary)) (x y : List S) :
    M.stateSum (s :: w) x y =
      ∑ a, ∑ b, ∑ c, M.rowWeight s x [a, b, c] * M.stateSum w [a, b, c] y := by
  rw [stateSum, h]
  exact sum_fin_three fun z => M.rowWeight s x (List.ofFn z) * M.stateSum w (List.ofFn z) y

/-- Two diagrams have the same operator when their state sums agree. -/
theorem operator_eq_iff {w w' : List (List Elementary)} {b t : ℕ} (h : IsSliced w b t)
    (h' : IsSliced w' b t) : M.operator w b t h = M.operator w' b t h' ↔
      ∀ (x : Fin t → S) (y : Fin b → S),
        M.stateSum w (List.ofFn x) (List.ofFn y) = M.stateSum w' (List.ofFn x) (List.ofFn y) := by
  simp only [← Matrix.ext_iff, operator_apply]

/-- A diagram has the identity as its operator when its state sums are those of vertical strands. -/
theorem operator_eq_one_iff {w : List (List Elementary)} {n : ℕ} (h : IsSliced w n n) :
    M.operator w n n h = 1 ↔ ∀ x y : Fin n → S,
      M.stateSum w (List.ofFn x) (List.ofFn y) = if List.ofFn x = List.ofFn y then 1 else 0 :=
  M.operator_eq_iff h (w' := []) rfl

/-- The state sum of a circle. -/
theorem stateSum_circle : M.stateSum [[.max], [.min]] [] [] =
    ∑ a, ∑ b, M.weight .max ![] ![a, b] * M.weight .min ![a, b] ![] := by
  rw [stateSum_cons_two _ rfl]
  simp [stateSum_singleton, rowWeight, Elementary.ends, pieceWeight_max, pieceWeight_min]

/-- The state sum of a curl on the left of a strand. -/
theorem stateSum_curl (a b : S) :
    M.stateSum [[.max, .id], [.id, .crossPos], [.min, .id]] [a] [b] =
      ∑ i, ∑ j, M.weight .max ![] ![i, j] *
        ∑ l, M.weight .crossPos ![j, a] ![l, b] * M.weight .min ![i, l] ![] := by
  rw [stateSum_cons_three _ rfl]
  simp [M.stateSum_cons_three (s := [.id, .crossPos]) rfl, stateSum_singleton, rowWeight,
    Elementary.ends, pieceWeight_max, pieceWeight_min, pieceWeight_id_singleton,
    pieceWeight_crossPos, Finset.sum_ite_irrel]

/-- The state sum of a minimum above a maximum. -/
theorem stateSum_min_max (a b c d : S) : M.stateSum [[.min], [.max]] [a, b] [c, d] =
    M.weight .min ![a, b] ![] * M.weight .max ![] ![c, d] := by
  have h : M.stateSum [[.min], [.max]] [a, b] [c, d] = ∑ z : Fin 0 → S,
    M.rowWeight [.min] [a, b] (List.ofFn z) * M.stateSum [[.max]] (List.ofFn z) [c, d] := rfl
  simp [h, stateSum_singleton, rowWeight, Elementary.ends, pieceWeight_max, pieceWeight_min]

/-- The state sum of a crossing at which the strand from the bottom left passes over. -/
theorem stateSum_crossPos (a b c d : S) :
    M.stateSum [[.crossPos]] [a, b] [c, d] = M.weight .crossPos ![a, b] ![c, d] := by
  simp [stateSum_singleton, rowWeight, Elementary.ends, pieceWeight_crossPos]

/-- The state sum of a crossing at which the strand from the bottom right passes over. -/
theorem stateSum_crossNeg (a b c d : S) :
    M.stateSum [[.crossNeg]] [a, b] [c, d] = M.weight .crossNeg ![a, b] ![c, d] := by
  simp [stateSum_singleton, rowWeight, Elementary.ends, pieceWeight_crossNeg]

end stateSum

/-- **Regular vertex models in coordinates.**  The model with the weights `D` of the maxima, `C` of
the minima and `X`, `Y` of the crossings is regular if and only if a curl can change sides, `X` and
`Y` are inverse to each other, `X` satisfies the Yang–Baxter equation, `C` and `D` are inverse to
each other, and a crossing below a maximum can change sides and become the other one. -/
theorem isRegular_ofWeights_iff (D C : S → S → k) (X Y : S → S → S → S → k) :
    (ofWeights D C X Y).IsRegular ↔
      ((∀ a b, ∑ i, ∑ j, D i j * ∑ l, X a i b l * C l j =
          ∑ i, ∑ j, D i j * ∑ l, X j a l b * C i l) ∧
        ∀ a b, ∑ i, ∑ j, D i j * ∑ l, Y a i b l * C l j =
          ∑ i, ∑ j, D i j * ∑ l, Y j a l b * C i l) ∧
      ((∀ a b c d, ∑ i, ∑ j, X a b i j * Y i j c d = if a = c ∧ b = d then 1 else 0) ∧
        ∀ a b c d, ∑ i, ∑ j, Y a b i j * X i j c d = if a = c ∧ b = d then 1 else 0) ∧
      (∀ a b c d e f, ∑ i, ∑ j, X a b i j * ∑ l, X j c l f * X i l d e =
        ∑ i, ∑ j, X b c i j * ∑ l, X a i d l * X l j e f) ∧
      ((∀ a b, ∑ i, D b i * C i a = if a = b then 1 else 0) ∧
        ∀ a b, ∑ i, D i b * C a i = if a = b then 1 else 0) ∧
      (∀ a b c d, ∑ i, D i d * X a i b c = ∑ i, D b i * Y i a c d) ∧
      ∀ a b c d, ∑ i, D i d * Y a i b c = ∑ i, D b i * X i a c d := by
  obtain ⟨M, hM⟩ : ∃ M, M = ofWeights D C X Y := ⟨_, rfl⟩
  have hD (c d : S) : M.weight .max ![] ![c, d] = D c d := hM ▸ rfl
  have hC (a b : S) : M.weight .min ![a, b] ![] = C a b := hM ▸ rfl
  have hX (a b c d : S) : M.weight .crossPos ![a, b] ![c, d] = X a b c d := hM ▸ rfl
  have hY (a b c d : S) : M.weight .crossNeg ![a, b] ![c, d] = Y a b c d := hM ▸ rfl
  rw [← hM]
  have h : M.IsRegular ↔ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨fun h => ⟨h.move_one, h.move_two, h.move_three, h.move_four, h.move_five, h.move_five'⟩,
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩
  rw [h]
  simp only [operator_eq_iff, operator_eq_one_iff]
  have f11 {F : List S → List S → Prop} : (∀ x y : Fin 1 → S, F (List.ofFn x) (List.ofFn y)) ↔
      ∀ a b, F [a] [b] := ⟨fun h a b => h ![a] ![b], fun h x y => h (x 0) (y 0)⟩
  have f22 {F : List S → List S → Prop} : (∀ x y : Fin 2 → S, F (List.ofFn x) (List.ofFn y)) ↔
      ∀ a b c d, F [a, b] [c, d] :=
    ⟨fun h a b c d => h ![a, b] ![c, d], fun h x y => h (x 0) (x 1) (y 0) (y 1)⟩
  have f33 {F : List S → List S → Prop} : (∀ x y : Fin 3 → S, F (List.ofFn x) (List.ofFn y)) ↔
      ∀ a b c d e f, F [a, b, c] [d, e, f] :=
    ⟨fun h a b c d e f => h ![a, b, c] ![d, e, f],
      fun h x y => h (x 0) (x 1) (x 2) (y 0) (y 1) (y 2)⟩
  have f13 {F : List S → List S → Prop} :
      (∀ (x : Fin 1 → S) (y : Fin 3 → S), F (List.ofFn x) (List.ofFn y)) ↔
        ∀ a b c d, F [a] [b, c, d] :=
    ⟨fun h a b c d => h ![a] ![b, c, d], fun h x y => h (x 0) (y 0) (y 1) (y 2)⟩
  have e₁ := fun w x y => M.stateSum_cons_three (s := [.id, .max]) rfl w x y
  have e₂ := fun w x y => M.stateSum_cons_three (s := [.max, .id]) rfl w x y
  have e₃ := fun s w x y => M.stateSum_cons_three (s := [.crossPos, .id]) rfl (s :: w) x y
  have e₄ := fun s w x y => M.stateSum_cons_three (s := [.id, .crossPos]) rfl (s :: w) x y
  have e₅ := fun s w x y => M.stateSum_cons_three (s := [.crossNeg, .id]) rfl (s :: w) x y
  have e₆ := fun s w x y => M.stateSum_cons_three (s := [.id, .crossNeg]) rfl (s :: w) x y
  have e₇ := fun s w x y => M.stateSum_cons_two (s := [.crossPos]) rfl (s :: w) x y
  have e₈ := fun s w x y => M.stateSum_cons_two (s := [.crossNeg]) rfl (s :: w) x y
  refine and_congr (and_congr ?_ ?_) (and_congr (and_congr ?_ ?_) (and_congr ?_
    (and_congr (and_congr ?_ ?_) (and_congr ?_ ?_))))
  · refine (f11 (F := fun x y => M.stateSum _ x y = M.stateSum _ x y)).trans
      (forall₂_congr fun a b => ?_)
    simp [hD, hC, hX, e₁, e₂, e₃, e₄, stateSum_singleton, rowWeight, pieceWeight_id_singleton,
      pieceWeight_max, pieceWeight_min, pieceWeight_crossPos, Elementary.ends, Finset.sum_ite_irrel]
  · refine (f11 (F := fun x y => M.stateSum _ x y = M.stateSum _ x y)).trans
      (forall₂_congr fun a b => ?_)
    simp [hD, hC, hY, e₁, e₂, e₅, e₆, stateSum_singleton, rowWeight, pieceWeight_id_singleton,
      pieceWeight_max, pieceWeight_min, pieceWeight_crossNeg, Elementary.ends, Finset.sum_ite_irrel]
  · refine (f22 (F := fun x y => M.stateSum _ x y = if x = y then 1 else 0)).trans
      (forall₄_congr fun a b c d => ?_)
    simp [hX, hY, e₇, stateSum_singleton, rowWeight, pieceWeight_crossPos, pieceWeight_crossNeg,
      Elementary.ends]
  · refine (f22 (F := fun x y => M.stateSum _ x y = if x = y then 1 else 0)).trans
      (forall₄_congr fun a b c d => ?_)
    simp [hX, hY, e₈, stateSum_singleton, rowWeight, pieceWeight_crossPos, pieceWeight_crossNeg,
      Elementary.ends]
  · refine (f33 (F := fun x y => M.stateSum _ x y = M.stateSum _ x y)).trans
      (forall₃_congr fun a b c => forall₃_congr fun d e f => ?_)
    simp [hX, e₃, e₄, stateSum_singleton, rowWeight, pieceWeight_id_singleton, pieceWeight_crossPos,
      Elementary.ends, Finset.sum_ite_irrel]
  · refine (f11 (F := fun x y => M.stateSum _ x y = if x = y then 1 else 0)).trans
      (forall₂_congr fun a b => ?_)
    simp [hD, hC, e₂, stateSum_singleton, rowWeight, pieceWeight_id_singleton, pieceWeight_max,
      pieceWeight_min, Elementary.ends, Finset.sum_ite_irrel]
  · refine (f11 (F := fun x y => M.stateSum _ x y = if x = y then 1 else 0)).trans
      (forall₂_congr fun a b => ?_)
    simp [hD, hC, e₁, stateSum_singleton, rowWeight, pieceWeight_id_singleton, pieceWeight_max,
      pieceWeight_min, Elementary.ends, Finset.sum_ite_irrel]
  · refine (f13 (F := fun x y => M.stateSum _ x y = M.stateSum _ x y)).trans
      (forall₄_congr fun a b c d => ?_)
    simp [hD, hX, hY, e₁, e₂, stateSum_singleton, rowWeight, pieceWeight_id_singleton,
      pieceWeight_max, pieceWeight_crossPos, pieceWeight_crossNeg, Elementary.ends,
      Finset.sum_ite_irrel]
  · refine (f13 (F := fun x y => M.stateSum _ x y = M.stateSum _ x y)).trans
      (forall₄_congr fun a b c d => ?_)
    simp [hD, hX, hY, e₁, e₂, stateSum_singleton, rowWeight, pieceWeight_id_singleton,
      pieceWeight_max, pieceWeight_crossPos, pieceWeight_crossNeg, Elementary.ends,
      Finset.sum_ite_irrel]

end Published2.VertexModel
