/-
Operators of vertex models: products, vertical strands, and local moves inside a diagram.
-/
import Canon.Lemmas.Links2.VertexModel.StateSum

/-!
# Local moves and the operators of a vertex model

* `Published2.VertexModel.operator_append`: the operator of a product of diagrams.
* `Published2.VertexModel.whisker`: a diagram with vertical strands on both sides.
* `Published2.VertexModel.operator_replace`: two diagrams with the same operator can replace each
  other anywhere inside a diagram.
-/

namespace Published2.VertexModel

universe u v

open Diagram

variable {S : Type u} {k : Type v} [CommSemiring k]

/-- A sum over the words of a length to which only the word `x` contributes. -/
theorem sum_ofFn_eq_single [Fintype S] {p : ℕ} {x : List S} (hx : x.length = p) (F : List S → k)
    (h : ∀ z, z ≠ x → F z = 0) : ∑ z : Fin p → S, F (List.ofFn z) = F x := by
  subst hx
  rw [Finset.sum_eq_single x.get]
  · rw [List.ofFn_get]
  · exact fun z _ hz => h _ fun h' => hz (List.ofFn_injective (h'.trans (List.ofFn_get x).symm))
  · exact fun h' => absurd (Finset.mem_univ _) h'

/-- A word of length `l + t + r` is made of three words of lengths `l`, `t` and `r`. -/
theorem exists_append_of_length {x : List S} {l t r : ℕ} (h : x.length = l + t + r) :
    ∃ x₁ x₂ x₃ : List S, x = x₁ ++ (x₂ ++ x₃) ∧ x₁.length = l ∧ x₂.length = t ∧ x₃.length = r :=
  ⟨x.take l, (x.drop l).take t, (x.drop l).drop t, by simp, by simp; omega, by simp; omega,
    by simp; omega⟩

/-- The diagram `w` with `l` vertical strands on its left and `r` on its right. -/
def whisker (l r : ℕ) (w : List (List Elementary)) : List (List Elementary) :=
  w.map fun s => List.replicate l .id ++ (s ++ List.replicate r .id)

/-- Adding vertical strands on both sides is putting diagrams of vertical strands side by side with
the given one. -/
theorem whisker_eq (l r : ℕ) (w : List (List Elementary)) :
    whisker l r w = List.zipWith (· ++ ·) (List.replicate w.length (List.replicate l .id))
      (List.zipWith (· ++ ·) w (List.replicate w.length (List.replicate r .id))) := by
  induction w with
  | nil => rfl
  | cons s w ih => exact congrArg (_ :: ·) ih

/-- The number of ends of a row of `n` vertical strands. -/
theorem simpleEnds_replicate_id (n : ℕ) (b : Bool) :
    simpleEnds (List.replicate n .id) b = n := by
  simp [simpleEnds, Elementary.ends]

/-- Rows of `n` vertical strands are a diagram. -/
theorem isSliced_replicate_id (m n : ℕ) :
    IsSliced (List.replicate m (List.replicate n .id)) n n := by
  induction m with
  | zero => rfl
  | succ m ih => exact ⟨simpleEnds_replicate_id n true, by rwa [simpleEnds_replicate_id]⟩

/-- A diagram with vertical strands on both sides is a diagram. -/
theorem isSliced_whisker (l r : ℕ) {w : List (List Elementary)} {b t : ℕ} (h : IsSliced w b t) :
    IsSliced (whisker l r w) (l + b + r) (l + t + r) := by
  induction w generalizing t with
  | nil => exact congrArg (fun n => l + n + r) h
  | cons s w ih =>
    have e : ∀ c, simpleEnds (List.replicate l .id ++ (s ++ List.replicate r .id)) c =
        l + simpleEnds s c + r := fun c => by
      simp [simpleEnds, Elementary.ends, add_assoc]
    refine ⟨(e true).trans (congrArg (fun n => l + n + r) h.1), ?_⟩
    rw [e false]
    exact ih h.2

variable [DecidableEq S] (M : VertexModel S k)

/-- The weight of a row of `n` vertical strands. -/
theorem rowWeight_replicate_id (n : ℕ) (x y : List S) :
    M.rowWeight (List.replicate n .id) x y = if x = y ∧ x.length = n then 1 else 0 := by
  induction n generalizing x y with
  | zero => cases x <;> cases y <;> simp [rowWeight]
  | succ n ih =>
    rw [List.replicate_succ, rowWeight, ih]
    rcases x with _ | ⟨a, x⟩ <;> rcases y with _ | ⟨c, y⟩ <;>
      simp [Elementary.ends, pieceWeight_id, ite_and]
    split_ifs <;> rfl

variable [Fintype S]

/-- A product of two diagrams is a diagram. -/
theorem isSliced_append {w w' : List (List Elementary)} {b n t : ℕ} (h : IsSliced w n t)
    (h' : IsSliced w' b n) : IsSliced (w ++ w') b t := by
  induction w generalizing t with
  | nil => exact (show n = t from h) ▸ h'
  | cons s w ih => exact ⟨h.1, ih h.2⟩

/-- The operator of a product of two diagrams, the first on top of the second, is the product of
their operators. -/
theorem operator_append {w w' : List (List Elementary)} {b n t : ℕ} (h : IsSliced w n t)
    (h' : IsSliced w' b n) :
    M.operator (w ++ w') b t (isSliced_append h h') =
      M.operator w n t h * M.operator w' b n h' := by
  ext x y
  simp only [Matrix.mul_apply, operator_apply]
  exact M.stateSum_append w (by rwa [List.length_ofFn])

/-- The state sum of `m` rows of `n` vertical strands. -/
theorem stateSum_replicate_id (m : ℕ) {n : ℕ} {x : List S} (hx : x.length = n) (y : List S) :
    M.stateSum (List.replicate m (List.replicate n .id)) x y = if x = y then 1 else 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, stateSum, sum_ofFn_eq_single (x := x)
      (hx.trans (simpleEnds_replicate_id n false).symm) fun z =>
        M.rowWeight (List.replicate n .id) x z *
          M.stateSum (List.replicate m (List.replicate n .id)) z y]
    · simp only [rowWeight_replicate_id, hx, and_self, if_true, one_mul, ih]
    · intro z hz
      rw [rowWeight_replicate_id, if_neg fun h => hz h.1.symm, zero_mul]

/-- The state sum of a diagram with `l` vertical strands on its left and `r` on its right. -/
theorem stateSum_whisker {l r : ℕ} {w : List (List Elementary)} {x x' x'' y y' y'' : List S}
    (hx : x.length = l) (hy : y.length = l) (hx'' : x''.length = r)
    (h : IsSliced w y'.length x'.length) :
    M.stateSum (whisker l r w) (x ++ (x' ++ x'')) (y ++ (y' ++ y'')) =
      (if x = y then 1 else 0) * (M.stateSum w x' y' * if x'' = y'' then 1 else 0) := by
  rw [whisker_eq, stateSum_zipWith, stateSum_zipWith, stateSum_replicate_id _ _ hx,
    stateSum_replicate_id _ _ hx'']
  · simp
  · exact h
  · simp
  · rw [hx, hy]
    exact isSliced_replicate_id _ _

/-- Two diagrams with the same operator also have the same operator when the same vertical strands
are added on both sides. -/
theorem operator_whisker_congr (l r : ℕ) {w w' : List (List Elementary)} {b t : ℕ}
    {hw : IsSliced w b t} {hw' : IsSliced w' b t}
    (h : M.operator w b t hw = M.operator w' b t hw') :
    M.operator (whisker l r w) (l + b + r) (l + t + r) (isSliced_whisker l r hw) =
      M.operator (whisker l r w') (l + b + r) (l + t + r) (isSliced_whisker l r hw') := by
  ext x y
  obtain ⟨x₁, x₂, x₃, hx, h₁, h₂, h₃⟩ := exists_append_of_length (List.length_ofFn (f := x))
  obtain ⟨y₁, y₂, y₃, hy, h₁', h₂', h₃'⟩ := exists_append_of_length (List.length_ofFn (f := y))
  subst h₂ h₂'
  have e := congrFun (congrFun h x₂.get) y₂.get
  rw [operator_apply, operator_apply, List.ofFn_get, List.ofFn_get] at e
  rw [operator_apply, operator_apply, hx, hy, M.stateSum_whisker h₁ h₁' h₃ hw,
    M.stateSum_whisker h₁ h₁' h₃ hw', e]

/-- **Local moves.** A part `w` of a diagram, with `l` vertical strands on its left and `r` on its
right, can be replaced by a diagram `w'` with the same operator. -/
theorem operator_replace {l r : ℕ} {w w' : List (List Elementary)} {b t : ℕ} {hw : IsSliced w b t}
    {hw' : IsSliced w' b t} (h : M.operator w b t hw = M.operator w' b t hw')
    {u v : List (List Elementary)} {b' t' : ℕ} (hu : IsSliced u (l + t + r) t')
    (hv : IsSliced v b' (l + b + r)) :
    M.operator (u ++ (whisker l r w ++ v)) b' t'
        (isSliced_append hu (isSliced_append (isSliced_whisker l r hw) hv)) =
      M.operator (u ++ (whisker l r w' ++ v)) b' t'
        (isSliced_append hu (isSliced_append (isSliced_whisker l r hw') hv)) := by
  rw [M.operator_append hu (isSliced_append (isSliced_whisker l r hw) hv),
    M.operator_append hu (isSliced_append (isSliced_whisker l r hw') hv),
    M.operator_append (isSliced_whisker l r hw) hv, M.operator_append (isSliced_whisker l r hw') hv,
    M.operator_whisker_congr l r h]

end Published2.VertexModel
