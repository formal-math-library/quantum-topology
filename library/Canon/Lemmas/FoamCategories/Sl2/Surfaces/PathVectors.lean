/-
Combinations of coloured ladders from functions on families of heights.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Levels
import Canon.Lemmas.LinkPoly.FoamEvaluation.SpecialVectors

/-!
# Combinations of coloured ladders

A function on the families of two heights of a web that shows a ladder, such as a colour vector,
gives a combination of coloured ladders for every choice of the heights outside the ladder.  A
matrix that changes the heights between two rows acts on it like an operator on the colourings of
these rows.

* `FoamCat.Sl2.rowPath_context`: the path of a ladder from that of some of its rows.
* `FoamCat.Sl2.pathVector`: the combination of coloured ladders.
* `FoamCat.Sl2.IsLocalStep.pathVector_eq`: a step between two rows.
-/

open GlFoam GlFoam.Brick PresentedBicategory
open Finsupp (single)
open MvPolynomial (X)
open scoped Matrix

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ} {K : Type*} [Field K]

section Rows

variable {a b : Fin 2 → ℤ × ℤ →₀ ℤ}

/-- A path has one colouring more than the ladder has rungs. -/
theorem length_rowPath (b : Fin 2 → ℤ × ℤ →₀ ℤ) (w : Rows m) (j : ℤ) :
    (rowPath b w j).length = w.reduceOption.length + 1 := by
  induction w generalizing j with
  | nil => rfl
  | cons r w ih => cases r <;> simp [rowPath, ih]

/-- The path of a ladder over another one: the last colouring of the upper one is the first of the
lower one. -/
theorem rowPath_append (b : Fin 2 → ℤ × ℤ →₀ ℤ) (w v : Rows m) (j : ℤ) :
    rowPath b (w ++ v) j = (rowPath b w j).dropLast ++ rowPath b v (j + w.length) := by
  induction w generalizing j with
  | nil => simp [rowPath]
  | cons r w ih =>
    have h : rowPath b w (j + 1) ≠ [] := fun h => by
      simpa [h] using length_rowPath b w (j + 1)
    cases r with
    | none =>
      simp only [List.cons_append, rowPath, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [add_assoc, add_comm (1 : ℤ)]
    | some r =>
      simp only [List.cons_append, rowPath, ih, List.length_cons, Nat.cast_add, Nat.cast_one,
        List.dropLast_cons_of_ne_nil h]
      rw [add_assoc, add_comm (1 : ℤ)]

/-- The factor of a ladder over another one. -/
theorem rowGauge_append (δ : K) (b : Fin 2 → ℤ × ℤ →₀ ℤ) (w v : Rows m) (j : ℤ) :
    rowGauge δ b (w ++ v) j = rowGauge δ b w j * rowGauge δ b v (j + w.length) := by
  induction w generalizing j with
  | nil => simp [rowGauge]
  | cons r w ih =>
    cases r <;>
    · simp only [List.cons_append, rowGauge, ih, List.length_cons, Nat.cast_add, Nat.cast_one,
        mul_assoc]
      rw [add_assoc, add_comm (1 : ℤ)]

/-- The colouring of a level depends on the heights there. -/
theorem levelColouring_congr {j : ℤ} (h : ∀ x i, a x (i, j) = b x (i, j)) :
    levelColouring m a j = levelColouring m b j := by
  funext p s
  simp only [levelColouring, h]

/-- The path and the factor of a ladder depend on the heights at its levels. -/
theorem row_congr (δ : K) {w : Rows m} {j : ℤ}
    (h : ∀ x i k, j ≤ k → k ≤ j + w.length → a x (i, k) = b x (i, k)) :
    rowPath a w j = rowPath b w j ∧ rowGauge δ a w j = rowGauge δ b w j := by
  induction w generalizing j with
  | nil =>
    exact ⟨by rw [rowPath, rowPath, levelColouring_congr fun x i => h x i j le_rfl (by simp)], rfl⟩
  | cons r w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
    obtain ⟨h₁, h₂⟩ := ih (j := j + 1) fun x i k hj hk => h x i k (by omega) (by omega)
    cases r with
    | none => exact ⟨h₁, h₂⟩
    | some r =>
      refine ⟨?_, ?_⟩
      · rw [rowPath, rowPath, h₁, levelColouring_congr fun x i => h x i j le_rfl (by omega)]
      · rw [rowGauge, rowGauge, h₂]
        congr 1
        have h₃ := fun x i => h x i (j + 1) (by omega) (by omega)
        cases r <;> simp only [rungGauge, levelColouring_congr h₃, h₃]

end Rows

variable {ℓ : Labels m} {w w' : Rows m} {H H' H'' : ℤ × ℤ →₀ ℤ}

/-- The first colouring of the lower rows of a ladder is that of their first level. -/
theorem rowPath_eq_cons (hH : Shows ℓ (w ++ w') H) (b : HeightFamily H 2) :
    rowPath b.1 w' w.length = levelColouring m b.1 w.length :: (rowPath b.1 w' w.length).tail := by
  induction w' generalizing w with
  | nil => rfl
  | cons r w' ih =>
    cases r with
    | some r => rfl
    | none =>
      have h := ih (w := w ++ [none]) (by simpa using hH)
      simp only [List.length_append, List.length_cons, List.length_nil, zero_add, Nat.cast_add,
        Nat.cast_one] at h
      rw [rowPath, levelColouring_row_none b.2 hH]
      exact h

/-- The colouring of each level of a ladder is determined by the path. -/
theorem levelColouring_eq_of_rowPath_eq (hH : Shows ℓ w H) (hH' : Shows ℓ w H')
    {a : HeightFamily H 2} {b : HeightFamily H' 2} (h : rowPath a.1 w 0 = rowPath b.1 w 0) {j : ℕ}
    (hj : j ≤ w.length) : levelColouring m a.1 j = levelColouring m b.1 j := by
  have hw : w.take j ++ w.drop j = w := List.take_append_drop j w
  have hl : (w.take j).length = j := by simp [hj]
  have ha := rowPath_eq_cons (w := w.take j) (w' := w.drop j) (by rwa [hw]) a
  have hb := rowPath_eq_cons (w := w.take j) (w' := w.drop j) (by rwa [hw]) b
  rw [← hw, rowPath_append, rowPath_append, zero_add] at h
  have h' := (List.append_inj h (by simp [length_rowPath])).2
  rw [ha, hb, List.cons.injEq, hl] at h'
  exact h'.1

/-- The path of a ladder from that of some of its rows. -/
theorem rowPath_context {p : Rows m} (hH : Shows ℓ (w ++ p ++ w') H) (b : HeightFamily H 2) :
    rowPath b.1 (w ++ p ++ w') 0 = (rowPath b.1 w 0).dropLast ++ rowPath b.1 p w.length ++
      (rowPath b.1 w' (w.length + p.length)).tail := by
  have h := rowPath_eq_cons hH b
  rw [List.length_append, Nat.cast_add] at h
  have hp : rowPath b.1 p w.length = (rowPath b.1 p w.length).dropLast ++
      [levelColouring m b.1 (w.length + p.length)] := by
    have := rowPath_append b.1 p [] w.length
    rwa [List.append_nil] at this
  rw [List.append_assoc, rowPath_append, rowPath_append, zero_add, h, List.append_assoc]
  conv_rhs => rw [hp]
  simp

/-- The families of two heights that are `o` outside a ladder with `L` rows. -/
def IsOutside (m L : ℕ) (o b : Fin 2 → ℤ × ℤ →₀ ℤ) : Prop :=
  ∀ x (i j : ℤ), ¬ (0 < i ∧ i < m ∧ 0 < j ∧ j < L) → b x (i, j) = o x (i, j)

open Classical in
/-- The combination of coloured ladders given by a function on the families of two heights of a web
that shows the rows `w`, for the families that are `o` outside the ladder. -/
def pathVector (φ : MvPolynomial (Fin 2) ℤ →+* K) (u : HeightFamily H 2 → RatFunInt 2) (w : Rows m)
    (o : Fin 2 → ℤ × ℤ →₀ ℤ) : List (Colouring m) →₀ K :=
  ∑ b : HeightFamily H 2, if IsOutside m w.length o b.1 then
    single (rowPath b.1 w 0) (specialValue φ (u b) * rowGauge (φ (X 0) - φ (X 1)) b.1 w 0) else 0

/-- **A step between two rows of a ladder** acts on the coloured ladders like its operator on the
colourings of these rows. -/
theorem IsLocalStep.pathVector_eq {φ : MvPolynomial (Fin 2) ℤ →+* K} {p q : Rows m}
    {f : List (Colouring m) → (List (Colouring m) →₀ K)}
    {W : Matrix (HeightFamily H 2) (HeightFamily H' 2) (RatFunInt 2)}
    (h : IsLocalStep φ w p q f W) (hp : p.length = 2) (hq : q.length = 2)
    (hH : Shows ℓ (w ++ p ++ w') H) (hH' : Shows ℓ (w ++ q ++ w') H')
    {u : HeightFamily H 2 → RatFunInt 2} (hu : ∀ b, u b ∈ specialisable φ)
    {T : (List (Colouring m) →₀ K) →ₗ[K] (List (Colouring m) →₀ K)}
    (hT : ∀ pre t post, pre.length = w.reduceOption.length → post.length = w'.reduceOption.length →
      T (single (pre ++ t ++ post) 1) = embed K pre post (f t)) (o : Fin 2 → ℤ × ℤ →₀ ℤ) :
    pathVector φ (u ᵥ* W) (w ++ q ++ w') o = T (pathVector φ u (w ++ p ++ w') o) := by
  classical
  set δ := φ (X 0) - φ (X 1)
  have hlen : (w ++ q ++ w').length = (w ++ p ++ w').length := by simp [hp, hq]
  have hpre : ∀ b : HeightFamily H 2, (rowPath b.1 w 0).dropLast.length = w.reduceOption.length :=
    fun b => by simp [length_rowPath]
  have hpost : ∀ b : HeightFamily H 2, (rowPath b.1 w' (w.length + p.length)).tail.length =
      w'.reduceOption.length := fun b => by simp [length_rowPath]
  have h0 : specialValue φ (0 : RatFunInt 2) = 0 := by simpa using specialValue_algebraMap φ 0
  -- the families above that are reached from one below
  have term : ∀ (b : HeightFamily H 2) (a : HeightFamily H' 2),
      (if IsOutside m (w ++ q ++ w').length o a.1 then single (rowPath a.1 (w ++ q ++ w') 0)
        (specialValue φ (W b a) * rowGauge δ a.1 (w ++ q ++ w') 0) else 0) =
      if IsOutside m (w ++ p ++ w').length o b.1 then
        (rowGauge δ b.1 w 0 * rowGauge δ b.1 w' (w.length + p.length)) •
          embed K (rowPath b.1 w 0).dropLast (rowPath b.1 w' (w.length + p.length)).tail
            (single (rowPath a.1 q w.length)
              (specialValue φ (W b a) * rowGauge δ a.1 q w.length)) else 0 := fun b a => by
    by_cases hW : W b a = 0
    · simp [hW, h0]
    have hoff := h.eq_off b a hW
    have hout : IsOutside m (w ++ q ++ w').length o a.1 ↔
        IsOutside m (w ++ p ++ w').length o b.1 := by
      rw [hlen]
      refine forall₄_congr fun x i j hij => ?_
      rw [hoff x i j fun h' => hij ⟨h'.1, h'.2.1, by omega, by simp; omega⟩]
    have hagree : ∀ x (i j : ℤ), j ≠ w.length + 1 → a.1 x (i, j) = b.1 x (i, j) :=
      fun x i j hj => hoff x i j fun h' => hj h'.2.2
    obtain ⟨h₁, h₂⟩ := row_congr δ (w := w) (j := 0) fun x i k _ hk => hagree x i k (by omega)
    obtain ⟨h₃, h₄⟩ := row_congr δ (w := w') (j := w.length + p.length)
      fun x i k hk _ => hagree x i k (by omega)
    refine if_congr hout ?_ rfl
    rw [rowPath_context hH' a, rowGauge_append, rowGauge_append, List.length_append, embed_single,
      Finsupp.smul_single', hq.trans hp.symm, Nat.cast_add, zero_add, zero_add, h₁, h₂, h₃, h₄]
    congr 1
    ring
  have key : ∀ b : HeightFamily H 2, (∑ a : HeightFamily H' 2,
      if IsOutside m (w ++ q ++ w').length o a.1 then single (rowPath a.1 (w ++ q ++ w') 0)
        (specialValue φ (W b a) * rowGauge δ a.1 (w ++ q ++ w') 0) else 0) =
      if IsOutside m (w ++ p ++ w').length o b.1 then rowGauge δ b.1 (w ++ p ++ w') 0 •
        T (single (rowPath b.1 (w ++ p ++ w') 0) 1) else 0 := fun b => by
    rw [Finset.sum_congr rfl fun a _ => term b a]
    split_ifs with hb
    · rw [← Finset.smul_sum, ← map_sum, h.sum_eq, map_smul, smul_smul, rowPath_context hH b,
        hT _ _ _ (hpre b) (hpost b), rowGauge_append, rowGauge_append, List.length_append,
        Nat.cast_add, zero_add, zero_add]
      congr 1
      ring
    · exact Finset.sum_const_zero
  have hsum : ∀ a, specialValue φ ((u ᵥ* W) a) =
      ∑ b, specialValue φ (u b) * specialValue φ (W b a) := fun a => by
    rw [Matrix.vecMul, dotProduct, specialValue_sum fun b _ => mul_mem (hu b) (h.special b a)]
    exact Finset.sum_congr rfl fun b _ => specialValue_mul (hu b) (h.special b a)
  calc pathVector φ (u ᵥ* W) (w ++ q ++ w') o
      = ∑ a : HeightFamily H' 2, ∑ b, specialValue φ (u b) •
          if IsOutside m (w ++ q ++ w').length o a.1 then single (rowPath a.1 (w ++ q ++ w') 0)
            (specialValue φ (W b a) * rowGauge δ a.1 (w ++ q ++ w') 0) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs
        · simp only [hsum, Finset.sum_mul, Finsupp.smul_single', Finsupp.single_finsetSum,
            mul_assoc]
          rfl
        · simp
    _ = T (pathVector φ u (w ++ p ++ w') o) := by
        rw [Finset.sum_comm, pathVector, map_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.smul_sum, key b]
        split_ifs
        · rw [smul_smul, ← map_smul, Finsupp.smul_single_one]
        · rw [smul_zero, map_zero]

/-- An operator that multiplies every coloured ladder by a number. -/
theorem map_pathVector {φ : MvPolynomial (Fin 2) ℤ →+* K}
    {T : (List (Colouring m) →₀ K) →ₗ[K] (List (Colouring m) →₀ K)} {r : HeightFamily H 2 → K}
    (hT : ∀ b, T (single (rowPath b.1 w 0) 1) = r b • single (rowPath b.1 w 0) 1)
    {u u' : HeightFamily H 2 → RatFunInt 2} {c : K}
    (hu : ∀ b, r b * specialValue φ (u b) = c * specialValue φ (u' b)) (o : Fin 2 → ℤ × ℤ →₀ ℤ) :
    T (pathVector φ u w o) = c • pathVector φ u' w o := by
  rw [pathVector, pathVector, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [← Finsupp.smul_single_one, map_smul, hT, smul_smul, Finsupp.smul_single',
      Finsupp.smul_single', mul_one, mul_right_comm, mul_comm (specialValue φ (u b)), hu, mul_assoc]
  · rw [map_zero, smul_zero]

end FoamCat.Sl2
