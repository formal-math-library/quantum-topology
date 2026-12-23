/-
Bending carries the exchange of two strings on an edge to itself.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.BondGauges

/-!
# The bent exchange of two strings on an edge

Bending each of two junctions on an edge to the dual string on the reversed edge turns the
exchange of the two strings in a sense into the exchange of the dual strings, the roles of first
and second string interchanged and the sense opposite.

## Main definitions

* `FusionTheory.bendJunction`: the bending of a junction, on junctions with any labels.

## Main results

* `FusionTheory.sum_bendJunction_mul_edgeExchange`: the exchange bends to itself.
-/

open Matrix

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

universe u

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

open BondPair

section Lift

variable {ι : Type*} [Fintype ι] {α β γ : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
  [∀ i, Fintype (γ i)] {R C K' : Type*} [DecidableEq R] [DecidableEq C] [DecidableEq K']

/-- Transposed blocks. -/
theorem liftBlocks_transpose (e : (Σ i, α i) → R) (f : (Σ i, β i) → C)
    (K : ∀ i, Matrix (α i) (β i) ℂ) (r : R) (c : C) :
    liftBlocks e f K r c = liftBlocks f e (fun i => (K i)ᵀ) c r := by
  simp only [liftBlocks, transpose_apply, and_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- Conjugate blocks. -/
theorem star_liftBlocks (e : (Σ i, α i) → R) (f : (Σ i, β i) → C)
    (K : ∀ i, Matrix (α i) (β i) ℂ) (r : R) (c : C) :
    star (liftBlocks e f K r c) = liftBlocks f e (fun i => (K i)ᴴ) c r := by
  rw [liftBlocks_transpose]
  simp only [liftBlocks, star_sum, apply_ite star, star_zero, conjTranspose_apply, transpose_apply]

/-- Blocks indexed through an equivalence. -/
theorem liftBlocks_reindex {κ : Type*} [Fintype κ] (g : κ ≃ ι) (e : (Σ i, α i) → R)
    (f : (Σ i, β i) → C) (K : ∀ i, Matrix (α i) (β i) ℂ) (r : R) (c : C) :
    liftBlocks (fun x : Σ k, α (g k) => e ⟨g x.1, x.2⟩) (fun x : Σ k, β (g k) => f ⟨g x.1, x.2⟩)
      (fun k => K (g k)) r c = liftBlocks e f K r c := by
  unfold liftBlocks
  exact g.sum_comp fun i => ∑ a, ∑ b, if e ⟨i, a⟩ = r ∧ f ⟨i, b⟩ = c then K i a b else 0

/-- The product of blocks is the blocks of the products. -/
theorem sum_liftBlocks_mul [Fintype C] {e : (Σ i, α i) → R} {f : (Σ i, β i) → C}
    {g : (Σ i, γ i) → K'} (hf : Function.Injective f) (A : ∀ i, Matrix (α i) (β i) ℂ)
    (A' : ∀ i, Matrix (β i) (γ i) ℂ) (r : R) (d : K') :
    ∑ c, liftBlocks e f A r c * liftBlocks f g A' c d =
      liftBlocks e g (fun i => A i * A' i) r d := by
  classical
  have key : ∀ i (x : β i), liftBlocks f g A' (f ⟨i, x⟩) d =
      ∑ z, if g ⟨i, z⟩ = d then A' i x z else 0 := by
    intro i x
    simp only [liftBlocks, hf.eq_iff, ite_and]
    rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), Finset.sum_eq_single x
      (fun y _ hy => ?_) (by simp)]
    · simp
    · exact Finset.sum_eq_zero fun z _ => if_neg fun h => hy (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    · exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ =>
        if_neg fun h => hj (congrArg Sigma.fst h)
  calc ∑ c, liftBlocks e f A r c * liftBlocks f g A' c d
      = ∑ i, ∑ a, ∑ x, (if e ⟨i, a⟩ = r then A i a x else 0) *
          liftBlocks f g A' (f ⟨i, x⟩) d := by
        simp only [liftBlocks.eq_def (e := e), Finset.sum_mul, ite_and, ite_mul, zero_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with h <;> simp
    _ = liftBlocks e g (fun i => A i * A' i) r d := by
        simp only [key]
        simp only [liftBlocks, ite_and, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs <;> simp

end Lift

variable {s s' t t' x x' y y' : M}

/-- The bending of a junction to the dual string on the reversed edge, zero off the labels. -/
noncomputable def bendJunction (q : T.V s' s T.one) :
    Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ :=
  liftBlocks (fun i : Σ p : M × M, T.V s p.1 p.2 => ⟨s, i.1.1, i.1.2, i.2⟩)
    (fun i : Σ p : M × M, T.V s' p.2 p.1 => ⟨s', i.1.2, i.1.1, i.2⟩)
    fun p => T.junctionLeft q p.1 p.2

/-- An entry of the bending of a junction between matching labels is that of `junctionLeft`. -/
theorem bendJunction_apply (q : T.V s' s T.one) {D U : M} (v : T.V s D U) (v' : T.V s' U D) :
    bendJunction q ⟨s, D, U, v⟩ ⟨s', U, D, v'⟩ = T.junctionLeft q D U v v' := by
  refine liftBlocks_apply
    (e := fun i : Σ p : M × M, T.V s p.1 p.2 => (⟨s, i.1.1, i.1.2, i.2⟩ : Σ a b c, T.V a b c))
    (f := fun i : Σ p : M × M, T.V s' p.2 p.1 => (⟨s', i.1.2, i.1.1, i.2⟩ : Σ a b c, T.V a b c))
    (K := fun p : M × M => T.junctionLeft q p.1 p.2)
    (fun a a' h => ?_) (fun a a' h => ?_) (D, U) v v'
  · obtain ⟨⟨D, U⟩, v⟩ := a
    obtain ⟨⟨D', U'⟩, v'⟩ := a'
    cases h
    rfl
  · obtain ⟨⟨D, U⟩, v⟩ := a
    obtain ⟨⟨D', U'⟩, v'⟩ := a'
    cases h
    rfl

/-- The junctions that bending joins. -/
theorem exists_of_bendJunction_ne_zero {q : T.V s' s T.one} {j r : Σ a b c, T.V a b c}
    (h : bendJunction q j r ≠ 0) : ∃ (D U : M) (v : T.V s D U) (v' : T.V s' U D),
      j = ⟨s, D, U, v⟩ ∧ r = ⟨s', U, D, v'⟩ := by
  obtain ⟨⟨D, U⟩, v, v', h₁, h₂⟩ := exists_of_liftBlocks_ne_zero h
  exact ⟨D, U, v, v', h₁.symm, h₂.symm⟩

/-- A bent pair on an edge as two junctions, indexed by the labels of the edge. -/
def bentPairJunctions {x y : M} :
    (Σ p : M × M, Pairs T x y p.2 p.1) → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) :=
  fun i => pairJunctions ⟨(i.1.2, i.1.1), i.2⟩

/-- A bent pair is determined by its two junctions. -/
theorem bentPairJunctions_injective {x y : M} :
    Function.Injective (bentPairJunctions (T := T) (x := x) (y := y)) := by
  rintro ⟨⟨D, U⟩, X, j, k⟩ ⟨⟨D', U'⟩, X', j', k'⟩ h
  cases h
  rfl

/-- Bending both junctions of a pair is the bending of pairs where either pair has its labels. -/
theorem bendJunction_mul_eq (qx : T.V x' x T.one) (qy : T.V y' y T.one)
    (w z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
    (h : (∃ i, pairJunctions (x := x) (y := y) i = w) ∨
      ∃ i, bentPairJunctions (x := y') (y := x') i = z) :
    bendJunction qx w.1 z.2 * bendJunction qy w.2 z.1 =
      liftBlocks pairJunctions bentPairJunctions
        (fun p : M × M => pairBend qy qx p.1 p.2) w z := by
  have both : ∀ (p : M × M) (l : Pairs T x y p.1 p.2) (l' : Pairs T y' x' p.2 p.1),
      bendJunction qx (pairJunctions ⟨p, l⟩).1 (bentPairJunctions ⟨p, l'⟩).2 *
          bendJunction qy (pairJunctions ⟨p, l⟩).2 (bentPairJunctions ⟨p, l'⟩).1 =
        liftBlocks pairJunctions bentPairJunctions
          (fun p : M × M => pairBend qy qx p.1 p.2) (pairJunctions ⟨p, l⟩)
          (bentPairJunctions ⟨p, l'⟩) := by
    rintro ⟨D, U⟩ ⟨X, j, k⟩ ⟨X', k', j'⟩
    rw [liftBlocks_apply pairJunctions_injective bentPairJunctions_injective]
    by_cases hX : X = X'
    · subst hX
      simp only [pairBend, blockDiagonal'_apply_eq, of_apply]
      exact congrArg₂ (· * ·) (bendJunction_apply qx j j') (bendJunction_apply qy k k')
    · rw [pairBend, blockDiagonal'_apply_ne _ _ _ hX]
      refine mul_eq_zero_of_left (by_contra fun hne => ?_) _
      obtain ⟨D₁, U₁, v, v', h₁, h₂⟩ := exists_of_bendJunction_ne_zero hne
      cases h₁
      cases h₂
      exact hX rfl
  by_cases hne : bendJunction qx w.1 z.2 * bendJunction qy w.2 z.1 = 0
  · rw [hne]
    by_contra hL
    obtain ⟨p, l, l', rfl, rfl⟩ := exists_of_liftBlocks_ne_zero (Ne.symm hL)
    exact hL (hne.symm.trans (both p l l'))
  · obtain ⟨w₁, w₂⟩ := w
    obtain ⟨z₁, z₂⟩ := z
    obtain ⟨A, U, v, v', rfl, rfl⟩ := exists_of_bendJunction_ne_zero (left_ne_zero_of_mul hne)
    obtain ⟨D, X, k, k', rfl, rfl⟩ := exists_of_bendJunction_ne_zero (right_ne_zero_of_mul hne)
    obtain rfl : A = X := by
      rcases h with ⟨⟨⟨D', U'⟩, X', a, a'⟩, e⟩ | ⟨⟨⟨D', U'⟩, X', a, a'⟩, e⟩ <;>
        simp only [bentPairJunctions, pairJunctions, Prod.mk.injEq] at e <;>
        obtain ⟨e₁, e₂⟩ := e <;> cases e₁ <;> cases e₂ <;> rfl
    exact both (D, U) ⟨A, v, k⟩ ⟨A, k', v'⟩

variable (B : T.Braiding)

/-- The transposed exchange gauge, bent, is that of the dual strings. -/
theorem exchangeGauge_transpose_mul_pairBend (σ : Bool) (qx : T.V x' x T.one)
    (qy : T.V y' y T.one) (D U : M) :
    (exchangeGauge B σ x y D U)ᵀ * pairBend qy qx D U =
      pairBend qx qy D U * exchangeGauge B σ x' y' U D := by
  have h := exchangeGauge_map_star_mul_pairBend B qx qy (!σ) D U
  rw [← conjTranspose_exchangeGauge B σ x y, Bool.not_not] at h
  refine Eq.trans ?_ h
  congr 1
  ext
  simp

/-- The exchange with the first of the two pairs outer, bent. -/
theorem sum_exchange_mul_bend (σ : Bool) (qx : T.V x' x T.one) (qy : T.V y' y T.one)
    (w z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    ∑ v, liftBlocks pairJunctions pairJunctions (fun p => exchangeGauge B σ x y p.1 p.2) v w *
        (bendJunction qx v.1 z.2 * bendJunction qy v.2 z.1) =
      ∑ u, bendJunction qy w.1 u.2 * bendJunction qx w.2 u.1 *
        star (liftBlocks pairJunctions pairJunctions
          (fun p => exchangeGauge B (!σ) y' x' p.1 p.2) z u) := by
  have hG : ∀ u, star (liftBlocks pairJunctions pairJunctions
      (fun p => exchangeGauge B (!σ) y' x' p.1 p.2) z u) =
      liftBlocks bentPairJunctions bentPairJunctions
        (fun p : M × M => exchangeGauge B σ x' y' p.2 p.1) u z := by
    intro u
    rw [star_liftBlocks, ← liftBlocks_reindex (Equiv.prodComm M M)]
    simp only [conjTranspose_exchangeGauge, Bool.not_not]
    rfl
  calc ∑ v, _ = ∑ v, liftBlocks pairJunctions pairJunctions
        (fun p => (exchangeGauge B σ x y p.1 p.2)ᵀ) w v *
          liftBlocks pairJunctions bentPairJunctions
            (fun p : M × M => pairBend qy qx p.1 p.2) v z := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← liftBlocks_transpose]
        by_cases h0 : liftBlocks pairJunctions pairJunctions
            (fun p => exchangeGauge B σ x y p.1 p.2) v w = 0
        · simp [h0]
        · obtain ⟨i, a, -, rfl, -⟩ := exists_of_liftBlocks_ne_zero h0
          rw [bendJunction_mul_eq qx qy _ z (.inl ⟨⟨i, a⟩, rfl⟩)]
    _ = ∑ u, liftBlocks pairJunctions bentPairJunctions
          (fun p : M × M => pairBend qx qy p.1 p.2) w u *
        liftBlocks bentPairJunctions bentPairJunctions
          (fun p : M × M => exchangeGauge B σ x' y' p.2 p.1) u z := by
        rw [sum_liftBlocks_mul pairJunctions_injective,
          sum_liftBlocks_mul bentPairJunctions_injective]
        simp only [exchangeGauge_transpose_mul_pairBend]
    _ = _ := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hG]
        by_cases h0 : liftBlocks bentPairJunctions bentPairJunctions
            (fun p : M × M => exchangeGauge B σ x' y' p.2 p.1) u z = 0
        · simp [h0]
        · obtain ⟨i, a, -, rfl, -⟩ := exists_of_liftBlocks_ne_zero h0
          rw [bendJunction_mul_eq qy qx w _ (.inr ⟨⟨i, a⟩, rfl⟩)]

/-- Swapping blocks. -/
theorem liftBlocks_swap {ι : Type*} [Fintype ι] {α β : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, Fintype (β i)] {J : Type*} [DecidableEq J] (e : (Σ i, α i) → J × J)
    (f : (Σ i, β i) → J × J) (K : ∀ i, Matrix (α i) (β i) ℂ) (v w : J × J) :
    liftBlocks (Prod.swap ∘ e) (Prod.swap ∘ f) K v w = liftBlocks e f K v.swap w.swap := by
  simp only [liftBlocks, Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun c _ => if_congr (Iff.and ?_ ?_) rfl rfl <;>
    exact ⟨fun h => by rw [← h, Prod.swap_swap], fun h => by rw [h, Prod.swap_swap]⟩

/-- **The exchange on an edge bends to itself**: the roles of the strings interchanged and the
sense opposite. -/
theorem sum_bendJunction_mul_edgeExchange (σ o : Bool) (qs : T.V s' s T.one)
    (qt : T.V t' t T.one) (j' k' r₁ q₁ : Σ a b c, T.V a b c) :
    ∑ r, ∑ q, bendJunction qs j' r * bendJunction qt k' q *
        star (edgeExchange B (!σ) o t' s' (r₁, q₁) (q, r)) =
      ∑ j, ∑ k, edgeExchange B σ o s t (k, j) (j', k') *
        (bendJunction qs j r₁ * bendJunction qt k q₁) := by
  cases o
  · simp only [edgeExchange, liftBlocks_swap, Prod.swap_prod_mk]
    have h := sum_exchange_mul_bend B σ qs qt (k', j') (q₁, r₁)
    simp only [Fintype.sum_prod_type] at h
    refine Eq.trans (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_) h.symm
    rw [mul_comm (bendJunction qs j' r)]
  · simp only [edgeExchange]
    have h := sum_exchange_mul_bend B σ qt qs (j', k') (r₁, q₁)
    simp only [Fintype.sum_prod_type] at h
    rw [Finset.sum_comm]
    refine Eq.trans h.symm ?_
    rw [Finset.sum_comm]
    simp only [mul_comm (bendJunction qt _ _)]

end FusionTheory
