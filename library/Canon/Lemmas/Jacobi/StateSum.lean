import Canon.Jacobi.Diagram
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# State sums of uni-trivalent graphs

For a tensor `f` with three indices in a finite set of colours, the state sum of a graph is the
sum over the colourings of its edges of the product of the values of `f` at the trivalent
vertices. It does not change under renaming of the vertices; it changes sign under AS when `f` is
alternating, and satisfies IHX when `f` satisfies the Jacobi identity. So it descends to
the spaces of diagrams (the weight systems of a Lie algebra with an orthonormal basis). The
alternating tensor on three colours, the structure constants of the cross product, is such a
tensor.
-/

noncomputable section

namespace Jacobi

open Equiv

namespace Diagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
variable {V L V' L' : Type*}

/-- A colouring of the half-edges of a graph is admissible when the two halves of every edge have
the same colour. -/
def IsColoring (D : Diagram V L) (col : HalfEdge V L → ι) : Prop :=
  ∀ x, col (D.pair x) = col x

/-- Whether a colouring is admissible can be decided. -/
instance decidablePredIsColoring [Fintype V] [Fintype L] (D : Diagram V L) :
    DecidablePred (D.IsColoring : (HalfEdge V L → ι) → Prop) := fun col =>
  inferInstanceAs (Decidable (∀ x, col (D.pair x) = col x))

omit [Fintype ι] [DecidableEq ι] in
/-- The admissible colourings of a transported graph are the transported colourings. -/
theorem isColoring_map_iff (D : Diagram V L) (e : HalfEdge V L ≃ HalfEdge V' L')
    (col : HalfEdge V L → ι) : (D.map e).IsColoring (col ∘ e.symm) ↔ D.IsColoring col := by
  constructor
  · intro h x
    have := h (e x)
    simpa using this
  · intro h y
    simpa using h (e.symm y)

variable [Fintype V] [Fintype L] [Fintype V'] [Fintype L'] [DecidableEq V] [DecidableEq L]
  [DecidableEq V'] [DecidableEq L']

/-- The product over the trivalent vertices of the values of a tensor `f` on the colours of the
three half-edges of the vertex, read in their cyclic order. -/
def vertexProd (f : ι → ι → ι → R) (col : HalfEdge V L → ι) : R :=
  ∏ v : V, f (col (Sum.inl (v, 0))) (col (Sum.inl (v, 1))) (col (Sum.inl (v, 2)))

/-- The state sum of a graph for a tensor `f` with three indices and prescribed colours `c` of the
legs: the sum, over the colourings of the half-edges that are constant on every edge and equal to
`c` on the legs, of the product of the values of `f` at the vertices. -/
def stateSum (f : ι → ι → ι → R) (D : Diagram V L) (c : L → ι) : R :=
  ∑ col : HalfEdge V L → ι,
    if D.IsColoring col ∧ ∀ l, col (Sum.inr l) = c l then vertexProd f col else 0

/-- The state sum of a transported graph, as a sum over the colourings of the graph itself. -/
theorem stateSum_map (f : ι → ι → ι → R) (D : Diagram V L) (e : HalfEdge V L ≃ HalfEdge V' L')
    (c' : L' → ι) :
    stateSum f (D.map e) c' =
      ∑ col : HalfEdge V L → ι,
        if D.IsColoring col ∧ ∀ l', col (e.symm (Sum.inr l')) = c' l' then
          ∏ v' : V', f (col (e.symm (Sum.inl (v', 0)))) (col (e.symm (Sum.inl (v', 1))))
            (col (e.symm (Sum.inl (v', 2))))
        else 0 := by
  unfold stateSum
  refine (Fintype.sum_equiv (e.arrowCongr (Equiv.refl ι)) _ _ fun col => ?_).symm
  exact if_congr (and_congr (isColoring_map_iff D e col).symm Iff.rfl) rfl rfl


/-- The state sum does not change under a renaming of the vertices. -/
theorem stateSum_relabel (f : ι → ι → ι → R) (D : Diagram V L) (g : V ≃ V') (c : L → ι) :
    stateSum f (D.relabel g) c = stateSum f D c := by
  rw [relabel, stateSum_map]
  unfold stateSum vertexProd
  refine Finset.sum_congr rfl fun col _ => ?_
  refine if_congr Iff.rfl ?_ rfl
  exact Fintype.prod_equiv g.symm _ _ (fun v' => rfl)

/-- The state sum of a graph in which two half-edges at trivalent vertices have exchanged their
partners: the colourings are those of the graph itself, and the vertices read their colours
through the transposition. -/
theorem stateSum_conj_swap (f : ι → ι → ι → R) (D : Diagram V L) (a b : V × Fin 3) (c : L → ι) :
    stateSum f (D.conj (swap (Sum.inl a) (Sum.inl b))) c =
      ∑ col : HalfEdge V L → ι,
        if D.IsColoring col ∧ ∀ l, col (Sum.inr l) = c l then
          ∏ v : V, f (col (swap (Sum.inl a) (Sum.inl b) (Sum.inl (v, 0))))
            (col (swap (Sum.inl a) (Sum.inl b) (Sum.inl (v, 1))))
            (col (swap (Sum.inl a) (Sum.inl b) (Sum.inl (v, 2))))
        else 0 := by
  rw [conj, stateSum_map]
  refine Finset.sum_congr rfl fun col _ => ?_
  simp only [symm_swap]
  refine if_congr (and_congr Iff.rfl (forall_congr' fun l => ?_)) rfl rfl
  rw [swap_apply_of_ne_of_ne (by simp) (by simp)]

/-- AS for the state sum of a tensor that changes sign when two of its indices are exchanged. -/
theorem stateSum_swap_slots (f : ι → ι → ι → R) (hf12 : ∀ a b c, f b a c = - f a b c)
    (hf23 : ∀ a b c, f a c b = - f a b c) (D : Diagram V L) (v : V) {i j : Fin 3} (hij : i ≠ j)
    (c : L → ι) :
    stateSum f (D.conj (swap (Sum.inl (v, i)) (Sum.inl (v, j)))) c = - stateSum f D c := by
  have hf13 : ∀ a b c, f c b a = - f a b c := fun a b c => by
    rw [hf12 b c a, hf23 b a c, hf12 a b c, neg_neg]
  rw [stateSum_conj_swap]
  unfold stateSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun col _ => ?_
  split_ifs with h
  · unfold vertexProd
    rw [Fintype.prod_eq_mul_prod_compl v,
      Fintype.prod_eq_mul_prod_compl v
        (fun u => f (col (Sum.inl (u, 0))) (col (Sum.inl (u, 1))) (col (Sum.inl (u, 2))))]
    have hrest : ∏ u ∈ ({v} : Finset V)ᶜ,
        f (col (swap (Sum.inl (v, i)) (Sum.inl (v, j)) (Sum.inl (u, 0))))
          (col (swap (Sum.inl (v, i)) (Sum.inl (v, j)) (Sum.inl (u, 1))))
          (col (swap (Sum.inl (v, i)) (Sum.inl (v, j)) (Sum.inl (u, 2)))) =
        ∏ u ∈ ({v} : Finset V)ᶜ,
          f (col (Sum.inl (u, 0))) (col (Sum.inl (u, 1))) (col (Sum.inl (u, 2))) := by
      refine Finset.prod_congr rfl fun u hu => ?_
      have huv : u ≠ v := by simpa using hu
      rw [swap_apply_of_ne_of_ne (by simp [huv]) (by simp [huv]),
        swap_apply_of_ne_of_ne (by simp [huv]) (by simp [huv]),
        swap_apply_of_ne_of_ne (by simp [huv]) (by simp [huv])]
    rw [hrest, ← neg_mul]
    congr 1
    have hs : ∀ k : Fin 3, swap (Sum.inl (v, i) : HalfEdge V L) (Sum.inl (v, j)) (Sum.inl (v, k)) =
        Sum.inl (v, swap i j k) := fun k =>
      Function.Injective.swap_apply (f := fun k : Fin 3 => (Sum.inl (v, k) : HalfEdge V L))
        (fun a b hab => by simpa using hab) i j k
    rw [hs, hs, hs]
    have key : ∀ g : Fin 3 → ι, f (g (swap i j 0)) (g (swap i j 1)) (g (swap i j 2)) =
        - f (g 0) (g 1) (g 2) := by
      intro g
      fin_cases i <;> fin_cases j <;> simp [swap_apply_def] at hij ⊢ <;>
        first | exact hf12 _ _ _ | exact hf23 _ _ _ | exact hf13 _ _ _
    exact key fun k => col (Sum.inl (v, k))
  · simp


/-- In a sum over colourings with prescribed colours at two positions, of a function that does
not read these positions, the prescribed colours can be changed. -/
theorem sum_ite_two_eq {α : Type*} [Fintype α] [DecidableEq α] {p q : α} (hpq : p ≠ q)
    (G : (α → ι) → R)
    (hG : ∀ col col' : α → ι, (∀ x, x ≠ p → x ≠ q → col x = col' x) → G col = G col')
    (e e' e₀ e₀' : ι) :
    ∑ col : α → ι, (if col p = e ∧ col q = e' then G col else 0) =
      ∑ col : α → ι, if col p = e₀ ∧ col q = e₀' then G col else 0 := by
  let τ : (α → ι) → (α → ι) := fun col x =>
    if x = p then swap e e₀ (col x) else if x = q then swap e' e₀' (col x) else col x
  have hτ : Function.Involutive τ := by
    intro col
    funext x
    by_cases hx : x = p
    · simp [τ, hx]
    · by_cases hx' : x = q
      · subst hx'
        simp [τ, hx]
      · simp [τ, hx, hx']
  refine Fintype.sum_equiv hτ.toPerm _ _ fun col => ?_
  have h1 : τ col p = e₀ ↔ col p = e := by
    simp only [τ, if_true]
    rw [← Equiv.eq_symm_apply, symm_swap, swap_apply_right, eq_comm]
  have h2 : τ col q = e₀' ↔ col q = e' := by
    simp only [τ, if_neg hpq.symm, if_true]
    rw [← Equiv.eq_symm_apply, symm_swap, swap_apply_right, eq_comm]
  have h3 : G (τ col) = G col := hG _ _ fun x hx hx' => by simp [τ, hx, hx']
  rw [Function.Involutive.coe_toPerm, h3]
  exact if_congr (and_congr h1 h2).symm rfl rfl

/-- IHX for the state sum of a tensor that satisfies the Jacobi identity. -/
theorem stateSum_ihx (f : ι → ι → ι → R)
    (hJ : ∀ a b c d, ∑ e, f e a b * f e c d = ∑ e, f e a c * f e b d + ∑ e, f e a d * f e c b)
    (D : Diagram V L) {v w : V} (hvw : v ≠ w) (h : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (c : L → ι) :
    stateSum f D c =
      stateSum f (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) c +
        stateSum f (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) c := by
  have hpq : (Sum.inl (v, 0) : HalfEdge V L) ≠ Sum.inl (w, 0) := by simp [hvw]
  have h' : D.pair (Sum.inl (w, 0)) = Sum.inl (v, 0) := by rw [← h, D.pair_pair]
  -- the product over the vertices other than `v` and `w`
  let rest : (HalfEdge V L → ι) → R := fun col =>
    ∏ u ∈ (Finset.univ.erase v).erase w,
      f (col (Sum.inl (u, 0))) (col (Sum.inl (u, 1))) (col (Sum.inl (u, 2)))
  have split : ∀ F : V → R, ∏ u, F u = F v * F w * ∏ u ∈ (Finset.univ.erase v).erase w, F u := by
    intro F
    rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ v),
      ← Finset.mul_prod_erase (Finset.univ.erase v) F
        (Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩), mul_assoc]
  -- the Jacobi combination at the two vertices
  let J : ι → ι → (HalfEdge V L → ι) → R := fun e e' col =>
    f e (col (Sum.inl (v, 1))) (col (Sum.inl (v, 2))) *
        f e' (col (Sum.inl (w, 1))) (col (Sum.inl (w, 2))) -
      f e (col (Sum.inl (v, 1))) (col (Sum.inl (w, 1))) *
        f e' (col (Sum.inl (v, 2))) (col (Sum.inl (w, 2))) -
      f e (col (Sum.inl (v, 1))) (col (Sum.inl (w, 2))) *
        f e' (col (Sum.inl (w, 1))) (col (Sum.inl (v, 2)))
  have hX : ∀ col : HalfEdge V L → ι, vertexProd f col =
      f (col (Sum.inl (v, 0))) (col (Sum.inl (v, 1))) (col (Sum.inl (v, 2))) *
        f (col (Sum.inl (w, 0))) (col (Sum.inl (w, 1))) (col (Sum.inl (w, 2))) * rest col :=
    fun col => split _
  have hswap : ∀ (j : Fin 3) (hj : j ≠ 0) (col : HalfEdge V L → ι),
      ∏ u : V, f (col (swap (Sum.inl (v, 2)) (Sum.inl (w, j)) (Sum.inl (u, 0))))
          (col (swap (Sum.inl (v, 2)) (Sum.inl (w, j)) (Sum.inl (u, 1))))
          (col (swap (Sum.inl (v, 2)) (Sum.inl (w, j)) (Sum.inl (u, 2)))) =
        f (col (Sum.inl (v, 0))) (col (Sum.inl (v, 1))) (col (Sum.inl (w, j))) *
          f (col (swap (Sum.inl (v, 2)) (Sum.inl (w, j)) (Sum.inl (w, 0))))
            (col (swap (Sum.inl (v, 2)) (Sum.inl (w, j)) (Sum.inl (w, 1))))
            (col (swap (Sum.inl (v, 2)) (Sum.inl (w, j)) (Sum.inl (w, 2)))) * rest col := by
    intro j hj col
    rw [split]
    have e0 : swap (Sum.inl (v, 2) : HalfEdge V L) (Sum.inl (w, j)) (Sum.inl (v, 0)) =
        Sum.inl (v, 0) := swap_apply_of_ne_of_ne (by simp) (by simp [hvw])
    have e1 : swap (Sum.inl (v, 2) : HalfEdge V L) (Sum.inl (w, j)) (Sum.inl (v, 1)) =
        Sum.inl (v, 1) := swap_apply_of_ne_of_ne (by simp) (by simp [hvw])
    rw [e0, e1, swap_apply_left]
    congr 1
    refine Finset.prod_congr rfl fun u hu => ?_
    have huw : u ≠ w := (Finset.mem_erase.mp hu).1
    have huv : u ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    rw [swap_apply_of_ne_of_ne (by simp [huv]) (by simp [huw]),
      swap_apply_of_ne_of_ne (by simp [huv]) (by simp [huw]),
      swap_apply_of_ne_of_ne (by simp [huv]) (by simp [huw])]
  have hX1 : ∀ col : HalfEdge V L → ι,
      ∏ u : V, f (col (swap (Sum.inl (v, 2)) (Sum.inl (w, 1)) (Sum.inl (u, 0))))
          (col (swap (Sum.inl (v, 2)) (Sum.inl (w, 1)) (Sum.inl (u, 1))))
          (col (swap (Sum.inl (v, 2)) (Sum.inl (w, 1)) (Sum.inl (u, 2)))) =
        f (col (Sum.inl (v, 0))) (col (Sum.inl (v, 1))) (col (Sum.inl (w, 1))) *
          f (col (Sum.inl (w, 0))) (col (Sum.inl (v, 2))) (col (Sum.inl (w, 2))) * rest col := by
    intro col
    rw [hswap 1 (by decide) col, swap_apply_right,
      swap_apply_of_ne_of_ne (by simp [hvw.symm]) (by simp),
      swap_apply_of_ne_of_ne (by simp [hvw.symm]) (by simp)]
  have hX2 : ∀ col : HalfEdge V L → ι,
      ∏ u : V, f (col (swap (Sum.inl (v, 2)) (Sum.inl (w, 2)) (Sum.inl (u, 0))))
          (col (swap (Sum.inl (v, 2)) (Sum.inl (w, 2)) (Sum.inl (u, 1))))
          (col (swap (Sum.inl (v, 2)) (Sum.inl (w, 2)) (Sum.inl (u, 2)))) =
        f (col (Sum.inl (v, 0))) (col (Sum.inl (v, 1))) (col (Sum.inl (w, 2))) *
          f (col (Sum.inl (w, 0))) (col (Sum.inl (w, 1))) (col (Sum.inl (v, 2))) * rest col := by
    intro col
    rw [hswap 2 (by decide) col, swap_apply_right,
      swap_apply_of_ne_of_ne (by simp [hvw.symm]) (by simp),
      swap_apply_of_ne_of_ne (by simp [hvw.symm]) (by simp)]
  -- the part of the constraint and of the weight that does not read the two ends of the edge
  let K : (HalfEdge V L → ι) → R := fun col =>
    if (∀ x, x ≠ Sum.inl (v, 0) → x ≠ Sum.inl (w, 0) → col (D.pair x) = col x) ∧
        ∀ l, col (Sum.inr l) = c l then rest col else 0
  have hcond : ∀ col : HalfEdge V L → ι, D.IsColoring col ↔
      col (Sum.inl (v, 0)) = col (Sum.inl (w, 0)) ∧
        ∀ x, x ≠ Sum.inl (v, 0) → x ≠ Sum.inl (w, 0) → col (D.pair x) = col x := by
    intro col
    constructor
    · intro hc
      exact ⟨by rw [← h, hc], fun x _ _ => hc x⟩
    · rintro ⟨h0, h1⟩ x
      by_cases hx : x = Sum.inl (v, 0)
      · rw [hx, h, h0]
      · by_cases hx' : x = Sum.inl (w, 0)
        · rw [hx', h', h0]
        · exact h1 x hx hx'
  have key : ∑ col : HalfEdge V L → ι,
      (if col (Sum.inl (v, 0)) = col (Sum.inl (w, 0)) then
        K col * J (col (Sum.inl (v, 0))) (col (Sum.inl (w, 0))) col else 0) = 0 := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨e₀⟩⟩
    · have : Nonempty (HalfEdge V L) := ⟨Sum.inl (v, 0)⟩
      exact Fintype.sum_empty _
    have hK : ∀ col col' : HalfEdge V L → ι,
        (∀ x, x ≠ Sum.inl (v, 0) → x ≠ Sum.inl (w, 0) → col x = col' x) → K col = K col' := by
      intro col col' hag
      have hpair : ∀ x, x ≠ Sum.inl (v, 0) → x ≠ Sum.inl (w, 0) →
          (col (D.pair x) = col x ↔ col' (D.pair x) = col' x) := by
        intro x hx hx'
        have h1 : D.pair x ≠ Sum.inl (v, 0) := fun hh => hx' (by rw [← h, ← hh, D.pair_pair])
        have h2 : D.pair x ≠ Sum.inl (w, 0) := fun hh => hx (by rw [← h', ← hh, D.pair_pair])
        rw [hag _ h1 h2, hag x hx hx']
      have hrest : rest col = rest col' := by
        refine Finset.prod_congr rfl fun u hu => ?_
        have huw : u ≠ w := (Finset.mem_erase.mp hu).1
        have huv : u ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        rw [hag _ (by simp [huv]) (by simp [huw]), hag _ (by simp [huv]) (by simp [huw]),
          hag _ (by simp [huv]) (by simp [huw])]
      simp only [K]
      rw [hrest]
      refine if_congr (and_congr ?_ ?_) rfl rfl
      · exact forall_congr' fun x => forall_congr' fun hx => forall_congr' fun hx' =>
          hpair x hx hx'
      · exact forall_congr' fun l => by rw [hag _ (by simp) (by simp)]
    have hM : ∀ (e : ι) (col col' : HalfEdge V L → ι),
        (∀ x, x ≠ Sum.inl (v, 0) → x ≠ Sum.inl (w, 0) → col x = col' x) →
          K col * J e e col = K col' * J e e col' := by
      intro e col col' hag
      simp only [J]
      rw [hK col col' hag, hag (Sum.inl (v, 1)) (by simp) (by simp [hvw]),
        hag (Sum.inl (v, 2)) (by simp) (by simp [hvw]),
        hag (Sum.inl (w, 1)) (by simp [hvw.symm]) (by simp),
        hag (Sum.inl (w, 2)) (by simp [hvw.symm]) (by simp)]
    have step1 : ∀ col : HalfEdge V L → ι,
        (if col (Sum.inl (v, 0)) = col (Sum.inl (w, 0)) then
          K col * J (col (Sum.inl (v, 0))) (col (Sum.inl (w, 0))) col else 0) =
        ∑ e, if col (Sum.inl (v, 0)) = e ∧ col (Sum.inl (w, 0)) = e then K col * J e e col
          else 0 := by
      intro col
      by_cases hc : col (Sum.inl (v, 0)) = col (Sum.inl (w, 0))
      · rw [if_pos hc, Finset.sum_eq_single (col (Sum.inl (v, 0)))]
        · rw [if_pos ⟨rfl, hc.symm⟩, ← hc]
        · intro e _ he
          rw [if_neg fun hh => he hh.1.symm]
        · intro hh
          exact absurd (Finset.mem_univ _) hh
      · rw [if_neg hc]
        refine (Finset.sum_eq_zero fun e _ => ?_).symm
        rw [if_neg fun hh => hc (hh.1.trans hh.2.symm)]
    have hJ0 : ∀ col : HalfEdge V L → ι, ∑ e, J e e col = 0 := by
      intro col
      simp only [J]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hJ]
      ring
    calc ∑ col : HalfEdge V L → ι,
          (if col (Sum.inl (v, 0)) = col (Sum.inl (w, 0)) then
            K col * J (col (Sum.inl (v, 0))) (col (Sum.inl (w, 0))) col else 0)
        = ∑ col : HalfEdge V L → ι, ∑ e,
            if col (Sum.inl (v, 0)) = e ∧ col (Sum.inl (w, 0)) = e then K col * J e e col
            else 0 := Finset.sum_congr rfl fun col _ => step1 col
      _ = ∑ e, ∑ col : HalfEdge V L → ι,
            if col (Sum.inl (v, 0)) = e ∧ col (Sum.inl (w, 0)) = e then K col * J e e col
            else 0 := Finset.sum_comm
      _ = ∑ e, ∑ col : HalfEdge V L → ι,
            if col (Sum.inl (v, 0)) = e₀ ∧ col (Sum.inl (w, 0)) = e₀ then K col * J e e col
            else 0 := Finset.sum_congr rfl fun e _ =>
              sum_ite_two_eq hpq (fun col => K col * J e e col) (hM e) e e e₀ e₀
      _ = ∑ col : HalfEdge V L → ι, ∑ e,
            if col (Sum.inl (v, 0)) = e₀ ∧ col (Sum.inl (w, 0)) = e₀ then K col * J e e col
            else 0 := Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun col _ => by
            split_ifs
            · rw [← Finset.mul_sum, hJ0, mul_zero]
            · exact Finset.sum_const_zero
  -- assembling
  have total : ∑ col : HalfEdge V L → ι,
      (if D.IsColoring col ∧ ∀ l, col (Sum.inr l) = c l then
        rest col * J (col (Sum.inl (v, 0))) (col (Sum.inl (w, 0))) col else 0) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun col _ => ?_) key
    simp only [K]
    by_cases h0 : col (Sum.inl (v, 0)) = col (Sum.inl (w, 0))
    · rw [if_pos h0, ite_mul, zero_mul]
      refine if_congr ?_ rfl rfl
      rw [hcond col]
      exact ⟨fun hh => ⟨hh.1.2, hh.2⟩, fun hh => ⟨⟨h0, hh.1⟩, hh.2⟩⟩
    · rw [if_neg h0, if_neg]
      rw [hcond col]
      exact fun hh => h0 hh.1.1
  rw [stateSum_conj_swap, stateSum_conj_swap]
  unfold stateSum
  rw [← Finset.sum_add_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun col _ => ?_) total
  rw [hX1 col, hX2 col, hX col]
  simp only [J]
  split_ifs <;> ring


/-- The state sum commutes with ring homomorphisms applied to the tensor. -/
theorem stateSum_ringHom {S : Type*} [CommRing S] (φ : S →+* R) (f : ι → ι → ι → S)
    (D : Diagram V L) (c : L → ι) :
    stateSum (fun a b d => φ (f a b d)) D c = φ (stateSum f D c) := by
  unfold stateSum vertexProd
  rw [map_sum]
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [apply_ite φ, map_zero, map_prod]

/-- The state sum as a sum over the colourings of the edges: if `q` maps the half-edges onto a
set `K` so that two half-edges have the same image exactly when they are equal or partners, then
the admissible colourings are the colourings of `K`. -/
theorem stateSum_eq_sum_comp {K : Type*} [Fintype K] [DecidableEq K] (f : ι → ι → ι → R)
    (D : Diagram V L) (c : L → ι) (q : HalfEdge V L → K) (hq : Function.Surjective q)
    (hq' : ∀ x y, q x = q y ↔ y = x ∨ y = D.pair x) :
    stateSum f D c =
      ∑ k : K → ι, if ∀ l, k (q (Sum.inr l)) = c l then vertexProd f (k ∘ q) else 0 := by
  have himg : (Finset.univ.filter fun col : HalfEdge V L → ι => D.IsColoring col) =
      Finset.univ.image (fun k : K → ι => k ∘ q) := by
    ext col
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hc
      refine ⟨col ∘ Function.surjInv hq, ?_⟩
      funext x
      rcases (hq' x (Function.surjInv hq (q x))).mp (Function.surjInv_eq hq (q x)).symm with h | h
      · simp [h]
      · simp [h, hc x]
    · rintro ⟨k, rfl⟩ x
      exact congrArg k ((hq' x (D.pair x)).mpr (Or.inr rfl)).symm
  unfold stateSum
  simp only [ite_and]
  rw [← Finset.sum_filter, himg,
    Finset.sum_image (fun k _ k' _ h => hq.injective_comp_right h)]
  rfl

omit [DecidableEq ι] in
/-- A sum over the colourings of `n + 1` positions, as a sum over the first colour and the
colourings of the other positions. -/
theorem sum_fin_succ_fun {n : ℕ} (F : (Fin (n + 1) → ι) → R) :
    ∑ k : Fin (n + 1) → ι, F k = ∑ a : ι, ∑ k : Fin n → ι, F (Fin.cons a k) :=
  ((Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => ι) _ _ fun _ => rfl).symm).trans
    (Fintype.sum_prod_type _)

omit [DecidableEq ι] in
/-- A sum over the colourings of no position has one term. -/
theorem sum_fin_zero_fun (F : (Fin 0 → ι) → R) : ∑ k : Fin 0 → ι, F k = F Fin.elim0 := by
  rw [Fintype.sum_unique]
  exact congrArg F (Subsingleton.elim _ _)

end Diagram

/-- The alternating tensor on three colours: `1` on the even permutations of `0, 1, 2`, `-1` on
the odd ones, and `0` when two of the colours coincide. -/
def epsilonInt (a b c : Fin 3) : ℤ :=
  ((b : ℤ) - a) * ((c : ℤ) - a) * ((c : ℤ) - b) / 2

/-- The alternating tensor changes sign when its first two indices are exchanged. -/
theorem epsilonInt_swap12 : ∀ a b c, epsilonInt b a c = - epsilonInt a b c := by decide

/-- The alternating tensor changes sign when its last two indices are exchanged. -/
theorem epsilonInt_swap23 : ∀ a b c, epsilonInt a c b = - epsilonInt a b c := by decide

/-- The Jacobi identity of the alternating tensor, in the form of the IHX relation. -/
theorem epsilonInt_jacobi : ∀ a b c d, ∑ e, epsilonInt e a b * epsilonInt e c d =
    ∑ e, epsilonInt e a c * epsilonInt e b d + ∑ e, epsilonInt e a d * epsilonInt e c b := by
  decide

/-- The value of the alternating tensor on the three colours in their order. -/
theorem epsilonInt_zero_one_two : epsilonInt 0 1 2 = 1 := by decide

section ring

variable (R : Type*) [CommRing R]

/-- The alternating tensor on three colours with values in a commutative ring. -/
def epsilon (a b c : Fin 3) : R := ((epsilonInt a b c : ℤ) : R)

theorem epsilon_swap12 (a b c : Fin 3) : epsilon R b a c = - epsilon R a b c := by
  rw [epsilon, epsilon, epsilonInt_swap12 a b c, Int.cast_neg]

theorem epsilon_swap23 (a b c : Fin 3) : epsilon R a c b = - epsilon R a b c := by
  rw [epsilon, epsilon, epsilonInt_swap23 a b c, Int.cast_neg]

theorem epsilon_jacobi (a b c d : Fin 3) : ∑ e, epsilon R e a b * epsilon R e c d =
    ∑ e, epsilon R e a c * epsilon R e b d + ∑ e, epsilon R e a d * epsilon R e c b := by
  have h := congrArg (Int.cast : ℤ → R) (epsilonInt_jacobi a b c d)
  simpa only [epsilon, Int.cast_sum, Int.cast_mul, Int.cast_add] using h

end ring

end Jacobi
