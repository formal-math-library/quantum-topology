/-
Commutations of toroidal and of planar grid diagrams.
-/
import Canon.Grid.Moves
import Canon.Other.Proofs.Floer.Grid.Moves

/-!
# Commutations of grid diagrams, twice

The official commutation `Grid.Diagram.IsCommutation` exchanges two columns, or two rows, that stand
side by side in the planar diagram. `Canon.GridDiagram.IsCommutation` lives on the torus: the last
column and the first one count as adjacent too, and so do the last row and the first one. The second
relation is the first one up to a cyclic permutation carried out on both diagrams.

## Main results

* `Published3.Links.gridDiagramEquiv`: the grid diagrams of the two kinds are the same, for a
  positive grid number.
* `Published3.Links.isCommutation_iff`: the relation between the two notions of commutation.
* `Published3.Links.exists_isCommutation_not_isCommutation`: the toroidal notion is wider.
-/

namespace Published3.Links

open Equiv

variable {n : ℕ}

/-- The official grid diagram with the same markings. -/
def gridDiagram (G : Canon.GridDiagram n) : Grid.Diagram n :=
  ⟨G.O, G.X, G.O_ne_X⟩

/-- **Grid diagrams**: for a positive grid number, `Canon.GridDiagram n` and the official
`Grid.Diagram n` are the same pairs of permutations. -/
def gridDiagramEquiv (hn : 0 < n) : Canon.GridDiagram n ≃ Grid.Diagram n where
  toFun := gridDiagram
  invFun G := ⟨G.O, G.X, G.O_ne_X, hn⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The cyclic permutation of a grid diagram that moves the markings up by `a` rows and to the left
by `b` columns. -/
def gridShift (a b : Fin n) (G : Grid.Diagram n) : Grid.Diagram n where
  O := finCycle a * G.O * finCycle b
  X := finCycle a * G.X * finCycle b
  O_ne_X _ h := G.O_ne_X _ ((finCycle a).injective h)

/-- The official cyclic permutations are the shifts `gridShift`. -/
theorem isCyclicPermutation_iff (G G' : Grid.Diagram n) :
    G.IsCyclicPermutation G' ↔ ∃ a b, G' = gridShift a b G := by
  obtain ⟨O, X, h⟩ := G'
  simp [Grid.Diagram.IsCyclicPermutation, gridShift]

/-- The open arcs of the circle `Fin n` are the same. -/
theorem inOpenArc_iff (a b c : Fin n) :
    Canon.GridDiagram.InOpenArc a b c ↔ Grid.InOpenArc a b c := by
  have h : ∀ x y : Fin n, (x - y).val = if y ≤ x then x.val - y.val else n + x.val - y.val := by
    intro x y
    split_ifs with hxy
    · exact Fin.sub_val_of_le hxy
    · exact Fin.coe_sub_iff_lt.2 (not_le.1 hxy)
  rw [Canon.GridDiagram.InOpenArc, Grid.InOpenArc, h, h]
  simp only [Fin.le_def, Fin.lt_def]
  split_ifs <;> omega

/-- Two pairs of points of the circle `Fin n` do not interleave in the one sense if and only if they
do not in the other. -/
theorem nonInterleaved_iff (a b c d : Fin n) :
    Canon.GridDiagram.NonInterleaved a b c d ↔ Grid.Diagram.OnOneArc a b c d := by
  simp only [Canon.GridDiagram.NonInterleaved, Grid.Diagram.OnOneArc, inOpenArc_iff]

/-- Whether two pairs of points interleave does not change under a rotation of the circle. -/
theorem nonInterleaved_add (a b c d k : Fin n) :
    Canon.GridDiagram.NonInterleaved (a + k) (b + k) (c + k) (d + k) ↔
      Canon.GridDiagram.NonInterleaved a b c d := by
  have : NeZero n := ⟨fun h => (h ▸ a).elim0⟩
  simp only [Canon.GridDiagram.NonInterleaved, Canon.GridDiagram.InOpenArc,
    add_sub_add_right_eq_sub]

/-- An exchange of two columns that stand side by side after cyclic permutations `σ` and `τ` of the
rows and columns is an exchange of two cyclically adjacent columns. -/
theorem exists_exchange_of_shift {O X O' X' σ τ : Perm (Fin n)} {a b : Fin n}
    (hσ : ∀ x, σ x = x + a) (hτ : ∀ x, τ x = x + b)
    (h : ∃ i j : Fin n, i < j ∧ (j : ℕ) ≤ i + 1 ∧ Grid.Diagram.OnOneArc ((σ * O * τ) i)
      ((σ * X * τ) i) ((σ * O * τ) j) ((σ * X * τ) j) ∧ σ * O' * τ = σ * O * τ * swap i j ∧
      σ * X' * τ = σ * X * τ * swap i j) :
    ∃ i j : Fin n, (j - i).val = 1 ∧ Canon.GridDiagram.NonInterleaved (O i) (X i) (O j) (X j) ∧
      O' = O * swap i j ∧ X' = X * swap i j := by
  obtain ⟨i, j, hij, hji, ha, hO, hX⟩ := h
  have : NeZero n := ⟨fun h => (h ▸ a).elim0⟩
  have key : ∀ {P P' : Perm (Fin n)}, σ * P' * τ = σ * P * τ * swap i j →
      P' = P * swap (τ i) (τ j) := fun {P P'} h => by
    rw [mul_assoc _ τ, mul_swap_eq_swap_mul, ← mul_assoc, mul_left_inj, mul_assoc,
      mul_right_inj] at h
    exact h
  refine ⟨τ i, τ j, ?_, ?_, key hO, key hX⟩
  · rw [hτ, hτ, add_sub_add_right_eq_sub, Fin.sub_val_of_le hij.le]
    have := Fin.lt_def.1 hij
    omega
  · rw [← nonInterleaved_iff] at ha
    simp only [Perm.mul_apply, hσ] at ha
    exact (nonInterleaved_add _ _ _ _ a).1 ha

/-- An exchange of two cyclically adjacent columns `i` and `j` becomes one of two columns that stand
side by side if the columns are permuted so that `i` comes first. -/
theorem exists_exchange_shift {O X O' X' σ τ : Perm (Fin n)} {a i j : Fin n}
    (hσ : ∀ x, σ x = x + a) (hτ : ∀ x, τ x = x + i) (hij : (j - i).val = 1)
    (ha : Canon.GridDiagram.NonInterleaved (O i) (X i) (O j) (X j))
    (hO : O' = O * swap i j) (hX : X' = X * swap i j) :
    ∃ i j : Fin n, i < j ∧ (j : ℕ) ≤ i + 1 ∧ Grid.Diagram.OnOneArc ((σ * O * τ) i)
      ((σ * X * τ) i) ((σ * O * τ) j) ((σ * X * τ) j) ∧ σ * O' * τ = σ * O * τ * swap i j ∧
      σ * X' * τ = σ * X * τ * swap i j := by
  have : NeZero n := ⟨fun h => (h ▸ a).elim0⟩
  have hi : τ 0 = i := by rw [hτ, zero_add]
  have hj : τ (j - i) = j := by rw [hτ, sub_add_cancel]
  refine ⟨0, j - i, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.lt_def, hij]; exact Nat.one_pos
  · rw [hij]; exact Nat.le_add_left _ _
  · rw [← nonInterleaved_iff]
    simp only [Perm.mul_apply, hi, hj, hσ]
    exact (nonInterleaved_add _ _ _ _ a).2 ha
  · rw [hO, mul_assoc _ τ, mul_swap_eq_swap_mul τ, hi, hj]; simp only [mul_assoc]
  · rw [hX, mul_assoc _ τ, mul_swap_eq_swap_mul τ, hi, hj]; simp only [mul_assoc]

/-- **Commutations of grid diagrams**: `G'` arises from `G` by a commutation in the sense of
`Canon.GridDiagram.IsCommutation` if and only if, after one and the same cyclic permutation of the
rows and columns of both diagrams, it does so by an official commutation.  The cyclic permutation
only serves to bring the two exchanged lines side by side. -/
theorem isCommutation_iff (G G' : Canon.GridDiagram n) :
    G.IsCommutation G' ↔ ∃ a b : Fin n,
      (gridShift a b (gridDiagram G)).IsCommutation (gridShift a b (gridDiagram G')) := by
  have hinv : ∀ (P P' : Perm (Fin n)) (i j), P' = swap i j * P ↔ P'.symm = P.symm * swap i j :=
    fun P P' i j => inv_inj.symm.trans (by rw [mul_inv_rev, swap_inv]; rfl)
  constructor
  · rintro (⟨i, j, hij, ha, hO, hX⟩ | ⟨i, j, hij, ha, hO, hX⟩)
    · exact ⟨i, i, .inl (exists_exchange_shift (fun _ => rfl) (fun _ => rfl) hij ha hO hX)⟩
    · have : NeZero n := ⟨fun h => (h ▸ i).elim0⟩
      obtain ⟨i', j', h, h', ha', hO', hX'⟩ := exists_exchange_shift (a := i)
        (σ := (finCycle (-i)).symm) (τ := (finCycle (-i)).symm) (fun x => sub_neg_eq_add x i)
        (fun x => sub_neg_eq_add x i) hij ha hO hX
      exact ⟨-i, -i, .inr ⟨i', j', h, h', ha', (hinv _ _ _ _).2 hO', (hinv _ _ _ _).2 hX'⟩⟩
  · rintro ⟨a, b, h | ⟨i, j, h, h', ha, hO, hX⟩⟩
    · exact .inl (exists_exchange_of_shift (fun _ => rfl) (fun _ => rfl) h)
    · have : NeZero n := ⟨fun h => (h ▸ i).elim0⟩
      exact .inr (exists_exchange_of_shift (σ := (finCycle b).symm) (τ := (finCycle a).symm)
        (a := -b) (b := -a) (fun x => sub_eq_add_neg x b) (fun x => sub_eq_add_neg x a)
        ⟨i, j, h, h', ha, (hinv _ _ _ _).1 hO, (hinv _ _ _ _).1 hX⟩)

/-- An official commutation is one in the sense of `Canon.GridDiagram.IsCommutation`. -/
theorem isCommutation_of_isCommutation {G G' : Canon.GridDiagram n}
    (h : (gridDiagram G).IsCommutation (gridDiagram G')) : G.IsCommutation G' := by
  have : NeZero n := ⟨G.pos.ne'⟩
  have hc : finCycle (0 : Fin n) = 1 := Equiv.ext fun i => add_zero i
  have h0 : ∀ G : Grid.Diagram n, gridShift 0 0 G = G := fun ⟨O, X, _⟩ => by
    simp [gridShift, hc]
  exact (isCommutation_iff G G').2 ⟨0, 0, by rwa [h0, h0]⟩

/-- **The toroidal notion of commutation is wider than the official one**: for the grid number `4`
there are diagrams that differ by the exchange of the last column and the first one, but not by an
official commutation. -/
theorem exists_isCommutation_not_isCommutation :
    ∃ G G' : Canon.GridDiagram 4,
      G.IsCommutation G' ∧ ¬ (gridDiagram G).IsCommutation (gridDiagram G') :=
  ⟨⟨⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩,
      ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩, by decide, by decide⟩,
    ⟨⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩,
      ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩, by decide, by decide⟩,
    by decide, by decide⟩

end Published3.Links
