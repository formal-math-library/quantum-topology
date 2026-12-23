import Canon.Jacobi.Space
import Canon.Lemmas.Jacobi.Linked
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic

/-!
# Basic lemmas on Jacobi diagrams, IHX at arbitrary slots and the Kirchhoff law

Exchange of partners, the finite-model method for identities between products of transpositions,
and the derived forms of the relations AS and IHX.

The Kirchhoff law (CDM, page 133; generalised IHX) in ambient form: in a diagram `D` that has a
vertex `n` with a loop on its slots `1` and `2`, moving `n` onto the edge of a half-edge `h` is the
conjugation by the transposition of `h` and `(n, 2)`. The classes of these diagrams, summed over
the three slots of any other vertex, vanish; summed over a set of half-edges closed under the
pairing they vanish as well. Hence the sum over the boundary half-edges of any set of vertices
vanishes.

Moving a coupon along an edge: a function `F D v` of a diagram and a marked vertex that respects
renaming, changes sign under a transposition of two slots of any vertex (AS, also at the marked
vertex) and satisfies the Kirchhoff law at the marked vertex (the sum over the three slots of the
marked vertex of moving another loop vertex onto them vanishes) does not depend on the marked
vertex along edges, provided the target has no 2-torsion. This is the argument of Ohtsuki's
Problems, pages 520-521, for the insertion of an element of Vogel's algebra; the four Kirchhoff
relations between the six ways of distributing four ends over the marked vertex and its neighbour
give `2 (F D v - F D w) = 0`.
-/

noncomputable section

namespace Jacobi

open Equiv

namespace Diagram

variable {V L : Type*}

/-- Two diagrams with the same pairing permutation are equal. -/
theorem ext_pair {D E : Diagram V L} (h : D.pair = E.pair) : D = E :=
  Diagram.ext fun x => by rw [h]

@[simp]
theorem pair_mul_pair (D : Diagram V L) : D.pair * D.pair = 1 :=
  Equiv.ext fun x => by simp

@[simp]
theorem pair_inv (D : Diagram V L) : D.pair⁻¹ = D.pair :=
  inv_eq_of_mul_eq_one_left D.pair_mul_pair

/-- The pairing of a conjugated diagram, as a product of permutations. -/
theorem conj_pair_eq (g : Perm (HalfEdge V L)) (D : Diagram V L) :
    (D.conj g).pair = g * D.pair * g⁻¹ := rfl

/-- A permutation that commutes with the pairing does not change the diagram. -/
theorem conj_eq_self_of_commute (D : Diagram V L) {g : Perm (HalfEdge V L)}
    (h : g * D.pair = D.pair * g) : D.conj g = D :=
  ext_pair <| by rw [conj_pair_eq, h, mul_assoc, mul_inv_cancel, mul_one]

variable [DecidableEq V] [DecidableEq L]

/-- Exchanging the two halves of one edge does not change a diagram. -/
theorem conj_swap_self_pair (D : Diagram V L) (x : HalfEdge V L) :
    D.conj (swap x (D.pair x)) = D := by
  refine D.conj_eq_self_of_commute ?_
  rw [mul_swap_eq_swap_mul, D.pair_pair, swap_comm]

/-- Two half-edges exchange their partners exactly when their partners exchange theirs. -/
theorem conj_swap_pair (D : Diagram V L) (x y : HalfEdge V L) :
    D.conj (swap (D.pair x) (D.pair y)) = D.conj (swap x y) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rcases eq_or_ne (D.pair x) y with rfl | hxy'
  · rw [D.pair_pair, swap_comm]
  have hyx : D.pair y ≠ x := fun h => hxy' (by rw [← h, D.pair_pair])
  have hc : Commute (swap x y) (swap (D.pair x) (D.pair y)) := by
    refine (Perm.disjoint_swap_swap ?_).commute
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true, not_false_eq_true]
    exact ⟨⟨hxy, (D.pair_ne x).symm, hyx.symm⟩, ⟨hxy'.symm, (D.pair_ne y).symm⟩,
      fun h => hxy (D.pair_injective h)⟩
  have h : swap (D.pair x) (D.pair y) = D.pair * swap x y * D.pair := by
    rw [swap_apply_apply, pair_inv]
  refine ext_pair ?_
  rw [conj_pair_eq, conj_pair_eq, swap_inv, swap_inv]
  have hc' := hc.eq
  rw [h] at hc' ⊢
  calc D.pair * swap x y * D.pair * D.pair * (D.pair * swap x y * D.pair)
      = D.pair * (swap x y * (D.pair * swap x y * D.pair)) := by
        simp only [mul_assoc, pair_mul_pair, mul_one]
    _ = D.pair * (D.pair * swap x y * D.pair * swap x y) := by rw [hc']
    _ = swap x y * D.pair * swap x y := by
        simp only [← mul_assoc, pair_mul_pair, one_mul]

end Diagram

/-- The finite-model method: distinct points `x 0, …, x (k-1)` of any type carry a copy of the
symmetric group on `k` letters in which transpositions go to transpositions. Identities between
products of transpositions of named points are thereby reduced to `decide` in `Perm (Fin k)`. -/
theorem exists_swapHom {α : Type*} [DecidableEq α] {k : ℕ} (x : Fin k → α)
    (hx : Function.Injective x) :
    ∃ φ : Perm (Fin k) →* Perm α, (∀ i j, φ (swap i j) = swap (x i) (x j)) ∧
      ∀ g i, φ g (x i) = x (g i) := by
  refine ⟨Perm.viaEmbeddingHom ⟨x, hx⟩, fun i j => ?_, fun g i => ?_⟩
  · ext y
    by_cases hy : y ∈ Set.range x
    · obtain ⟨a, rfl⟩ := hy
      rw [Perm.viaEmbeddingHom_apply]
      exact (Perm.viaEmbedding_apply (swap i j) ⟨x, hx⟩ a).trans (hx.swap_apply i j a).symm
    · rw [Perm.viaEmbeddingHom_apply, Perm.viaEmbedding_apply_of_notMem _ _ _ hy,
        swap_apply_of_ne_of_ne] <;> rintro rfl <;> exact hy ⟨_, rfl⟩
  · rw [Perm.viaEmbeddingHom_apply]
    exact Perm.viaEmbedding_apply g ⟨x, hx⟩ i

namespace Diagram

variable {V L : Type*} [DecidableEq V] [DecidableEq L]

/-- The permutation of the half-edges that permutes the three slots of the vertex `v` by `σ`. -/
def slotPerm (L : Type*) (v : V) (σ : Perm (Fin 3)) : Perm (HalfEdge V L) :=
  Equiv.sumCongr (Equiv.prodShear (Equiv.refl V) fun w => if w = v then σ else 1) (Equiv.refl L)

omit [DecidableEq L] in
@[simp]
theorem slotPerm_inl_self (v : V) (σ : Perm (Fin 3)) (i : Fin 3) :
    slotPerm L v σ (Sum.inl (v, i)) = Sum.inl (v, σ i) := by
  simp [slotPerm, Equiv.prodShear]

omit [DecidableEq L] in
theorem slotPerm_inl_of_ne {v w : V} (h : w ≠ v) (σ : Perm (Fin 3)) (i : Fin 3) :
    slotPerm L v σ (Sum.inl (w, i)) = Sum.inl (w, i) := by
  simp [slotPerm, Equiv.prodShear, h]

omit [DecidableEq L] in
@[simp]
theorem slotPerm_inr (v : V) (σ : Perm (Fin 3)) (l : L) :
    slotPerm L v σ (Sum.inr l) = Sum.inr l := rfl

omit [DecidableEq L] in
@[simp]
theorem slotPerm_one (v : V) : slotPerm L v 1 = 1 := by
  ext x
  rcases x with ⟨w, i⟩ | l
  · by_cases h : w = v
    · subst h; simp
    · simp [slotPerm_inl_of_ne h]
  · simp

omit [DecidableEq L] in
theorem slotPerm_mul (v : V) (σ τ : Perm (Fin 3)) :
    slotPerm L v (σ * τ) = slotPerm L v σ * slotPerm L v τ := by
  ext x
  rcases x with ⟨w, i⟩ | l
  · by_cases h : w = v
    · subst h; simp
    · simp [slotPerm_inl_of_ne h]
  · simp

theorem slotPerm_swap (v : V) (i j : Fin 3) :
    slotPerm L v (swap i j) = swap (Sum.inl (v, i)) (Sum.inl (v, j)) := by
  ext x
  rcases x with ⟨w, k⟩ | l
  · by_cases h : w = v
    · subst h
      rw [slotPerm_inl_self]
      exact (Function.Injective.swap_apply (f := fun k : Fin 3 => (Sum.inl (w, k) : HalfEdge V L))
        (fun a b hab => by simpa using hab) i j k).symm
    · rw [slotPerm_inl_of_ne h, swap_apply_of_ne_of_ne] <;> simp [h]
  · rw [slotPerm_inr, swap_apply_of_ne_of_ne] <;> simp

section cls

variable {R : Type*} [CommRing R] [Fintype V]

omit [DecidableEq V] in
/-- Renaming the vertices by a permutation, seen as a conjugation. -/
theorem cls_conj_vertexEquiv (D : Diagram V L) (f : Perm V) :
    (D.conj (vertexEquiv L f)).cls R = D.cls R :=
  cls_relabel D f

/-- Permuting the slots of a vertex multiplies the class by the sign of the permutation. -/
theorem cls_conj_slotPerm (D : Diagram V L) (v : V) (σ : Perm (Fin 3)) :
    (D.conj (slotPerm L v σ)).cls R = ((Perm.sign σ : ℤˣ) : ℤ) • D.cls R := by
  induction σ using Perm.swap_induction_on generalizing D with
  | one => simp
  | swap_mul f x y hxy ih =>
    rw [slotPerm_mul, conj_mul, slotPerm_swap, cls_swap_slots _ _ hxy, ih, Perm.sign_mul,
      Perm.sign_swap hxy]
    simp

/-- A cyclic rotation of the slots of a vertex does not change the class. -/
theorem cls_conj_slotPerm_of_sign (D : Diagram V L) (v : V) {σ : Perm (Fin 3)}
    (h : Perm.sign σ = 1) : (D.conj (slotPerm L v σ)).cls R = D.cls R := by
  rw [cls_conj_slotPerm, h]; simp

/-- A diagram with a loop at a vertex has twice its class equal to zero. -/
theorem two_smul_cls_eq_zero_of_loop (D : Diagram V L) {v : V} {i j : Fin 3}
    (h : D.pair (Sum.inl (v, i)) = Sum.inl (v, j)) : (2 : R) • D.cls R = 0 := by
  have hij : i ≠ j := fun hij => D.pair_ne (Sum.inl (v, i)) (by rw [h, hij])
  have := cls_swap_slots (R := R) D v hij
  rw [← h, conj_swap_self_pair] at this
  rw [two_smul]
  nth_rewrite 1 [this]
  exact neg_add_cancel _

/-- A diagram with a loop at a vertex is zero when `2` is invertible. -/
theorem cls_eq_zero_of_loop [Invertible (2 : R)] (D : Diagram V L) {v : V} {i j : Fin 3}
    (h : D.pair (Sum.inl (v, i)) = Sum.inl (v, j)) : D.cls R = 0 := by
  have := congrArg (fun x => (⅟2 : R) • x) (two_smul_cls_eq_zero_of_loop (R := R) D h)
  simpa [smul_smul] using this

end cls

end Diagram

end Jacobi

namespace Jacobi

open Equiv

namespace Diagram

variable {V L : Type*} [DecidableEq V] [DecidableEq L] [Fintype V]
variable {R : Type*} [CommRing R]

theorem sign_subRight (k : Fin 3) : Perm.sign (Equiv.subRight k) = 1 := by
  fin_cases k <;> decide

/-- IHX for an edge joining slot `i` of `v` to slot `j` of a different vertex `w`. -/
theorem cls_ihx_slots (D : Diagram V L) {v w : V} (hvw : v ≠ w) {i j : Fin 3}
    (h : D.pair (Sum.inl (v, i)) = Sum.inl (w, j)) :
    D.cls R = (D.conj (swap (Sum.inl (v, i + 2)) (Sum.inl (w, j + 1)))).cls R
      + (D.conj (swap (Sum.inl (v, i + 2)) (Sum.inl (w, j + 2)))).cls R := by
  set g : Perm (HalfEdge V L) := slotPerm L v (Equiv.subRight i) * slotPerm L w (Equiv.subRight j)
    with hg
  have hgv : ∀ k, g (Sum.inl (v, k)) = Sum.inl (v, k - i) := fun k => by
    simp [hg, slotPerm_inl_of_ne hvw]
  have hgw : ∀ k, g (Sum.inl (w, k)) = Sum.inl (w, k - j) := fun k => by
    simp [hg, slotPerm_inl_of_ne hvw.symm]
  have hgv' : ∀ k, g⁻¹ (Sum.inl (v, k)) = Sum.inl (v, k + i) := fun k => by
    rw [Perm.inv_eq_iff_eq, hgv]; simp
  have hgw' : ∀ k, g⁻¹ (Sum.inl (w, k)) = Sum.inl (w, k + j) := fun k => by
    rw [Perm.inv_eq_iff_eq, hgw]; simp
  have hcls : ∀ E : Diagram V L, (E.conj g).cls R = E.cls R := fun E => by
    rw [hg, conj_mul, cls_conj_slotPerm_of_sign _ _ (sign_subRight i),
      cls_conj_slotPerm_of_sign _ _ (sign_subRight j)]
  have hE : (D.conj g).pair (Sum.inl (v, 0)) = Sum.inl (w, 0) := by
    have : g.symm (Sum.inl (v, 0)) = Sum.inl (v, i) := by
      have := hgv' 0; simpa using this
    rw [map_pair, this, h, hgw]; simp
  have key : ∀ a b : HalfEdge V L, (D.conj g).conj (swap a b) =
      (D.conj (swap (g⁻¹ a) (g⁻¹ b))).conj g := fun a b => by
    rw [← conj_mul, ← conj_mul, swap_mul_eq_mul_swap]
  rw [← hcls D, cls_ihx (D.conj g) hvw hE, key, key, hcls, hcls, hgv', hgw', hgw']
  rw [add_comm 2 i, add_comm 1 j, add_comm 2 j]

omit [Fintype V] in
/-- The half-edge permutation of a transposition of two vertices, as a product of three
transpositions of half-edges. -/
theorem vertexEquiv_swap (v n : V) :
    vertexEquiv L (swap v n) = swap (Sum.inl (v, 0)) (Sum.inl (n, 0))
      * swap (Sum.inl (v, 1)) (Sum.inl (n, 1)) * swap (Sum.inl (v, 2)) (Sum.inl (n, 2)) := by
  ext x
  rcases x with ⟨w, k⟩ | l
  · simp only [vertexEquiv_inl, Perm.mul_apply]
    by_cases h1 : w = v
    · subst h1
      fin_cases k <;> simp [swap_apply_def]
    · by_cases h2 : w = n
      · subst h2
        fin_cases k <;> simp [swap_apply_def, h1]
      · rw [swap_apply_of_ne_of_ne h1 h2]
        simp [swap_apply_def, h1, h2]
  · simp [swap_apply_def]

section kirchhoff

variable (D : Diagram V L) {n : V}

omit [DecidableEq V] [DecidableEq L] [Fintype V] in
/-- The six half-edges of two distinct vertices are distinct. -/
theorem injective_six {v n : V} (hvn : v ≠ n) :
    Function.Injective (![Sum.inl (v, 0), Sum.inl (v, 1), Sum.inl (v, 2), Sum.inl (n, 0),
      Sum.inl (n, 1), Sum.inl (n, 2)] : Fin 6 → HalfEdge V L) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all

/-- Moving the loop vertex `n` onto the edge of `h` from its two ends gives opposite classes. -/
theorem kirchhoff_pair (hloop : D.pair (Sum.inl (n, 1)) = Sum.inl (n, 2)) (h : HalfEdge V L)
    (h1 : h ≠ Sum.inl (n, 1)) (h2 : h ≠ Sum.inl (n, 2)) :
    (D.conj (swap (D.pair h) (Sum.inl (n, 2)))).cls R
      = - (D.conj (swap h (Sum.inl (n, 2)))).cls R := by
  have e1 : D.conj (swap (D.pair h) (Sum.inl (n, 2))) = D.conj (swap h (Sum.inl (n, 1))) := by
    rw [← hloop, conj_swap_pair]
  have e2 : (D.conj (swap h (Sum.inl (n, 2)))).conj (swap (Sum.inl (n, 1)) (Sum.inl (n, 2)))
      = D.conj (swap h (Sum.inl (n, 1))) := by
    have hκ : D.conj (swap (Sum.inl (n, 1)) (Sum.inl (n, 2))) = D := by
      have := D.conj_swap_self_pair (Sum.inl (n, 1))
      rwa [hloop] at this
    rw [← conj_mul, mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne h1 h2, swap_apply_right,
      conj_mul, hκ]
  rw [e1, ← e2, cls_swap_slots _ _ (by decide)]

/-- The Kirchhoff law at a vertex: moving the loop vertex `n` onto the three edges at a vertex
`v` gives classes with sum zero. -/
theorem kirchhoff_vertex (hloop : D.pair (Sum.inl (n, 1)) = Sum.inl (n, 2)) {v : V}
    (hvn : v ≠ n) : ∑ i : Fin 3, (D.conj (swap (Sum.inl (v, i)) (Sum.inl (n, 2)))).cls R = 0 := by
  obtain ⟨φ, hφ, -⟩ := exists_swapHom _ (injective_six (L := L) hvn)
  have hκ : D.conj (swap (Sum.inl (n, 1)) (Sum.inl (n, 2))) = D := by
    have := D.conj_swap_self_pair (Sum.inl (n, 1))
    rwa [hloop] at this
  -- the diagram with `n` on the edge of slot `0` of `v`
  have hE : (D.conj (swap (Sum.inl (v, 0)) (Sum.inl (n, 2)))).pair (Sum.inl (v, 0))
      = Sum.inl (n, 1) := by
    have hn2 : D.pair (Sum.inl (n, 2)) = Sum.inl (n, 1) := by rw [← hloop, D.pair_pair]
    rw [map_pair, symm_swap, swap_apply_left, hn2, swap_apply_of_ne_of_ne] <;> simp [hvn.symm]
  have key := cls_ihx_slots (R := R) _ hvn hE
  -- first term
  have g1 : swap (Sum.inl (v, 2)) (Sum.inl (n, 2)) * swap (Sum.inl (v, 0)) (Sum.inl (n, 2))
      = swap (Sum.inl (v, 0)) (Sum.inl (v, 2)) * swap (Sum.inl (v, 2)) (Sum.inl (n, 2))
        (α := HalfEdge V L) := by
    have := congrArg φ (show swap (2 : Fin 6) 5 * swap 0 5 = swap 0 2 * swap 2 5 by decide)
    simpa [hφ] using this
  have t1 : ((D.conj (swap (Sum.inl (v, 0)) (Sum.inl (n, 2)))).conj
      (swap (Sum.inl (v, 0 + 2)) (Sum.inl (n, 1 + 1)))).cls R
      = - (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (n, 2)))).cls R := by
    rw [← conj_mul]
    change (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (n, 2))
      * swap (Sum.inl (v, 0)) (Sum.inl (n, 2)))).cls R = _
    rw [g1, conj_mul, cls_swap_slots _ _ (by decide)]
  -- second term
  have g2 : swap (Sum.inl (v, 2)) (Sum.inl (n, 0)) * swap (Sum.inl (v, 0)) (Sum.inl (n, 2))
      = vertexEquiv L (swap v n) * swap (Sum.inl (v, 0)) (Sum.inl (v, 2))
        * (swap (Sum.inl (n, 0)) (Sum.inl (n, 1)) * swap (Sum.inl (n, 0)) (Sum.inl (n, 2)))
        * swap (Sum.inl (v, 1)) (Sum.inl (n, 2)) * swap (Sum.inl (n, 1)) (Sum.inl (n, 2)) := by
    rw [vertexEquiv_swap]
    have := congrArg φ (show swap (2 : Fin 6) 3 * swap 0 5 = swap 0 3 * swap 1 4 * swap 2 5
      * swap 0 2 * (swap 3 4 * swap 3 5) * swap 1 5 * swap 4 5 by decide)
    simpa [hφ] using this
  have t2 : ((D.conj (swap (Sum.inl (v, 0)) (Sum.inl (n, 2)))).conj
      (swap (Sum.inl (v, 0 + 2)) (Sum.inl (n, 1 + 2)))).cls R
      = - (D.conj (swap (Sum.inl (v, 1)) (Sum.inl (n, 2)))).cls R := by
    rw [← conj_mul]
    change (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (n, 0))
      * swap (Sum.inl (v, 0)) (Sum.inl (n, 2)))).cls R = _
    rw [g2, conj_mul, conj_mul, conj_mul, conj_mul, cls_conj_vertexEquiv,
      cls_swap_slots _ _ (by decide), conj_mul, cls_swap_slots _ _ (by decide),
      cls_swap_slots _ _ (by decide), neg_neg, hκ]
  rw [t1, t2] at key
  rw [Fin.sum_univ_three, key]
  abel

/-- The half-edges at the vertices of a set `S`. -/
def slotsOf (L : Type*) (S : Finset V) : Finset (HalfEdge V L) :=
  (S ×ˢ (Finset.univ : Finset (Fin 3))).map ⟨Sum.inl, Sum.inl_injective⟩

omit [DecidableEq V] [DecidableEq L] [Fintype V] in
theorem mem_slotsOf {S : Finset V} {h : HalfEdge V L} :
    h ∈ slotsOf L S ↔ ∃ v ∈ S, ∃ i, h = Sum.inl (v, i) := by
  simp only [slotsOf, Finset.mem_map, Finset.mem_product, Finset.mem_univ, and_true,
    Function.Embedding.coeFn_mk, Prod.exists]
  constructor
  · rintro ⟨v, i, hv, rfl⟩; exact ⟨v, hv, i, rfl⟩
  · rintro ⟨v, hv, i, rfl⟩; exact ⟨v, i, hv, rfl⟩

omit [DecidableEq V] [DecidableEq L] [Fintype V] in
theorem sum_slotsOf {M : Type*} [AddCommMonoid M] (S : Finset V) (f : HalfEdge V L → M) :
    ∑ h ∈ slotsOf L S, f h = ∑ v ∈ S, ∑ i : Fin 3, f (Sum.inl (v, i)) := by
  rw [slotsOf, Finset.sum_map, Finset.sum_product]
  rfl

/-- The Kirchhoff law on a set of half-edges closed under the pairing: the two ends of each edge
cancel. -/
theorem kirchhoff_sum [Invertible (2 : R)] (hloop : D.pair (Sum.inl (n, 1)) = Sum.inl (n, 2))
    (T : Finset (HalfEdge V L)) (hT : ∀ h ∈ T, D.pair h ∈ T) (hn1 : Sum.inl (n, 1) ∉ T)
    (hn2 : Sum.inl (n, 2) ∉ T) :
    ∑ h ∈ T, (D.conj (swap h (Sum.inl (n, 2)))).cls R = 0 := by
  have h1 : ∑ h ∈ T, (D.conj (swap h (Sum.inl (n, 2)))).cls R
      = ∑ h ∈ T, (D.conj (swap (D.pair h) (Sum.inl (n, 2)))).cls R := by
    refine (Finset.sum_bij (fun h _ => D.pair h) (fun h hh => hT h hh)
      (fun a _ b _ hab => D.pair_injective hab)
      (fun b hb => ⟨D.pair b, hT b hb, D.pair_pair b⟩) (fun h _ => rfl)).symm
  have h2 : ∑ h ∈ T, (D.conj (swap (D.pair h) (Sum.inl (n, 2)))).cls R
      = - ∑ h ∈ T, (D.conj (swap h (Sum.inl (n, 2)))).cls R := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun h hh => kirchhoff_pair D hloop h ?_ ?_
    · rintro rfl; exact hn1 hh
    · rintro rfl; exact hn2 hh
  have h3 : (2 : R) • ∑ h ∈ T, (D.conj (swap h (Sum.inl (n, 2)))).cls R = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h1, h2]
    exact neg_add_cancel _
  have := congrArg (fun x => (⅟2 : R) • x) h3
  simpa [smul_smul] using this

/-- The Kirchhoff law for a set `S` of vertices not containing the loop vertex `n`: moving `n`
onto the edges that leave `S` gives classes with sum zero. -/
theorem kirchhoff_boundary [Invertible (2 : R)]
    (hloop : D.pair (Sum.inl (n, 1)) = Sum.inl (n, 2)) (S : Finset V) (hS : n ∉ S) :
    ∑ h ∈ (slotsOf L S).filter (fun h => D.pair h ∉ slotsOf L S),
      (D.conj (swap h (Sum.inl (n, 2)))).cls R = 0 := by
  have hnot : ∀ i, Sum.inl (n, i) ∉ slotsOf L S := fun i hi => by
    obtain ⟨v, hv, j, hj⟩ := mem_slotsOf.mp hi
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hj
    exact hS (hj.1 ▸ hv)
  have htot : ∑ h ∈ slotsOf L S, (D.conj (swap h (Sum.inl (n, 2)))).cls R = 0 := by
    rw [sum_slotsOf]
    refine Finset.sum_eq_zero fun v hv => kirchhoff_vertex D hloop ?_
    rintro rfl; exact hS hv
  have hint : ∑ h ∈ (slotsOf L S).filter (fun h => D.pair h ∈ slotsOf L S),
      (D.conj (swap h (Sum.inl (n, 2)))).cls R = 0 := by
    refine kirchhoff_sum D hloop _ (fun h hh => ?_) (fun h => hnot 1 (Finset.mem_filter.mp h).1)
      (fun h => hnot 2 (Finset.mem_filter.mp h).1)
    rw [Finset.mem_filter] at hh ⊢
    exact ⟨hh.2, by rw [D.pair_pair]; exact hh.1⟩
  rw [← Finset.sum_filter_add_sum_filter_not (slotsOf L S) (fun h => D.pair h ∈ slotsOf L S),
    hint, zero_add] at htot
  exact htot

end kirchhoff

end Diagram

end Jacobi

namespace Jacobi

open Equiv

namespace Diagram

variable {V L : Type*} [DecidableEq V] [DecidableEq L]

/-- Independence of the marked vertex along an edge joining slots `0`. -/
theorem marked_eq_of_pair_zero {M : Type*} [AddCommGroup M] (hM : ∀ x : M, x + x = 0 → x = 0)
    (F : Diagram V L → V → M)
    (h_rel : ∀ (D : Diagram V L) (f : Perm V) (v : V), F (D.conj (vertexEquiv L f)) (f v) = F D v)
    (h_as : ∀ (D : Diagram V L) (v w : V) (i j : Fin 3), i ≠ j →
      F (D.conj (swap (Sum.inl (w, i)) (Sum.inl (w, j)))) v = - F D v)
    (h_kir : ∀ (D : Diagram V L) (v n : V), v ≠ n → D.pair (Sum.inl (n, 1)) = Sum.inl (n, 2) →
      ∑ i : Fin 3, F (D.conj (swap (Sum.inl (v, i)) (Sum.inl (n, 2)))) v = 0)
    (D : Diagram V L) {v w : V} (hvw : v ≠ w) (h : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    F D v = F D w := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_swapHom _ (injective_six (L := L) hvw)
  set P : Perm (Fin 6) → M := fun g => F (D.conj (φ g)) v with hP
  -- AS at the two vertices
  have hslot : ∀ a b : Fin 6, a ≠ b → (a.val < 3 ↔ b.val < 3) → ∀ g, P (swap a b * g) = - P g := by
    intro a b hab hblock g
    simp only [hP, map_mul, conj_mul, hφ]
    fin_cases a <;> fin_cases b <;>
      first
        | exact absurd rfl hab
        | exact absurd hblock (by decide)
        | exact h_as _ _ _ _ _ (by decide)
  -- the two halves of the edge may be exchanged
  have hκ : ∀ g, P (g * swap 0 3) = P g := by
    intro g
    simp only [hP, map_mul, conj_mul, hφ]
    have : D.conj (swap (Sum.inl (v, 0)) (Sum.inl (w, 0))) = D := by
      have := D.conj_swap_self_pair (Sum.inl (v, 0)); rwa [h] at this
    simp [this]
  -- Kirchhoff at `v` with `w` moving
  have hkir' : ∀ hk : Perm (Fin 6), hk 0 = 4 → hk 3 = 5 →
      P (swap 0 5 * hk) + P (swap 1 5 * hk) + P (swap 2 5 * hk) = 0 := by
    intro hk h0 h3
    have hloop : (D.conj (φ hk)).pair (Sum.inl (w, 1)) = Sum.inl (w, 2) := by
      have e1 : φ hk (Sum.inl (v, 0)) = Sum.inl (w, 1) := by
        have := hφ' hk 0; rw [h0] at this; simpa using this
      have e2 : φ hk (Sum.inl (w, 0)) = Sum.inl (w, 2) := by
        have := hφ' hk 3; rw [h3] at this; simpa using this
      rw [map_pair, ← e1, Equiv.symm_apply_apply, h, e2]
    have := h_kir (D.conj (φ hk)) v w hvw hloop
    rw [Fin.sum_univ_three] at this
    simpa [hP, map_mul, conj_mul, hφ] using this
  -- the value at `w`
  have hw : F D w = P (swap 0 3 * swap 1 4 * swap 2 5) := by
    have := h_rel D (swap v w) w
    rw [swap_apply_right, vertexEquiv_swap] at this
    rw [← this]
    simp only [hP, map_mul, hφ]
    rfl
  have hv : F D v = P 1 := by simp [hP]
  have r1 := hkir' (swap 0 4 * swap 1 4 * swap 2 4 * swap 3 5) (by decide) (by decide)
  have e10 : P (swap 0 5 * (swap 0 4 * swap 1 4 * swap 2 4 * swap 3 5)) = P (swap 1 4 * swap 2 4) := by
    rw [show (swap 0 5 * (swap 0 4 * swap 1 4 * swap 2 4 * swap 3 5) : Perm (Fin 6)) = (swap 3 5 * (swap 3 4 * ((swap 1 4 * swap 2 4) * swap 0 3))) from by decide, hslot _ _ (by decide) (by decide), hslot _ _ (by decide) (by decide), hκ]
    simp only [neg_neg]
  have e11 : P (swap 1 5 * (swap 0 4 * swap 1 4 * swap 2 4 * swap 3 5)) = - P (swap 2 4) := by
    rw [show (swap 1 5 * (swap 0 4 * swap 1 4 * swap 2 4 * swap 3 5) : Perm (Fin 6)) = (swap 3 5 * (swap 3 4 * (swap 0 1 * ((swap 2 4) * swap 0 3)))) from by decide, hslot _ _ (by decide) (by decide), hslot _ _ (by decide) (by decide), hslot _ _ (by decide) (by decide), hκ]
    simp only [neg_neg]
  have e12 : P (swap 2 5 * (swap 0 4 * swap 1 4 * swap 2 4 * swap 3 5)) = P 1 := by
    rw [show (swap 2 5 * (swap 0 4 * swap 1 4 * swap 2 4 * swap 3 5) : Perm (Fin 6)) = (swap 3 5 * (swap 3 4 * (swap 1 2 * (swap 0 1 * (1 * swap 0 3))))) from by decide, hslot _ _ (by decide) (by decide), hslot _ _ (by decide) (by decide), hslot _ _ (by decide) (by decide), hslot _ _ (by decide) (by decide), hκ]
    simp only [neg_neg]
  rw [e10, e11, e12] at r1
  have r2 := hkir' (swap 0 4 * swap 1 4 * swap 2 4 * swap 3 5 * swap 4 5) (by decide) (by decide)
  have e20 : P (swap 0 5 * (swap 0 4 * swap 1 4 * swap 2 4 * swap 3 5 * swap 4 5)) = P (swap 1 4 * swap 2 4 * swap 4 5) := by
    rw [show (swap 0 5 * (swap 0 4 * swap 1 4 * swap 2 4 * swap 3 5 * swap 4 5) : Perm (Fin 6)) = (swap 3 5 * (swap 3 4 * ((swap 1 4 * swap 2 4 * swap 4 5) * swap 0 3))) from by decide, hslot _ _ (by decide) (by decide), hslot _ _ (by decide) (by decide), hκ]
    simp only [neg_neg]
  have e21 : P (swap 1 5 * (swap 0 4 * swap 1 4 * swap 2 4 * swap 3 5 * swap 4 5)) = - P (swap 2 4 * swap 4 5) := by
    rw [show (swap 1 5 * (swap 0 4 * swap 1 4 * swap 2 4 * swap 3 5 * swap 4 5) : Perm (Fin 6)) = (swap 3 5 * (swap 3 4 * (swap 0 1 * ((swap 2 4 * swap 4 5) * swap 0 3)))) from by decide, hslot _ _ (by decide) (by decide), hslot _ _ (by decide) (by decide), hslot _ _ (by decide) (by decide), hκ]
    simp only [neg_neg]
  have e22 : P (swap 2 5 * (swap 0 4 * swap 1 4 * swap 2 4 * swap 3 5 * swap 4 5)) = - P 1 := by
    rw [show (swap 2 5 * (swap 0 4 * swap 1 4 * swap 2 4 * swap 3 5 * swap 4 5) : Perm (Fin 6)) = (swap 3 4 * (swap 1 2 * (swap 0 1 * (1 * swap 0 3)))) from by decide, hslot _ _ (by decide) (by decide), hslot _ _ (by decide) (by decide), hslot _ _ (by decide) (by decide), hκ]
    simp only [neg_neg]
  rw [e20, e21, e22] at r2
  have r3 := hkir' (swap 0 4 * swap 1 4 * swap 2 3 * swap 3 5) (by decide) (by decide)
  have e30 : P (swap 0 5 * (swap 0 4 * swap 1 4 * swap 2 3 * swap 3 5)) = P (swap 0 3 * swap 1 4 * swap 2 5) := by
    rw [show (swap 0 5 * (swap 0 4 * swap 1 4 * swap 2 3 * swap 3 5) : Perm (Fin 6)) = (swap 3 5 * (swap 3 4 * (swap 0 3 * swap 1 4 * swap 2 5))) from by decide, hslot _ _ (by decide) (by decide), hslot _ _ (by decide) (by decide)]
    simp only [neg_neg]
  have e31 : P (swap 1 5 * (swap 0 4 * swap 1 4 * swap 2 3 * swap 3 5)) = P (swap 2 4 * swap 4 5) := by
    rw [show (swap 1 5 * (swap 0 4 * swap 1 4 * swap 2 3 * swap 3 5) : Perm (Fin 6)) = (swap 3 4 * (swap 0 1 * ((swap 2 4 * swap 4 5) * swap 0 3))) from by decide, hslot _ _ (by decide) (by decide), hslot _ _ (by decide) (by decide), hκ]
    simp only [neg_neg]
  have e32 : P (swap 2 5 * (swap 0 4 * swap 1 4 * swap 2 3 * swap 3 5)) = - P (swap 2 4) := by
    rw [show (swap 2 5 * (swap 0 4 * swap 1 4 * swap 2 3 * swap 3 5) : Perm (Fin 6)) = (swap 3 4 * (swap 1 2 * (swap 0 1 * ((swap 2 4) * swap 0 3)))) from by decide, hslot _ _ (by decide) (by decide), hslot _ _ (by decide) (by decide), hslot _ _ (by decide) (by decide), hκ]
    simp only [neg_neg]
  rw [e30, e31, e32] at r3
  have r4 := hkir' (swap 0 4 * swap 1 3 * swap 2 4 * swap 3 5 * swap 4 5) (by decide) (by decide)
  have e40 : P (swap 0 5 * (swap 0 4 * swap 1 3 * swap 2 4 * swap 3 5 * swap 4 5)) = - P (swap 0 3 * swap 1 4 * swap 2 5) := by
    rw [show (swap 0 5 * (swap 0 4 * swap 1 3 * swap 2 4 * swap 3 5 * swap 4 5) : Perm (Fin 6)) = (swap 3 4 * (swap 0 3 * swap 1 4 * swap 2 5)) from by decide, hslot _ _ (by decide) (by decide)]
  have e41 : P (swap 1 5 * (swap 0 4 * swap 1 3 * swap 2 4 * swap 3 5 * swap 4 5)) = P (swap 1 4 * swap 2 4 * swap 4 5) := by
    rw [show (swap 1 5 * (swap 0 4 * swap 1 3 * swap 2 4 * swap 3 5 * swap 4 5) : Perm (Fin 6)) = (swap 3 4 * (swap 0 1 * ((swap 1 4 * swap 2 4 * swap 4 5) * swap 0 3))) from by decide, hslot _ _ (by decide) (by decide), hslot _ _ (by decide) (by decide), hκ]
    simp only [neg_neg]
  have e42 : P (swap 2 5 * (swap 0 4 * swap 1 3 * swap 2 4 * swap 3 5 * swap 4 5)) = - P (swap 1 4 * swap 2 4) := by
    rw [show (swap 2 5 * (swap 0 4 * swap 1 3 * swap 2 4 * swap 3 5 * swap 4 5) : Perm (Fin 6)) = (swap 3 4 * (swap 1 2 * (swap 0 1 * ((swap 1 4 * swap 2 4) * swap 0 3)))) from by decide, hslot _ _ (by decide) (by decide), hslot _ _ (by decide) (by decide), hslot _ _ (by decide) (by decide), hκ]
    simp only [neg_neg]
  rw [e40, e41, e42] at r4
  rw [hv, hw]
  have key : P 1 + P 1 - (P (swap 0 3 * swap 1 4 * swap 2 5) + P (swap 0 3 * swap 1 4 * swap 2 5))
      = 0 := by
    have e : P 1 + P 1 - (P (swap 0 3 * swap 1 4 * swap 2 5) + P (swap 0 3 * swap 1 4 * swap 2 5))
        = (P (swap 1 4 * swap 2 4) + -P (swap 2 4) + P 1)
          - (P (swap 1 4 * swap 2 4 * swap 4 5) + -P (swap 2 4 * swap 4 5) + -P 1)
          - (P (swap 0 3 * swap 1 4 * swap 2 5) + P (swap 2 4 * swap 4 5) + -P (swap 2 4))
          + (-P (swap 0 3 * swap 1 4 * swap 2 5) + P (swap 1 4 * swap 2 4 * swap 4 5)
            + -P (swap 1 4 * swap 2 4)) := by abel
    rw [e, r1, r2, r3, r4]; simp
  have := hM (P 1 - P (swap 0 3 * swap 1 4 * swap 2 5)) (by
    rw [sub_add_sub_comm, key])
  exact sub_eq_zero.mp this

/-- A function of diagrams that changes sign under transpositions of two slots of `u` is
multiplied by the sign under any permutation of the slots of `u`. -/
theorem map_conj_slotPerm {M : Type*} [AddCommGroup M] (G : Diagram V L → M) (u : V)
    (hG : ∀ (D : Diagram V L) (i j : Fin 3), i ≠ j →
      G (D.conj (swap (Sum.inl (u, i)) (Sum.inl (u, j)))) = - G D)
    (σ : Perm (Fin 3)) (D : Diagram V L) :
    G (D.conj (slotPerm L u σ)) = ((Perm.sign σ : ℤˣ) : ℤ) • G D := by
  induction σ using Perm.swap_induction_on generalizing D with
  | one => simp
  | swap_mul f x y hxy ih =>
    rw [slotPerm_mul, conj_mul, slotPerm_swap, hG _ _ _ hxy, ih, Perm.sign_mul,
      Perm.sign_swap hxy]
    simp

/-- Independence of the marked vertex along an edge. -/
theorem marked_eq_of_pair {M : Type*} [AddCommGroup M] (hM : ∀ x : M, x + x = 0 → x = 0)
    (F : Diagram V L → V → M)
    (h_rel : ∀ (D : Diagram V L) (f : Perm V) (v : V), F (D.conj (vertexEquiv L f)) (f v) = F D v)
    (h_as : ∀ (D : Diagram V L) (v w : V) (i j : Fin 3), i ≠ j →
      F (D.conj (swap (Sum.inl (w, i)) (Sum.inl (w, j)))) v = - F D v)
    (h_kir : ∀ (D : Diagram V L) (v n : V), v ≠ n → D.pair (Sum.inl (n, 1)) = Sum.inl (n, 2) →
      ∑ i : Fin 3, F (D.conj (swap (Sum.inl (v, i)) (Sum.inl (n, 2)))) v = 0)
    (D : Diagram V L) {v w : V} (hvw : v ≠ w) {i j : Fin 3}
    (h : D.pair (Sum.inl (v, i)) = Sum.inl (w, j)) : F D v = F D w := by
  set g : Perm (HalfEdge V L) := slotPerm L v (Equiv.subRight i) * slotPerm L w (Equiv.subRight j)
    with hg
  have hgw : ∀ k, g (Sum.inl (w, k)) = Sum.inl (w, k - j) := fun k => by
    simp [hg, slotPerm_inl_of_ne hvw.symm]
  have hgv : ∀ k, g (Sum.inl (v, k)) = Sum.inl (v, k - i) := fun k => by
    simp [hg, slotPerm_inl_of_ne hvw]
  have hF : ∀ x, F (D.conj g) x = F D x := fun x => by
    rw [hg, conj_mul, map_conj_slotPerm (fun D => F D x) v (fun D i j hij => h_as D x v i j hij),
      map_conj_slotPerm (fun D => F D x) w (fun D i j hij => h_as D x w i j hij),
      sign_subRight, sign_subRight]
    simp
  have hE : (D.conj g).pair (Sum.inl (v, 0)) = Sum.inl (w, 0) := by
    have : g.symm (Sum.inl (v, 0)) = Sum.inl (v, i) := by
      rw [Equiv.symm_apply_eq, hgv]; simp
    rw [map_pair, this, h, hgw]; simp
  rw [← hF v, ← hF w]
  exact marked_eq_of_pair_zero hM F h_rel h_as h_kir (D.conj g) hvw hE

/-- Independence of the marked vertex inside a connected component. -/
theorem marked_eq_of_linked {M : Type*} [AddCommGroup M] (hM : ∀ x : M, x + x = 0 → x = 0)
    (F : Diagram V L → V → M)
    (h_rel : ∀ (D : Diagram V L) (f : Perm V) (v : V), F (D.conj (vertexEquiv L f)) (f v) = F D v)
    (h_as : ∀ (D : Diagram V L) (v w : V) (i j : Fin 3), i ≠ j →
      F (D.conj (swap (Sum.inl (w, i)) (Sum.inl (w, j)))) v = - F D v)
    (h_kir : ∀ (D : Diagram V L) (v n : V), v ≠ n → D.pair (Sum.inl (n, 1)) = Sum.inl (n, 2) →
      ∑ i : Fin 3, F (D.conj (swap (Sum.inl (v, i)) (Sum.inl (n, 2)))) v = 0)
    (D : Diagram V L) {v w : V} (h : D.Linked (Sum.inl v) (Sum.inl w)) : F D v = F D w := by
  -- the value attached to a vertex or a leg: legs take the value of the vertex they hang on
  let G : V ⊕ L → M := fun a => match a with
    | Sum.inl u => F D u
    | Sum.inr l => match D.pair (Sum.inr l) with
      | Sum.inl (u, _) => F D u
      | Sum.inr _ => 0
  have hG : ∀ a b, D.Adj a b → G a = G b := by
    rintro a b ⟨x, rfl, rfl⟩
    rcases x with ⟨u, i⟩ | l
    · rcases hx : D.pair (Sum.inl (u, i)) with ⟨u', i'⟩ | l'
      · by_cases huu : u = u'
        · subst huu; rfl
        · exact marked_eq_of_pair hM F h_rel h_as h_kir D huu hx
      · have : D.pair (Sum.inr l') = Sum.inl (u, i) := by rw [← hx, D.pair_pair]
        simp only [vertexOf, G, this]
    · rcases hx : D.pair (Sum.inr l) with ⟨u', i'⟩ | l'
      · simp only [vertexOf, G, hx]
      · have : D.pair (Sum.inr l') = Sum.inr l := by rw [← hx, D.pair_pair]
        simp only [vertexOf, G, hx, this]
  have : ∀ a b, D.Linked a b → G a = G b := by
    intro a b hab
    induction hab with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (hG _ _ hbc)
  exact this _ _ h

/-- IHX at the marked vertex: for an edge joining slot `0` of `v` to slot `0` of the marked
vertex `w`, the value is the sum of the values on the two other diagrams of the IHX relation.
This is the Kirchhoff law at `w` for the vertex `v`, moved along the three edges at `w`. -/
theorem marked_ihx {M : Type*} [AddCommGroup M] (F : Diagram V L → V → M)
    (h_as : ∀ (D : Diagram V L) (v w : V) (i j : Fin 3), i ≠ j →
      F (D.conj (swap (Sum.inl (w, i)) (Sum.inl (w, j)))) v = - F D v)
    (h_kir : ∀ (D : Diagram V L) (v n : V), v ≠ n → D.pair (Sum.inl (n, 1)) = Sum.inl (n, 2) →
      ∑ i : Fin 3, F (D.conj (swap (Sum.inl (v, i)) (Sum.inl (n, 2)))) v = 0)
    (D : Diagram V L) {v w : V} (hvw : v ≠ w) (h : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    F D w = F (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) w
      + F (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) w := by
  obtain ⟨φ, hφ, -⟩ := exists_swapHom _ (injective_six (L := L) hvw)
  -- the diagram in which `v` is a loop vertex hanging on the former partner of `(v, 1)`
  set g0 : Perm (HalfEdge V L) :=
    swap (Sum.inl (v, 0)) (Sum.inl (v, 1)) * swap (Sum.inl (v, 2)) (Sum.inl (w, 0)) with hg0
  have hloop : (D.conj g0).pair (Sum.inl (v, 1)) = Sum.inl (v, 2) := by
    have a1 : swap (Sum.inl (v, 2) : HalfEdge V L) (Sum.inl (w, 0)) (Sum.inl (v, 0))
        = Sum.inl (v, 0) := swap_apply_of_ne_of_ne (by simp) (by simp [hvw])
    have a2 : swap (Sum.inl (v, 0) : HalfEdge V L) (Sum.inl (v, 1)) (Sum.inl (v, 2))
        = Sum.inl (v, 2) := swap_apply_of_ne_of_ne (by simp) (by simp)
    have e1 : g0.symm (Sum.inl (v, 1)) = Sum.inl (v, 0) := by
      rw [Equiv.symm_apply_eq, hg0, Perm.mul_apply, a1, swap_apply_left]
    have e2 : g0 (Sum.inl (w, 0)) = Sum.inl (v, 2) := by
      rw [hg0, Perm.mul_apply, swap_apply_right, a2]
    rw [map_pair, e1, h, e2]
  have key := h_kir (D.conj g0) w v hvw.symm hloop
  rw [Fin.sum_univ_three] at key
  have e0 : swap (Sum.inl (w, 0)) (Sum.inl (v, 2)) * g0
      = swap (Sum.inl (v, 0)) (Sum.inl (v, 1)) (α := HalfEdge V L) := by
    have := congrArg φ (show swap (3 : Fin 6) 2 * (swap 0 1 * swap 2 3) = swap 0 1 by decide)
    simpa [hφ] using this
  have e1 : swap (Sum.inl (w, 1)) (Sum.inl (v, 2)) * g0
      = (swap (Sum.inl (v, 0)) (Sum.inl (v, 1)) * (swap (Sum.inl (w, 0)) (Sum.inl (w, 1))
        * swap (Sum.inl (v, 2)) (Sum.inl (w, 1))) : Perm (HalfEdge V L)) := by
    have := congrArg φ (show swap (4 : Fin 6) 2 * (swap 0 1 * swap 2 3)
      = swap 0 1 * (swap 3 4 * swap 2 4) by decide)
    simpa [hφ] using this
  have e2 : swap (Sum.inl (w, 2)) (Sum.inl (v, 2)) * g0
      = (swap (Sum.inl (v, 0)) (Sum.inl (v, 1)) * (swap (Sum.inl (w, 0)) (Sum.inl (w, 2))
        * swap (Sum.inl (v, 2)) (Sum.inl (w, 2))) : Perm (HalfEdge V L)) := by
    have := congrArg φ (show swap (5 : Fin 6) 2 * (swap 0 1 * swap 2 3)
      = swap 0 1 * (swap 3 5 * swap 2 5) by decide)
    simpa [hφ] using this
  rw [← conj_mul, ← conj_mul, ← conj_mul, e0, e1, e2, conj_mul, conj_mul, conj_mul, conj_mul,
    h_as _ _ _ _ _ (by decide), h_as _ _ _ _ _ (by decide), h_as _ _ _ _ _ (by decide),
    h_as _ _ _ _ _ (by decide), h_as _ _ _ _ _ (by decide), neg_neg, neg_neg] at key
  rw [neg_add_eq_sub, sub_add_eq_add_sub, sub_eq_zero] at key
  exact key.symm

end Diagram

end Jacobi

end
