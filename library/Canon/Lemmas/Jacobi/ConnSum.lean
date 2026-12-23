import Canon.Lemmas.Jacobi.Sum
import Canon.Lemmas.Jacobi.Slide
import Canon.Lemmas.Jacobi.Connected
import Canon.Jacobi.Connected

/-!
# The connected sum of uni-trivalent graphs: lemmas

The pairing of a connected sum and its behaviour under the moves of the relations; for graphs
without legs, the class of the connected sum of two connected graphs does not depend on the two
half-edges along which it is taken (CDM, Theorem 7.2.1), and respects renaming, AS and IHX in each
summand; the connected sum of two connected graphs is connected unless both cut edges are
bridges, in which case the classes of the summands vanish.
-/

noncomputable section

namespace Jacobi

open Equiv

namespace Diagram

variable {V W U L M N V' W' L' M' : Type*}

/-- The first half-edge of a graph on a nonempty standard set of vertices: the half-edge number
`0` of the vertex `0`. -/
def firstHalfEdge (n : ℕ) (L : Type*) : HalfEdge (Fin (n + 1)) L :=
  Sum.inl (0, 0)

section pairing

variable [DecidableEq V] [DecidableEq W] [DecidableEq L] [DecidableEq M]

/-- In a connected sum the first cut half-edge is joined to the former partner of the second. -/
theorem connSum_pair_inl_self (D : Diagram V L) (E : Diagram W M) (x : HalfEdge V L)
    (y : HalfEdge W M) :
    (connSum D E x y).pair (sumEquiv V W L M (Sum.inl x)) =
      sumEquiv V W L M (Sum.inr (E.pair y)) := by
  rw [connSum, map_pair, symm_swap, swap_apply_left, sum_pair_inr, swap_apply_of_ne_of_ne]
  · simp
  · simpa using E.pair_ne y

/-- In a connected sum the second cut half-edge is joined to the former partner of the first. -/
theorem connSum_pair_inr_self (D : Diagram V L) (E : Diagram W M) (x : HalfEdge V L)
    (y : HalfEdge W M) :
    (connSum D E x y).pair (sumEquiv V W L M (Sum.inr y)) =
      sumEquiv V W L M (Sum.inl (D.pair x)) := by
  rw [connSum, map_pair, symm_swap, swap_apply_right, sum_pair_inl, swap_apply_of_ne_of_ne]
  · simpa using D.pair_ne x
  · simp

/-- In a connected sum the edges of the first summand other than the cut one are kept. -/
theorem connSum_pair_inl_of_ne (D : Diagram V L) (E : Diagram W M) (x : HalfEdge V L)
    (y : HalfEdge W M) {z : HalfEdge V L} (hz : z ≠ x) (hz' : z ≠ D.pair x) :
    (connSum D E x y).pair (sumEquiv V W L M (Sum.inl z)) =
      sumEquiv V W L M (Sum.inl (D.pair z)) := by
  have hz'' : D.pair z ≠ x := fun h => hz' (by rw [← h, D.pair_pair])
  have h1 : swap (sumEquiv V W L M (Sum.inl x)) (sumEquiv V W L M (Sum.inr y))
      (sumEquiv V W L M (Sum.inl z)) = sumEquiv V W L M (Sum.inl z) :=
    swap_apply_of_ne_of_ne (by simpa using hz) (by simp)
  have h2 : swap (sumEquiv V W L M (Sum.inl x)) (sumEquiv V W L M (Sum.inr y))
      (sumEquiv V W L M (Sum.inl (D.pair z))) = sumEquiv V W L M (Sum.inl (D.pair z)) :=
    swap_apply_of_ne_of_ne (by simpa using hz'') (by simp)
  rw [connSum, map_pair, symm_swap, h1, sum_pair_inl, h2]

/-- In a connected sum the edges of the second summand other than the cut one are kept. -/
theorem connSum_pair_inr_of_ne (D : Diagram V L) (E : Diagram W M) (x : HalfEdge V L)
    (y : HalfEdge W M) {z : HalfEdge W M} (hz : z ≠ y) (hz' : z ≠ E.pair y) :
    (connSum D E x y).pair (sumEquiv V W L M (Sum.inr z)) =
      sumEquiv V W L M (Sum.inr (E.pair z)) := by
  have hz'' : E.pair z ≠ y := fun h => hz' (by rw [← h, E.pair_pair])
  have h1 : swap (sumEquiv V W L M (Sum.inl x)) (sumEquiv V W L M (Sum.inr y))
      (sumEquiv V W L M (Sum.inr z)) = sumEquiv V W L M (Sum.inr z) :=
    swap_apply_of_ne_of_ne (by simp) (by simpa using hz)
  have h2 : swap (sumEquiv V W L M (Sum.inl x)) (sumEquiv V W L M (Sum.inr y))
      (sumEquiv V W L M (Sum.inr (E.pair z))) = sumEquiv V W L M (Sum.inr (E.pair z)) :=
    swap_apply_of_ne_of_ne (by simp) (by simpa using hz'')
  rw [connSum, map_pair, symm_swap, h1, sum_pair_inr, h2]

end pairing


section natural

variable [DecidableEq V] [DecidableEq W] [DecidableEq L] [DecidableEq M] [DecidableEq V']
  [DecidableEq W']

/-- Renaming the vertices of the first summand of a connected sum. -/
theorem connSum_relabel_left (D : Diagram V L) (E : Diagram W M) (f : V ≃ V')
    (x : HalfEdge V L) (y : HalfEdge W M) :
    connSum (D.relabel f) E (vertexEquiv L f x) y =
      (connSum D E x y).relabel (Equiv.sumCongr f (Equiv.refl W)) := by
  rw [connSum, connSum, sum_relabel_left, relabel_conj_swap]
  congr 2
  · rcases x with ⟨v, i⟩ | l <;> rfl
  · rcases y with ⟨v, i⟩ | l <;> rfl

/-- Renaming the vertices of the second summand of a connected sum. -/
theorem connSum_relabel_right (D : Diagram V L) (E : Diagram W M) (f : W ≃ W')
    (x : HalfEdge V L) (y : HalfEdge W M) :
    connSum D (E.relabel f) x (vertexEquiv M f y) =
      (connSum D E x y).relabel (Equiv.sumCongr (Equiv.refl V) f) := by
  rw [connSum, connSum, sum_relabel_right, relabel_conj_swap]
  congr 2
  · rcases x with ⟨v, i⟩ | l <;> rfl
  · rcases y with ⟨v, i⟩ | l <;> rfl

/-- An exchange of partners in the first summand, away from the cut half-edge, commutes with
the connected sum. -/
theorem connSum_conj_swap_left (D : Diagram V L) (E : Diagram W M) {a b x : HalfEdge V L}
    (hxa : x ≠ a) (hxb : x ≠ b) (y : HalfEdge W M) :
    connSum (D.conj (swap a b)) E x y =
      (connSum D E x y).conj
        (swap (sumEquiv V W L M (Sum.inl a)) (sumEquiv V W L M (Sum.inl b))) := by
  rw [connSum, connSum, sum_conj_swap_left, ← conj_mul, ← conj_mul]
  congr 1
  by_cases hab : a = b
  · subst hab; rw [swap_self]; rfl
  · exact (Perm.disjoint_swap_swap (by simp [hxa, hxb, hab])).commute

/-- An exchange of partners in the second summand, away from the cut half-edge, commutes with
the connected sum. -/
theorem connSum_conj_swap_right (D : Diagram V L) (E : Diagram W M) (x : HalfEdge V L)
    {a b y : HalfEdge W M} (hya : y ≠ a) (hyb : y ≠ b) :
    connSum D (E.conj (swap a b)) x y =
      (connSum D E x y).conj
        (swap (sumEquiv V W L M (Sum.inr a)) (sumEquiv V W L M (Sum.inr b))) := by
  rw [connSum, connSum, sum_conj_swap_right, ← conj_mul, ← conj_mul]
  congr 1
  by_cases hab : a = b
  · subst hab; rw [swap_self]; rfl
  · exact (Perm.disjoint_swap_swap (by simp [hya, hyb, hab])).commute

/-- The connected sum in the other order is the transport along the exchange of the summands. -/
theorem connSum_comm (D : Diagram V L) (E : Diagram W M) (x : HalfEdge V L) (y : HalfEdge W M) :
    connSum E D y x = (connSum D E x y).map (sumCommEquiv V W L M) := by
  rw [connSum, connSum, sum_comm D E, map_conj_swap, sumCommEquiv_inl, sumCommEquiv_inr, swap_comm]

end natural


section closed

variable [DecidableEq V] [DecidableEq W] [DecidableEq L] [DecidableEq M] [Fintype V] [Fintype W]
variable {R : Type*} [CommRing R] [Invertible (2 : R)]

omit [DecidableEq V] [DecidableEq W] [DecidableEq L] [DecidableEq M] [Fintype W] in
/-- In the disjoint union with a graph without legs, the half-edges at the vertices of that
graph are paired among themselves. -/
theorem sum_pair_mem_slotsOf_inl [IsEmpty L] (D : Diagram V L) (E : Diagram W M) :
    ∀ h ∈ slotsOf (L ⊕ M) (Finset.univ.map ⟨(Sum.inl : V → V ⊕ W), Sum.inl_injective⟩),
      (D.sum E).pair h ∈
        slotsOf (L ⊕ M) (Finset.univ.map ⟨(Sum.inl : V → V ⊕ W), Sum.inl_injective⟩) := by
  intro h hh
  obtain ⟨v', hv', i, rfl⟩ := mem_slotsOf.mp hh
  obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hv'
  obtain ⟨m, k, hmk⟩ := exists_eq_inl (D.pair (Sum.inl (v, i)))
  have h1 := sum_pair_inl D E (Sum.inl (v, i))
  rw [hmk] at h1
  rw [mem_slotsOf]
  exact ⟨Sum.inl m, Finset.mem_map.mpr ⟨m, Finset.mem_univ _, rfl⟩, k, h1⟩

/-- The class of the connected sum of two graphs without legs depends only on the components
of the two half-edges along which it is taken. -/
theorem cls_connSum_eq_of_linked [IsEmpty L] [IsEmpty M] (D : Diagram V L) (E : Diagram W M)
    {x x' : HalfEdge V L} {y y' : HalfEdge W M} (hx : D.Linked (vertexOf x) (vertexOf x'))
    (hy : E.Linked (vertexOf y) (vertexOf y')) :
    (connSum D E x y).cls R = (connSum D E x' y').cls R := by
  obtain ⟨u, i, rfl⟩ := exists_eq_inl x
  obtain ⟨u', i', rfl⟩ := exists_eq_inl x'
  obtain ⟨n, j, rfl⟩ := exists_eq_inl y
  obtain ⟨n', j', rfl⟩ := exists_eq_inl y'
  exact cls_conj_swap_of_linked (R := R) (D.sum E) _ (sum_pair_mem_slotsOf_inl D E)
    (u := Sum.inl u) (u' := Sum.inl u') (n := Sum.inr n) (n' := Sum.inr n')
    (Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩) (by simp)
    (Linked.sum_inl E hx) (Linked.sum_inr D hy) i i' j j'

/-- The class of the connected sum of two connected graphs without legs does not depend on the
half-edges along which it is taken. -/
theorem cls_connSum_eq [IsEmpty L] [IsEmpty M] {D : Diagram V L} {E : Diagram W M}
    (hD : D.Connected) (hE : E.Connected) (x x' : HalfEdge V L) (y y' : HalfEdge W M) :
    (connSum D E x y).cls R = (connSum D E x' y').cls R :=
  cls_connSum_eq_of_linked D E (hD.2 _ _) (hE.2 _ _)


omit [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W] [DecidableEq L] [DecidableEq M] in
/-- Two slots of a trivalent vertex leave a third one. -/
theorem exists_slot_ne (i j : Fin 3) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  revert i j; decide

variable [IsEmpty L] [IsEmpty M] [Fintype V'] [DecidableEq V'] [Fintype W'] [DecidableEq W']

/-- The class of a connected sum of connected graphs without legs is not changed by a renaming
of the vertices of the first summand. -/
theorem cls_connSum_relabel_left {D : Diagram V L} {E : Diagram W M} (hD : D.Connected)
    (hE : E.Connected) (f : V ≃ V') (x' : HalfEdge V' L) (x : HalfEdge V L) (y : HalfEdge W M) :
    (connSum (D.relabel f) E x' y).cls R = (connSum D E x y).cls R := by
  obtain ⟨x0, rfl⟩ := (vertexEquiv L f).surjective x'
  rw [connSum_relabel_left, cls_relabel]
  exact cls_connSum_eq hD hE _ _ _ _

/-- The class of a connected sum of connected graphs without legs is not changed by a renaming
of the vertices of the second summand. -/
theorem cls_connSum_relabel_right {D : Diagram V L} {E : Diagram W M} (hD : D.Connected)
    (hE : E.Connected) (f : W ≃ W') (x : HalfEdge V L) (y' : HalfEdge W' M) (y : HalfEdge W M) :
    (connSum D (E.relabel f) x y').cls R = (connSum D E x y).cls R := by
  obtain ⟨y0, rfl⟩ := (vertexEquiv M f).surjective y'
  rw [connSum_relabel_right, cls_relabel]
  exact cls_connSum_eq hD hE _ _ _ _

/-- AS in the first summand of a connected sum of connected graphs without legs. -/
theorem cls_connSum_swap_slots_left {D : Diagram V L} {E : Diagram W M} (hD : D.Connected)
    (hE : E.Connected) (v : V) {i j : Fin 3} (hij : i ≠ j) (x : HalfEdge V L)
    (y : HalfEdge W M) :
    (connSum (D.conj (swap (Sum.inl (v, i)) (Sum.inl (v, j)))) E x y).cls R =
      - (connSum D E x y).cls R := by
  obtain ⟨k, hki, hkj⟩ := exists_slot_ne i j
  rw [cls_connSum_eq (hD.conj_swap_slots v i j) hE x (Sum.inl (v, k)) y y,
    cls_connSum_eq hD hE x (Sum.inl (v, k)) y y,
    connSum_conj_swap_left D E (by simp [hki]) (by simp [hkj])]
  exact cls_swap_slots _ (Sum.inl v) hij

/-- AS in the second summand of a connected sum of connected graphs without legs. -/
theorem cls_connSum_swap_slots_right {D : Diagram V L} {E : Diagram W M} (hD : D.Connected)
    (hE : E.Connected) (w : W) {i j : Fin 3} (hij : i ≠ j) (x : HalfEdge V L)
    (y : HalfEdge W M) :
    (connSum D (E.conj (swap (Sum.inl (w, i)) (Sum.inl (w, j)))) x y).cls R =
      - (connSum D E x y).cls R := by
  obtain ⟨k, hki, hkj⟩ := exists_slot_ne i j
  rw [cls_connSum_eq hD (hE.conj_swap_slots w i j) x x y (Sum.inl (w, k)),
    cls_connSum_eq hD hE x x y (Sum.inl (w, k)),
    connSum_conj_swap_right D E x (by simp [hki]) (by simp [hkj])]
  exact cls_swap_slots _ (Sum.inr w) hij

/-- IHX in the first summand of a connected sum of connected graphs without legs. -/
theorem cls_connSum_ihx_left {D : Diagram V L} {E : Diagram W M} (hD : D.Connected)
    (hE : E.Connected) {v w : V} (hvw : v ≠ w) (h : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (x : HalfEdge V L) (y : HalfEdge W M) :
    (connSum D E x y).cls R =
      (connSum (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) E x y).cls R +
        (connSum (D.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) E x y).cls R := by
  rw [cls_connSum_eq hD hE x (Sum.inl (v, 1)) y y,
    cls_connSum_eq (hD.conj_swap_ihx h (by decide) (by decide)) hE x (Sum.inl (v, 1)) y y,
    cls_connSum_eq (hD.conj_swap_ihx h (by decide) (by decide)) hE x (Sum.inl (v, 1)) y y,
    connSum_conj_swap_left D E (by simp) (by simp [hvw]),
    connSum_conj_swap_left D E (by simp) (by simp [hvw])]
  refine cls_ihx _ (fun h' => hvw (Sum.inl_injective h')) ?_
  have h1 := connSum_pair_inl_of_ne D E (Sum.inl (v, 1)) y (z := Sum.inl (v, 0)) (by simp)
    (fun h' => by
      rw [h', D.pair_pair] at h
      simp at h)
  rw [h] at h1
  exact h1

/-- IHX in the second summand of a connected sum of connected graphs without legs. -/
theorem cls_connSum_ihx_right {D : Diagram V L} {E : Diagram W M} (hD : D.Connected)
    (hE : E.Connected) {v w : W} (hvw : v ≠ w) (h : E.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (x : HalfEdge V L) (y : HalfEdge W M) :
    (connSum D E x y).cls R =
      (connSum D (E.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) x y).cls R +
        (connSum D (E.conj (swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) x y).cls R := by
  rw [cls_connSum_eq hD hE x x y (Sum.inl (v, 1)),
    cls_connSum_eq hD (hE.conj_swap_ihx h (by decide) (by decide)) x x y (Sum.inl (v, 1)),
    cls_connSum_eq hD (hE.conj_swap_ihx h (by decide) (by decide)) x x y (Sum.inl (v, 1)),
    connSum_conj_swap_right D E x (by simp) (by simp [hvw]),
    connSum_conj_swap_right D E x (by simp) (by simp [hvw])]
  refine cls_ihx _ (fun h' => hvw (Sum.inr_injective h')) ?_
  have h1 := connSum_pair_inr_of_ne D E x (Sum.inl (v, 1)) (z := Sum.inl (v, 0)) (by simp)
    (fun h' => by
      rw [h', E.pair_pair] at h
      simp at h)
  rw [h] at h1
  exact h1

end closed


section connected

variable [DecidableEq V] [DecidableEq W] [DecidableEq L] [DecidableEq M]

/-- In a connected sum, a vertex of the component of the first cut half-edge in the first
summand is linked to the vertex of that half-edge or to the vertex of its former partner. -/
theorem linked_connSum_inl (D : Diagram V L) (E : Diagram W M) (x : HalfEdge V L)
    (y : HalfEdge W M) {a : V ⊕ L} (h : D.Linked (vertexOf x) a) :
    (connSum D E x y).Linked (Sum.map Sum.inl Sum.inl (vertexOf x)) (Sum.map Sum.inl Sum.inl a) ∨
      (connSum D E x y).Linked (Sum.map Sum.inl Sum.inl (vertexOf (D.pair x)))
        (Sum.map Sum.inl Sum.inl a) := by
  induction h with
  | refl => exact Or.inl (Linked.refl _ _)
  | tail _ hbc ih =>
    obtain ⟨z, rfl, rfl⟩ := hbc
    by_cases hz : z = x
    · subst hz; exact Or.inr (Linked.refl _ _)
    by_cases hz' : z = D.pair x
    · subst hz'; rw [D.pair_pair]; exact Or.inl (Linked.refl _ _)
    have hadj : (connSum D E x y).Linked (Sum.map Sum.inl Sum.inl (vertexOf z))
        (Sum.map Sum.inl Sum.inl (vertexOf (D.pair z))) := by
      rw [← vertexOf_sumEquiv_inl, ← vertexOf_sumEquiv_inl, ← connSum_pair_inl_of_ne D E x y hz hz']
      exact linked_pair _ _
    exact ih.imp (fun h => h.trans hadj) (fun h => h.trans hadj)

/-- In a connected sum, a vertex of the component of the second cut half-edge in the second
summand is linked to the vertex of that half-edge or to the vertex of its former partner. -/
theorem linked_connSum_inr (D : Diagram V L) (E : Diagram W M) (x : HalfEdge V L)
    (y : HalfEdge W M) {a : W ⊕ M} (h : E.Linked (vertexOf y) a) :
    (connSum D E x y).Linked (Sum.map Sum.inr Sum.inr (vertexOf y)) (Sum.map Sum.inr Sum.inr a) ∨
      (connSum D E x y).Linked (Sum.map Sum.inr Sum.inr (vertexOf (E.pair y)))
        (Sum.map Sum.inr Sum.inr a) := by
  induction h with
  | refl => exact Or.inl (Linked.refl _ _)
  | tail _ hbc ih =>
    obtain ⟨z, rfl, rfl⟩ := hbc
    by_cases hz : z = y
    · subst hz; exact Or.inr (Linked.refl _ _)
    by_cases hz' : z = E.pair y
    · subst hz'; rw [E.pair_pair]; exact Or.inl (Linked.refl _ _)
    have hadj : (connSum D E x y).Linked (Sum.map Sum.inr Sum.inr (vertexOf z))
        (Sum.map Sum.inr Sum.inr (vertexOf (E.pair z))) := by
      rw [← vertexOf_sumEquiv_inr, ← vertexOf_sumEquiv_inr, ← connSum_pair_inr_of_ne D E x y hz hz']
      exact linked_pair _ _
    exact ih.imp (fun h => h.trans hadj) (fun h => h.trans hadj)

/-- The connected sum of two connected graphs is connected as soon as the two ends of the cut
edge of the first summand are still linked in it. -/
theorem connSum_connected_of_linked {D : Diagram V L} {E : Diagram W M} (hD : D.Connected)
    (hE : E.Connected) (x : HalfEdge V L) (y : HalfEdge W M)
    (h : (connSum D E x y).Linked (Sum.map Sum.inl Sum.inl (vertexOf x))
      (Sum.map Sum.inl Sum.inl (vertexOf (D.pair x)))) :
    (connSum D E x y).Connected := by
  have hab' : (connSum D E x y).Linked (Sum.map Sum.inl Sum.inl (vertexOf x))
      (Sum.map Sum.inr Sum.inr (vertexOf (E.pair y))) := by
    rw [← vertexOf_sumEquiv_inl, ← vertexOf_sumEquiv_inr, ← connSum_pair_inl_self D E x y]
    exact linked_pair _ _
  have hba' : (connSum D E x y).Linked (Sum.map Sum.inr Sum.inr (vertexOf y))
      (Sum.map Sum.inl Sum.inl (vertexOf (D.pair x))) := by
    rw [← vertexOf_sumEquiv_inl, ← vertexOf_sumEquiv_inr, ← connSum_pair_inr_self D E x y]
    exact linked_pair _ _
  have all : ∀ c, (connSum D E x y).Linked (Sum.map Sum.inl Sum.inl (vertexOf x)) c := by
    have hl : ∀ c0 : V ⊕ L, (connSum D E x y).Linked (Sum.map Sum.inl Sum.inl (vertexOf x))
        (Sum.map Sum.inl Sum.inl c0) := fun c0 =>
      (linked_connSum_inl D E x y (hD.2 (vertexOf x) c0)).elim id (fun h' => h.trans h')
    have hr : ∀ c0 : W ⊕ M, (connSum D E x y).Linked (Sum.map Sum.inl Sum.inl (vertexOf x))
        (Sum.map Sum.inr Sum.inr c0) := fun c0 =>
      (linked_connSum_inr D E x y (hE.2 (vertexOf y) c0)).elim
        (fun h' => (h.trans hba'.symm).trans h') (fun h' => hab'.trans h')
    rintro ((v | w) | (l | m))
    · exact hl (Sum.inl v)
    · exact hr (Sum.inl w)
    · exact hl (Sum.inr l)
    · exact hr (Sum.inr m)
  exact ⟨hD.1.map (Sum.map Sum.inl Sum.inl), fun p q => (all p).symm.trans (all q)⟩

variable [Fintype V] {R : Type*} [CommRing R] [Invertible (2 : R)]

open Classical in
/-- If the connected sum of two connected graphs is not connected, then the cut edge of the
first summand is a bridge, and the class of the first summand vanishes. -/
theorem cls_eq_zero_of_connSum_not_connected [IsEmpty L] {D : Diagram V L} {E : Diagram W M}
    (hD : D.Connected) (hE : E.Connected) (x : HalfEdge V L) (y : HalfEdge W M)
    (hC : ¬ (connSum D E x y).Connected) : D.cls R = 0 := by
  obtain ⟨u, i, rfl⟩ := exists_eq_inl x
  obtain ⟨n, k, hnk⟩ := exists_eq_inl (D.pair (Sum.inl (u, i)))
  have hn : ¬ (connSum D E (Sum.inl (u, i)) y).Linked (Sum.inl (Sum.inl u))
      (Sum.inl (Sum.inl n)) := by
    intro h
    refine hC (connSum_connected_of_linked hD hE _ y ?_)
    rw [hnk]
    exact h
  refine cls_eq_zero_of_bridge D
    (Finset.univ.filter fun v : V =>
      (connSum D E (Sum.inl (u, i)) y).Linked (Sum.inl (Sum.inl u)) (Sum.inl (Sum.inl v)))
    (a := Sum.inl (u, i)) (n := n) (i := k)
    (mem_slotsOf.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Linked.refl _ _⟩, i, rfl⟩)
    ?_ (fun h => hn (Finset.mem_filter.mp h).2) hnk
  intro h hh hne
  obtain ⟨v, hv, j, rfl⟩ := mem_slotsOf.mp hh
  obtain ⟨v', j', hv'⟩ := exists_eq_inl (D.pair (Sum.inl (v, j)))
  have hv1 := (Finset.mem_filter.mp hv).2
  have hne' : (Sum.inl (v, j) : HalfEdge V L) ≠ D.pair (Sum.inl (u, i)) := by
    rw [hnk]
    intro h'
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
    exact hn (h'.1 ▸ hv1)
  have hp := connSum_pair_inl_of_ne D E (Sum.inl (u, i)) y hne hne'
  rw [hv'] at hp
  have hl := linked_pair (connSum D E (Sum.inl (u, i)) y)
    (sumEquiv V W L M (Sum.inl (Sum.inl (v, j))))
  rw [hp] at hl
  rw [hv', mem_slotsOf]
  exact ⟨v', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1.trans hl⟩, j', rfl⟩

end connected


section legs

variable {R : Type*} [CommRing R] [DecidableEq L] [DecidableEq M] [DecidableEq N]

/-- The class of a diagram with renamed legs is the image of its class under the renaming. -/
theorem cls_relabelLegs [Fintype V] (e : L ≃ M) (D : Diagram V L) :
    (D.relabelLegs e).cls R = Space.relabelLegs R e (D.cls R) := by
  rw [cls, cls, Space.relabelLegs_of, relabelLegs_relabel]

/-- The class of a connected diagram lies in the connected part of the space of diagrams. -/
theorem cls_mem_connSubmodule [Fintype V] {D : Diagram V L} (hD : D.Connected) :
    D.cls R ∈ connSubmodule R L :=
  Submodule.subset_span ⟨_, _, hD.relabel _, rfl⟩

end legs

/-- The transport along the exchange of the summands is a renaming of the vertices followed by
a renaming of the legs. -/
theorem map_sumCommEquiv (C : Diagram (V ⊕ W) (L ⊕ M)) :
    C.map (sumCommEquiv V W L M) =
      (C.relabel (Equiv.sumComm V W)).relabelLegs (Equiv.sumComm L M) := by
  rw [relabelLegs, relabel, map_map]
  congr 1
  ext z; rcases z with ⟨v | w, i⟩ | l | m <;> rfl

/-- The transport along the reassociation of three summands is a renaming of the vertices
followed by a renaming of the legs. -/
theorem map_sumAssocEquiv (C : Diagram ((V ⊕ W) ⊕ U) ((L ⊕ M) ⊕ N)) :
    C.map (sumAssocEquiv V W U L M N) =
      (C.relabel (Equiv.sumAssoc V W U)).relabelLegs (Equiv.sumAssoc L M N) := by
  rw [relabelLegs, relabel, map_map]
  congr 1
  ext z; rcases z with ⟨(v | w) | u, i⟩ | (l | m) | n <;> rfl

/-- A renaming of the legs of the first summand, as a bijection of the half-edges of the
disjoint union. -/
theorem sumMapEquiv_legEquiv_refl (e : L ≃ L') :
    sumMapEquiv (legEquiv V e) (Equiv.refl (HalfEdge W M)) =
      legEquiv (V ⊕ W) (Equiv.sumCongr e (Equiv.refl M)) := by
  ext z; rcases z with ⟨v | w, i⟩ | l | m <;> rfl

/-- A renaming of the legs of the second summand, as a bijection of the half-edges of the
disjoint union. -/
theorem sumMapEquiv_refl_legEquiv (e : M ≃ M') :
    sumMapEquiv (Equiv.refl (HalfEdge V L)) (legEquiv W e) =
      legEquiv (V ⊕ W) (Equiv.sumCongr (Equiv.refl L) e) := by
  ext z; rcases z with ⟨v | w, i⟩ | l | m <;> rfl

section assoc

variable [DecidableEq V] [DecidableEq W] [DecidableEq U] [DecidableEq L] [DecidableEq M]
  [DecidableEq N]

/-- Renaming the legs of the first summand of a connected sum. -/
theorem connSum_relabelLegs_left [DecidableEq L'] (D : Diagram V L) (E : Diagram W M)
    (e : L ≃ L')
    (x : HalfEdge V L) (y : HalfEdge W M) :
    connSum (D.relabelLegs e) E (legEquiv V e x) y =
      (connSum D E x y).relabelLegs (Equiv.sumCongr e (Equiv.refl M)) := by
  have h := sum_map D E (legEquiv V e) (Equiv.refl _)
  rw [map_refl, sumMapEquiv_legEquiv_refl] at h
  rw [connSum, connSum, relabelLegs, h, relabelLegs, map_conj_swap]
  congr 2
  · rcases x with ⟨v, i⟩ | l <;> rfl
  · rcases y with ⟨v, i⟩ | l <;> rfl

/-- Renaming the legs of the second summand of a connected sum. -/
theorem connSum_relabelLegs_right [DecidableEq M'] (D : Diagram V L) (E : Diagram W M)
    (e : M ≃ M')
    (x : HalfEdge V L) (y : HalfEdge W M) :
    connSum D (E.relabelLegs e) x (legEquiv W e y) =
      (connSum D E x y).relabelLegs (Equiv.sumCongr (Equiv.refl L) e) := by
  have h := sum_map D E (Equiv.refl _) (legEquiv W e)
  rw [map_refl, sumMapEquiv_refl_legEquiv] at h
  rw [connSum, connSum, relabelLegs, h, relabelLegs, map_conj_swap]
  congr 2
  · rcases x with ⟨v, i⟩ | l <;> rfl
  · rcases y with ⟨v, i⟩ | l <;> rfl

/-- Associativity of the connected sum of graphs: the sum of three graphs along two different
half-edges of the middle one can be formed in either order. -/
theorem connSum_assoc (D : Diagram V L) (E : Diagram W M) (F : Diagram U N) (x : HalfEdge V L)
    {y y' : HalfEdge W M} (hy : y ≠ y') (w : HalfEdge U N) :
    connSum D (connSum E F y' w) x (sumEquiv W U M N (Sum.inl y)) =
      (connSum (connSum D E x y) F (sumEquiv V W L M (Sum.inr y')) w).map
        (sumAssocEquiv V W U L M N) := by
  rw [connSum, connSum, connSum, connSum, sum_conj_swap_right, sum_conj_swap_left, sum_assoc,
    map_conj_swap, map_conj_swap, sumAssocEquiv_inl_inl, sumAssocEquiv_inl_inr,
    sumAssocEquiv_inl_inr, sumAssocEquiv_inr, ← conj_mul, ← conj_mul]
  congr 1
  exact (Perm.disjoint_swap_swap (by simp [hy])).commute

end assoc

section comm

variable [DecidableEq V] [DecidableEq W] [DecidableEq L] [DecidableEq M] [Fintype V] [Fintype W]
variable {R : Type*} [CommRing R]

/-- The class of the connected sum in the other order is the class of the connected sum with
the two sets of legs exchanged. -/
theorem cls_connSum_comm (D : Diagram V L) (E : Diagram W M) (x : HalfEdge V L)
    (y : HalfEdge W M) :
    (connSum E D y x).cls R =
      Space.relabelLegs R (Equiv.sumComm L M) ((connSum D E x y).cls R) := by
  rw [connSum_comm, map_sumCommEquiv, cls_relabelLegs, cls_relabel]

end comm

end Diagram


namespace Space

variable {R : Type*} [CommRing R] {L M N : Type*} [DecidableEq L] [DecidableEq M] [DecidableEq N]

/-- Renaming the legs twice is renaming them along the composite bijection. -/
theorem relabelLegs_relabelLegs (e : L ≃ M) (e' : M ≃ N) (x : Space R L) :
    Space.relabelLegs R e' (Space.relabelLegs R e x) = Space.relabelLegs R (e.trans e') x := by
  have h : (Space.relabelLegs R e').comp (Space.relabelLegs R e) =
      Space.relabelLegs R (e.trans e') := by
    refine Space.hom_ext fun n D => ?_
    rw [LinearMap.comp_apply, Space.relabelLegs_of, Space.relabelLegs_of, Space.relabelLegs_of,
      Diagram.relabelLegs, Diagram.relabelLegs, Diagram.relabelLegs, Diagram.map_map]
    congr 2
    ext z; rcases z with ⟨v, i⟩ | l <;> rfl
  exact LinearMap.congr_fun h x

/-- A renaming of the legs maps the connected part into the connected part. -/
theorem relabelLegs_mem_connSubmodule (e : L ≃ M) {x : Space R L} (hx : x ∈ connSubmodule R L) :
    Space.relabelLegs R e x ∈ connSubmodule R M := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨n, D, hD, rfl⟩
    rw [Space.relabelLegs_of]
    exact Submodule.subset_span ⟨n, _, hD.relabelLegs e, rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro r a _ ha; rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- On spaces of diagrams without legs, the renaming of the legs does not depend on the
bijection between the two empty sets of names. -/
theorem relabelLegs_eq_of_isEmpty [IsEmpty L] (e e' : L ≃ M) :
    Space.relabelLegs R e = Space.relabelLegs R e' := by
  have h : e = e' := Equiv.ext fun l => isEmptyElim l
  rw [h]

end Space

end Jacobi
