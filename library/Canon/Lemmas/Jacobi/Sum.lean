import Canon.Jacobi.Sum
import Canon.Lemmas.Jacobi.Linked

/-!
# Disjoint unions of uni-trivalent graphs: basic lemmas

The pairing of a disjoint union, its behaviour under transport of the summands (renaming of
vertices, exchange of the partners of two half-edges), the exchange and the reassociation of the
summands, and the components of a disjoint union.
-/

namespace Jacobi

namespace Diagram

variable {V W U L M N V' W' L' M' : Type*}

/-- A half-edge of a trivalent vertex of the first summand, seen in the disjoint union. -/
@[simp]
theorem sumEquiv_inl_inl (v : V) (i : Fin 3) :
    sumEquiv V W L M (Sum.inl (Sum.inl (v, i))) = Sum.inl (Sum.inl v, i) := rfl

/-- A half-edge of a trivalent vertex of the second summand, seen in the disjoint union. -/
@[simp]
theorem sumEquiv_inr_inl (w : W) (i : Fin 3) :
    sumEquiv V W L M (Sum.inr (Sum.inl (w, i))) = Sum.inl (Sum.inr w, i) := rfl

/-- A leg of the first summand, seen in the disjoint union. -/
@[simp]
theorem sumEquiv_inl_inr (l : L) :
    sumEquiv V W L M (Sum.inl (Sum.inr l)) = Sum.inr (Sum.inl l) := rfl

/-- A leg of the second summand, seen in the disjoint union. -/
@[simp]
theorem sumEquiv_inr_inr (m : M) :
    sumEquiv V W L M (Sum.inr (Sum.inr m)) = Sum.inr (Sum.inr m) := rfl

/-- In a disjoint union the half-edges of the first summand are paired as in that summand. -/
@[simp]
theorem sum_pair_inl (D : Diagram V L) (E : Diagram W M) (x : HalfEdge V L) :
    (D.sum E).pair (sumEquiv V W L M (Sum.inl x)) = sumEquiv V W L M (Sum.inl (D.pair x)) := by
  simp [sum, ofPerm]

/-- In a disjoint union the half-edges of the second summand are paired as in that summand. -/
@[simp]
theorem sum_pair_inr (D : Diagram V L) (E : Diagram W M) (y : HalfEdge W M) :
    (D.sum E).pair (sumEquiv V W L M (Sum.inr y)) = sumEquiv V W L M (Sum.inr (E.pair y)) := by
  simp [sum, ofPerm]

/-- The bijection of the half-edges of a disjoint union given by bijections of the half-edges of
the two summands. -/
def sumMapEquiv (e : HalfEdge V L ≃ HalfEdge V' L') (e' : HalfEdge W M ≃ HalfEdge W' M') :
    HalfEdge (V ⊕ W) (L ⊕ M) ≃ HalfEdge (V' ⊕ W') (L' ⊕ M') :=
  ((sumEquiv V W L M).symm.trans (Equiv.sumCongr e e')).trans (sumEquiv V' W' L' M')

/-- The bijection given by two bijections acts on the first summand by the first of them. -/
@[simp]
theorem sumMapEquiv_inl (e : HalfEdge V L ≃ HalfEdge V' L') (e' : HalfEdge W M ≃ HalfEdge W' M')
    (x : HalfEdge V L) :
    sumMapEquiv e e' (sumEquiv V W L M (Sum.inl x)) = sumEquiv V' W' L' M' (Sum.inl (e x)) := by
  simp [sumMapEquiv]

/-- The bijection given by two bijections acts on the second summand by the second of them. -/
@[simp]
theorem sumMapEquiv_inr (e : HalfEdge V L ≃ HalfEdge V' L') (e' : HalfEdge W M ≃ HalfEdge W' M')
    (y : HalfEdge W M) :
    sumMapEquiv e e' (sumEquiv V W L M (Sum.inr y)) = sumEquiv V' W' L' M' (Sum.inr (e' y)) := by
  simp [sumMapEquiv]

/-- Transport of both summands is a transport of the disjoint union. -/
theorem sum_map (D : Diagram V L) (E : Diagram W M) (e : HalfEdge V L ≃ HalfEdge V' L')
    (e' : HalfEdge W M ≃ HalfEdge W' M') :
    (D.map e).sum (E.map e') = (D.sum E).map (sumMapEquiv e e') := by
  ext z
  obtain ⟨z, rfl⟩ := (sumEquiv V' W' L' M').surjective z
  rcases z with x | y
  · obtain ⟨x, rfl⟩ := e.surjective x
    rw [sum_pair_inl, map_pair_apply, ← sumMapEquiv_inl e e' x, map_pair_apply, sum_pair_inl,
      sumMapEquiv_inl]
  · obtain ⟨y, rfl⟩ := e'.surjective y
    rw [sum_pair_inr, map_pair_apply, ← sumMapEquiv_inr e e' y, map_pair_apply, sum_pair_inr,
      sumMapEquiv_inr]

/-- A renaming of the vertices of the first summand, as a bijection of the half-edges of the
disjoint union. -/
theorem sumMapEquiv_vertexEquiv_refl (f : V ≃ V') :
    sumMapEquiv (vertexEquiv L f) (Equiv.refl (HalfEdge W M)) =
      vertexEquiv (L ⊕ M) (Equiv.sumCongr f (Equiv.refl W)) := by
  ext z; rcases z with ⟨v | w, i⟩ | l | m <;> rfl

/-- A renaming of the vertices of the second summand, as a bijection of the half-edges of the
disjoint union. -/
theorem sumMapEquiv_refl_vertexEquiv (f : W ≃ W') :
    sumMapEquiv (Equiv.refl (HalfEdge V L)) (vertexEquiv M f) =
      vertexEquiv (L ⊕ M) (Equiv.sumCongr (Equiv.refl V) f) := by
  ext z; rcases z with ⟨v | w, i⟩ | l | m <;> rfl

/-- Renaming the vertices of the first summand renames the vertices of the disjoint union. -/
theorem sum_relabel_left (D : Diagram V L) (E : Diagram W M) (f : V ≃ V') :
    (D.relabel f).sum E = (D.sum E).relabel (Equiv.sumCongr f (Equiv.refl W)) := by
  have h := sum_map D E (vertexEquiv L f) (Equiv.refl _)
  rw [map_refl, sumMapEquiv_vertexEquiv_refl] at h
  exact h

/-- Renaming the vertices of the second summand renames the vertices of the disjoint union. -/
theorem sum_relabel_right (D : Diagram V L) (E : Diagram W M) (f : W ≃ W') :
    D.sum (E.relabel f) = (D.sum E).relabel (Equiv.sumCongr (Equiv.refl V) f) := by
  have h := sum_map D E (Equiv.refl _) (vertexEquiv M f)
  rw [map_refl, sumMapEquiv_refl_vertexEquiv] at h
  exact h

section swap

variable [DecidableEq V] [DecidableEq W] [DecidableEq L] [DecidableEq M]

/-- A transposition of two half-edges of the first summand, as a bijection of the half-edges of
the disjoint union. -/
theorem sumMapEquiv_swap_refl (a b : HalfEdge V L) :
    sumMapEquiv (Equiv.swap a b) (Equiv.refl (HalfEdge W M)) =
      Equiv.swap (sumEquiv V W L M (Sum.inl a)) (sumEquiv V W L M (Sum.inl b)) := by
  ext z
  obtain ⟨z, rfl⟩ := (sumEquiv V W L M).surjective z
  rcases z with x | y
  · rw [sumMapEquiv_inl]
    exact (Function.Injective.swap_apply
      ((sumEquiv V W L M).injective.comp Sum.inl_injective) a b x).symm
  · rw [sumMapEquiv_inr, Equiv.swap_apply_of_ne_of_ne] <;> simp

/-- A transposition of two half-edges of the second summand, as a bijection of the half-edges of
the disjoint union. -/
theorem sumMapEquiv_refl_swap (a b : HalfEdge W M) :
    sumMapEquiv (Equiv.refl (HalfEdge V L)) (Equiv.swap a b) =
      Equiv.swap (sumEquiv V W L M (Sum.inr a)) (sumEquiv V W L M (Sum.inr b)) := by
  ext z
  obtain ⟨z, rfl⟩ := (sumEquiv V W L M).surjective z
  rcases z with x | y
  · rw [sumMapEquiv_inl, Equiv.swap_apply_of_ne_of_ne] <;> simp
  · rw [sumMapEquiv_inr]
    exact (Function.Injective.swap_apply
      ((sumEquiv V W L M).injective.comp Sum.inr_injective) a b y).symm

/-- Exchanging the partners of two half-edges of the first summand commutes with the disjoint
union. -/
theorem sum_conj_swap_left (D : Diagram V L) (E : Diagram W M) (a b : HalfEdge V L) :
    (D.conj (Equiv.swap a b)).sum E =
      (D.sum E).conj
        (Equiv.swap (sumEquiv V W L M (Sum.inl a)) (sumEquiv V W L M (Sum.inl b))) := by
  have h := sum_map D E (Equiv.swap a b) (Equiv.refl _)
  rw [map_refl, sumMapEquiv_swap_refl] at h
  exact h

/-- Exchanging the partners of two half-edges of the second summand commutes with the disjoint
union. -/
theorem sum_conj_swap_right (D : Diagram V L) (E : Diagram W M) (a b : HalfEdge W M) :
    D.sum (E.conj (Equiv.swap a b)) =
      (D.sum E).conj
        (Equiv.swap (sumEquiv V W L M (Sum.inr a)) (sumEquiv V W L M (Sum.inr b))) := by
  have h := sum_map D E (Equiv.refl _) (Equiv.swap a b)
  rw [map_refl, sumMapEquiv_refl_swap] at h
  exact h

end swap

/-- The bijection of half-edges that exchanges the two summands of a disjoint union. -/
def sumCommEquiv (V W L M : Type*) : HalfEdge (V ⊕ W) (L ⊕ M) ≃ HalfEdge (W ⊕ V) (M ⊕ L) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.sumComm V W) (Equiv.refl (Fin 3))) (Equiv.sumComm L M)

/-- The exchange of the summands sends the first summand to the second. -/
@[simp]
theorem sumCommEquiv_inl (x : HalfEdge V L) :
    sumCommEquiv V W L M (sumEquiv V W L M (Sum.inl x)) = sumEquiv W V M L (Sum.inr x) := by
  rcases x with ⟨v, i⟩ | l <;> rfl

/-- The exchange of the summands sends the second summand to the first. -/
@[simp]
theorem sumCommEquiv_inr (y : HalfEdge W M) :
    sumCommEquiv V W L M (sumEquiv V W L M (Sum.inr y)) = sumEquiv W V M L (Sum.inl y) := by
  rcases y with ⟨v, i⟩ | l <;> rfl

/-- The disjoint union in the other order is the transport along the exchange of the summands. -/
theorem sum_comm (D : Diagram V L) (E : Diagram W M) :
    E.sum D = (D.sum E).map (sumCommEquiv V W L M) := by
  ext z
  obtain ⟨z, rfl⟩ := (sumEquiv W V M L).surjective z
  rcases z with y | x
  · rw [sum_pair_inl, ← sumCommEquiv_inr (V := V) (L := L) y, map_pair_apply, sum_pair_inr,
      sumCommEquiv_inr]
  · rw [sum_pair_inr, ← sumCommEquiv_inl (W := W) (M := M) x, map_pair_apply, sum_pair_inl,
      sumCommEquiv_inl]

/-- The bijection of half-edges that reassociates an iterated disjoint union. -/
def sumAssocEquiv (V W U L M N : Type*) :
    HalfEdge ((V ⊕ W) ⊕ U) ((L ⊕ M) ⊕ N) ≃ HalfEdge (V ⊕ (W ⊕ U)) (L ⊕ (M ⊕ N)) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.sumAssoc V W U) (Equiv.refl (Fin 3)))
    (Equiv.sumAssoc L M N)

/-- Reassociation on the half-edges of the first of three summands. -/
@[simp]
theorem sumAssocEquiv_inl_inl (x : HalfEdge V L) :
    sumAssocEquiv V W U L M N
        (sumEquiv (V ⊕ W) U (L ⊕ M) N (Sum.inl (sumEquiv V W L M (Sum.inl x)))) =
      sumEquiv V (W ⊕ U) L (M ⊕ N) (Sum.inl x) := by
  rcases x with ⟨v, i⟩ | l <;> rfl

/-- Reassociation on the half-edges of the second of three summands. -/
@[simp]
theorem sumAssocEquiv_inl_inr (y : HalfEdge W M) :
    sumAssocEquiv V W U L M N
        (sumEquiv (V ⊕ W) U (L ⊕ M) N (Sum.inl (sumEquiv V W L M (Sum.inr y)))) =
      sumEquiv V (W ⊕ U) L (M ⊕ N) (Sum.inr (sumEquiv W U M N (Sum.inl y))) := by
  rcases y with ⟨v, i⟩ | l <;> rfl

/-- Reassociation on the half-edges of the third of three summands. -/
@[simp]
theorem sumAssocEquiv_inr (z : HalfEdge U N) :
    sumAssocEquiv V W U L M N (sumEquiv (V ⊕ W) U (L ⊕ M) N (Sum.inr z)) =
      sumEquiv V (W ⊕ U) L (M ⊕ N) (Sum.inr (sumEquiv W U M N (Sum.inr z))) := by
  rcases z with ⟨v, i⟩ | l <;> rfl

/-- The two iterated disjoint unions of three graphs are transports of each other. -/
theorem sum_assoc (D : Diagram V L) (E : Diagram W M) (F : Diagram U N) :
    D.sum (E.sum F) = ((D.sum E).sum F).map (sumAssocEquiv V W U L M N) := by
  ext z
  obtain ⟨z, rfl⟩ := (sumEquiv V (W ⊕ U) L (M ⊕ N)).surjective z
  rcases z with x | z
  · rw [sum_pair_inl, ← sumAssocEquiv_inl_inl (W := W) (U := U) (M := M) (N := N) x,
      map_pair_apply, sum_pair_inl, sum_pair_inl, sumAssocEquiv_inl_inl]
  · obtain ⟨z, rfl⟩ := (sumEquiv W U M N).surjective z
    rcases z with y | z
    · rw [sum_pair_inr, sum_pair_inl,
        ← sumAssocEquiv_inl_inr (V := V) (U := U) (L := L) (N := N) y,
        map_pair_apply, sum_pair_inl, sum_pair_inr, sumAssocEquiv_inl_inr]
    · rw [sum_pair_inr, sum_pair_inr,
        ← sumAssocEquiv_inr (V := V) (W := W) (L := L) (M := M) z,
        map_pair_apply, sum_pair_inr, sumAssocEquiv_inr]

/-- The vertex of a half-edge of the first summand, seen in the disjoint union. -/
theorem vertexOf_sumEquiv_inl (x : HalfEdge V L) :
    vertexOf (sumEquiv V W L M (Sum.inl x)) = Sum.map Sum.inl Sum.inl (vertexOf x) := by
  rcases x with ⟨v, i⟩ | l <;> rfl

/-- The vertex of a half-edge of the second summand, seen in the disjoint union. -/
theorem vertexOf_sumEquiv_inr (y : HalfEdge W M) :
    vertexOf (sumEquiv V W L M (Sum.inr y)) = Sum.map Sum.inr Sum.inr (vertexOf y) := by
  rcases y with ⟨v, i⟩ | l <;> rfl

/-- Vertices linked in the first summand are linked in the disjoint union. -/
theorem Linked.sum_inl {D : Diagram V L} (E : Diagram W M) {a b : V ⊕ L} (h : D.Linked a b) :
    (D.sum E).Linked (Sum.map Sum.inl Sum.inl a) (Sum.map Sum.inl Sum.inl b) := by
  obtain ⟨x, rfl⟩ := exists_vertexOf_eq a
  obtain ⟨y, rfl⟩ := exists_vertexOf_eq b
  rw [← vertexOf_sumEquiv_inl, ← vertexOf_sumEquiv_inl]
  refine Linked.map (fun x => sumEquiv V W L M (Sum.inl x)) (fun x => sum_pair_inl D E x) ?_ h x y
    rfl rfl
  intro x y hxy
  rw [vertexOf_sumEquiv_inl, vertexOf_sumEquiv_inl, hxy]
  exact Linked.refl _ _

/-- Vertices linked in the second summand are linked in the disjoint union. -/
theorem Linked.sum_inr (D : Diagram V L) {E : Diagram W M} {a b : W ⊕ M} (h : E.Linked a b) :
    (D.sum E).Linked (Sum.map Sum.inr Sum.inr a) (Sum.map Sum.inr Sum.inr b) := by
  obtain ⟨x, rfl⟩ := exists_vertexOf_eq a
  obtain ⟨y, rfl⟩ := exists_vertexOf_eq b
  rw [← vertexOf_sumEquiv_inr, ← vertexOf_sumEquiv_inr]
  refine Linked.map (fun x => sumEquiv V W L M (Sum.inr x)) (fun x => sum_pair_inr D E x) ?_ h x y
    rfl rfl
  intro x y hxy
  rw [vertexOf_sumEquiv_inr, vertexOf_sumEquiv_inr, hxy]
  exact Linked.refl _ _

end Diagram

end Jacobi
