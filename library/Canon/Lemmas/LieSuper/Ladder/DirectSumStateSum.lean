import Canon.LieSuper.TensorCoeff
import Canon.Lemmas.LieSuper.StateSum
import Canon.Jacobi.Operations
import Canon.Jacobi.TangleDiagram

/-!
# State sums of connected diagrams with indices of several colours

The state sum of a diagram puts a coefficient on every edge and at every trivalent vertex and
sums over the labellings of the half-edges by indices. Suppose that the indices are coloured and
that the coefficients vanish unless all their indices have one colour, as happens for a direct
sum of metrized Lie superalgebras in a basis made of bases of the summands. Then, for a connected
diagram, only the labellings of one colour contribute: the state sum vanishes at labels of the
legs of two colours, and at labels of one colour it is the state sum over the indices of that
colour.

## Main results

* `Jacobi.Diagram.Connected.eq_of_forall_pair`: a function on the half-edges of a connected
  diagram that is constant along the edges and at the vertices is constant.
* `Jacobi.Diagram.superStateSum_eq_zero_of_colour_ne`: the state sum vanishes at labels of the
  legs of two colours.
* `Jacobi.Diagram.superStateSum_comp_of_connected`: at labels of one colour, the state sum is
  the state sum over the indices of that colour.
-/

namespace Jacobi

namespace Diagram

section Colour

variable {V L : Type*} {κ : Type*}

/-- A function on the half-edges of a connected diagram that takes the same value at the two
ends of every edge and at the three half-edges of every trivalent vertex is constant. -/
theorem Connected.eq_of_forall_pair {D : Diagram V L} (hD : D.Connected)
    (f : HalfEdge V L → κ) (hpair : ∀ x, f (D.pair x) = f x)
    (hvert : ∀ (v : V) (i : Fin 3), f (Sum.inl (v, i)) = f (Sum.inl (v, 0)))
    (x y : HalfEdge V L) : f x = f y := by
  set cv : V ⊕ L → κ := Sum.elim (fun v => f (Sum.inl (v, 0))) (fun l => f (Sum.inr l)) with hcv
  have h1 : ∀ z : HalfEdge V L, cv (vertexOf z) = f z := by
    rintro (⟨v, i⟩ | l)
    · exact (hvert v i).symm
    · rfl
  have h2 : ∀ a b : V ⊕ L, D.Linked a b → cv a = cv b := by
    intro a b hab
    induction hab with
    | refl => rfl
    | tail _ hbc ih =>
      obtain ⟨z, rfl, rfl⟩ := hbc
      rw [ih, h1, h1, hpair]
  rw [← h1 x, ← h1 y]
  exact h2 _ _ (hD.2 _ _)

end Colour

section Block

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {κ : Type*}
  {p : ι → ZMod 2} {Ω : ι → ι → R} {F : ι → ι → ι → R}

omit [Fintype ι] in
/-- If the coefficients `Ω i j` vanish for indices of different colours, a labelling of the
half-edges whose weight is not zero has the same colour at the two ends of every edge. -/
theorem colour_pair_of_edgeWeight_ne_zero (c : ι → κ)
    (hΩ : ∀ i j, c i ≠ c j → Ω i j = 0) {n m : ℕ} (D : Diagram (Fin n) (Fin m))
    (l : HalfEdge (Fin n) (Fin m) → ι) (hne : edgeWeight p Ω rank D.pair l ≠ 0)
    (x : HalfEdge (Fin n) (Fin m)) : c (l (D.pair x)) = c (l x) := by
  have key : ∀ y : HalfEdge (Fin n) (Fin m), rank y < rank (D.pair y) →
      c (l (D.pair y)) = c (l y) := by
    intro y hy
    by_contra hc
    refine hne ?_
    unfold edgeWeight
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ y) ?_)
    rw [if_pos hy]
    exact hΩ _ _ (Ne.symm hc)
  rcases lt_or_gt_of_ne (fun e => D.pair_ne x (rank_injective n m e).symm) with hlt | hlt
  · exact key x hlt
  · have := key (D.pair x) (by rwa [D.pair_pair])
    rw [D.pair_pair] at this
    exact this.symm

omit [Fintype ι] in
/-- In the state sum of a connected diagram, with coefficients on the edges and at the vertices
that vanish unless all their indices have the same colour, a labelling of the half-edges that
takes two colours contributes zero. -/
theorem edgeWeight_mul_prod_eq_zero_of_colour_ne (c : ι → κ)
    (hΩ : ∀ i j, c i ≠ c j → Ω i j = 0)
    (hF : ∀ i j k, c i ≠ c j ∨ c j ≠ c k → F i j k = 0) {n m : ℕ}
    {D : Diagram (Fin n) (Fin m)} (hD : D.Connected) (l : HalfEdge (Fin n) (Fin m) → ι)
    {x y : HalfEdge (Fin n) (Fin m)} (hxy : c (l x) ≠ c (l y)) :
    edgeWeight p Ω rank D.pair l *
      ∏ v : Fin n, F (l (Sum.inl (v, 0))) (l (Sum.inl (v, 1))) (l (Sum.inl (v, 2))) = 0 := by
  by_contra hne
  have hw : edgeWeight p Ω rank D.pair l ≠ 0 := left_ne_zero_of_mul hne
  have hv : ∀ v : Fin n,
      F (l (Sum.inl (v, 0))) (l (Sum.inl (v, 1))) (l (Sum.inl (v, 2))) ≠ 0 := fun v hv0 =>
    right_ne_zero_of_mul hne (Finset.prod_eq_zero (Finset.mem_univ v) hv0)
  refine hxy (hD.eq_of_forall_pair (fun z => c (l z))
    (colour_pair_of_edgeWeight_ne_zero c hΩ D l hw) (fun v i => ?_) x y)
  have h1 : c (l (Sum.inl (v, 0))) = c (l (Sum.inl (v, 1))) := by
    by_contra h
    exact hv v (hF _ _ _ (Or.inl h))
  have h2 : c (l (Sum.inl (v, 1))) = c (l (Sum.inl (v, 2))) := by
    by_contra h
    exact hv v (hF _ _ _ (Or.inr h))
  fin_cases i
  · rfl
  · exact h1.symm
  · exact (h1.trans h2).symm

/-- The state sum of a connected diagram, with coefficients on the edges and at the vertices
that vanish unless all their indices have the same colour, vanishes at labels of the legs of
two colours. -/
theorem superStateSum_eq_zero_of_colour_ne (c : ι → κ)
    (hΩ : ∀ i j, c i ≠ c j → Ω i j = 0)
    (hF : ∀ i j k, c i ≠ c j ∨ c j ≠ c k → F i j k = 0) {n m : ℕ}
    {D : Diagram (Fin n) (Fin m)} (hD : D.Connected) (a : Fin m → ι) {l l' : Fin m}
    (hll : c (a l) ≠ c (a l')) : superStateSum p Ω F D a = 0 :=
  Finset.sum_eq_zero fun s _ =>
    edgeWeight_mul_prod_eq_zero_of_colour_ne c hΩ hF hD (Sum.elim s a)
      (x := Sum.inr l) (y := Sum.inr l') hll

/-- The state sum of a connected diagram with a leg, with coefficients on the edges and at the
vertices that vanish unless all their indices have the same colour, at labels of the legs of one
colour: only the labellings of that colour contribute, so it is the state sum over the indices of
that colour. The indices of the colour `k` are given as the image of an injective map `f`. -/
theorem superStateSum_comp_of_connected {J : Type*} [Fintype J] (c : ι → κ)
    (hΩ : ∀ i j, c i ≠ c j → Ω i j = 0)
    (hF : ∀ i j k, c i ≠ c j ∨ c j ≠ c k → F i j k = 0) {f : J → ι}
    (hf : Function.Injective f) {k : κ} (hk : ∀ i, c i = k → ∃ j, f j = i) {n m : ℕ}
    {D : Diagram (Fin n) (Fin m)} (hD : D.Connected) (a : Fin m → J) {l₀ : Fin m}
    (h₀ : c (f (a l₀)) = k) :
    superStateSum p Ω F D (f ∘ a) =
      superStateSum (p ∘ f) (fun i j => Ω (f i) (f j)) (fun i j k => F (f i) (f j) (f k)) D a := by
  unfold superStateSum
  symm
  refine Fintype.sum_of_injective (fun s : Fin n × Fin 3 → J => f ∘ s) hf.comp_left _ _
    (fun s hs => ?_) (fun s => ?_)
  · obtain ⟨z, hz⟩ : ∃ z, ∀ j, f j ≠ s z := by
      by_contra hcon
      have hall : ∀ z, ∃ j, f j = s z := fun z => by
        by_contra h
        exact hcon ⟨z, fun j hj => h ⟨j, hj⟩⟩
      choose t ht using hall
      exact hs ⟨t, funext ht⟩
    have hne : c (Sum.elim s (f ∘ a) (Sum.inl z)) ≠ c (Sum.elim s (f ∘ a) (Sum.inr l₀)) := by
      intro h
      obtain ⟨j, hj⟩ := hk (s z) (h.trans h₀)
      exact hz j hj
    exact edgeWeight_mul_prod_eq_zero_of_colour_ne c hΩ hF hD (Sum.elim s (f ∘ a)) hne
  · rw [← Sum.comp_elim]
    rfl

end Block

end Diagram

end Jacobi

