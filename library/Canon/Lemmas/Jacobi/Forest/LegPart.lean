/-
The gradings of the space of Jacobi diagrams with free legs by the number of legs and by the
number of trivalent vertices.
-/
import Canon.Jacobi.TangleLift
import Canon.Jacobi.TreeDiagram
import Canon.Lemmas.Jacobi.TangleSpace

/-!
# The numbers of legs and of trivalent vertices of a diagram with free legs

In a space of Jacobi diagrams all of whose legs are free (every site a plain colour) the
relations are the identification of diagrams, AS and IHX, and none of them changes the number of
legs or the number of trivalent vertices. So the space is graded by each of these numbers. This
file gives, for every number attached to the diagrams that these relations respect, the
projections onto the parts of the grading and the operator that multiplies a diagram by its
number.

## Main definitions

* `Jacobi.TangleDiagram.IsFreeCount f`: the number `f D` is not changed by the relations between
  diagrams with free legs; `isFreeCount_card_L` and `isFreeCount_card_V` are the cases of the
  number of legs and of the number of trivalent vertices.
* `Jacobi.TangleSpace.countPart k hf q`: the projection onto the combinations of diagrams `D`
  with `f D = q`; `legPart k q` and `vertexPart k q` are the two cases.
* `Jacobi.TangleSpace.legEuler k`: the operator `[D] ↦ (number of legs of D) • [D]`.

## Main results

* `Jacobi.TangleSpace.exists_forall_eq_sum_countPart`: every element is the sum of finitely many
  of its parts.
* `Jacobi.TangleSpace.countPart_mem_span`: a span of classes of diagrams is stable under the
  projections; `countPart_mem_cyclePart` is the case of the diagrams with a cycle.
* `Jacobi.TangleSpace.legPart_zero_of_mem_degreePart`: in positive degree the part with no leg
  vanishes.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

variable {S : Type}

/-- A number attached to the diagrams on the sites `S` that the relations between diagrams with
free legs do not change: identified diagrams have the same number, and the number is changed
neither by the exchange of two slots at a trivalent vertex nor by the two exchanges of partners
of the IHX relation. -/
structure IsFreeCount (f : TangleDiagram S → ℕ) : Prop where
  /-- Identified diagrams have the same number. -/
  iso : ∀ D E : TangleDiagram S, Iso (fun _ => SiteKind.asterisk) D E → f E = f D
  /-- The exchange of two slots at a trivalent vertex does not change the number. -/
  swapSlots : ∀ (D : TangleDiagram S) (v : D.V) (i j : Fin 3), f (D.swapSlots v i j) = f D
  /-- The exchanges of partners of the IHX relation do not change the number. -/
  ihxSwap : ∀ (D : TangleDiagram S) (v w : D.V) (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0),
    f (D.ihxSwap v w j hD hj) = f D

/-- The number of legs is not changed by the relations between diagrams with free legs. -/
theorem isFreeCount_card_L : IsFreeCount fun D : TangleDiagram S => Fintype.card D.L where
  iso _ _ h := by
    obtain ⟨-, g, -, -⟩ := id h
    exact (Fintype.card_congr g).symm
  swapSlots _ _ _ _ := rfl
  ihxSwap _ _ _ _ _ _ := rfl

/-- The number of trivalent vertices is not changed by the relations between diagrams with free
legs. -/
theorem isFreeCount_card_V : IsFreeCount fun D : TangleDiagram S => Fintype.card D.V where
  iso _ _ h := by
    obtain ⟨f, -, -, -⟩ := id h
    exact (Fintype.card_congr f).symm
  swapSlots _ _ _ _ := rfl
  ihxSwap _ _ _ _ _ _ := rfl

/-- A diagram without legs has no trivalent vertex: it is empty. -/
theorem card_V_eq_zero_of_card_L_eq_zero (D : TangleDiagram S)
    (h : Fintype.card D.L = 0) : Fintype.card D.V = 0 := by
  rw [Fintype.card_eq_zero_iff] at h ⊢
  exact IsEmpty.mk fun v => h.elim (D.linked_leg v).choose

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] {S : Type} {f : TangleDiagram S → ℕ}

/-- The projection of the space of Jacobi diagrams with free legs onto its part where the number
`f` is `q`: the class of a diagram `D` with `f D = q` is kept, the class of any other diagram
goes to zero. -/
def countPart (hf : IsFreeCount f) (q : ℕ) :
    TangleSpace k (fun _ : S => SiteKind.asterisk) →ₗ[k]
      TangleSpace k (fun _ : S => SiteKind.asterisk) :=
  lift (fun D => if f D = q then of k _ D else 0)
    (fun D E h => by rw [hf.iso D E h, of_iso h])
    (fun D v i j hij => by
      rw [hf.swapSlots]
      split_ifs
      · exact of_swapSlots D v hij
      · exact neg_zero.symm)
    (fun D v w hD hvw => by
      rw [hf.ihxSwap, hf.ihxSwap]
      split_ifs
      · exact of_ihx D hD hvw
      · exact (add_zero _).symm)
    (fun D s l₁ l₂ p q hpq hs hl => by rcases hs with hs | hs <;> exact absurd hs (by decide))
    (fun D s ℓ hs hℓ => absurd hs (by decide))

/-- The projection onto the combinations of diagrams with `q` legs. -/
abbrev legPart (q : ℕ) :
    TangleSpace k (fun _ : S => SiteKind.asterisk) →ₗ[k]
      TangleSpace k (fun _ : S => SiteKind.asterisk) :=
  countPart k isFreeCount_card_L q

/-- The projection onto the combinations of diagrams with `q` trivalent vertices. -/
abbrev vertexPart (q : ℕ) :
    TangleSpace k (fun _ : S => SiteKind.asterisk) →ₗ[k]
      TangleSpace k (fun _ : S => SiteKind.asterisk) :=
  countPart k isFreeCount_card_V q

/-- The operator on the space of Jacobi diagrams with free legs that multiplies the class of a
diagram by the number of its legs. -/
def legEuler :
    TangleSpace k (fun _ : S => SiteKind.asterisk) →ₗ[k]
      TangleSpace k (fun _ : S => SiteKind.asterisk) :=
  lift (fun D => (Fintype.card D.L : k) • of k _ D)
    (fun D E h => by rw [isFreeCount_card_L.iso D E h, of_iso h])
    (fun D v i j hij => by
      change (Fintype.card D.L : k) • of k _ (D.swapSlots v i j) = _
      rw [of_swapSlots D v hij, smul_neg])
    (fun D v w hD hvw => by
      change _ = (Fintype.card D.L : k) • of k _ (D.ihxSwap v w 1 hD (by decide)) +
        (Fintype.card D.L : k) • of k _ (D.ihxSwap v w 2 hD (by decide))
      rw [← smul_add, ← of_ihx D hD hvw])
    (fun D s l₁ l₂ p q hpq hs hl => by rcases hs with hs | hs <;> exact absurd hs (by decide))
    (fun D s ℓ hs hℓ => absurd hs (by decide))

variable {k}

/-- The projection onto the part where the number `f` is `q` keeps the class of a diagram on which
`f` is `q` and sends the class of any other diagram to zero. -/
@[simp]
theorem countPart_of (hf : IsFreeCount f) (q : ℕ) (D : TangleDiagram S) :
    countPart k hf q (of k _ D) = if f D = q then of k _ D else 0 := by
  rw [countPart, lift_of]

/-- The operator `legEuler` multiplies the class of a diagram by the number of its legs. -/
@[simp]
theorem legEuler_of (D : TangleDiagram S) :
    legEuler k (of k _ D) = (Fintype.card D.L : k) • of k _ D := by
  rw [legEuler, lift_of]

/-- The part with `q` legs of `legEuler x` is `q` times the part with `q` legs of `x`. -/
theorem legPart_legEuler (q : ℕ) (x : TangleSpace k (fun _ : S => SiteKind.asterisk)) :
    legPart k q (legEuler k x) = (q : k) • legPart k q x := by
  induction x using induction_on with
  | h0 => simp
  | hof D =>
    rw [legEuler_of, map_smul, countPart_of]
    split_ifs with h
    · rw [h]
    · rw [smul_zero, smul_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
  | hsmul r x hx => rw [map_smul, map_smul, hx, map_smul, smul_comm]

/-- Every element is the sum of its parts with number less than `M`, for all large `M`. -/
theorem exists_forall_eq_sum_countPart (hf : IsFreeCount f)
    (x : TangleSpace k (fun _ : S => SiteKind.asterisk)) :
    ∃ N : ℕ, ∀ M, N ≤ M → x = ∑ q ∈ Finset.range M, countPart k hf q x := by
  induction x using induction_on with
  | h0 => exact ⟨0, fun M _ => by simp⟩
  | hof D =>
    refine ⟨f D + 1, fun M hM => ?_⟩
    simp only [countPart_of]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]
  | hadd x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hy
    refine ⟨max N N', fun M hM => ?_⟩
    simp only [map_add]
    rw [Finset.sum_add_distrib, ← hN M (le_trans (le_max_left _ _) hM),
      ← hN' M (le_trans (le_max_right _ _) hM)]
  | hsmul r x hx =>
    obtain ⟨N, hN⟩ := hx
    refine ⟨N, fun M hM => ?_⟩
    simp only [map_smul]
    rw [← Finset.smul_sum, ← hN M hM]

/-- A span of classes of diagrams is stable under the projections onto the parts: the part with
number `q` of a combination of diagrams with the property `P` is a combination of diagrams with
number `q` and the property `P`. -/
theorem countPart_mem_span (hf : IsFreeCount f) {P : TangleDiagram S → Prop} (q : ℕ)
    {x : TangleSpace k (fun _ : S => SiteKind.asterisk)}
    (hx : x ∈ Submodule.span k {x | ∃ D : TangleDiagram S, P D ∧ x = of k _ D}) :
    countPart k hf q x ∈ Submodule.span k
      {x | ∃ D : TangleDiagram S, (P D ∧ f D = q) ∧ x = of k _ D} := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [countPart_of]
    split_ifs with h
    · exact Submodule.subset_span ⟨D, ⟨hD, h⟩, rfl⟩
    · exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The part with number `q` of a combination of diagrams with a cycle is a combination of
diagrams with a cycle. -/
theorem countPart_mem_cyclePart (hf : IsFreeCount f) (q : ℕ)
    {x : TangleSpace k (fun _ : S => SiteKind.asterisk)}
    (hx : x ∈ cyclePart k (fun _ : S => SiteKind.asterisk)) :
    countPart k hf q x ∈ cyclePart k (fun _ : S => SiteKind.asterisk) :=
  Submodule.span_mono (fun _ h => h.imp fun _ hD => ⟨hD.1.1, hD.2⟩)
    (countPart_mem_span hf (P := fun D => D.graph.HasCycle) q hx)

/-- The part with number `q` of a combination of diagrams whose number is not `q` vanishes. -/
theorem countPart_eq_zero_of_mem_span (hf : IsFreeCount f) {P : TangleDiagram S → Prop} {q : ℕ}
    (hP : ∀ D, P D → f D ≠ q) {x : TangleSpace k (fun _ : S => SiteKind.asterisk)}
    (hx : x ∈ Submodule.span k {x | ∃ D : TangleDiagram S, P D ∧ x = of k _ D}) :
    countPart k hf q x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [countPart_of, if_neg (hP D hD)]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-- A combination of diagrams with the property `P` without its part with number `q` is a
combination of diagrams with the property `P` whose number is not `q`. -/
theorem sub_countPart_mem_span (hf : IsFreeCount f) {P : TangleDiagram S → Prop} (q : ℕ)
    {x : TangleSpace k (fun _ : S => SiteKind.asterisk)}
    (hx : x ∈ Submodule.span k {x | ∃ D : TangleDiagram S, P D ∧ x = of k _ D}) :
    x - countPart k hf q x ∈ Submodule.span k
      {x | ∃ D : TangleDiagram S, (P D ∧ f D ≠ q) ∧ x = of k _ D} := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [countPart_of]
    split_ifs with h
    · rw [sub_self]
      exact Submodule.zero_mem _
    · rw [sub_zero]
      exact Submodule.subset_span ⟨D, ⟨hD, h⟩, rfl⟩
  | zero => rw [map_zero, sub_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add, add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [map_smul, ← smul_sub]
    exact Submodule.smul_mem _ r hx

/-- In positive degree the part without legs of an element vanishes. -/
theorem legPart_zero_of_mem_degreePart {n : ℕ} (hn : 1 ≤ n)
    {x : TangleSpace k (fun _ : S => SiteKind.asterisk)}
    (hx : x ∈ degreePart k (fun _ : S => SiteKind.asterisk) n) : legPart k 0 x = 0 := by
  refine countPart_eq_zero_of_mem_span isFreeCount_card_L (P := fun D => D.degree = n)
    (fun D hD h => ?_) hx
  have hV := D.card_V_eq_zero_of_card_L_eq_zero h
  rw [TangleDiagram.degree, h, hV] at hD
  omega

end TangleSpace

end Jacobi

end
