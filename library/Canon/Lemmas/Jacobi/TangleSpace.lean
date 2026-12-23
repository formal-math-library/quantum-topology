import Canon.Jacobi.TangleLift

/-!
# Basic lemmas on the spaces of Jacobi diagrams on a skeleton

The relations that hold between the classes of diagrams, the universal property of the space, and
induction on its elements.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open Finsupp

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}

theorem mk_surjective : Function.Surjective (mk k κ) :=
  Submodule.mkQ_surjective _

theorem mk_eq_zero_of_mem {x : TangleDiagram S →₀ k} (hx : x ∈ relators k κ) : mk k κ x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span hx)

/-- Identified diagrams have the same class. -/
theorem of_iso {D E : TangleDiagram S} (h : TangleDiagram.Iso κ D E) : of k κ E = of k κ D := by
  rw [of, of, ← sub_eq_zero, ← map_sub]
  exact mk_eq_zero_of_mem (Or.inl (Or.inl (Or.inl (Or.inl ⟨D, E, h, rfl⟩))))

/-- AS: exchanging two half-edges at a trivalent vertex changes the sign of the class. -/
theorem of_swapSlots (D : TangleDiagram S) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    of k κ (D.swapSlots v i j) = - of k κ D := by
  rw [of, of, eq_neg_iff_add_eq_zero, ← map_add]
  exact mk_eq_zero_of_mem (Or.inl (Or.inl (Or.inl (Or.inr ⟨D, v, i, j, hij, rfl⟩))))

/-- IHX for an edge joining slot `0` of `v` to slot `0` of `w`. -/
theorem of_ihx (D : TangleDiagram S) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    of k κ D = of k κ (D.ihxSwap v w 1 hD (by decide))
      + of k κ (D.ihxSwap v w 2 hD (by decide)) := by
  rw [of, of, of, ← sub_eq_zero, ← sub_sub, ← map_sub, ← map_sub]
  exact mk_eq_zero_of_mem (Or.inl (Or.inl (Or.inr ⟨D, v, w, hD, hvw, rfl⟩)))

/-- STU for two legs that follow each other on a component of the skeleton. -/
theorem of_stu (D : TangleDiagram S) {s : S} {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q)
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (hl : D.legs s = l₁ ++ p :: q :: l₂) :
    of k κ (D.fuse p q hpq) = of k κ D - of k κ (D.permLegs (Equiv.swap p q)) := by
  have h := mk_eq_zero_of_mem (k := k) (κ := κ)
    (Or.inl (Or.inr ⟨D, s, l₁, l₂, p, q, hpq, hs, hl, rfl⟩))
  rw [map_add, map_sub] at h
  rw [of, of, of, eq_sub_iff_add_eq, ← sub_eq_zero, ← h]
  exact add_sub_right_comm _ _ _

/-- The link relation for a free leg `ℓ`, of any colour `t`, and a colour `s` of kind
`circledAsterisk`. -/
theorem of_link_of_mem (D : TangleDiagram S) {s t : S} {ℓ : D.L}
    (hs : κ s = SiteKind.circledAsterisk)
    (ht : κ t = SiteKind.asterisk ∨ κ t = SiteKind.circledAsterisk) (hℓ : ℓ ∈ D.legs t) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs s then of k κ (D.fuse v.1 ℓ v.2) else 0) = 0 := by
  have h := mk_eq_zero_of_mem (k := k) (κ := κ) (Or.inr ⟨D, s, t, ℓ, hs, ht, hℓ, rfl⟩)
  rw [map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) h
  split_ifs
  · rfl
  · exact (map_zero (mk k κ)).symm

/-- The link relation for a leg of a colour of kind `circledAsterisk` and that colour. -/
theorem of_link (D : TangleDiagram S) {s : S} {ℓ : D.L} (hs : κ s = SiteKind.circledAsterisk)
    (hℓ : ℓ ∈ D.legs s) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs s then of k κ (D.fuse v.1 ℓ v.2) else 0) = 0 :=
  of_link_of_mem D hs (Or.inr hs) hℓ

section lift

variable {M : Type*} [AddCommGroup M] [Module k M]

@[simp]
theorem lift_of (f : TangleDiagram S → M) (hiso) (has) (hihx) (hstu) (hlink)
    (D : TangleDiagram S) :
    lift (k := k) (κ := κ) f hiso has hihx hstu hlink (of k κ D) = f D := by
  change (Finsupp.lift M k (TangleDiagram S) f) (single D 1) = f D
  simp

end lift

theorem induction_on {P : TangleSpace k κ → Prop} (x : TangleSpace k κ) (h0 : P 0)
    (hof : ∀ D, P (of k κ D)) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : k) x, P x → P (r • x)) : P x := by
  obtain ⟨y, rfl⟩ := mk_surjective x
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact h0
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy
  | single a r =>
    have := hsmul r _ (hof a)
    rwa [of, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one] at this

/-- Two linear maps out of the space of diagrams that agree on all diagrams are equal. -/
theorem hom_ext {M : Type*} [AddCommGroup M] [Module k M] {f g : TangleSpace k κ →ₗ[k] M}
    (h : ∀ D, f (of k κ D) = g (of k κ D)) : f = g := by
  ext x
  induction x using induction_on with
  | h0 => simp
  | hof D => exact h D
  | hadd x y hx hy => simp [hx, hy]
  | hsmul r x hx => simp [hx]

/-- The classes of the diagrams span the space. -/
theorem span_range_of : Submodule.span k (Set.range (of k κ)) = ⊤ := by
  have key : ∀ x : TangleSpace k κ, x ∈ Submodule.span k (Set.range (of k κ)) := by
    intro x
    induction x using induction_on with
    | h0 => exact Submodule.zero_mem _
    | hof D => exact Submodule.subset_span ⟨D, rfl⟩
    | hadd x y hx hy => exact Submodule.add_mem _ hx hy
    | hsmul r x hx => exact Submodule.smul_mem _ r hx
  exact eq_top_iff.mpr fun x _ => key x

end TangleSpace

/-! ### Mirror images -/

namespace TangleDiagram

variable {S : Type}

/-- The permutation of the half-edges that exchanges the slots `1` and `2` at each vertex of a
list, one vertex after the other. -/
def flipPerm (D : TangleDiagram S) (l : List D.V) : Equiv.Perm (HalfEdge D.V D.L) :=
  (l.map fun v => Equiv.swap (Sum.inl (v, (1 : Fin 3))) (Sum.inl (v, (2 : Fin 3)))).prod

theorem flipPerm_cons (D : TangleDiagram S) (v : D.V) (l : List D.V) :
    D.flipPerm (v :: l)
      = Equiv.swap (Sum.inl (v, (1 : Fin 3))) (Sum.inl (v, (2 : Fin 3))) * D.flipPerm l := by
  rw [flipPerm, List.map_cons, List.prod_cons]; rfl

theorem linked_leg_flip (D : TangleDiagram S) (l : List D.V) (u : D.V) :
    ∃ a : D.L, (D.graph.conj (D.flipPerm l)).Linked (Sum.inl u) (Sum.inr a) := by
  induction l with
  | nil =>
    have h : D.flipPerm [] = 1 := rfl
    rw [h, Diagram.conj_one]
    exact D.linked_leg u
  | cons v l ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a, ?_⟩
    rw [flipPerm_cons, Diagram.conj_mul]
    exact Diagram.Linked.conj_swap_slots v 1 2 ha

/-- The diagram in which the cyclic order is reversed at each vertex of a list: there the
half-edges in the slots `1` and `2` exchange their partners. -/
def flip (D : TangleDiagram S) (l : List D.V) : TangleDiagram S :=
  { D with
    graph := D.graph.conj (D.flipPerm l)
    linked_leg := D.linked_leg_flip l }

theorem flip_cons (D : TangleDiagram S) (v : D.V) (l : List D.V) :
    D.flip (v :: l) = (D.flip l).swapSlots v 1 2 := by
  unfold flip swapSlots
  congr 1

theorem flipPerm_inr (D : TangleDiagram S) (l : List D.V) (a : D.L) :
    D.flipPerm l (Sum.inr a) = Sum.inr a := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [flipPerm_cons, Equiv.Perm.mul_apply, ih]
    exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

theorem flipPerm_inl_of_notMem (D : TangleDiagram S) {l : List D.V} {v : D.V} (hv : v ∉ l)
    (j : Fin 3) : D.flipPerm l (Sum.inl (v, j)) = Sum.inl (v, j) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [flipPerm_cons, Equiv.Perm.mul_apply, ih (fun h => hv (List.mem_cons_of_mem _ h))]
    have hu : v ≠ u := fun h => hv (h ▸ List.mem_cons_self)
    exact Equiv.swap_apply_of_ne_of_ne (by simp [hu]) (by simp [hu])

theorem flipPerm_inl (D : TangleDiagram S) {l : List D.V} (hl : l.Nodup) {v : D.V} (hv : v ∈ l)
    (j : Fin 3) : D.flipPerm l (Sum.inl (v, j)) = Sum.inl (v, Equiv.swap 1 2 j) := by
  induction l with
  | nil => simp at hv
  | cons w l ih =>
    rw [flipPerm_cons, Equiv.Perm.mul_apply]
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.mp hv with rfl | hv'
    · rw [D.flipPerm_inl_of_notMem hl.1]
      fin_cases j
      · exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
      · exact Equiv.swap_apply_left _ _
      · exact Equiv.swap_apply_right _ _
    · rw [ih hl.2 hv']
      have hw : v ≠ w := fun h => hl.1 (h ▸ hv')
      exact Equiv.swap_apply_of_ne_of_ne (by simp [hw]) (by simp [hw])

/-- The mirror image of a diagram: the cyclic order is reversed at every trivalent vertex. -/
def mirror (D : TangleDiagram S) : TangleDiagram S :=
  D.flip Finset.univ.toList

theorem flipPerm_univ_inl (D : TangleDiagram S) (v : D.V) (j : Fin 3) :
    D.flipPerm Finset.univ.toList (Sum.inl (v, j)) = Sum.inl (v, Equiv.swap 1 2 j) :=
  D.flipPerm_inl (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_univ v)) j

/-- The partner in the mirror image of a half-edge at a trivalent vertex. -/
theorem mirror_pair_inl (D : TangleDiagram S) (v : D.V) (j : Fin 3) :
    D.mirror.graph.pair (Sum.inl (v, j))
      = D.flipPerm Finset.univ.toList (D.graph.pair (Sum.inl (v, Equiv.swap 1 2 j))) := by
  have h : (D.flipPerm Finset.univ.toList).symm (Sum.inl (v, j))
      = Sum.inl (v, Equiv.swap 1 2 j) := by
    rw [Equiv.symm_apply_eq, D.flipPerm_univ_inl, Equiv.swap_apply_self]
  exact congrArg (fun z => D.flipPerm Finset.univ.toList (D.graph.pair z)) h

/-- The partner in the mirror image of a leg. -/
theorem mirror_pair_inr (D : TangleDiagram S) (a : D.L) :
    D.mirror.graph.pair (Sum.inr a)
      = D.flipPerm Finset.univ.toList (D.graph.pair (Sum.inr a)) := by
  have h : (D.flipPerm Finset.univ.toList).symm (Sum.inr a) = Sum.inr a := by
    rw [Equiv.symm_apply_eq, D.flipPerm_inr]
  exact congrArg (fun z => D.flipPerm Finset.univ.toList (D.graph.pair z)) h

end TangleDiagram

namespace TangleSpace

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}

/-- AS at several vertices: reversing the cyclic order at the vertices of a list changes the
class by one sign for each of them. -/
theorem of_flip (D : TangleDiagram S) (l : List D.V) :
    of k κ (D.flip l) = (-1) ^ l.length • of k κ D := by
  induction l with
  | nil =>
    rw [List.length_nil, pow_zero, one_smul]
    congr 1
  | cons v l ih =>
    have h := of_swapSlots (k := k) (κ := κ) (D.flip l) v (i := 1) (j := 2) (by decide)
    rw [TangleDiagram.flip_cons, h, ih, List.length_cons, pow_succ, mul_smul, neg_smul, one_smul,
      smul_neg]

/-- AS at all vertices: the class of the mirror image of a diagram is the class of the diagram
up to one sign for each trivalent vertex. -/
theorem of_mirror (D : TangleDiagram S) :
    of k κ D.mirror = (-1) ^ Fintype.card D.V • of k κ D := by
  rw [TangleDiagram.mirror, of_flip, Finset.length_toList, Finset.card_univ]

end TangleSpace

end Jacobi
