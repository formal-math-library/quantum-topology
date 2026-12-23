import Canon.Lemmas.Jacobi.Kirchhoff
import Canon.Lemmas.Jacobi.Linked

/-!
# Sliding a closed part of a diagram through a vertex

Let `S` be a set of vertices of a diagram `D` whose half-edges are paired among themselves (a union
of components), and cut `S` open at the edge of a half-edge `a`. Exchanging `a` with a half-edge
`h` outside `S` inserts the opened part into the edge of `h`. The class of the result does not
change when the inserted part is carried through a vertex (CDM, Lemma 7.2.2), nor when it is
turned around (CDM, Lemma 7.2.3).
-/

noncomputable section

namespace Jacobi

open Equiv

namespace Diagram

variable {V L : Type*} [DecidableEq V] [DecidableEq L] [Fintype V]
variable {R : Type*} [CommRing R] [Invertible (2 : R)]

omit [DecidableEq V] [DecidableEq L] [Fintype V] in
theorem inl_notMem_slotsOf {S : Finset V} {n : V} (hn : n ∉ S) (i : Fin 3) :
    (Sum.inl (n, i) : HalfEdge V L) ∉ slotsOf L S := fun hi => by
  obtain ⟨v, hv, j, hj⟩ := mem_slotsOf.mp hi
  simp only [Sum.inl.injEq, Prod.mk.injEq] at hj
  exact hn (hj.1 ▸ hv)

/-- Carrying a closed part through a vertex, normalised slots: the part `S`, cut open at `a` and
attached to slot `1` of `n`, may be attached to slot `2` by its other end instead. -/
theorem cls_conj_swap_slide_one_two (D : Diagram V L) (S : Finset V)
    (hS : ∀ h ∈ slotsOf L S, D.pair h ∈ slotsOf L S) {n : V} (hn : n ∉ S)
    {a : HalfEdge V L} (ha : a ∈ slotsOf L S) :
    (D.conj (swap a (Sum.inl (n, 1)))).cls R
      = (D.conj (swap (D.pair a) (Sum.inl (n, 2)))).cls R := by
  by_cases hloop : D.pair (Sum.inl (n, 1)) = Sum.inl (n, 2)
  · rw [← hloop, conj_swap_pair]
  have hb : (Sum.inl (n, 1) : HalfEdge V L) ∉ slotsOf L S := inl_notMem_slotsOf hn 1
  have hc : (Sum.inl (n, 2) : HalfEdge V L) ∉ slotsOf L S := inl_notMem_slotsOf hn 2
  have hbc : (Sum.inl (n, 1) : HalfEdge V L) ≠ Sum.inl (n, 2) := by simp
  have ha' : D.pair a ∈ slotsOf L S := hS a ha
  have hpp := D.pair_pair
  have hpn := D.pair_ne
  generalize hbdef : (Sum.inl (n, 1) : HalfEdge V L) = b at *
  generalize hcdef : (Sum.inl (n, 2) : HalfEdge V L) = c at *
  -- the diagram in which the vertex `n` is taken off its edge
  have hD0 : ∀ x, ((D.conj (swap a b)).conj (swap (D.pair a) c)).pair x
      = swap (D.pair a) c (swap a b (D.pair (swap a b (swap (D.pair a) c x)))) := by
    intro x; simp [conj]
  have hD0loop : ((D.conj (swap a b)).conj (swap (D.pair a) c)).pair b = c := by
    rw [hD0]; simp only [swap_apply_def]; grind
  subst hbdef hcdef
  have hK := kirchhoff_boundary (R := R) _ hD0loop S hn
  have hbd : (slotsOf L S).filter
      (fun h => ((D.conj (swap a (Sum.inl (n, 1)))).conj
        (swap (D.pair a) (Sum.inl (n, 2)))).pair h ∉ slotsOf L S) = {a, D.pair a} := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hD0]
    simp only [swap_apply_def]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hcon
      simp only [not_or] at hcon
      have h3 := hS h h1
      grind
    · rintro (rfl | rfl)
      · refine ⟨ha, fun hmem => ?_⟩
        have h3 := hS _ hmem
        grind
      · refine ⟨ha', fun hmem => ?_⟩
        have h3 := hS _ hmem
        grind
  rw [hbd, Finset.sum_pair (hpn a).symm] at hK
  -- the two terms
  have e1 : ((D.conj (swap a (Sum.inl (n, 1)))).conj (swap (D.pair a) (Sum.inl (n, 2)))).conj
      (swap (D.pair a) (Sum.inl (n, 2))) = D.conj (swap a (Sum.inl (n, 1))) := by
    rw [← conj_mul, swap_mul_self, conj_one]
  have e2 : ((D.conj (swap a (Sum.inl (n, 1)))).conj (swap (D.pair a) (Sum.inl (n, 2)))).conj
      (swap a (Sum.inl (n, 2))) = (D.conj (swap (D.pair a) (Sum.inl (n, 2)))).conj
        (swap (Sum.inl (n, 1)) (Sum.inl (n, 2))) := by
    have hperm : swap a (Sum.inl (n, 2)) * swap (D.pair a) (Sum.inl (n, 2))
        * swap a (Sum.inl (n, 1)) = swap (Sum.inl (n, 1)) (Sum.inl (n, 2))
        * swap (D.pair a) (Sum.inl (n, 2)) * swap a (D.pair a) (α := HalfEdge V L) := by
      ext x : 1
      simp only [Perm.mul_apply, swap_apply_def]
      grind
    rw [← conj_mul, ← conj_mul, hperm, conj_mul, conj_mul, conj_swap_self_pair, ← conj_mul]
  rw [e1, e2, cls_swap_slots _ _ (by decide)] at hK
  rw [← sub_eq_zero, sub_eq_add_neg, add_comm]
  exact hK

omit [DecidableEq V] [DecidableEq L] [Fintype V] in
theorem exists_perm_one_two {i j : Fin 3} (h : i ≠ j) :
    ∃ s : Perm (Fin 3), s i = 1 ∧ s j = 2 := by
  revert i j; decide

omit [Fintype V] [DecidableEq L] in
/-- A permutation of the slots of a vertex outside `S` fixes the half-edges of `S`. -/
theorem slotPerm_apply_of_mem_slotsOf {S : Finset V} {n : V} (hn : n ∉ S) (s : Perm (Fin 3))
    {h : HalfEdge V L} (hh : h ∈ slotsOf L S) : slotPerm L n s h = h := by
  obtain ⟨v, hv, i, rfl⟩ := mem_slotsOf.mp hh
  exact slotPerm_inl_of_ne (fun hvn : v = n => hn (hvn ▸ hv)) s i

/-- Carrying a closed part through a vertex (CDM, Lemma 7.2.2): the part `S`, cut open at `a` and
attached to a slot of a vertex `n` outside `S`, may be attached to any other slot of `n` by its
other end instead. -/
theorem cls_conj_swap_slide (D : Diagram V L) (S : Finset V)
    (hS : ∀ h ∈ slotsOf L S, D.pair h ∈ slotsOf L S) {n : V} (hn : n ∉ S)
    {a : HalfEdge V L} (ha : a ∈ slotsOf L S) {i j : Fin 3} (hij : i ≠ j) :
    (D.conj (swap a (Sum.inl (n, i)))).cls R
      = (D.conj (swap (D.pair a) (Sum.inl (n, j)))).cls R := by
  obtain ⟨s, hs1, hs2⟩ := exists_perm_one_two hij
  set ρ : Perm (HalfEdge V L) := slotPerm L n s with hρ
  have hfix : ∀ h ∈ slotsOf L S, ρ h = h := fun h hh => slotPerm_apply_of_mem_slotsOf hn s hh
  have hfix' : ∀ h ∈ slotsOf L S, ρ.symm h = h := fun h hh => by
    rw [Equiv.symm_apply_eq, hfix h hh]
  have hpair : ∀ h ∈ slotsOf L S, (D.conj ρ).pair h = D.pair h := fun h hh => by
    rw [map_pair, hfix' h hh, hfix _ (hS h hh)]
  have hS' : ∀ h ∈ slotsOf L S, (D.conj ρ).pair h ∈ slotsOf L S := fun h hh => by
    rw [hpair h hh]; exact hS h hh
  have key := cls_conj_swap_slide_one_two (R := R) (D.conj ρ) S hS' hn ha
  rw [hpair a ha] at key
  have e1 : (D.conj ρ).conj (swap a (Sum.inl (n, 1)))
      = (D.conj (swap a (Sum.inl (n, i)))).conj ρ := by
    rw [← conj_mul, ← conj_mul, mul_swap_eq_swap_mul, hfix a ha, hρ, slotPerm_inl_self, hs1]
  have e2 : (D.conj ρ).conj (swap (D.pair a) (Sum.inl (n, 2)))
      = (D.conj (swap (D.pair a) (Sum.inl (n, j)))).conj ρ := by
    rw [← conj_mul, ← conj_mul, mul_swap_eq_swap_mul, hfix _ (hS a ha), hρ, slotPerm_inl_self, hs2]
  rw [e1, e2, hρ, cls_conj_slotPerm, cls_conj_slotPerm] at key
  have := congrArg (fun z => ((Perm.sign s : ℤˣ) : ℤ) • z) key
  simp only [smul_smul] at this
  have hunit : ((Perm.sign s : ℤˣ) : ℤ) * ((Perm.sign s : ℤˣ) : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self]; rfl
  rwa [hunit, one_smul, one_smul] at this

/-- The class of the diagram obtained by inserting the part `S`, cut open at `a`, next to a vertex
`n` outside `S` depends neither on the slot of `n` nor on the end of the opened part that is
attached to it, and it is the same for a slot of `n` and for its partner. -/
theorem cls_conj_swap_vertex (D : Diagram V L) (S : Finset V)
    (hS : ∀ h ∈ slotsOf L S, D.pair h ∈ slotsOf L S) {n : V} (hn : n ∉ S)
    {a : HalfEdge V L} (ha : a ∈ slotsOf L S) (i j : Fin 3) :
    (D.conj (swap a (Sum.inl (n, i)))).cls R = (D.conj (swap a (Sum.inl (n, j)))).cls R ∧
    (D.conj (swap (D.pair a) (Sum.inl (n, i)))).cls R = (D.conj (swap a (Sum.inl (n, j)))).cls R ∧
    (D.conj (swap a (D.pair (Sum.inl (n, i))))).cls R
      = (D.conj (swap a (Sum.inl (n, j)))).cls R := by
  have ha' : D.pair a ∈ slotsOf L S := hS a ha
  have F : ∀ {i j : Fin 3}, i ≠ j → (D.conj (swap a (Sum.inl (n, i)))).cls R
      = (D.conj (swap (D.pair a) (Sum.inl (n, j)))).cls R :=
    fun hij => cls_conj_swap_slide D S hS hn ha hij
  have G : ∀ {i j : Fin 3}, i ≠ j → (D.conj (swap (D.pair a) (Sum.inl (n, i)))).cls R
      = (D.conj (swap a (Sum.inl (n, j)))).cls R := fun hij => by
    have := cls_conj_swap_slide (R := R) D S hS hn ha' hij
    rwa [D.pair_pair] at this
  have hthird : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
  have FF : ∀ i j : Fin 3, (D.conj (swap a (Sum.inl (n, i)))).cls R
      = (D.conj (swap a (Sum.inl (n, j)))).cls R := fun i j => by
    obtain ⟨k, hki, hkj⟩ := hthird i j
    rw [F (Ne.symm hki), G hkj]
  have GF : ∀ i j : Fin 3, (D.conj (swap (D.pair a) (Sum.inl (n, i)))).cls R
      = (D.conj (swap a (Sum.inl (n, j)))).cls R := fun i j => by
    obtain ⟨k, hki, -⟩ := hthird i i
    rw [G (Ne.symm hki), FF k j]
  refine ⟨FF i j, GF i j, ?_⟩
  have : D.conj (swap a (D.pair (Sum.inl (n, i))))
      = D.conj (swap (D.pair a) (Sum.inl (n, i))) := by
    rw [← conj_swap_pair, D.pair_pair]
  rw [this, GF i j]

section closed

variable [IsEmpty L]

omit [DecidableEq V] [DecidableEq L] [Fintype V] in
/-- In a graph without legs every half-edge sits at a trivalent vertex. -/
theorem exists_eq_inl (x : HalfEdge V L) : ∃ m k, x = Sum.inl (m, k) := by
  rcases x with ⟨m, k⟩ | l
  · exact ⟨m, k, rfl⟩
  · exact isEmptyElim l

omit [DecidableEq L] in
/-- In a graph without legs the complement of a set of vertices closed under the pairing is closed
under the pairing. -/
theorem pair_mem_slotsOf_compl (D : Diagram V L) (S : Finset V)
    (hS : ∀ h ∈ slotsOf L S, D.pair h ∈ slotsOf L S) :
    ∀ h ∈ slotsOf L Sᶜ, D.pair h ∈ slotsOf L Sᶜ := by
  intro h hh
  obtain ⟨m, k, hmk⟩ := exists_eq_inl (D.pair h)
  rw [hmk, mem_slotsOf]
  refine ⟨m, ?_, k, rfl⟩
  rw [Finset.mem_compl]
  intro hm
  have h1 : D.pair h ∈ slotsOf L S := by rw [hmk, mem_slotsOf]; exact ⟨m, hm, k, rfl⟩
  have h2 := hS _ h1
  rw [D.pair_pair] at h2
  obtain ⟨v, hv, i, rfl⟩ := mem_slotsOf.mp hh
  obtain ⟨v', hv', i', hvi⟩ := mem_slotsOf.mp h2
  simp only [Sum.inl.injEq, Prod.mk.injEq] at hvi
  rw [Finset.mem_compl] at hv
  exact hv (hvi.1 ▸ hv')

/-- The insertion of the opened part `S` next to a vertex outside `S` gives the same class at all
vertices of one component. -/
theorem cls_conj_swap_of_linked_right (D : Diagram V L) (S : Finset V)
    (hS : ∀ h ∈ slotsOf L S, D.pair h ∈ slotsOf L S) {a : HalfEdge V L} (ha : a ∈ slotsOf L S)
    {n : V} (hn : n ∉ S) {c : V ⊕ L} (h : D.Linked (Sum.inl n) c) :
    ∃ m, c = Sum.inl m ∧ m ∉ S ∧ ∀ j j' : Fin 3,
      (D.conj (swap a (Sum.inl (n, j)))).cls R = (D.conj (swap a (Sum.inl (m, j')))).cls R := by
  induction h with
  | refl => exact ⟨n, rfl, hn, fun j j' => (cls_conj_swap_vertex D S hS hn ha j j').1⟩
  | tail _ hbc ih =>
    obtain ⟨m, rfl, hm, hcls⟩ := ih
    obtain ⟨x, hx, hx'⟩ := hbc
    obtain ⟨m0, k, rfl⟩ := exists_eq_inl x
    have hm0 : m0 = m := by simpa [vertexOf] using hx
    subst hm0
    obtain ⟨m', k', hmk⟩ := exists_eq_inl (D.pair (Sum.inl (m0, k)))
    rw [hmk] at hx'
    have hm' : m' ∉ S := by
      intro hmem
      have h1 : D.pair (Sum.inl (m0, k)) ∈ slotsOf L S := by
        rw [hmk, mem_slotsOf]; exact ⟨m', hmem, k', rfl⟩
      have h2 := hS _ h1
      rw [D.pair_pair] at h2
      exact inl_notMem_slotsOf hm k h2
    refine ⟨m', by simpa [vertexOf] using hx'.symm, hm', fun j j' => ?_⟩
    rw [hcls j k, (cls_conj_swap_vertex (R := R) D S hS hm' ha j' k').1, ← hmk,
      (cls_conj_swap_vertex (R := R) D S hS hm ha k k).2.2]

/-- Independence of the connected sum of the chosen half-edges (CDM, Theorem 7.2.1): if the
half-edges of a set `S` of vertices of a graph without legs are paired among themselves, then the
class of the graph in which a half-edge of `S` and a half-edge outside `S` exchange their partners
depends only on the components of the two half-edges. -/
theorem cls_conj_swap_of_linked (D : Diagram V L) (S : Finset V)
    (hS : ∀ h ∈ slotsOf L S, D.pair h ∈ slotsOf L S) {u u' n n' : V} (hu : u ∈ S) (hn : n ∉ S)
    (h1 : D.Linked (Sum.inl u) (Sum.inl u')) (h2 : D.Linked (Sum.inl n) (Sum.inl n'))
    (i i' j j' : Fin 3) :
    (D.conj (swap (Sum.inl (u, i)) (Sum.inl (n, j)))).cls R
      = (D.conj (swap (Sum.inl (u', i')) (Sum.inl (n', j')))).cls R := by
  have ha : (Sum.inl (u, i) : HalfEdge V L) ∈ slotsOf L S := mem_slotsOf.mpr ⟨u, hu, i, rfl⟩
  obtain ⟨m, hm, hn', hcls⟩ := cls_conj_swap_of_linked_right (R := R) D S hS ha hn h2
  have hm' : m = n' := (Sum.inl_injective hm).symm
  subst hm'
  rw [hcls j j']
  have hb : (Sum.inl (m, j') : HalfEdge V L) ∈ slotsOf L Sᶜ :=
    mem_slotsOf.mpr ⟨m, Finset.mem_compl.mpr hn', j', rfl⟩
  have hu0 : u ∉ Sᶜ := by simpa using hu
  obtain ⟨m2, hm2, -, hcls2⟩ := cls_conj_swap_of_linked_right (R := R) D Sᶜ
    (pair_mem_slotsOf_compl D S hS) hb hu0 h1
  have hm2' : m2 = u' := (Sum.inl_injective hm2).symm
  subst hm2'
  rw [swap_comm, hcls2 i i', swap_comm]

end closed

/-- A graph with a bridge is zero (CDM, Lemma 7.2.6): if all half-edges of a set `S` of vertices
are paired among themselves, except for one that is joined to a vertex outside `S`, then the class
of the graph vanishes. -/
theorem cls_eq_zero_of_bridge (D : Diagram V L) (S : Finset V) {a : HalfEdge V L}
    (ha : a ∈ slotsOf L S) (hS : ∀ h ∈ slotsOf L S, h ≠ a → D.pair h ∈ slotsOf L S)
    {n : V} (hn : n ∉ S) {i : Fin 3} (hpair : D.pair a = Sum.inl (n, i)) : D.cls R = 0 := by
  -- normalise the slot of `n` to `1`
  obtain ⟨s, hs1⟩ : ∃ s : Perm (Fin 3), s i = 1 := ⟨swap i 1, swap_apply_left i 1⟩
  set ρ : Perm (HalfEdge V L) := slotPerm L n s with hρ
  have hfix : ∀ h ∈ slotsOf L S, ρ h = h := fun h hh => slotPerm_apply_of_mem_slotsOf hn s hh
  have hfix' : ∀ h ∈ slotsOf L S, ρ.symm h = h := fun h hh => by
    rw [Equiv.symm_apply_eq, hfix h hh]
  suffices hzero : (D.conj ρ).cls R = 0 by
    rw [hρ, cls_conj_slotPerm] at hzero
    have := congrArg (fun z => ((Perm.sign s : ℤˣ) : ℤ) • z) hzero
    simp only [smul_smul, smul_zero] at this
    have hunit : ((Perm.sign s : ℤˣ) : ℤ) * ((Perm.sign s : ℤˣ) : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self]; rfl
    rwa [hunit, one_smul] at this
  have hpair' : (D.conj ρ).pair a = Sum.inl (n, 1) := by
    rw [map_pair, hfix' a ha, hpair, hρ, slotPerm_inl_self, hs1]
  have hS' : ∀ h ∈ slotsOf L S, h ≠ a → (D.conj ρ).pair h ∈ slotsOf L S := fun h hh hne => by
    rw [map_pair, hfix' h hh, hfix _ (hS h hh hne)]; exact hS h hh hne
  generalize D.conj ρ = E at hpair' hS' ⊢
  have hb : (Sum.inl (n, 1) : HalfEdge V L) ∉ slotsOf L S := inl_notMem_slotsOf hn 1
  have hc : (Sum.inl (n, 2) : HalfEdge V L) ∉ slotsOf L S := inl_notMem_slotsOf hn 2
  have hbc : (Sum.inl (n, 1) : HalfEdge V L) ≠ Sum.inl (n, 2) := by simp
  have hpp := E.pair_pair
  have hpn := E.pair_ne
  generalize hbdef : (Sum.inl (n, 1) : HalfEdge V L) = b at *
  generalize hcdef : (Sum.inl (n, 2) : HalfEdge V L) = c at *
  have hE0 : ∀ x, (E.conj (swap a c)).pair x = swap a c (E.pair (swap a c x)) := by
    intro x; simp [conj]
  have hloop : (E.conj (swap a c)).pair b = c := by
    rw [hE0]; simp only [swap_apply_def]; grind
  subst hbdef hcdef
  have hK := kirchhoff_boundary (R := R) _ hloop S hn
  have hbd : (slotsOf L S).filter
      (fun h => (E.conj (swap a (Sum.inl (n, 2)))).pair h ∉ slotsOf L S) = {a} := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_singleton, hE0]
    simp only [swap_apply_def]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hcon
      have h3 := hS' h h1 hcon
      grind
    · rintro rfl
      refine ⟨ha, fun hmem => ?_⟩
      by_cases hq : E.pair (Sum.inl (n, 2)) = h
      · grind
      · have h3 := hS' _ hmem
        grind
  rw [hbd, Finset.sum_singleton, ← conj_mul, swap_mul_self, conj_one] at hK
  exact hK

end Diagram

end Jacobi

end
