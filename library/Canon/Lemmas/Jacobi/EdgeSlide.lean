import Canon.Lemmas.Jacobi.Slide

/-!
# Cutting a closed part of a diagram at another edge

Let `S` be a set of vertices of a diagram `D` whose half-edges are paired among themselves.
Exchanging a half-edge `a` of `S` with a half-edge `x` outside `S` cuts `S` open at the edge of
`a` and inserts it into the edge of `x`. The diagram outside `S` may have legs. The class of the
result does not change when the cut is moved to another edge of the same component of `S`, when
the opened part is turned around, or when it is inserted into another edge of the same component
outside `S`.
-/

noncomputable section

namespace Jacobi

open Equiv

namespace Diagram

variable {V L : Type*} [DecidableEq V] [DecidableEq L] [Fintype V]
variable {R : Type*} [CommRing R] [Invertible (2 : R)]

omit [DecidableEq L] [Fintype V] in
/-- The half-edges at the vertices of `S` other than `u`. -/
theorem mem_slotsOf_erase_iff {S : Finset V} {u : V} {h : HalfEdge V L} :
    h ∈ slotsOf L (S.erase u) ↔ h ∈ slotsOf L S ∧ ∀ m : Fin 3, h ≠ Sum.inl (u, m) := by
  simp only [mem_slotsOf, Finset.mem_erase]
  constructor
  · rintro ⟨v, ⟨hvu, hv⟩, i, rfl⟩
    refine ⟨⟨v, hv, i, rfl⟩, fun m h => ?_⟩
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    exact hvu h.1
  · rintro ⟨⟨v, hv, i, rfl⟩, hne⟩
    refine ⟨v, ⟨?_, hv⟩, i, rfl⟩
    rintro rfl
    exact hne i rfl

omit [DecidableEq L] [Fintype V] in
/-- The half-edges at the vertices of `S` other than `u`, the three slots of `u` listed. -/
theorem mem_slotsOf_erase {S : Finset V} {u : V} {h : HalfEdge V L} :
    h ∈ slotsOf L (S.erase u) ↔
      h ∈ slotsOf L S ∧ h ≠ Sum.inl (u, 0) ∧ h ≠ Sum.inl (u, 1) ∧ h ≠ Sum.inl (u, 2) := by
  rw [mem_slotsOf_erase_iff]
  refine and_congr_right fun _ => ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h m => ?_⟩
  fin_cases m
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- Moving the cut through a vertex, normalised slots: the part `S`, cut open at slot `2` of its
vertex `u` and inserted into the edge of `a`, is the part cut open at slot `1` of `u` and inserted
the other way round. -/
theorem cls_conj_swap_cut_two_one (D : Diagram V L) (S : Finset V)
    (hS : ∀ h ∈ slotsOf L S, D.pair h ∈ slotsOf L S) {u : V} (hu : u ∈ S)
    (hloop : ∀ i j : Fin 3, D.pair (Sum.inl (u, i)) ≠ Sum.inl (u, j))
    {a : HalfEdge V L} (ha : a ∉ slotsOf L S) :
    (D.conj (swap (Sum.inl (u, 2)) (D.pair a))).cls R
      = (D.conj (swap (Sum.inl (u, 1)) a)).cls R := by
  have ha' : D.pair a ∉ slotsOf L S := fun h => ha (by have := hS _ h; rwa [D.pair_pair] at this)
  have hzS : (Sum.inl (u, 0) : HalfEdge V L) ∈ slotsOf L S := mem_slotsOf.mpr ⟨u, hu, 0, rfl⟩
  have hbS : (Sum.inl (u, 1) : HalfEdge V L) ∈ slotsOf L S := mem_slotsOf.mpr ⟨u, hu, 1, rfl⟩
  have hcS : (Sum.inl (u, 2) : HalfEdge V L) ∈ slotsOf L S := mem_slotsOf.mpr ⟨u, hu, 2, rfl⟩
  have hzb : (Sum.inl (u, 0) : HalfEdge V L) ≠ Sum.inl (u, 1) := by simp
  have hzc : (Sum.inl (u, 0) : HalfEdge V L) ≠ Sum.inl (u, 2) := by simp
  have hbc : (Sum.inl (u, 1) : HalfEdge V L) ≠ Sum.inl (u, 2) := by simp
  have hl00 := hloop 0 0
  have hl01 := hloop 0 1
  have hl02 := hloop 0 2
  have hl10 := hloop 1 0
  have hl11 := hloop 1 1
  have hl12 := hloop 1 2
  have hl20 := hloop 2 0
  have hl21 := hloop 2 1
  have hl22 := hloop 2 2
  have hpp := D.pair_pair
  have hpn := D.pair_ne
  have hme : ∀ h : HalfEdge V L, h ∈ slotsOf L (S.erase u) ↔
      h ∈ slotsOf L S ∧ h ≠ Sum.inl (u, 0) ∧ h ≠ Sum.inl (u, 1) ∧ h ≠ Sum.inl (u, 2) :=
    fun h => mem_slotsOf_erase
  have hsw : ∀ E : Diagram V L, (E.conj (swap (Sum.inl (u, 1)) (Sum.inl (u, 2)))).cls R
      = - E.cls R := fun E => cls_swap_slots E u (by decide)
  have hlp : ∀ E : Diagram V L, E.pair (Sum.inl (u, 2)) = Sum.inl (u, 0) → E.cls R = 0 :=
    fun E h => cls_eq_zero_of_loop E h
  have hK : ∀ E : Diagram V L, E.pair (Sum.inl (u, 1)) = Sum.inl (u, 2) →
      ∑ h ∈ (slotsOf L (S.erase u)).filter (fun h => E.pair h ∉ slotsOf L (S.erase u)),
        (E.conj (swap h (Sum.inl (u, 2)))).cls R = 0 :=
    fun E h => kirchhoff_boundary (R := R) E h (S.erase u) (Finset.notMem_erase u S)
  clear hloop hu
  generalize (Sum.inl (u, 0) : HalfEdge V L) = z at *
  generalize (Sum.inl (u, 1) : HalfEdge V L) = b at *
  generalize (Sum.inl (u, 2) : HalfEdge V L) = c at *
  -- the diagram in which the vertex `u` is taken off its edges
  have hD0 : ∀ x, ((D.conj (swap a b)).conj (swap (D.pair a) c)).pair x
      = swap (D.pair a) c (swap a b (D.pair (swap a b (swap (D.pair a) c x)))) := by
    intro x; simp [conj]
  have hD0loop : ((D.conj (swap a b)).conj (swap (D.pair a) c)).pair b = c := by
    clear hK hsw hlp hme
    rw [hD0]; simp only [swap_apply_def]; grind
  have key := hK _ hD0loop
  have hbd : (slotsOf L (S.erase u)).filter
      (fun h => ((D.conj (swap a b)).conj (swap (D.pair a) c)).pair h ∉ slotsOf L (S.erase u))
      = {D.pair z, D.pair b, D.pair c} := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hD0, hme]
    simp only [swap_apply_def]
    clear hK hsw hlp hme key hD0 hD0loop
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      by_contra hcon
      simp only [not_or] at hcon
      have h6 := hS h h1
      grind
    · rintro (rfl | rfl | rfl)
      · have h6 := hS _ hzS
        grind
      · have h6 := hS _ hbS
        grind
      · have h6 := hS _ hcS
        grind
  have hn1 : D.pair z ∉ ({D.pair b, D.pair c} : Finset (HalfEdge V L)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hzb (D.pair_injective h), fun h => hzc (D.pair_injective h)⟩
  have hn2 : D.pair b ∉ ({D.pair c} : Finset (HalfEdge V L)) := by
    simp only [Finset.mem_singleton]
    exact fun h => hbc (D.pair_injective h)
  rw [hbd, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton] at key
  -- the term of the edge at slot `0` has a loop
  have t0 : (((D.conj (swap a b)).conj (swap (D.pair a) c)).conj (swap (D.pair z) c)).cls R
      = 0 := by
    refine hlp _ ?_
    have : ∀ x, (((D.conj (swap a b)).conj (swap (D.pair a) c)).conj (swap (D.pair z) c)).pair x
        = swap (D.pair z) c (swap (D.pair a) c (swap a b (D.pair (swap a b (swap (D.pair a) c
          (swap (D.pair z) c x)))))) := by
      intro x; simp [conj]
    rw [this]; simp only [swap_apply_def]
    have h6 := hS _ hzS
    clear hK hsw hlp hme key hD0 hD0loop hbd this
    grind
  -- the term of the edge at slot `1` is the part cut at slot `2`
  have t1 : ((D.conj (swap a b)).conj (swap (D.pair a) c)).conj (swap (D.pair b) c)
      = D.conj (swap c (D.pair a)) := by
    have hperm : swap (D.pair b) c * swap (D.pair a) c * swap a b
        = swap c (D.pair a) * (swap a b * swap (D.pair a) (D.pair b)) := by
      ext x : 1
      simp only [Perm.mul_apply, swap_apply_def]
      have h6 := hS _ hbS
      clear hK hsw hlp hme key hD0 hD0loop hbd t0
      grind
    rw [← conj_mul, ← conj_mul, hperm, conj_mul, conj_mul, conj_swap_pair, ← conj_mul (swap a b),
      swap_mul_self, conj_one]
  -- the term of the edge at slot `2` is the part cut at slot `1`, with two slots exchanged
  have t2 : ((D.conj (swap a b)).conj (swap (D.pair a) c)).conj (swap (D.pair c) c)
      = (D.conj (swap b a)).conj (swap b c) := by
    have hperm : swap (D.pair c) c * swap (D.pair a) c * swap a b
        = swap b c * swap b a * (swap a c * swap (D.pair a) (D.pair c) * swap c (D.pair c)) := by
      ext x : 1
      simp only [Perm.mul_apply, swap_apply_def]
      have h6 := hS _ hcS
      clear hK hsw hlp hme key hD0 hD0loop hbd t0 t1
      grind
    have e : D.conj (swap a c * swap (D.pair a) (D.pair c) * swap c (D.pair c)) = D := by
      rw [conj_mul, conj_swap_self_pair, conj_mul, conj_swap_pair, ← conj_mul, swap_mul_self,
        conj_one]
    rw [← conj_mul, ← conj_mul, hperm, conj_mul (swap b c * swap b a), e, conj_mul]
  rw [t0, t1, t2, hsw, zero_add, add_neg_eq_zero] at key
  exact key

omit [DecidableEq L] [Fintype V] in
/-- A permutation of the slots of a vertex of `S` fixes the half-edges outside `S`. -/
theorem slotPerm_apply_of_notMem_slotsOf {S : Finset V} {u : V} (hu : u ∈ S) (s : Perm (Fin 3))
    {h : HalfEdge V L} (hh : h ∉ slotsOf L S) : slotPerm L u s h = h := by
  rcases h with ⟨w, i⟩ | l
  · refine slotPerm_inl_of_ne (fun hwu => hh ?_) s i
    exact mem_slotsOf.mpr ⟨w, hwu ▸ hu, i, rfl⟩
  · rfl

omit [DecidableEq L] [Fintype V] in
/-- A permutation of the slots of a vertex of `S` keeps the half-edges of `S`. -/
theorem slotPerm_mem_slotsOf_iff {S : Finset V} {u : V} (hu : u ∈ S) (s : Perm (Fin 3))
    {h : HalfEdge V L} : slotPerm L u s h ∈ slotsOf L S ↔ h ∈ slotsOf L S := by
  rcases h with ⟨w, i⟩ | l
  · by_cases hw : w = u
    · subst hw
      rw [slotPerm_inl_self]
      exact ⟨fun _ => mem_slotsOf.mpr ⟨w, hu, i, rfl⟩, fun _ => mem_slotsOf.mpr ⟨w, hu, _, rfl⟩⟩
    · rw [slotPerm_inl_of_ne hw]
  · rw [slotPerm_inr]

/-- Moving the cut through a vertex: the part `S`, cut open at slot `j` of its vertex `u` and
inserted into the edge of `a`, is the part cut open at another slot `i` of `u` and inserted the
other way round. -/
theorem cls_conj_swap_cut (D : Diagram V L) (S : Finset V)
    (hS : ∀ h ∈ slotsOf L S, D.pair h ∈ slotsOf L S) {u : V} (hu : u ∈ S)
    (hloop : ∀ i j : Fin 3, D.pair (Sum.inl (u, i)) ≠ Sum.inl (u, j))
    {a : HalfEdge V L} (ha : a ∉ slotsOf L S) {i j : Fin 3} (hij : i ≠ j) :
    (D.conj (swap (Sum.inl (u, j)) (D.pair a))).cls R
      = (D.conj (swap (Sum.inl (u, i)) a)).cls R := by
  have ha' : D.pair a ∉ slotsOf L S := fun h => ha (by have := hS _ h; rwa [D.pair_pair] at this)
  obtain ⟨s, hs1, hs2⟩ := exists_perm_one_two hij
  set ρ : Perm (HalfEdge V L) := slotPerm L u s with hρ
  have hfix : ∀ h ∉ slotsOf L S, ρ h = h := fun h hh => slotPerm_apply_of_notMem_slotsOf hu s hh
  have hfix' : ∀ h ∉ slotsOf L S, ρ.symm h = h := fun h hh => by
    rw [Equiv.symm_apply_eq, hfix h hh]
  have hmem : ∀ h, ρ h ∈ slotsOf L S ↔ h ∈ slotsOf L S := fun h => slotPerm_mem_slotsOf_iff hu s
  have hmem' : ∀ h, ρ.symm h ∈ slotsOf L S ↔ h ∈ slotsOf L S := fun h => by
    rw [← hmem (ρ.symm h), Equiv.apply_symm_apply]
  have hslot : ∀ m : Fin 3, ρ.symm (Sum.inl (u, m)) = Sum.inl (u, s.symm m) := fun m => by
    rw [Equiv.symm_apply_eq, hρ, slotPerm_inl_self, Equiv.apply_symm_apply]
  have hS' : ∀ h ∈ slotsOf L S, (D.conj ρ).pair h ∈ slotsOf L S := fun h hh => by
    rw [map_pair, hmem]
    exact hS _ ((hmem' h).mpr hh)
  have hloop' : ∀ i j : Fin 3, (D.conj ρ).pair (Sum.inl (u, i)) ≠ Sum.inl (u, j) := by
    intro i' j' h
    rw [map_pair, hslot, ← Equiv.eq_symm_apply, hslot] at h
    exact hloop _ _ h
  have key := cls_conj_swap_cut_two_one (R := R) (D.conj ρ) S hS' hu hloop' ha
  have hpa : (D.conj ρ).pair a = D.pair a := by
    rw [map_pair, hfix' a ha, hfix _ ha']
  rw [hpa] at key
  have e1 : (D.conj ρ).conj (swap (Sum.inl (u, 2)) (D.pair a))
      = (D.conj (swap (Sum.inl (u, j)) (D.pair a))).conj ρ := by
    rw [← conj_mul, ← conj_mul, mul_swap_eq_swap_mul, hfix _ ha', hρ, slotPerm_inl_self, hs2]
  have e2 : (D.conj ρ).conj (swap (Sum.inl (u, 1)) a)
      = (D.conj (swap (Sum.inl (u, i)) a)).conj ρ := by
    rw [← conj_mul, ← conj_mul, mul_swap_eq_swap_mul, hfix _ ha, hρ, slotPerm_inl_self, hs1]
  rw [e1, e2, hρ, cls_conj_slotPerm, cls_conj_slotPerm] at key
  have := congrArg (fun z => ((Perm.sign s : ℤˣ) : ℤ) • z) key
  simp only [smul_smul] at this
  have hunit : ((Perm.sign s : ℤˣ) : ℤ) * ((Perm.sign s : ℤˣ) : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self]; rfl
  rwa [hunit, one_smul, one_smul] at this

/-- The class of the diagram obtained by cutting the part `S` open at a slot of its vertex `u`,
which carries no loop, and inserting it into the edge of a half-edge `a` outside `S` depends
neither on the slot of `u` nor on the direction of the insertion. -/
theorem cls_conj_swap_cut_vertex (D : Diagram V L) (S : Finset V)
    (hS : ∀ h ∈ slotsOf L S, D.pair h ∈ slotsOf L S) {u : V} (hu : u ∈ S)
    (hloop : ∀ i j : Fin 3, D.pair (Sum.inl (u, i)) ≠ Sum.inl (u, j))
    {a : HalfEdge V L} (ha : a ∉ slotsOf L S) (i j : Fin 3) :
    (D.conj (swap (Sum.inl (u, i)) a)).cls R = (D.conj (swap (Sum.inl (u, j)) a)).cls R ∧
    (D.conj (swap (Sum.inl (u, i)) (D.pair a))).cls R
      = (D.conj (swap (Sum.inl (u, j)) a)).cls R := by
  have ha' : D.pair a ∉ slotsOf L S := fun h => ha (by have := hS _ h; rwa [D.pair_pair] at this)
  have F : ∀ {i j : Fin 3}, i ≠ j → (D.conj (swap (Sum.inl (u, j)) (D.pair a))).cls R
      = (D.conj (swap (Sum.inl (u, i)) a)).cls R :=
    fun hij => cls_conj_swap_cut D S hS hu hloop ha hij
  have G : ∀ {i j : Fin 3}, i ≠ j → (D.conj (swap (Sum.inl (u, j)) a)).cls R
      = (D.conj (swap (Sum.inl (u, i)) (D.pair a))).cls R := fun hij => by
    have := cls_conj_swap_cut (R := R) D S hS hu hloop ha' hij
    rwa [D.pair_pair] at this
  have hthird : ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ j ≠ k ∧ k ≠ i := by decide
  have turn : ∀ i : Fin 3, (D.conj (swap (Sum.inl (u, i)) a)).cls R
      = (D.conj (swap (Sum.inl (u, i)) (D.pair a))).cls R := fun i => by
    obtain ⟨j, k, hij, hjk, hki⟩ := hthird i
    rw [← F hij, ← G hjk, ← F hki]
  have slot : ∀ i j : Fin 3, (D.conj (swap (Sum.inl (u, i)) a)).cls R
      = (D.conj (swap (Sum.inl (u, j)) a)).cls R := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · rw [← F hij, ← turn j]
  exact ⟨slot i j, by rw [← turn i, slot i j]⟩

/-- A closed part with a loop at one of its vertices, cut open and inserted into an edge outside
it, gives the class zero. -/
theorem cls_conj_swap_eq_zero_of_loop (D : Diagram V L) (S : Finset V)
    (hS : ∀ h ∈ slotsOf L S, D.pair h ∈ slotsOf L S) {u : V} (hu : u ∈ S) {i j : Fin 3}
    (hl : D.pair (Sum.inl (u, i)) = Sum.inl (u, j)) {a x : HalfEdge V L}
    (ha : a ∈ slotsOf L S) (hx : x ∉ slotsOf L S) : (D.conj (swap a x)).cls R = 0 := by
  have hij : i ≠ j := fun h => D.pair_ne (Sum.inl (u, i)) (by rw [hl, h])
  have hax : a ≠ x := fun h => hx (h ▸ ha)
  have hl' : D.pair (Sum.inl (u, j)) = Sum.inl (u, i) := by rw [← hl, D.pair_pair]
  have hiS : (Sum.inl (u, i) : HalfEdge V L) ∈ slotsOf L S := mem_slotsOf.mpr ⟨u, hu, i, rfl⟩
  have hjS : (Sum.inl (u, j) : HalfEdge V L) ∈ slotsOf L S := mem_slotsOf.mpr ⟨u, hu, j, rfl⟩
  have hpair : ∀ y, (D.conj (swap a x)).pair y = swap a x (D.pair (swap a x y)) := by
    intro y; simp [conj]
  by_cases hcase : a ≠ Sum.inl (u, i) ∧ a ≠ Sum.inl (u, j)
  · -- the loop is not cut
    refine cls_eq_zero_of_loop (v := u) (i := i) (j := j) _ ?_
    rw [hpair]
    simp only [swap_apply_def]
    grind
  · -- the loop is cut: the rest of the part hangs on a bridge
    have hthird : ∀ i j : Fin 3, i ≠ j →
        ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ m : Fin 3, m = i ∨ m = j ∨ m = k := by decide
    obtain ⟨k, hki, hkj, hall⟩ := hthird i j hij
    have hkS : (Sum.inl (u, k) : HalfEdge V L) ∈ slotsOf L S := mem_slotsOf.mpr ⟨u, hu, k, rfl⟩
    have hme : ∀ h : HalfEdge V L, h ∈ slotsOf L (S.erase u) ↔
        h ∈ slotsOf L S ∧ h ≠ Sum.inl (u, i) ∧ h ≠ Sum.inl (u, j) ∧ h ≠ Sum.inl (u, k) := by
      intro h
      rw [mem_slotsOf_erase_iff]
      refine and_congr_right fun _ => ⟨fun h => ⟨h i, h j, h k⟩, fun h m => ?_⟩
      rcases hall m with rfl | rfl | rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    have hik : (Sum.inl (u, i) : HalfEdge V L) ≠ Sum.inl (u, k) := by simp [hki.symm]
    have hjk : (Sum.inl (u, j) : HalfEdge V L) ≠ Sum.inl (u, k) := by simp [hkj.symm]
    have hij' : (Sum.inl (u, i) : HalfEdge V L) ≠ Sum.inl (u, j) := by simp [hij]
    have hbr : ∀ E : Diagram V L, D.pair (Sum.inl (u, k)) ∈ slotsOf L (S.erase u) →
        (∀ h ∈ slotsOf L (S.erase u), h ≠ D.pair (Sum.inl (u, k)) →
          E.pair h ∈ slotsOf L (S.erase u)) →
        E.pair (D.pair (Sum.inl (u, k))) = Sum.inl (u, k) → E.cls R = 0 :=
      fun E h1 h2 h3 => cls_eq_zero_of_bridge E (S.erase u) h1 h2 (Finset.notMem_erase u S) h3
    have hpp := D.pair_pair
    have hpn := D.pair_ne
    have h6 := hS _ hkS
    refine hbr _ ?_ ?_ ?_
    · rw [hme]
      clear hbr hme hpair
      generalize (Sum.inl (u, i) : HalfEdge V L) = p at *
      generalize (Sum.inl (u, j) : HalfEdge V L) = q at *
      generalize (Sum.inl (u, k) : HalfEdge V L) = c at *
      grind
    · intro h hh hne
      rw [hme] at hh ⊢
      rw [hpair]
      simp only [swap_apply_def]
      have h7 := hS _ hh.1
      clear hbr hme hpair
      generalize (Sum.inl (u, i) : HalfEdge V L) = p at *
      generalize (Sum.inl (u, j) : HalfEdge V L) = q at *
      generalize (Sum.inl (u, k) : HalfEdge V L) = c at *
      grind
    · rw [hpair]
      simp only [swap_apply_def]
      clear hbr hme hpair
      generalize (Sum.inl (u, i) : HalfEdge V L) = p at *
      generalize (Sum.inl (u, j) : HalfEdge V L) = q at *
      generalize (Sum.inl (u, k) : HalfEdge V L) = c at *
      grind

omit [DecidableEq V] [DecidableEq L] [Fintype V] in
/-- A half-edge lies at a vertex of `S` exactly when its vertex is in `S`. -/
theorem mem_slotsOf_iff_vertexOf {S : Finset V} {h : HalfEdge V L} :
    h ∈ slotsOf L S ↔ ∃ v ∈ S, vertexOf h = Sum.inl v := by
  rcases h with ⟨w, i⟩ | l
  · rw [mem_slotsOf]
    constructor
    · rintro ⟨v, hv, j, hj⟩
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hj
      exact ⟨v, hv, by rw [hj.1]; rfl⟩
    · rintro ⟨v, hv, hw⟩
      have : w = v := Sum.inl_injective hw
      exact ⟨v, hv, i, by rw [this]⟩
  · rw [mem_slotsOf]
    constructor
    · rintro ⟨v, _, j, hj⟩
      exact absurd hj (by simp)
    · rintro ⟨v, _, hw⟩
      exact absurd hw (by simp [vertexOf])

omit [DecidableEq V] [DecidableEq L] [Fintype V] in
/-- A chain of edges neither leaves nor enters a set of vertices closed under the pairing. -/
theorem Linked.mem_iff_of_closed {D : Diagram V L} {S : Finset V}
    (hS : ∀ h ∈ slotsOf L S, D.pair h ∈ slotsOf L S) {p q : V ⊕ L} (h : D.Linked p q) :
    (∃ v ∈ S, p = Sum.inl v) ↔ ∃ v ∈ S, q = Sum.inl v := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    rw [ih]
    obtain ⟨y, rfl, rfl⟩ := hbc
    rw [← mem_slotsOf_iff_vertexOf, ← mem_slotsOf_iff_vertexOf]
    exact ⟨hS y, fun h => by have := hS _ h; rwa [D.pair_pair] at this⟩

/-- Independence of the insertion of a closed part into an edge (CDM, Lemmas 7.2.2 and 7.2.3, for
a diagram that may have legs): if the half-edges of a set `S` of vertices are paired among
themselves, then the class of the diagram in which a half-edge `a` of `S` and a half-edge `x`
outside `S`, at a vertex or at a leg, exchange their partners depends only on the components of
`a` and of `x`. -/
theorem cls_conj_swap_eq_of_linked_of_closed (D : Diagram V L) (S : Finset V)
    (hS : ∀ h ∈ slotsOf L S, D.pair h ∈ slotsOf L S)
    {a a' x x' : HalfEdge V L} (ha : a ∈ slotsOf L S) (hx : x ∉ slotsOf L S)
    (h1 : D.Linked (vertexOf a) (vertexOf a')) (h2 : D.Linked (vertexOf x) (vertexOf x')) :
    (D.conj (swap a x)).cls R = (D.conj (swap a' x')).cls R := by
  have hS' : ∀ h ∉ slotsOf L S, D.pair h ∉ slotsOf L S := fun h hh hp => hh (by
    have := hS _ hp; rwa [D.pair_pair] at this)
  have ha' : a' ∈ slotsOf L S := by
    rw [mem_slotsOf_iff_vertexOf] at ha ⊢
    exact (h1.mem_iff_of_closed hS).mp ha
  have hx' : x' ∉ slotsOf L S := by
    rw [mem_slotsOf_iff_vertexOf] at hx ⊢
    exact fun h => hx ((h2.mem_iff_of_closed hS).mpr h)
  by_cases hL : ∃ u ∈ S, ∃ i j : Fin 3, D.pair (Sum.inl (u, i)) = Sum.inl (u, j)
  · obtain ⟨u, hu, i, j, hl⟩ := hL
    rw [cls_conj_swap_eq_zero_of_loop D S hS hu hl ha hx,
      cls_conj_swap_eq_zero_of_loop D S hS hu hl ha' hx']
  have hno : ∀ u ∈ S, ∀ i j : Fin 3, D.pair (Sum.inl (u, i)) ≠ Sum.inl (u, j) :=
    fun u hu i j h => hL ⟨u, hu, i, j, h⟩
  -- turning the opened part around
  have turn : ∀ y ∈ slotsOf L S, ∀ w ∉ slotsOf L S,
      (D.conj (swap y (D.pair w))).cls R = (D.conj (swap y w)).cls R := by
    intro y hy w hw
    obtain ⟨u, hu, i, rfl⟩ := mem_slotsOf.mp hy
    exact (cls_conj_swap_cut_vertex D S hS hu (hno u hu) hw i i).2
  have turn' : ∀ y ∈ slotsOf L S, ∀ w ∉ slotsOf L S,
      (D.conj (swap (D.pair y) w)).cls R = (D.conj (swap y w)).cls R := by
    intro y hy w hw
    have h := conj_swap_pair D y (D.pair w)
    rw [D.pair_pair] at h
    rw [h, turn y hy w hw]
  -- two half-edges at one vertex of `S`
  have same : ∀ y ∈ slotsOf L S, ∀ y', vertexOf y = vertexOf y' → ∀ w ∉ slotsOf L S,
      (D.conj (swap y w)).cls R = (D.conj (swap y' w)).cls R := by
    intro y hy y' hyy w hw
    obtain ⟨u, hu, i, rfl⟩ := mem_slotsOf.mp hy
    rcases y' with ⟨u', j⟩ | l
    · have : u = u' := Sum.inl_injective hyy
      subst this
      exact (cls_conj_swap_cut_vertex D S hS hu (hno u hu) hw i j).1
    · exact absurd hyy (by simp [vertexOf])
  -- two half-edges at one vertex or leg outside `S`
  have same' : ∀ w ∉ slotsOf L S, ∀ w', vertexOf w = vertexOf w' → ∀ y ∈ slotsOf L S,
      (D.conj (swap y w)).cls R = (D.conj (swap y w')).cls R := by
    intro w hw w' hww y hy
    rcases w with ⟨n, i⟩ | l
    · rcases w' with ⟨n', j⟩ | l'
      · have : n = n' := Sum.inl_injective hww
        subst this
        have hn : n ∉ S := fun hn => hw (mem_slotsOf.mpr ⟨n, hn, i, rfl⟩)
        exact (cls_conj_swap_vertex D S hS hn hy i j).1
      · exact absurd hww (by simp [vertexOf])
    · rcases w' with ⟨n', j⟩ | l'
      · exact absurd hww (by simp [vertexOf])
      · have : l = l' := Sum.inr_injective hww
        rw [this]
  -- the cut moves inside its component
  have left : ∀ p q, D.Linked p q → ∀ y ∈ slotsOf L S, ∀ y', vertexOf y = p → vertexOf y' = q →
      (D.conj (swap y x)).cls R = (D.conj (swap y' x)).cls R := by
    intro p q hpq
    induction hpq with
    | refl => exact fun y hy y' hyp hy'p => same y hy y' (hyp.trans hy'p.symm) x hx
    | tail hpb hbc ih =>
      intro y hy y' hyp hy'c
      obtain ⟨t, htb, htc⟩ := hbc
      have ht : t ∈ slotsOf L S := by
        rw [mem_slotsOf_iff_vertexOf] at hy ⊢
        rw [htb]
        rw [hyp] at hy
        exact (Linked.mem_iff_of_closed hS hpb).mp hy
      rw [ih y hy t hyp htb, ← turn' t ht x hx]
      exact same _ (hS t ht) y' (htc.trans hy'c.symm) x hx
  -- the place of the insertion moves inside its component
  have right : ∀ p q, D.Linked p q → ∀ w ∉ slotsOf L S, ∀ w', vertexOf w = p → vertexOf w' = q →
      (D.conj (swap a' w)).cls R = (D.conj (swap a' w')).cls R := by
    intro p q hpq
    induction hpq with
    | refl => exact fun w hw w' hwp hw'p => same' w hw w' (hwp.trans hw'p.symm) a' ha'
    | tail hpb hbc ih =>
      intro w hw w' hwp hw'c
      obtain ⟨t, htb, htc⟩ := hbc
      have ht : t ∉ slotsOf L S := by
        rw [mem_slotsOf_iff_vertexOf] at hw ⊢
        rw [htb]
        rw [hwp] at hw
        exact fun h => hw ((Linked.mem_iff_of_closed hS hpb).mpr h)
      rw [ih w hw t hwp htb, ← turn a' ha' t ht]
      exact same' _ (hS' t ht) w' (htc.trans hw'c.symm) a' ha'
  rw [left _ _ h1 a ha a' rfl rfl, right _ _ h2 x hx x' rfl rfl]

end Diagram

end Jacobi

end
