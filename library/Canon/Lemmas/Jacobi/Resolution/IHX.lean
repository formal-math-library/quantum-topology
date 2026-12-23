import Canon.Lemmas.Jacobi.Resolution.Natural

/-!
# The values of states satisfy the IHX relation

For an edge joining slot `0` of `v` to slot `0` of `w` the value of a state is the sum of its
values for the two graphs in which slot `2` of `v` has exchanged partners with slot `1`,
respectively slot `2`, of `w`. After the other vertices are resolved, a site lies at `v` or `w`;
resolving both turns the three terms into combinations of orders of three ends, and the relation
becomes the Jacobi identity of commutators.

## Main statements

* `Jacobi.Diagram.resolve_ihx`: the IHX relation for values of states.
-/

noncomputable section

namespace Jacobi

open ChordDiagram

namespace Diagram

variable {V L : Type*} [DecidableEq V] [DecidableEq L] {G : Diagram V L}
variable {k : Type*} [CommRing k]

omit [DecidableEq V] [DecidableEq L] in
/-- Three elements in the order turned by one step. -/
theorem perm_turn_three (a b c : HalfEdge V L) : [a, b, c].Perm [c, a, b] :=
  List.perm_append_comm (l₁ := [a, b]) (l₂ := [c])

/-- The state in which two adjacent vertices are resolved: an end is replaced by three. -/
theorem IsState.two {R : Finset V} {ls : List (HalfEdge V L)} (hS : G.IsState R ls) {x y : V}
    {i j t : Fin 3} (hs : G.IsSite R ls (x, i)) (hj : G.pair (Sum.inl (x, j)) = Sum.inl (y, 0))
    (hne : i ≠ j ∧ i ≠ t ∧ j ≠ t) (hxy : x ≠ y) (hy : y ∈ R)
    {l : List (HalfEdge V L)}
    (hl : l.Perm [Sum.inl (x, t), Sum.inl (y, 2), Sum.inl (y, 1)]) :
    G.IsState ((R.erase x).erase y) (replaceEnd (G.pair (Sum.inl (x, i))) l ls) := by
  have hp : ([Sum.inl (x, t), Sum.inl (x, j)] : List (HalfEdge V L)).Perm (newEnds (x, i)) := by
    obtain ⟨h1, h2, h3⟩ := hne
    rcases fin_three_cases i j with e | e | e
    · exact absurd e.symm h1
    · rcases fin_three_cases i t with e' | e' | e'
      · exact absurd e'.symm h2
      · exact absurd (e.trans e'.symm) h3
      · rw [e, e']
    · rcases fin_three_cases i t with e' | e' | e'
      · exact absurd e'.symm h2
      · rw [e, e']; exact List.Perm.swap _ _ _
      · exact absurd (e.trans e'.symm) h3
  have hy0 : G.pair (Sum.inl (y, 0)) = Sum.inl (x, j) := G.pair_eq_iff.mpr hj.symm
  have h1 := (hS.resolve hs).perm (replaceEnd_perm_of_perm _ hp.symm _)
  have hsite : G.IsSite (R.erase x)
      (replaceEnd (G.pair (Sum.inl (x, i))) [Sum.inl (x, t), Sum.inl (x, j)] ls) (y, 0) :=
    ⟨Finset.mem_erase.mpr ⟨hxy.symm, hy⟩,
      mem_replaceEnd.mpr (Or.inr ⟨hs.2, by rw [hy0]; simp⟩)⟩
  have h2 := h1.resolve hsite
  rw [hy0, replaceEnd_replaceEnd (hS.notMem (x, j) hs.1)] at h2
  refine h2.perm (replaceEnd_perm_of_perm _ ?_ _)
  have htj : (Sum.inl (x, t) : HalfEdge V L) ≠ Sum.inl (x, j) := by simp [Ne.symm hne.2.2]
  simp only [replaceEnd_cons, replaceEnd_nil, if_neg htj, newEnds, List.singleton_append,
    List.append_nil, if_true]
  simpa using hl.symm

/-- The value of a state resolved at slot `1` of a vertex whose slot `0` leads to slot `0` of
another vertex: a commutator of a commutator. -/
theorem resolve_two_one {R : Finset V} {ls : List (HalfEdge V L)} (hS : G.IsState R ls) {x y : V}
    (hs : G.IsSite R ls (x, 1)) (he : G.pair (Sum.inl (x, 0)) = Sum.inl (y, 0)) (hxy : x ≠ y)
    (hy : y ∈ R) {P : List (HalfEdge V L) → Space k 1}
    (hP : ∀ l, l.Perm [Sum.inl (x, 2), Sum.inl (y, 2), Sum.inl (y, 1)] →
      G.resolve k ((R.erase x).erase y) (replaceEnd (G.pair (Sum.inl (x, 1))) l ls) = P l) :
    G.resolve k R ls =
      P [Sum.inl (y, 2), Sum.inl (y, 1), Sum.inl (x, 2)] -
        P [Sum.inl (y, 1), Sum.inl (y, 2), Sum.inl (x, 2)] -
        P [Sum.inl (x, 2), Sum.inl (y, 2), Sum.inl (y, 1)] +
        P [Sum.inl (x, 2), Sum.inl (y, 1), Sum.inl (y, 2)] := by
  have hy0 : G.pair (Sum.inl (y, 0)) = Sum.inl (x, 0) := G.pair_eq_iff.mpr he.symm
  have hsite : ∀ l : List (HalfEdge V L), l.Perm (newEnds (x, 1)) →
      G.IsSite (R.erase x) (replaceEnd (G.pair (Sum.inl (x, 1))) l ls) (y, 0) := fun l hl =>
    ⟨Finset.mem_erase.mpr ⟨hxy.symm, hy⟩,
      mem_replaceEnd.mpr (Or.inr ⟨hs.2, hl.mem_iff.mpr (by rw [hy0]; simp [newEnds])⟩)⟩
  rw [resolve_eq_resolveAt hS hs, resolveAt,
    resolve_eq_resolveAt (hS.resolve hs) (hsite _ (List.Perm.refl _)),
    resolve_eq_resolveAt (hS.resolve_reverse hs) (hsite _ (List.reverse_perm _))]
  have h0 : (Sum.inl (x, 2) : HalfEdge V L) ≠ Sum.inl (x, 0) := by simp
  simp only [resolveAt, hy0, replaceEnd_replaceEnd (hS.notMem (x, 0) hs.1)]
  simp only [newEnds, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    replaceEnd_cons, replaceEnd_nil, show (1 : Fin 3) + 2 = 0 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (0 : Fin 3) + 1 = 1 from rfl, if_true, if_neg h0, List.append_nil]
  rw [hP _ (perm_turn_three _ _ _), hP _ ((perm_turn_three _ _ _).trans
      ((List.Perm.swap _ _ _).cons _)),
    hP _ (List.Perm.refl _), hP _ ((List.Perm.swap _ _ _).cons _)]
  abel

/-- The value of a state resolved at slot `2` of a vertex whose slot `0` leads to slot `0` of
another vertex: a commutator with a commutator. -/
theorem resolve_two_two {R : Finset V} {ls : List (HalfEdge V L)} (hS : G.IsState R ls) {x y : V}
    (hs : G.IsSite R ls (x, 2)) (he : G.pair (Sum.inl (x, 0)) = Sum.inl (y, 0)) (hxy : x ≠ y)
    (hy : y ∈ R) {P : List (HalfEdge V L) → Space k 1}
    (hP : ∀ l, l.Perm [Sum.inl (x, 1), Sum.inl (y, 2), Sum.inl (y, 1)] →
      G.resolve k ((R.erase x).erase y) (replaceEnd (G.pair (Sum.inl (x, 2))) l ls) = P l) :
    G.resolve k R ls =
      P [Sum.inl (x, 1), Sum.inl (y, 2), Sum.inl (y, 1)] -
        P [Sum.inl (x, 1), Sum.inl (y, 1), Sum.inl (y, 2)] -
        P [Sum.inl (y, 2), Sum.inl (y, 1), Sum.inl (x, 1)] +
        P [Sum.inl (y, 1), Sum.inl (y, 2), Sum.inl (x, 1)] := by
  have hy0 : G.pair (Sum.inl (y, 0)) = Sum.inl (x, 0) := G.pair_eq_iff.mpr he.symm
  have hsite : ∀ l : List (HalfEdge V L), l.Perm (newEnds (x, 2)) →
      G.IsSite (R.erase x) (replaceEnd (G.pair (Sum.inl (x, 2))) l ls) (y, 0) := fun l hl =>
    ⟨Finset.mem_erase.mpr ⟨hxy.symm, hy⟩,
      mem_replaceEnd.mpr (Or.inr ⟨hs.2, hl.mem_iff.mpr (by rw [hy0]; simp [newEnds])⟩)⟩
  rw [resolve_eq_resolveAt hS hs, resolveAt,
    resolve_eq_resolveAt (hS.resolve hs) (hsite _ (List.Perm.refl _)),
    resolve_eq_resolveAt (hS.resolve_reverse hs) (hsite _ (List.reverse_perm _))]
  have h0 : (Sum.inl (x, 1) : HalfEdge V L) ≠ Sum.inl (x, 0) := by simp
  simp only [resolveAt, hy0, replaceEnd_replaceEnd (hS.notMem (x, 0) hs.1)]
  simp only [newEnds, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    replaceEnd_cons, replaceEnd_nil, show (2 : Fin 3) + 2 = 1 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (0 : Fin 3) + 1 = 1 from rfl, if_true, if_neg h0, List.append_nil]
  rw [hP _ (List.Perm.refl _), hP _ ((List.Perm.swap _ _ _).cons _),
    hP _ (perm_turn_three _ _ _), hP _ ((perm_turn_three _ _ _).trans
      ((List.Perm.swap _ _ _).cons _))]
  abel

variable (G)

/-- The exchange of slot `2` of `v` with slot `j` of `w`. -/
abbrev ihxExchange (v w : V) (j : Fin 3) : Equiv.Perm (HalfEdge V L) :=
  Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j))

omit [DecidableEq V] [DecidableEq L] in
/-- The pairing after an exchange of two half-edges, at an exchanged half-edge. -/
theorem conj_pair_apply (σ : Equiv.Perm (HalfEdge V L)) (x : HalfEdge V L) :
    (G.conj σ).pair (σ x) = σ (G.pair x) :=
  map_pair_apply σ G x

variable {G}

/-- The exchanges fix the ends. -/
theorem ihxExchange_of_mem {R : Finset V} {ls : List (HalfEdge V L)} (hS : G.IsState R ls)
    {v w : V} (hv : v ∈ R) (hw : w ∈ R) (j : Fin 3) {x : HalfEdge V L} (hx : x ∈ ls) :
    ihxExchange v w j x = x :=
  Equiv.swap_apply_of_ne_of_ne (fun e => hS.notMem (v, 2) hv (e ▸ hx))
    fun e => hS.notMem (w, j) hw (e ▸ hx)

/-- A state of the exchanged graph. -/
theorem IsState.ihx {R : Finset V} {ls : List (HalfEdge V L)} (hS : G.IsState R ls)
    {v w : V} (hv : v ∈ R) (hw : w ∈ R) (j : Fin 3) :
    (G.conj (ihxExchange v w j)).IsState R ls := by
  refine ⟨hS.nodup, hS.notMem, fun x hx => ?_⟩
  set σ : Equiv.Perm (HalfEdge V L) := ihxExchange v w j
  have hlive : ∀ z, IsLive R ls z → IsLive R ls (σ z) := by
    rintro z (hz | ⟨t, ht, rfl⟩)
    · exact Or.inl ((ihxExchange_of_mem hS hv hw j hz).symm ▸ hz)
    · by_cases e : (Sum.inl t : HalfEdge V L) = Sum.inl (v, 2)
      · exact Or.inr ⟨(w, j), hw, by simp [σ, e]⟩
      · by_cases e' : (Sum.inl t : HalfEdge V L) = Sum.inl (w, j)
        · exact Or.inr ⟨(v, 2), hv, by simp [σ, e']⟩
        · exact Or.inr ⟨t, ht, Equiv.swap_apply_of_ne_of_ne e e'⟩
  have hx' := hlive _ hx
  have e : x = σ (σ x) := (Equiv.swap_apply_self _ _ _).symm
  rw [e, conj_pair_apply]
  exact hlive _ (hS.closed _ hx')

/-- The value on the exchanged graph of a state in which `v` and `w` are resolved is the value on
the old graph with the two slots exchanged in the list of ends. -/
theorem resolve_conj_ihx {R : Finset V} {ls : List (HalfEdge V L)} (hS : G.IsState R ls)
    {v w : V} (hv : v ∈ R) (hw : w ∈ R) (j : Fin 3) {R' : Finset V} (hR' : v ∉ R' ∧ w ∉ R')
    {h : HalfEdge V L} (hh : h ∈ ls) (l : List (HalfEdge V L))
    (hS' : (G.conj (ihxExchange v w j)).IsState R' (replaceEnd h l ls)) :
    (G.conj (ihxExchange v w j)).resolve k R' (replaceEnd h l ls) =
      G.resolve k R' (replaceEnd h (l.map (ihxExchange v w j)) ls) := by
  set σ : Equiv.Perm (HalfEdge V L) := ihxExchange v w j
  have key := resolve_map (k := k) (G := G.conj σ) (G' := G) (φ := σ) (f := id)
    (fun _ => 1) hS' σ.injective (Set.injOn_id _)
    (fun x => by
      have := conj_pair_apply G σ (σ x)
      rw [Equiv.swap_apply_self] at this
      rw [this, Equiv.swap_apply_self])
    (fun u hu i => Equiv.swap_apply_of_ne_of_ne
      (fun e => by
        have e' : (u, i) = (v, 2) := Sum.inl_injective e
        obtain rfl : u = v := congrArg Prod.fst e'
        exact hR'.1 hu)
      fun e => by
        have e' : (u, i) = (w, j) := Sum.inl_injective e
        obtain rfl : u = w := congrArg Prod.fst e'
        exact hR'.2 hu)
  simp only [Equiv.Perm.sign_one, Finset.prod_const_one, Units.val_one, one_smul,
    Finset.image_id] at key
  rw [← key, map_replaceEnd σ.injective]
  congr 2
  · exact ihxExchange_of_mem hS hv hw j hh
  · exact (List.map_congr_left fun x hx => ihxExchange_of_mem hS hv hw j hx).trans (List.map_id _)

/-- The IHX relation, when one of the two vertices has a site. -/
theorem resolve_ihx_of_site {R : Finset V} {ls : List (HalfEdge V L)} (hS : G.IsState R ls)
    {v w : V} (hvw : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hne : v ≠ w) (hv : v ∈ R)
    (hw : w ∈ R) {s : V × Fin 3} (hs : G.IsSite R ls s) (hsv : s.1 = v ∨ s.1 = w) :
    G.resolve k R ls = (G.conj (ihxExchange v w 1)).resolve k R ls +
      (G.conj (ihxExchange v w 2)).resolve k R ls := by
  have hwv : G.pair (Sum.inl (w, 0)) = Sum.inl (v, 0) := G.pair_eq_iff.mpr hvw.symm
  have hS₁ := hS.ihx hv hw 1
  have hS₂ := hS.ihx hv hw 2
  have fix0 : ∀ (j : Fin 3), j ≠ 0 → ∀ u : V,
      ihxExchange (L := L) v w j (Sum.inl (u, 0)) = Sum.inl (u, 0) := fun j hj u =>
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [Ne.symm hj])
  have edge : ∀ (j : Fin 3), j ≠ 0 → ∀ a b : V, G.pair (Sum.inl (a, 0)) = Sum.inl (b, 0) →
      (G.conj (ihxExchange v w j)).pair (Sum.inl (a, 0)) = Sum.inl (b, 0) := fun j hj a b hab => by
    rw [← fix0 j hj a, conj_pair_apply, hab, fix0 j hj b]
  have site : ∀ (j : Fin 3) (t t' : V × Fin 3), G.IsSite R ls t → t'.1 ∈ R →
      ihxExchange v w j (Sum.inl t) = (Sum.inl t' : HalfEdge V L) →
      (G.conj (ihxExchange v w j)).IsSite R ls t' ∧
        (G.conj (ihxExchange v w j)).pair (Sum.inl t') = G.pair (Sum.inl t) := by
    intro j t t' ht ht' e
    have e' : (G.conj (ihxExchange v w j)).pair (Sum.inl t') = G.pair (Sum.inl t) := by
      rw [← e, conj_pair_apply, ihxExchange_of_mem hS hv hw j ht.2]
    exact ⟨⟨ht', e'.symm ▸ ht.2⟩, e'⟩
  have er : ∀ x y : V, (x = v ∧ y = w ∨ x = w ∧ y = v) → (R.erase x).erase y = (R.erase v).erase w := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.erase_right_comm
  have notin : v ∉ (R.erase v).erase w ∧ w ∉ (R.erase v).erase w := by simp
  set P : List (HalfEdge V L) → Space k 1 := fun l =>
    G.resolve k ((R.erase v).erase w) (replaceEnd (G.pair (Sum.inl s)) l ls) with hP
  -- the values on the exchanged graphs after resolving both vertices
  have transfer : ∀ (j : Fin 3), j ≠ 0 → ∀ (x y : V) (i t : Fin 3),
      (x = v ∧ y = w ∨ x = w ∧ y = v) → i ≠ 0 ∧ i ≠ t ∧ (0 : Fin 3) ≠ t →
      (G.conj (ihxExchange v w j)).IsSite R ls (x, i) →
      (G.conj (ihxExchange v w j)).pair (Sum.inl (x, i)) = G.pair (Sum.inl s) →
      ∀ l : List (HalfEdge V L), l.Perm [Sum.inl (x, t), Sum.inl (y, 2), Sum.inl (y, 1)] →
        (G.conj (ihxExchange v w j)).resolve k ((R.erase x).erase y)
          (replaceEnd ((G.conj (ihxExchange v w j)).pair (Sum.inl (x, i))) l ls) =
          P (l.map (ihxExchange v w j)) := by
    intro j hj x y i t hxy hit hsite epair l hl
    have hedge : (G.conj (ihxExchange v w j)).pair (Sum.inl (x, 0)) = Sum.inl (y, 0) := by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact edge j hj _ _ hvw
      · exact edge j hj _ _ hwv
    have hne' : x ≠ y ∧ y ∈ R := by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hne, hw⟩
      · exact ⟨hne.symm, hv⟩
    have hst := (hS.ihx hv hw j).two hsite hedge hit hne'.1 hne'.2 hl
    rw [er x y hxy, epair] at hst ⊢
    exact resolve_conj_ihx hS hv hw j notin hs.2 l hst
  have v1 : ∀ j : Fin 3, ihxExchange (L := L) v w j (Sum.inl (v, 1)) = Sum.inl (v, 1) := fun j =>
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hne])
  have v2 : ∀ j : Fin 3, ihxExchange (L := L) v w j (Sum.inl (v, 2)) = Sum.inl (w, j) := fun j =>
    Equiv.swap_apply_left _ _
  have wj : ∀ j : Fin 3, ihxExchange (L := L) v w j (Sum.inl (w, j)) = Sum.inl (v, 2) := fun j =>
    Equiv.swap_apply_right _ _
  have wo : ∀ i j : Fin 3, i ≠ j →
      ihxExchange (L := L) v w j (Sum.inl (w, i)) = Sum.inl (w, i) := fun i j hij =>
    Equiv.swap_apply_of_ne_of_ne (by simp [hne.symm]) (by simp [hij])
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  obtain ⟨u, i⟩ := s
  have hi : i ≠ 0 := by
    rintro rfl
    rcases hsv with e | e <;> (obtain rfl : u = _ := e)
    · exact hS.notMem (w, 0) hw (hvw ▸ hs.2)
    · exact hS.notMem (v, 0) hv (hwv ▸ hs.2)
  have hi' : i = 1 ∨ i = 2 := (show ∀ i : Fin 3, i ≠ 0 → i = 1 ∨ i = 2 by decide) i hi
  rcases hsv with e | e <;> (obtain rfl : u = _ := e) <;> rcases hi' with rfl | rfl
  · -- slot `1` of `v`
    obtain ⟨s₁, p₁⟩ := site 1 _ (u, 1) hs hv (v1 1)
    obtain ⟨s₂, p₂⟩ := site 2 _ (u, 1) hs hv (v1 2)
    rw [resolve_two_one hS hs hvw hne hw (P := P) fun l _ => rfl,
      resolve_two_one hS₁ s₁ (edge 1 (by decide) _ _ hvw) hne hw
        (transfer 1 (by decide) u w 1 2 (Or.inl ⟨rfl, rfl⟩) (by decide) s₁ p₁),
      resolve_two_one hS₂ s₂ (edge 2 (by decide) _ _ hvw) hne hw
        (transfer 2 (by decide) u w 1 2 (Or.inl ⟨rfl, rfl⟩) (by decide) s₂ p₂)]
    simp only [List.map_cons, List.map_nil, v2, wj, wo 2 1 h12.symm, wo 1 2 h12]
    abel
  · -- slot `2` of `v`
    obtain ⟨s₁, p₁⟩ := site 1 _ (w, 1) hs hw (v2 1)
    obtain ⟨s₂, p₂⟩ := site 2 _ (w, 2) hs hw (v2 2)
    rw [resolve_two_two hS hs hvw hne hw (P := P) fun l _ => rfl,
      resolve_two_one hS₁ s₁ (edge 1 (by decide) _ _ hwv) hne.symm hv
        (transfer 1 (by decide) w u 1 2 (Or.inr ⟨rfl, rfl⟩) (by decide) s₁ p₁),
      resolve_two_two hS₂ s₂ (edge 2 (by decide) _ _ hwv) hne.symm hv
        (transfer 2 (by decide) w u 2 1 (Or.inr ⟨rfl, rfl⟩) (by decide) s₂ p₂)]
    simp only [List.map_cons, List.map_nil, v1, v2, wo 2 1 h12.symm, wo 1 2 h12]
    abel
  · -- slot `1` of `w`
    obtain ⟨s₁, p₁⟩ := site 1 _ (v, 2) hs hv (wj 1)
    obtain ⟨s₂, p₂⟩ := site 2 _ (u, 1) hs hw (wo 1 2 h12)
    rw [resolve_two_one hS hs hwv hne.symm hv (P := P) (fun l _ => by rw [er u v (Or.inr ⟨rfl, rfl⟩)]),
      resolve_two_two hS₁ s₁ (edge 1 (by decide) _ _ hvw) hne hw
        (transfer 1 (by decide) v u 2 1 (Or.inl ⟨rfl, rfl⟩) (by decide) s₁ p₁),
      resolve_two_one hS₂ s₂ (edge 2 (by decide) _ _ hwv) hne.symm hv
        (transfer 2 (by decide) u v 1 2 (Or.inr ⟨rfl, rfl⟩) (by decide) s₂ p₂)]
    simp only [List.map_cons, List.map_nil, v1, v2, wj, wo 2 1 h12.symm]
    abel
  · -- slot `2` of `w`
    obtain ⟨s₁, p₁⟩ := site 1 _ (u, 2) hs hw (wo 2 1 h12.symm)
    obtain ⟨s₂, p₂⟩ := site 2 _ (v, 2) hs hv (wj 2)
    rw [resolve_two_two hS hs hwv hne.symm hv (P := P) (fun l _ => by rw [er u v (Or.inr ⟨rfl, rfl⟩)]),
      resolve_two_two hS₁ s₁ (edge 1 (by decide) _ _ hwv) hne.symm hv
        (transfer 1 (by decide) u v 2 1 (Or.inr ⟨rfl, rfl⟩) (by decide) s₁ p₁),
      resolve_two_two hS₂ s₂ (edge 2 (by decide) _ _ hvw) hne hw
        (transfer 2 (by decide) v u 2 1 (Or.inl ⟨rfl, rfl⟩) (by decide) s₂ p₂)]
    simp only [List.map_cons, List.map_nil, v1, v2, wj, wo 1 2 h12]
    abel

/-- The values of states satisfy the IHX relation. -/
theorem resolve_ihx {v w : V} (hvw : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hne : v ≠ w) :
    ∀ (R : Finset V) (ls : List (HalfEdge V L)), G.IsState R ls → v ∈ R → w ∈ R →
      G.resolve k R ls = (G.conj (ihxExchange v w 1)).resolve k R ls +
        (G.conj (ihxExchange v w 2)).resolve k R ls := by
  intro R
  induction R using Finset.strongInduction with
  | _ R ih =>
    intro ls hS hv hw
    by_cases h : ∃ s, G.IsSite R ls s ∧ (s.1 = v ∨ s.1 = w)
    · obtain ⟨s, hs, hsv⟩ := h
      exact resolve_ihx_of_site hS hvw hne hv hw hs hsv
    by_cases h' : ∃ s, G.IsSite R ls s
    swap
    · have hR : R ≠ ∅ := Finset.ne_empty_of_mem hv
      have none' : ∀ j : Fin 3, ∀ t, ¬ (G.conj (ihxExchange v w j)).IsSite R ls t := by
        intro j t ⟨ht, htm⟩
        set σ : Equiv.Perm (HalfEdge V L) := ihxExchange v w j
        have e : (Sum.inl t : HalfEdge V L) = σ (σ (Sum.inl t)) :=
          (Equiv.swap_apply_self _ _ _).symm
        rw [e, conj_pair_apply] at htm
        have hx := ihxExchange_of_mem hS hv hw j htm
        rw [Equiv.swap_apply_self] at hx
        rw [← hx] at htm
        obtain ⟨t', ht', e'⟩ : ∃ t' : V × Fin 3, t'.1 ∈ R ∧ σ (Sum.inl t) = Sum.inl t' := by
          by_cases a : (Sum.inl t : HalfEdge V L) = Sum.inl (v, 2)
          · exact ⟨(w, j), hw, by simp [σ, a]⟩
          · by_cases b : (Sum.inl t : HalfEdge V L) = Sum.inl (w, j)
            · exact ⟨(v, 2), hv, by simp [σ, b]⟩
            · exact ⟨t, ht, Equiv.swap_apply_of_ne_of_ne a b⟩
        rw [e'] at htm
        exact h' ⟨t', ht', htm⟩
      rw [G.resolve_eq_zero k hR (not_exists.mp h'),
        (G.conj _).resolve_eq_zero k hR (none' 1), (G.conj _).resolve_eq_zero k hR (none' 2),
        add_zero]
    obtain ⟨⟨u, i⟩, hs⟩ := h'
    have huv : u ≠ v := fun e => h ⟨_, hs, Or.inl e⟩
    have huw : u ≠ w := fun e => h ⟨_, hs, Or.inr e⟩
    have fix' : ∀ (j a : Fin 3), ihxExchange (L := L) v w j (Sum.inl (u, a)) = Sum.inl (u, a) :=
      fun j a => Equiv.swap_apply_of_ne_of_ne (by simp [huv]) (by simp [huw])
    have same : ∀ j, (G.conj (ihxExchange v w j)).pair (Sum.inl (u, i)) = G.pair (Sum.inl (u, i)) :=
      fun j => by rw [← fix' j i, conj_pair_apply, ihxExchange_of_mem hS hv hw j hs.2, fix' j i]
    have hs' : ∀ j, (G.conj (ihxExchange v w j)).IsSite R ls (u, i) := fun j =>
      ⟨hs.1, (same j).symm ▸ hs.2⟩
    have hsub : R.erase u ⊂ R := Finset.erase_ssubset hs.1
    have hv' : v ∈ R.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    have hw' : w ∈ R.erase u := Finset.mem_erase.mpr ⟨huw.symm, hw⟩
    rw [resolve_eq_resolveAt hS hs, resolve_eq_resolveAt (hS.ihx hv hw 1) (hs' 1),
      resolve_eq_resolveAt (hS.ihx hv hw 2) (hs' 2), resolveAt, resolveAt, resolveAt, same, same,
      ih _ hsub _ (hS.resolve hs) hv' hw', ih _ hsub _ (hS.resolve_reverse hs) hv' hw']
    abel

end Diagram

end Jacobi
