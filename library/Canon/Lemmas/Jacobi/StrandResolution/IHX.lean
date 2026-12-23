/-
The IHX relation for values on strands.
-/
import Canon.Lemmas.Jacobi.Resolution.IHX
import Canon.Lemmas.Jacobi.StrandResolution.Natural

/-!
# The values on strands satisfy the IHX relation

Resolving two vertices joined by an edge puts three ends in the place of one, on its strand; the
three terms of the relation become combinations of the orders of these ends, and the relation is
the Jacobi identity of commutators.

## Main results

* `Jacobi.StrandResolution.value_ihx`: the IHX relation for values of states on strands.
-/

noncomputable section

namespace Jacobi.StrandResolution

open StrandChord Diagram

variable {V L X : Type*} [DecidableEq V] [DecidableEq L] [DecidableEq X] {G : Diagram V L}
variable {k : Type*} [CommRing k]

/-- The strands after two vertices are put on one strand. -/
def twoCol (col : HalfEdge V L → X) (v w : V) (c : X) : HalfEdge V L → X :=
  vertexCol (vertexCol col v c) w c

omit [DecidableEq L] [DecidableEq X] in
/-- Both vertices are on the strand. -/
theorem twoCol_slot (col : HalfEdge V L → X) {v w u : V} (c : X) (i : Fin 3)
    (hu : u = v ∨ u = w) : twoCol col v w c (Sum.inl (u, i)) = c := by
  by_cases e : u = w
  · subst e
    exact vertexCol_slot _ _ _ _
  · rw [twoCol, vertexCol_of_ne _ _ _ e, hu.resolve_right e, vertexCol_slot]

/-- The value of a state resolved at slot `1` of a vertex whose slot `0` leads to slot `0` of
another vertex: a commutator of a commutator. -/
theorem value_two_one {col : HalfEdge V L → X} {R : Finset V} {ls : List (HalfEdge V L)}
    (hS : G.IsState R ls) {x y : V} (hs : G.IsSite R ls (x, 1))
    (he : G.pair (Sum.inl (x, 0)) = Sum.inl (y, 0)) (hxy : x ≠ y) (hy : y ∈ R)
    {P : List (HalfEdge V L) → ChordAlgebra k X}
    (hP : ∀ l, l.Perm [Sum.inl (x, 2), Sum.inl (y, 2), Sum.inl (y, 1)] →
      value G k (twoCol col x y (col (G.pair (Sum.inl (x, 1))))) ((R.erase x).erase y)
        (replaceEnd (G.pair (Sum.inl (x, 1))) l ls) = P l) :
    value G k col R ls =
      P [Sum.inl (y, 2), Sum.inl (y, 1), Sum.inl (x, 2)] -
        P [Sum.inl (y, 1), Sum.inl (y, 2), Sum.inl (x, 2)] -
        P [Sum.inl (x, 2), Sum.inl (y, 2), Sum.inl (y, 1)] +
        P [Sum.inl (x, 2), Sum.inl (y, 1), Sum.inl (y, 2)] := by
  have hy0 : G.pair (Sum.inl (y, 0)) = Sum.inl (x, 0) := G.pair_eq_iff.mpr he.symm
  have hsite : ∀ l : List (HalfEdge V L), l.Perm (newEnds (x, 1)) →
      G.IsSite (R.erase x) (replaceEnd (G.pair (Sum.inl (x, 1))) l ls) (y, 0) := fun l hl =>
    ⟨Finset.mem_erase.mpr ⟨hxy.symm, hy⟩,
      mem_replaceEnd.mpr (Or.inr ⟨hs.2, hl.mem_iff.mpr (by rw [hy0]; simp [newEnds])⟩)⟩
  rw [value_eq_valueAt hS hs, valueAt,
    value_eq_valueAt (hS.resolve hs) (hsite _ (List.Perm.refl _)),
    value_eq_valueAt (hS.resolve_reverse hs) (hsite _ (List.reverse_perm _))]
  have h0 : (Sum.inl (x, 2) : HalfEdge V L) ≠ Sum.inl (x, 0) := by simp
  simp only [valueAt, stepCol, hy0, vertexCol_slot, ← twoCol.eq_def,
    replaceEnd_replaceEnd (hS.notMem (x, 0) hs.1)]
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
theorem value_two_two {col : HalfEdge V L → X} {R : Finset V} {ls : List (HalfEdge V L)}
    (hS : G.IsState R ls) {x y : V} (hs : G.IsSite R ls (x, 2))
    (he : G.pair (Sum.inl (x, 0)) = Sum.inl (y, 0)) (hxy : x ≠ y) (hy : y ∈ R)
    {P : List (HalfEdge V L) → ChordAlgebra k X}
    (hP : ∀ l, l.Perm [Sum.inl (x, 1), Sum.inl (y, 2), Sum.inl (y, 1)] →
      value G k (twoCol col x y (col (G.pair (Sum.inl (x, 2))))) ((R.erase x).erase y)
        (replaceEnd (G.pair (Sum.inl (x, 2))) l ls) = P l) :
    value G k col R ls =
      P [Sum.inl (x, 1), Sum.inl (y, 2), Sum.inl (y, 1)] -
        P [Sum.inl (x, 1), Sum.inl (y, 1), Sum.inl (y, 2)] -
        P [Sum.inl (y, 2), Sum.inl (y, 1), Sum.inl (x, 1)] +
        P [Sum.inl (y, 1), Sum.inl (y, 2), Sum.inl (x, 1)] := by
  have hy0 : G.pair (Sum.inl (y, 0)) = Sum.inl (x, 0) := G.pair_eq_iff.mpr he.symm
  have hsite : ∀ l : List (HalfEdge V L), l.Perm (newEnds (x, 2)) →
      G.IsSite (R.erase x) (replaceEnd (G.pair (Sum.inl (x, 2))) l ls) (y, 0) := fun l hl =>
    ⟨Finset.mem_erase.mpr ⟨hxy.symm, hy⟩,
      mem_replaceEnd.mpr (Or.inr ⟨hs.2, hl.mem_iff.mpr (by rw [hy0]; simp [newEnds])⟩)⟩
  rw [value_eq_valueAt hS hs, valueAt,
    value_eq_valueAt (hS.resolve hs) (hsite _ (List.Perm.refl _)),
    value_eq_valueAt (hS.resolve_reverse hs) (hsite _ (List.reverse_perm _))]
  have h0 : (Sum.inl (x, 1) : HalfEdge V L) ≠ Sum.inl (x, 0) := by simp
  simp only [valueAt, stepCol, hy0, vertexCol_slot, ← twoCol.eq_def,
    replaceEnd_replaceEnd (hS.notMem (x, 0) hs.1)]
  simp only [newEnds, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    replaceEnd_cons, replaceEnd_nil, show (2 : Fin 3) + 2 = 1 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (0 : Fin 3) + 1 = 1 from rfl, if_true, if_neg h0, List.append_nil]
  rw [hP _ (List.Perm.refl _), hP _ ((List.Perm.swap _ _ _).cons _),
    hP _ (perm_turn_three _ _ _), hP _ ((perm_turn_three _ _ _).trans
      ((List.Perm.swap _ _ _).cons _))]
  abel

/-- The value on the exchanged graph of a state in which `v` and `w` are resolved and lie on one
strand is the value on the old graph with the two slots exchanged in the list of ends. -/
theorem value_conj_ihx {col : HalfEdge V L → X} {c : X} {R : Finset V}
    {ls : List (HalfEdge V L)} (hS : G.IsState R ls) {v w : V} (hv : v ∈ R) (hw : w ∈ R)
    (j : Fin 3) {R' : Finset V} (hR' : v ∉ R' ∧ w ∉ R') {h : HalfEdge V L} (hh : h ∈ ls)
    {l : List (HalfEdge V L)} (hl : ∀ x ∈ l, ∃ i, x = Sum.inl (v, i) ∨ x = Sum.inl (w, i))
    (hS' : (G.conj (ihxExchange v w j)).IsState R' (replaceEnd h l ls)) :
    value (G.conj (ihxExchange v w j)) k (twoCol col v w c) R' (replaceEnd h l ls) =
      value G k (twoCol col v w c) R' (replaceEnd h (l.map (ihxExchange v w j)) ls) := by
  set σ : Equiv.Perm (HalfEdge V L) := ihxExchange v w j
  have hcol : ∀ x ∈ replaceEnd h l ls, twoCol col v w c (σ x) = twoCol col v w c x := by
    intro x hx
    rcases mem_replaceEnd.mp hx with ⟨hx, -⟩ | ⟨-, hx⟩
    · rw [show σ x = x from ihxExchange_of_mem hS hv hw j hx]
    · obtain ⟨i, e | e⟩ := hl x hx <;> subst e <;>
        simp only [σ, ihxExchange, Equiv.swap_apply_def] <;> split_ifs <;>
        simp [twoCol_slot]
  have key := value_map (k := k) (G := G.conj σ) (G' := G) (φ := σ) (f := id)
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
    (col := twoCol col v w c) (col' := twoCol col v w c) hcol
  simp only [Equiv.Perm.sign_one, Finset.prod_const_one, Units.val_one, one_smul,
    Finset.image_id] at key
  rw [← key, map_replaceEnd σ.injective]
  congr 2
  · exact ihxExchange_of_mem hS hv hw j hh
  · exact (List.map_congr_left fun x hx => ihxExchange_of_mem hS hv hw j hx).trans (List.map_id _)

/-- The IHX relation, when one of the two vertices has a site. -/
theorem value_ihx_of_site {col : HalfEdge V L → X} {R : Finset V} {ls : List (HalfEdge V L)}
    (hS : G.IsState R ls) {v w : V} (hvw : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hne : v ≠ w)
    (hv : v ∈ R) (hw : w ∈ R) {s : V × Fin 3} (hs : G.IsSite R ls s) (hsv : s.1 = v ∨ s.1 = w) :
    value G k col R ls = value (G.conj (ihxExchange v w 1)) k col R ls +
      value (G.conj (ihxExchange v w 2)) k col R ls := by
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
  have er : ∀ x y : V, (x = v ∧ y = w ∨ x = w ∧ y = v) →
      (R.erase x).erase y = (R.erase v).erase w := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.erase_right_comm
  have notin : v ∉ (R.erase v).erase w ∧ w ∉ (R.erase v).erase w := by simp
  set c := col (G.pair (Sum.inl s)) with hc
  have ec : ∀ x y : V, (x = v ∧ y = w ∨ x = w ∧ y = v) →
      twoCol col x y c = twoCol col v w c := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact vertexCol_comm col c c hne.symm
  set P : List (HalfEdge V L) → ChordAlgebra k X := fun l =>
    value G k (twoCol col v w c) ((R.erase v).erase w) (replaceEnd (G.pair (Sum.inl s)) l ls)
    with hP
  have transfer : ∀ (j : Fin 3), j ≠ 0 → ∀ (x y : V) (i t : Fin 3),
      (x = v ∧ y = w ∨ x = w ∧ y = v) → i ≠ 0 ∧ i ≠ t ∧ (0 : Fin 3) ≠ t →
      (G.conj (ihxExchange v w j)).IsSite R ls (x, i) →
      (G.conj (ihxExchange v w j)).pair (Sum.inl (x, i)) = G.pair (Sum.inl s) →
      ∀ l : List (HalfEdge V L), l.Perm [Sum.inl (x, t), Sum.inl (y, 2), Sum.inl (y, 1)] →
        value (G.conj (ihxExchange v w j)) k
          (twoCol col x y (col ((G.conj (ihxExchange v w j)).pair (Sum.inl (x, i)))))
          ((R.erase x).erase y)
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
    rw [← hc, ec x y hxy]
    refine value_conj_ihx hS hv hw j notin hs.2 (fun z hz => ?_) hst
    have hz' := hl.mem_iff.mp hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz' with rfl | rfl | rfl <;>
      first | exact ⟨_, Or.inl rfl⟩ | exact ⟨_, Or.inr rfl⟩
  have base : ∀ (x y : V), (x = v ∧ y = w ∨ x = w ∧ y = v) → ∀ l : List (HalfEdge V L),
      value G k (twoCol col x y c) ((R.erase x).erase y)
        (replaceEnd (G.pair (Sum.inl s)) l ls) = P l := fun x y hxy l => by
    rw [er x y hxy, ec x y hxy]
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
    rw [value_two_one hS hs hvw hne hw (P := P) (fun l _ => base u w (Or.inl ⟨rfl, rfl⟩) l),
      value_two_one hS₁ s₁ (edge 1 (by decide) _ _ hvw) hne hw
        (transfer 1 (by decide) u w 1 2 (Or.inl ⟨rfl, rfl⟩) (by decide) s₁ p₁),
      value_two_one hS₂ s₂ (edge 2 (by decide) _ _ hvw) hne hw
        (transfer 2 (by decide) u w 1 2 (Or.inl ⟨rfl, rfl⟩) (by decide) s₂ p₂)]
    simp only [List.map_cons, List.map_nil, v2, wj, wo 2 1 h12.symm, wo 1 2 h12]
    abel
  · -- slot `2` of `v`
    obtain ⟨s₁, p₁⟩ := site 1 _ (w, 1) hs hw (v2 1)
    obtain ⟨s₂, p₂⟩ := site 2 _ (w, 2) hs hw (v2 2)
    rw [value_two_two hS hs hvw hne hw (P := P) (fun l _ => base u w (Or.inl ⟨rfl, rfl⟩) l),
      value_two_one hS₁ s₁ (edge 1 (by decide) _ _ hwv) hne.symm hv
        (transfer 1 (by decide) w u 1 2 (Or.inr ⟨rfl, rfl⟩) (by decide) s₁ p₁),
      value_two_two hS₂ s₂ (edge 2 (by decide) _ _ hwv) hne.symm hv
        (transfer 2 (by decide) w u 2 1 (Or.inr ⟨rfl, rfl⟩) (by decide) s₂ p₂)]
    simp only [List.map_cons, List.map_nil, v1, v2, wo 2 1 h12.symm, wo 1 2 h12]
    abel
  · -- slot `1` of `w`
    obtain ⟨s₁, p₁⟩ := site 1 _ (v, 2) hs hv (wj 1)
    obtain ⟨s₂, p₂⟩ := site 2 _ (u, 1) hs hw (wo 1 2 h12)
    rw [value_two_one hS hs hwv hne.symm hv (P := P) (fun l _ => base u v (Or.inr ⟨rfl, rfl⟩) l),
      value_two_two hS₁ s₁ (edge 1 (by decide) _ _ hvw) hne hw
        (transfer 1 (by decide) v u 2 1 (Or.inl ⟨rfl, rfl⟩) (by decide) s₁ p₁),
      value_two_one hS₂ s₂ (edge 2 (by decide) _ _ hwv) hne.symm hv
        (transfer 2 (by decide) u v 1 2 (Or.inr ⟨rfl, rfl⟩) (by decide) s₂ p₂)]
    simp only [List.map_cons, List.map_nil, v1, v2, wj, wo 2 1 h12.symm]
    abel
  · -- slot `2` of `w`
    obtain ⟨s₁, p₁⟩ := site 1 _ (u, 2) hs hw (wo 2 1 h12.symm)
    obtain ⟨s₂, p₂⟩ := site 2 _ (v, 2) hs hv (wj 2)
    rw [value_two_two hS hs hwv hne.symm hv (P := P) (fun l _ => base u v (Or.inr ⟨rfl, rfl⟩) l),
      value_two_two hS₁ s₁ (edge 1 (by decide) _ _ hwv) hne.symm hv
        (transfer 1 (by decide) u v 2 1 (Or.inr ⟨rfl, rfl⟩) (by decide) s₁ p₁),
      value_two_two hS₂ s₂ (edge 2 (by decide) _ _ hvw) hne hw
        (transfer 2 (by decide) v u 2 1 (Or.inl ⟨rfl, rfl⟩) (by decide) s₂ p₂)]
    simp only [List.map_cons, List.map_nil, v1, v2, wj, wo 1 2 h12]
    abel

/-- **The values on strands satisfy the IHX relation.** -/
theorem value_ihx {v w : V} (hvw : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hne : v ≠ w) :
    ∀ (R : Finset V) (ls : List (HalfEdge V L)) (col : HalfEdge V L → X), G.IsState R ls →
      v ∈ R → w ∈ R →
      value G k col R ls = value (G.conj (ihxExchange v w 1)) k col R ls +
        value (G.conj (ihxExchange v w 2)) k col R ls := by
  intro R
  induction R using Finset.strongInduction with
  | _ R ih =>
    intro ls col hS hv hw
    by_cases h : ∃ s, G.IsSite R ls s ∧ (s.1 = v ∨ s.1 = w)
    · obtain ⟨s, hs, hsv⟩ := h
      exact value_ihx_of_site hS hvw hne hv hw hs hsv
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
      rw [value_eq_zero G k hR (not_exists.mp h'), value_eq_zero _ k hR (none' 1),
        value_eq_zero _ k hR (none' 2), add_zero]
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
    have hstep : ∀ j, stepCol (G.conj (ihxExchange v w j)) col (u, i) = stepCol G col (u, i) :=
      fun j => by rw [stepCol, stepCol, same j]
    rw [value_eq_valueAt hS hs, value_eq_valueAt (hS.ihx hv hw 1) (hs' 1),
      value_eq_valueAt (hS.ihx hv hw 2) (hs' 2), valueAt, valueAt, valueAt, same, same,
      hstep, hstep,
      ih _ hsub _ _ (hS.resolve hs) hv' hw', ih _ hsub _ _ (hS.resolve_reverse hs) hv' hw']
    abel

end Jacobi.StrandResolution

end
