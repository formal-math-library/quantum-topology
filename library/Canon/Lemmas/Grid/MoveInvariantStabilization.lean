/-
Commutations of rows and stabilizations at any place, for a relation between marked grid
diagrams that is invariant under the grid moves.
-/
import Canon.Lemmas.Grid.BlockedBoundary
import Canon.Lemmas.Grid.MoveInvariant
import Canon.Lemmas.Grid.SpinSign

/-!
# Row commutations and general stabilizations for a move-invariant relation

A relation between marked grid diagrams that satisfies `Grid.Diagram.IsMoveInvariant` holds
between a validly marked diagram and

* the diagram with two adjacent rows commuted (`Grid.Diagram.IsMoveInvariant.of_rowSwap`): the
  transposes differ by a commutation of columns;
* every stabilization of it (`Grid.Diagram.IsMoveInvariant.of_stabilization`): the new column
  walks along the split row, by commutations of columns and one cyclic permutation, until it
  stands next to the `X` of that row.
-/

namespace Grid

namespace Diagram

open Equiv

variable {l : ℕ} {k : Type*} [CommRing k] {E : MarkedRel l}

/-- **Commutation of two adjacent rows** `i` and `j = i + 1`, the column `c` of `G` being the
column `c` of `G'`. -/
theorem IsMoveInvariant.of_rowSwap (hE : IsMoveInvariant k E) {n : ℕ} {G G' : Diagram n}
    {i j : Fin n} (hij : (i : ℕ) + 1 = j)
    (harc : OnOneArc (G.O.symm i) (G.X.symm i) (G.O.symm j) (G.X.symm j))
    (hO : G'.O = Equiv.swap i j * G.O) (hX : G'.X = Equiv.swap i j * G.X)
    {m : Fin l → Fin n} (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ c, e' (G'.comp c) = e (G.comp c)) (hme : ∀ i, e (G.comp (m i)) = i)
    {S S' : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) (hS' : IsSignFunction k S') :
    E G G' m m e e' S S' := by
  obtain ⟨ε, hε⟩ := G.exists_equiv_component_transpose
  obtain ⟨ε', hε'⟩ := G'.exists_equiv_component_transpose
  obtain ⟨T⟩ := nonempty_signAssignment n
  have hT := T.isSignFunction k
  -- the numberings of the components of the transposes
  have h1 : ∀ c, (ε.symm.trans e) (G.transpose.comp (G.O c)) = e (G.comp c) := fun c => by
    rw [← hε, Equiv.trans_apply, Equiv.symm_apply_apply]
  have h1' : ∀ c, (ε'.symm.trans e') (G'.transpose.comp (G'.O c)) = e' (G'.comp c) := fun c => by
    rw [← hε', Equiv.trans_apply, Equiv.symm_apply_apply]
  have h2 : ∀ c, (ε'.symm.trans e') (G'.transpose.comp (Equiv.swap i j c)) =
      (ε.symm.trans e) (G.transpose.comp c) := fun c => by
    obtain ⟨c, rfl⟩ := G.O.surjective c
    have hc : Equiv.swap i j (G.O c) = G'.O c := by rw [hO, Perm.mul_apply]
    rw [hc, h1', h1, hee']
  -- the markings of `G'` and of the transpose of `G` are valid
  have hme' : ∀ a, e' (G'.comp (m a)) = a := fun a => by rw [hee', hme]
  have hv : ∀ a, (ε.symm.trans e) (G.transpose.comp ((G.O ∘ m) a)) = a := fun a => by
    rw [Function.comp_apply, h1, hme]
  -- the transposes differ by a commutation of columns
  have hO' : G'.transpose.O = G.transpose.O * Equiv.swap i j := by
    change G'.O⁻¹ = G.O⁻¹ * Equiv.swap i j
    rw [hO, mul_inv_rev, swap_inv]
  have hX' : G'.transpose.X = G.transpose.X * Equiv.swap i j := by
    change G'.X⁻¹ = G.X⁻¹ * Equiv.swap i j
    rw [hX, mul_inv_rev, swap_inv]
  have hB := hE.of_swap (G := G.transpose) (G' := G'.transpose) hij harc hO' hX'
    (ε.symm.trans e) (ε'.symm.trans e') h2 hv hT hT
  have hmm : Equiv.swap i j ∘ (G.O ∘ m) = G'.O ∘ m := by
    rw [hO]
    rfl
  rw [hmm] at hB
  exact hE.of_transpose e e' _ _ h1 h1' hme hme' hS hS' hT hT hB

section Stabilization

variable {n : ℕ} {G : Diagram n} {j : Fin n} {rO rX : Fin n.succ}

/-- The diagram `G` and the diagram `D`, in which a row of `G` is split and the new column stands
at the position `q`, are in the relation `E`: for every valid marking of `G`, carried to `D`
along the old columns, all numberings of the components that agree on the old columns and all
signs that can serve. -/
private def StabRel (k : Type*) [CommRing k] (E : MarkedRel l) (G : Diagram n) (q : Fin n.succ)
    (D : Diagram n.succ) : Prop :=
  ∀ (m : Fin l → Fin n) (e : G.Component ≃ Fin l) (e' : D.Component ≃ Fin l),
    (∀ i, e' (D.comp (q.succAbove i)) = e (G.comp i)) → (∀ i, e (G.comp (m i)) = i) →
      ∀ (S : EmptyRectB n → ℤˣ) (S' : EmptyRectB n.succ → ℤˣ),
        IsSignFunction k S → IsSignFunction k S' → E G D m (q.succAbove ∘ m) e e' S S'

/-- Two diagrams with the same split row and the new column at two positions that are in the
relation `E` along the old columns are in the relation `StabRel` with `G` together. -/
private theorem IsSplitAt.stabRel_iff (hE : IsMoveInvariant k E) {q q' : Fin n.succ}
    {D D' : Diagram n.succ} (hD : G.IsSplitAt j rO rX q D) (hD' : G.IsSplitAt j rO rX q' D')
    (h : ∀ (m : Fin l → Fin n) (e : D.Component ≃ Fin l) (e' : D'.Component ≃ Fin l),
      (∀ i, e' (D'.comp (q'.succAbove i)) = e (D.comp (q.succAbove i))) →
        (∀ i, e (D.comp (q.succAbove (m i))) = i) →
          ∀ S S' : EmptyRectB n.succ → ℤˣ, IsSignFunction k S → IsSignFunction k S' →
            E D D' (q.succAbove ∘ m) (q'.succAbove ∘ m) e e' S S') :
    StabRel k E G q D ↔ StabRel k E G q' D' := by
  obtain ⟨ε, hε⟩ := hD.exists_equiv_component
  obtain ⟨ε', hε'⟩ := hD'.exists_equiv_component
  obtain ⟨T⟩ := nonempty_signAssignment n.succ
  have hT := T.isSignFunction k
  constructor
  · intro hQ m e e' hee' hme S S' hS hS'
    have h1 : ∀ i, (ε.symm.trans e) (D.comp (q.succAbove i)) = e (G.comp i) := fun i => by
      rw [← hε, Equiv.trans_apply, Equiv.symm_apply_apply]
    have hv : ∀ i, (ε.symm.trans e) (D.comp (q.succAbove (m i))) = i := fun i => by
      rw [h1, hme]
    exact hE.trans (hQ m e _ h1 hme S T.sign hS hT)
      (h m _ e' (fun i => by rw [h1, hee']) hv T.sign S' hT hS') hv hT
  · intro hQ m e e' hee' hme S S' hS hS'
    have h1 : ∀ i, (ε'.symm.trans e) (D'.comp (q'.succAbove i)) = e (G.comp i) := fun i => by
      rw [← hε', Equiv.trans_apply, Equiv.symm_apply_apply]
    have hv : ∀ i, (ε'.symm.trans e) (D'.comp (q'.succAbove (m i))) = i := fun i => by
      rw [h1, hme]
    exact hE.trans (hQ m e _ h1 hme S T.sign hS hT)
      (hE.symm (h m e' _ (fun i => by rw [h1, hee']) (fun i => by rw [hee', hme]) S' T.sign
        hS' hT)) hv hT

/-- Moving the new column one step to the right, across a column `c` that has no decoration in
the split row, does not change the relation `StabRel` with `G`. -/
private theorem IsSplitAt.stabRel_iff_of_succ (hE : IsMoveInvariant k E)
    (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc))
    {q q' : Fin n.succ} {D D' : Diagram n.succ} (hD : G.IsSplitAt j rO rX q D)
    (hD' : G.IsSplitAt j rO rX q' D') (hq : (q : ℕ) + 1 = q') (c : Fin n) (hc : (c : ℕ) = q)
    (hcO : G.O c ≠ j) (hcX : G.X c ≠ j) : StabRel k E G q D ↔ StabRel k E G q' D' := by
  refine hD.stabRel_iff hE hD' fun m e e' hee' hme S S' hS hS' => ?_
  obtain ⟨a, b, hab, hba, harc, hO, hX⟩ := (hD.isColumnCommutation hr hD' hq c hc hcO hcX).1
  have hab' := Fin.lt_def.mp hab
  -- the exchange of the two columns carries the old columns to themselves
  have hπ : ∀ i, Equiv.swap a b (q.succAbove i) = q'.succAbove i := fun i => by
    apply D'.O.injective
    rw [hD'.1 i, hO, Perm.mul_apply, Equiv.swap_apply_self, hD.1 i]
  have hπq : Equiv.swap a b q = q' := by
    apply D'.O.injective
    rw [hD'.2.2.1, hO, Perm.mul_apply, Equiv.swap_apply_self, hD.2.2.1]
  have hee : ∀ x, e' (D'.comp (Equiv.swap a b x)) = e (D.comp x) := fun x => by
    rcases Fin.eq_self_or_eq_succAbove q x with rfl | ⟨i, rfl⟩
    · rw [hπq, hD'.comp_new, hD.comp_new, hee']
    · rw [hπ, hee']
  have key := hE.of_swap (m := q.succAbove ∘ m) (by omega : (a : ℕ) + 1 = b) harc hO hX e e' hee
    hme hS hS'
  have hmm : Equiv.swap a b ∘ (q.succAbove ∘ m) = q'.succAbove ∘ m := funext fun i => hπ (m i)
  rwa [hmm] at key

/-- Moving the new column from the far right to the far left does not change the relation
`StabRel` with `G`. -/
private theorem IsSplitAt.stabRel_iff_last_zero (hE : IsMoveInvariant k E) {D D' : Diagram n.succ}
    (hD : G.IsSplitAt j rO rX (Fin.last n) D) (hD' : G.IsSplitAt j rO rX 0 D') :
    StabRel k E G (Fin.last n) D ↔ StabRel k E G 0 D' := by
  refine hD.stabRel_iff hE hD' fun m e e' hee' hme S S' hS hS' => ?_
  have hO := (eq_finCycle_mul_of_succAbove hD.1 hD.2.2.1 hD'.1 hD'.2.2.1).1
  have hX := (eq_finCycle_mul_of_succAbove hD.2.1 hD.2.2.2 hD'.2.1 hD'.2.2.2).1
  -- the cyclic permutation carries the old columns to themselves
  have hb : ∀ i : Fin n,
      finCycle (Fin.last n) ((0 : Fin n.succ).succAbove i) = (Fin.last n).succAbove i := fun i => by
    rw [finCycle_apply, Fin.succAbove_zero, Fin.succAbove_last, ← Fin.coeSucc_eq_succ, add_assoc,
      add_comm 1, Fin.last_add_one, add_zero]
  have hb0 : finCycle (Fin.last n) (0 : Fin n.succ) = Fin.last n := by
    rw [finCycle_apply, zero_add]
  have hee : ∀ x, e' (D'.comp x) = e (D.comp (finCycle (Fin.last n) x)) := fun x => by
    rcases Fin.eq_self_or_eq_succAbove 0 x with rfl | ⟨i, rfl⟩
    · rw [hb0, hD'.comp_new, hD.comp_new, hee']
    · rw [hb, hee']
  have key := hE.of_finCycle 0 (Fin.last n) hO hX ((Fin.last n).succAbove ∘ m) e e' hee hme
    hS hS'
  have hmm : (finCycle (Fin.last n)).symm ∘ ((Fin.last n).succAbove ∘ m) =
      (0 : Fin n.succ).succAbove ∘ m := funext fun i => by
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Equiv.symm_apply_eq, hb]
  rwa [hmm] at key

/-- Moving the new column to the right across `t` columns that have no decoration in the split
row does not change the relation `StabRel` with `G`. -/
private theorem IsSplitAt.stabRel_iff_of_add (hE : IsMoveInvariant k E)
    (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) :
    ∀ (t : ℕ) {q q' : Fin n.succ} {D D' : Diagram n.succ}, G.IsSplitAt j rO rX q D →
      G.IsSplitAt j rO rX q' D' → (q : ℕ) + t = q' →
      (∀ c : Fin n, (q : ℕ) ≤ c → (c : ℕ) < q' → G.O c ≠ j ∧ G.X c ≠ j) →
        (StabRel k E G q D ↔ StabRel k E G q' D')
  | 0, q, q', D, D', hD, hD', hq, _ => by
    have hqq' : q = q' := Fin.ext (by omega)
    subst hqq'
    rw [hD.eq hD']
  | t + 1, q, q', D, D', hD, hD', hq, hav => by
    have hlt : (q : ℕ) < n := by
      have := q'.is_lt
      omega
    obtain ⟨D₁, hD₁⟩ := exists_isSplitAt G j hr (Fin.succ ⟨q, hlt⟩)
    have hc := hav ⟨q, hlt⟩ (le_refl _) (by rw [← hq]; exact Nat.lt_add_of_pos_right (by omega))
    have hval : ((Fin.succ ⟨q, hlt⟩ : Fin n.succ) : ℕ) = q + 1 := rfl
    exact (hD.stabRel_iff_of_succ hE hr hD₁ (by rw [Fin.val_succ]) ⟨q, hlt⟩ rfl hc.1 hc.2).trans
      (IsSplitAt.stabRel_iff_of_add hE hr t hD₁ hD' (by rw [hval]; omega)
        fun c h1 h2 => hav c (by rw [hval] at h1; omega) h2)

/-- Walking the new column to the right from the position just after the column `u` to the
position just before another column `v`, around the diagram if `v` stands before `u`, does not
change the relation `StabRel` with `G`, when no column other than `u` and `v` has a decoration
in the split row. -/
private theorem IsSplitAt.stabRel_iff_succ_castSucc (hE : IsMoveInvariant k E)
    (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) {u v : Fin n}
    (huv : u ≠ v) (hav : ∀ c : Fin n, c ≠ u → c ≠ v → G.O c ≠ j ∧ G.X c ≠ j)
    {D D' : Diagram n.succ} (hD : G.IsSplitAt j rO rX u.succ D)
    (hD' : G.IsSplitAt j rO rX v.castSucc D') :
    StabRel k E G u.succ D ↔ StabRel k E G v.castSucc D' := by
  have hav' : ∀ c : Fin n, (c : ℕ) ≠ u → (c : ℕ) ≠ v → G.O c ≠ j ∧ G.X c ≠ j := fun c h1 h2 =>
    hav c (fun h => h1 (congrArg Fin.val h)) (fun h => h2 (congrArg Fin.val h))
  have hu := u.is_lt
  have hv := v.is_lt
  rcases Nat.lt_or_gt_of_ne (fun h => huv (Fin.ext h)) with h | h
  · refine IsSplitAt.stabRel_iff_of_add hE hr (v - (u + 1)) hD hD'
      (by rw [Fin.val_succ, Fin.val_castSucc]; omega) fun c h1 h2 => hav' c ?_ ?_
    · rw [Fin.val_succ] at h1
      omega
    · rw [Fin.val_castSucc] at h2
      omega
  · obtain ⟨Dl, hDl⟩ := exists_isSplitAt G j hr (Fin.last n)
    obtain ⟨Dz, hDz⟩ := exists_isSplitAt G j hr 0
    have h1 : StabRel k E G u.succ D ↔ StabRel k E G (Fin.last n) Dl := by
      refine IsSplitAt.stabRel_iff_of_add hE hr (n - (u + 1)) hD hDl
        (by rw [Fin.val_succ, Fin.val_last]; omega) fun c h1 h2 => hav' c ?_ ?_
      · rw [Fin.val_succ] at h1
        omega
      · rw [Fin.val_succ] at h1
        omega
    have h3 : StabRel k E G 0 Dz ↔ StabRel k E G v.castSucc D' := by
      refine IsSplitAt.stabRel_iff_of_add hE hr v hDz hD'
        (by rw [Fin.val_castSucc, Fin.val_zero, zero_add]) fun c h1 h2 => hav' c ?_ ?_
      · rw [Fin.val_castSucc] at h2
        omega
      · rw [Fin.val_castSucc] at h2
        omega
    exact h1.trans ((hDl.stabRel_iff_last_zero hE hDz).trans h3)

end Stabilization

/-- **Stabilization at any place**, the column `c` of `G` being the column `p.succAbove c` of
`G'`, where `p` is the new column. -/
theorem IsMoveInvariant.of_stabilization (hE : IsMoveInvariant k E) {n : ℕ} {G : Diagram n}
    {G' : Diagram n.succ} {j : Fin n} {p rO rX : Fin n.succ}
    (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc))
    (hc : ∃ c : Fin n, (G.O c = j ∨ G.X c = j) ∧
      ((p : ℕ) + 1 = (p.succAbove c : ℕ) ∨ (p.succAbove c : ℕ) + 1 = p))
    (hO : ∀ i : Fin n, G'.O (p.succAbove i) = splitRow j rO (G.O i))
    (hX : ∀ i : Fin n, G'.X (p.succAbove i) = splitRow j rX (G.X i))
    (hOp : G'.O p = rX) (hXp : G'.X p = rO)
    {m : Fin l → Fin n} (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ c, e' (G'.comp (p.succAbove c)) = e (G.comp c)) (hme : ∀ i, e (G.comp (m i)) = i)
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB n.succ → ℤˣ}
    (hS : IsSignFunction k S) (hS' : IsSignFunction k S') :
    E G G' m (p.succAbove ∘ m) e e' S S' := by
  have hG' : G.IsSplitAt j rO rX p G' := ⟨hO, hX, hOp, hXp⟩
  suffices h : StabRel k E G p G' from h m e e' hee' hme S S' hS hS'
  have hXc : G.X (G.X.symm j) = j := G.X.apply_symm_apply j
  -- the new column next to the `X` of the split row
  have base : ∀ (q : Fin n.succ) (D : Diagram n.succ), G.IsSplitAt j rO rX q D →
      ((q : ℕ) + 1 = (q.succAbove (G.X.symm j) : ℕ) ∨
        (q.succAbove (G.X.symm j) : ℕ) + 1 = q) → StabRel k E G q D :=
    fun q D hD hq m e e' hee' hme S S' hS hS' =>
      hE.of_stabilizationX hr ⟨G.X.symm j, hXc, hq⟩ hD.1 hD.2.1 hD.2.2.1 hD.2.2.2 e e' hee' hme
        hS hS'
  obtain ⟨c, hc, hp⟩ := hc
  rcases hc with hcO | hcX
  swap
  · have hcj : c = G.X.symm j := by rw [← hcX, Equiv.symm_apply_apply]
    rw [hcj] at hp
    exact base p G' hG' hp
  have hne : c ≠ G.X.symm j := fun h => G.O_ne_X c (by rw [hcO, h, hXc])
  have hav : ∀ i : Fin n, i ≠ c → i ≠ G.X.symm j → G.O i ≠ j ∧ G.X i ≠ j := fun i h1 h2 =>
    ⟨fun h => h1 (G.O.injective (h.trans hcO.symm)),
      fun h => h2 (G.X.injective (h.trans hXc.symm))⟩
  rcases hp with hp | hp
  · have hpc : p = c.castSucc := by
      rcases lt_or_ge c.castSucc p with hlt | hge
      · rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc] at hp
        have := Fin.lt_def.mp hlt
        rw [Fin.val_castSucc] at this
        omega
      · rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.val_succ] at hp
        exact Fin.ext (by rw [Fin.val_castSucc]; omega)
    obtain ⟨D, hD⟩ := exists_isSplitAt G j hr (G.X.symm j).succ
    subst hpc
    refine (hD.stabRel_iff_succ_castSucc hE hr hne.symm (fun i h1 h2 => hav i h2 h1) hG').1
      (base _ D hD (Or.inr ?_))
    rw [Fin.succAbove_succ_self, Fin.val_castSucc, Fin.val_succ]
  · have hpc : p = c.succ := by
      rcases lt_or_ge c.castSucc p with hlt | hge
      · rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc] at hp
        exact Fin.ext (by rw [Fin.val_succ]; omega)
      · rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.val_succ] at hp
        have := Fin.le_def.mp hge
        rw [Fin.val_castSucc] at this
        omega
    obtain ⟨D, hD⟩ := exists_isSplitAt G j hr (G.X.symm j).castSucc
    subst hpc
    refine (hG'.stabRel_iff_succ_castSucc hE hr hne hav hD).2 (base _ D hD (Or.inl ?_))
    rw [Fin.succAbove_castSucc_self, Fin.val_castSucc, Fin.val_succ]

end Diagram

end Grid
