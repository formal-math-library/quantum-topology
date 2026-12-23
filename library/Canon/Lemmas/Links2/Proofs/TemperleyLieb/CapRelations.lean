import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Bending
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CapCup

/-!
# Relations between caps and cups

Every planar matching is built from vertical strands by putting caps below and cups above. The order
of caps and cups at a distance does not matter, and a cup under a cap is a strand or a loop. These
facts determine the value of a diagram wherever cups and caps have values.

## Main results

* `insertCap_insertCap`, `cupAt_comp_capAt_of_lt`, `cupAt_comp_capAt_of_gt`: caps and cups at a
  distance.
* `capAt_tensor_id`, `id_tensor_capAt`: a cap beside a strand.
* `matching_induction`: induction over diagrams.
-/

namespace Published2.Links.TemperleyLieb

open Canon Canon.PlanarMatching Sum

variable {n m k : ℕ}

/-- A cap is inserted by stacking on it, and no loop arises. -/
theorem capAt_comp_eq (i : Fin (n + 1)) (D : PlanarMatching n m) :
    (capAt i).comp D = insertCap i D :=
  (capAt_comp i D).1

/-- A matching is determined by what is left when a cap has been inserted. -/
theorem insertCap_injective (i : Fin (n + 1)) :
    Function.Injective (insertCap i : PlanarMatching n m → PlanarMatching (n + 2) m) := by
  intro D E h
  refine PlanarMatching.ext (funext fun z => ?_)
  have h' := insertCap_partner i D (inr z)
  rw [h, insertCap_partner] at h'
  exact (inr_injective ((insertCapEquiv i).injective h')).symm

/-- Two caps at a distance can be inserted in both orders. -/
theorem insertCap_insertCap {i j : Fin (n + 1)} {i' j' : Fin (n + 2 + 1)} (hij : (i : ℕ) ≤ j)
    (hi : (i' : ℕ) = i) (hj : (j' : ℕ) = j + 2) (E : PlanarMatching n m) :
    insertCap i' (insertCap j E) = insertCap j' (insertCap i E) := by
  have h₁ (s : Fin 2) : insertCapEquiv (m := m) i' (inl s) =
      insertCapEquiv j' (inr (insertCapEquiv i (inl s))) := by
    refine congrArg inl (Fin.ext ?_)
    have e₁ := skipEquiv_inl i s
    have e₂ := skipEquiv_inl i' s
    rw [skipEquiv_inr]
    split_ifs <;> omega
  have h₂ (s : Fin 2) : insertCapEquiv (m := m) i' (inr (insertCapEquiv j (inl s))) =
      insertCapEquiv j' (inl s) := by
    refine congrArg inl (Fin.ext ?_)
    have e₁ := skipEquiv_inl j s
    have e₂ := skipEquiv_inl j' s
    rw [skipEquiv_inr]
    split_ifs <;> omega
  have h₃ (z : Fin n ⊕ Fin m) : insertCapEquiv (m := m) i' (inr (insertCapEquiv j (inr z))) =
      insertCapEquiv j' (inr (insertCapEquiv i (inr z))) := by
    rcases z with a | b
    · refine congrArg inl (Fin.ext ?_)
      have e₁ := skipEquiv_inr i a
      have e₂ := skipEquiv_inr j a
      refine ((skipEquiv_inr i' _).trans ?_).trans (skipEquiv_inr j' _).symm
      split_ifs at e₁ e₂ ⊢ <;> omega
    · rfl
  refine PlanarMatching.ext (funext fun x => ?_)
  obtain ⟨s | y, rfl⟩ := (insertCapEquiv i').surjective x
  · rw [insertCap_partner, map_inl, h₁, h₁, insertCap_partner, map_inr, insertCap_partner, map_inl]
  · obtain ⟨s | z, rfl⟩ := (insertCapEquiv j).surjective y
    · rw [insertCap_partner, map_inr, insertCap_partner, map_inl, h₂, h₂, insertCap_partner,
        map_inl]
    · rw [insertCap_partner, map_inr, insertCap_partner, map_inr, h₃, h₃, insertCap_partner,
        map_inr, insertCap_partner, map_inr]

/-- The inserted cap joins its two places. -/
theorem insertCap_partner_castSucc (i : Fin (n + 1)) (D : PlanarMatching n m) :
    (insertCap i D).partner (inl i.castSucc) = inl i.succ := by
  have h0 : skipEquiv i (inl 0) = i.castSucc := Fin.ext (by simp)
  have h1 : skipEquiv i (inl 1) = i.succ := Fin.ext (by simp)
  rw [← h0, ← h1, insertCap_partner_inl]
  rfl

/-- A matching with two caps at different places has a cap inserted after the other. -/
theorem exists_of_insertCap_eq {i j : Fin (n + 1)} (hij : (i : ℕ) < j) {D D' : PlanarMatching n m}
    (h : insertCap i D = insertCap j D') :
    ∃ (k : ℕ) (i' j' : Fin (k + 1)) (E : PlanarMatching k m), n = k + 2 ∧ (i' : ℕ) = i ∧
      (j' : ℕ) + 2 = j ∧ (i : ℕ) ≤ j' ∧ HEq D (insertCap j' E) ∧ HEq D' (insertCap i' E) := by
  have hi := insertCap_partner_castSucc i D
  have hj := insertCap_partner_castSucc j D'
  rw [← h] at hj
  have hij' : (i : ℕ) + 2 ≤ j := by
    by_contra hc
    have e : j.castSucc = i.succ := Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
    rw [e, ← hi, partner_partner] at hj
    have := congrArg Fin.val (inl_injective hj)
    simp only [Fin.val_castSucc, Fin.val_succ] at this
    omega
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨i', hi'⟩ : ∃ i' : Fin (k + 1), (i' : ℕ) = i := ⟨⟨i, by omega⟩, rfl⟩
  obtain ⟨j', hj'⟩ : ∃ j' : Fin (k + 1), (j' : ℕ) + 2 = j :=
    ⟨⟨j - 2, by omega⟩, Nat.sub_add_cancel (by omega)⟩
  have e₁ : j.castSucc = skipEquiv i (inr j'.castSucc) := Fin.ext <| by
    rw [skipEquiv_inr]
    simp only [Fin.val_castSucc]
    split_ifs <;> omega
  have e₂ : j.succ = skipEquiv i (inr j'.succ) := Fin.ext <| by
    rw [skipEquiv_inr]
    simp only [Fin.val_succ]
    split_ifs <;> omega
  rw [e₁, e₂] at hj
  have hD : D.partner (inl j'.castSucc) = inl j'.succ := by
    have := (insertCap_partner i D (inr (inl j'.castSucc))).symm.trans hj
    exact inr_injective ((insertCapEquiv i).injective this)
  obtain ⟨E, rfl⟩ := exists_eq_insertCap D j' hD
  refine ⟨k, i', j', E, rfl, hi', hj', by omega, .rfl, heq_of_eq (insertCap_injective j ?_)⟩
  rw [← h, insertCap_insertCap (i := i') (j := j') (by omega) hi'.symm hj'.symm]

/-- A cup on a matching, in terms of the reflected matching. -/
theorem comp_cupAt_eq (i : Fin (m + 1)) (D : PlanarMatching n m) :
    D.comp (cupAt i) = (insertCap i D.reflect).reflect := by
  rw [← capAt_comp_eq, reflect_comp, PlanarMatching.reflect_reflect, cupAt]

/-- A cup on a matching does not change the arcs between bottom points. -/
theorem partner_of_comp_cupAt {i : Fin (m + 1)} {D : PlanarMatching n m} {a b : Fin n}
    (h : (D.comp (cupAt i)).partner (inl a) = inl b) : D.partner (inl a) = inl b := by
  rw [comp_cupAt_eq, reflect_partner] at h
  have h' := insertCap_partner i D.reflect (inr (inr a))
  rw [map_inr, reflect_partner, swap_inr] at h'
  have h := (congrArg swap h'.symm).trans h
  cases hc : D.partner (inl a) with
  | inl c =>
    rw [hc] at h
    exact congrArg inl (inl_injective h)
  | inr c =>
    rw [hc] at h
    exact absurd h inr_ne_inl

/-- No loop arises on a cap. -/
theorem loopCount_capAt (i : Fin (n + 1)) (D : PlanarMatching n m) : loopCount (capAt i) D = 0 :=
  (capAt_comp i D).2

/-- No loop arises under a cup. -/
theorem loopCount_cupAt (i : Fin (m + 1)) (D : PlanarMatching n m) : loopCount D (cupAt i) = 0 := by
  rw [← PlanarMatching.reflect_reflect D, cupAt, loopCount_reflect, loopCount_capAt]

/-- A cup under a cap at a distance to the right of it can be put on top of the cap. -/
theorem cupAt_comp_capAt_of_lt {i j : Fin (k + 2 + 1)} {i₀ j₀ : Fin (k + 1)} (hi : (i₀ : ℕ) = i)
    (hj : (j₀ : ℕ) + 2 = j) (hij : (i₀ : ℕ) ≤ j₀) :
    (cupAt i).comp (capAt j) = (capAt j₀).comp (cupAt i₀) ∧ loopCount (cupAt i) (capAt j) = 0 := by
  set F := (cupAt i).comp (capAt j) with hF
  have hcaps : (capAt j).comp (capAt i₀) = (capAt i).comp (capAt j₀) := by
    rw [capAt_comp_eq, capAt_comp_eq, capAt, capAt]
    exact (insertCap_insertCap hij hi.symm hj.symm _).symm
  have hF₁ : F.partner (inr i₀.castSucc) = inr i₀.succ := by
    have hup (t : Fin (k + 2)) := stackSetoid_rel_upper (cupAt i) (capAt j)
      (inl (skipEquiv j (inr t)))
    have hlow := stackSetoid_rel_lower (cupAt i) (capAt j) (inr (skipEquiv i (inl 0)))
    simp only [capAt_partner_skip] at hup
    rw [cupAt_partner_inr] at hlow
    have e₀ : skipEquiv j (inr i₀.castSucc) = skipEquiv i (inl 0) := Fin.ext <| by
      rw [skipEquiv_inr, skipEquiv_inl, Fin.val_castSucc, Fin.val_zero]
      split_ifs <;> omega
    have e₁ : skipEquiv j (inr i₀.succ) = skipEquiv i (inl (Fin.rev 0)) := Fin.ext <| by
      rw [skipEquiv_inr, skipEquiv_inl, Fin.val_succ]
      simp
      split_ifs <;> omega
    refine (stackPartner_eq_iff _ _).2 ⟨fun h => ?_, ?_⟩
    · have := congrArg Fin.val (inr_injective h)
      simp at this
    · refine .trans _ _ _ (.symm _ _ (hup _)) (.trans _ _ _ ?_ (hup _))
      rw [e₀, e₁]
      exact hlow
  obtain ⟨G, hG⟩ := exists_eq_insertCap F.reflect i₀ (by simp [hF₁])
  have hFG : F = G.reflect.comp (cupAt i₀) := by
    rw [comp_cupAt_eq, PlanarMatching.reflect_reflect, ← hG, PlanarMatching.reflect_reflect]
  have hGF : F.comp (capAt i₀) = G.reflect := by
    rw [hFG, comp_assoc, (cupAt_comp_capAt_self i₀).1, comp_id]
  have hGj : F.comp (capAt i₀) = capAt j₀ := by
    rw [hF, comp_assoc, hcaps, ← comp_assoc, (cupAt_comp_capAt_self i).1, id_comp]
  refine ⟨by rw [hFG, ← hGF, hGj], ?_⟩
  have l₁ := loopCount_assoc (cupAt i) (capAt j) (capAt i₀)
  have l₂ := loopCount_assoc (cupAt i) (capAt i) (capAt j₀)
  have l₃ := loopCount_assoc G.reflect (cupAt i₀) (capAt i₀)
  rw [← hF, hcaps, loopCount_capAt] at l₁
  rw [loopCount_capAt, (cupAt_comp_capAt_self i).1, (cupAt_comp_capAt_self i).2,
    loopCount_id_left] at l₂
  rw [← hFG, loopCount_cupAt, (cupAt_comp_capAt_self i₀).1, (cupAt_comp_capAt_self i₀).2,
    loopCount_id_right] at l₃
  omega

/-- A cup under a cap at a distance to the left of it can be put on top of the cap. -/
theorem cupAt_comp_capAt_of_gt {i j : Fin (k + 2 + 1)} {i₀ j₀ : Fin (k + 1)}
    (hi : (i₀ : ℕ) + 2 = i) (hj : (j₀ : ℕ) = j) (hij : (j₀ : ℕ) ≤ i₀) :
    (cupAt i).comp (capAt j) = (capAt j₀).comp (cupAt i₀) ∧ loopCount (cupAt i) (capAt j) = 0 := by
  have h := cupAt_comp_capAt_of_lt hj hi hij
  constructor
  · have := congrArg reflect h.1
    rwa [reflect_comp, reflect_comp, cupAt, cupAt, PlanarMatching.reflect_reflect,
      PlanarMatching.reflect_reflect] at this
  · rw [← h.2, ← loopCount_reflect (cupAt j), cupAt, cupAt, PlanarMatching.reflect_reflect]

/-- A matching is the cap at a place if it joins each top point to the bottom point below it. -/
theorem eq_capAt {D : PlanarMatching (n + 2) n} {i : Fin (n + 1)}
    (h : ∀ j, D.partner (inr j) = inl (skipEquiv i (inr j))) : D = capAt i := by
  have h' (j : Fin n) : D.partner (inl (skipEquiv i (inr j))) = inr j := by
    rw [← h, partner_partner]
  have h'' (s : Fin 2) : D.partner (inl (skipEquiv i (inl s))) = inl (skipEquiv i (inl s.rev)) := by
    rcases hx : D.partner (inl (skipEquiv i (inl s))) with a | b
    · obtain ⟨t | j, rfl⟩ := (skipEquiv i).surjective a
      · by_cases ht : t = s
        · subst ht
          exact absurd hx (D.partner_ne _)
        · exact congrArg (fun t => inl (skipEquiv i (inl t))) (Fin.ext (by rw [Fin.val_rev]; omega))
      · have := congrArg D.partner hx
        rw [partner_partner, h'] at this
        exact absurd this inl_ne_inr
    · have := congrArg D.partner hx
      rw [partner_partner, h] at this
      exact absurd ((skipEquiv i).injective (inl_injective this)) inl_ne_inr
  refine PlanarMatching.ext (funext fun x => ?_)
  rcases x with a | j
  · obtain ⟨s | j, rfl⟩ := (skipEquiv i).surjective a
    · rw [h'', capAt, insertCap_partner_inl]
    · rw [h', capAt_partner_skip]
  · rw [h, capAt_partner_inr]

/-- A cap with a strand on its right is the cap at the same place. -/
theorem capAt_tensor_id (i : Fin (n + 1)) :
    ((capAt i).tensor (PlanarMatching.id 1) : PlanarMatching (n + 1 + 2) (n + 1)) =
      capAt i.castSucc := by
  refine eq_capAt fun j => ?_
  induction j using Fin.lastCases with
  | last =>
    have := tensor_partner (capAt i) (PlanarMatching.id 1) (inr (inr 0))
    refine this.trans (congrArg inl (Fin.ext ?_))
    rw [skipEquiv_inr]
    simp
    omega
  | cast j =>
    have := tensor_partner (capAt i) (PlanarMatching.id 1) (inl (inr j))
    rw [map_inl, capAt_partner_inr] at this
    refine this.trans (congrArg inl (Fin.ext ?_))
    rw [skipEquiv_inr]
    simp

/-- A cap with a strand on its left is the cap at the next place. -/
theorem id_tensor_capAt (i : Fin (n + 1)) :
    ((PlanarMatching.id 1).tensor (capAt i) : PlanarMatching (1 + n + 2) (1 + n)) =
      capAt (n := 1 + n) ⟨i + 1, by omega⟩ := by
  refine eq_capAt fun j => ?_
  induction j using Fin.addCases with
  | left j =>
    have := tensor_partner (PlanarMatching.id 1) (capAt i) (inl (inr j))
    refine this.trans (congrArg inl (Fin.ext ?_))
    rw [skipEquiv_inr]
    simp
  | right j =>
    have := tensor_partner (PlanarMatching.id 1) (capAt i) (inr (inr j))
    rw [map_inr, capAt_partner_inr] at this
    refine this.trans (congrArg inl (Fin.ext ?_))
    rw [skipEquiv_inr]
    simp
    split_ifs <;> omega

/-- A cup with a strand on its right is the cup at the same place. -/
theorem cupAt_tensor_id (i : Fin (n + 1)) :
    ((cupAt i).tensor (PlanarMatching.id 1) : PlanarMatching (n + 1) (n + 1 + 2)) =
      cupAt i.castSucc := by
  rw [cupAt, cupAt, ← capAt_tensor_id, ← reflect_id, ← reflect_tensor, reflect_id]

/-- A cup with a strand on its left is the cup at the next place. -/
theorem id_tensor_cupAt (i : Fin (n + 1)) :
    ((PlanarMatching.id 1).tensor (cupAt i) : PlanarMatching (1 + n) (1 + n + 2)) =
      cupAt (n := 1 + n) ⟨i + 1, by omega⟩ := by
  rw [cupAt, cupAt, ← id_tensor_capAt, ← reflect_id, ← reflect_tensor, reflect_id]

/-- **Induction over diagrams.** Every planar matching is built from vertical strands by putting
caps below and cups above. -/
theorem matching_induction {P : ∀ {n m : ℕ}, PlanarMatching n m → Prop}
    (id : ∀ n, P (PlanarMatching.id n))
    (cap : ∀ {n m : ℕ} (i : Fin (n + 1)) (D : PlanarMatching n m), P D → P (insertCap i D))
    (cup : ∀ {n m : ℕ} (i : Fin (m + 1)) (D : PlanarMatching n m), P D → P (D.comp (cupAt i)))
    (D : PlanarMatching n m) : P D := by
  induction h : n + m using Nat.strong_induction_on generalizing n m with
  | _ N ih =>
    subst h
    have key {c d : ℕ} (D : PlanarMatching c d)
        (h : ∃ i i' : Fin c, (i' : ℕ) = i + 1 ∧ D.partner (inl i) = inl i') :
        ∃ (e : ℕ) (j : Fin (e + 1)) (E : PlanarMatching e d),
          c = e + 2 ∧ HEq D (insertCap j E) := by
      obtain ⟨i, i', hi, hD⟩ := h
      obtain ⟨e, rfl⟩ : ∃ e, c = e + 2 := ⟨c - 2, by omega⟩
      obtain ⟨E, rfl⟩ := exists_eq_insertCap D ⟨i, by omega⟩
        (hD.trans (congrArg inl (Fin.ext hi)))
      exact ⟨e, _, E, rfl, .rfl⟩
    rcases lt_trichotomy n m with h | rfl | h
    · obtain ⟨e, j, E, rfl, hE⟩ := key D.reflect (exists_adjacent_of_lt D.reflect h)
      have := cup j E.reflect (ih _ (by omega) _ rfl)
      rwa [comp_cupAt_eq, PlanarMatching.reflect_reflect, ← eq_of_heq hE,
        PlanarMatching.reflect_reflect] at this
    · by_cases hD : D = PlanarMatching.id n
      · exact hD ▸ id n
      · obtain ⟨e, j, E, rfl, hE⟩ := key D (exists_adjacent_of_ne_id D hD)
        exact eq_of_heq hE ▸ cap j E (ih _ (by omega) _ rfl)
    · obtain ⟨e, j, E, rfl, hE⟩ := key D (exists_adjacent_of_lt D h)
      exact eq_of_heq hE ▸ cap j E (ih _ (by omega) _ rfl)

end Published2.Links.TemperleyLieb
