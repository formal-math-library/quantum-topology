import Canon.Lemmas.Links2.Proofs.BorderedKnot.CrossingTables

/-!
# The structure equation of a word of crossings

The invariance proofs have a test for the structure equation of a word of crossings, which computes
with tables of terms modulo two. For a window that contains the whole line the test succeeds if and
only if the official type `DD` operations of the word satisfy the structure equation.

## Main results

* `Published2.Links.BorderedKnot.isZero_iff_real_eq_zero`: tables that vanish modulo two.
* `Published2.Links.BorderedKnot.isFlat_iff`: the structure equation.
-/

open _root_.BorderedKnot DDWindow SliceAlgebra DD Published2.BorderedKnot
open scoped TensorProduct

namespace Published2.Links.BorderedKnot

/-- The lists of a term have one entry for each point of the window. -/
structure HasWidth (w : ℕ) (d : Data) : Prop where
  wt : d.wt.length = w
  gens : d.gens.length = w
  wt' : d.wt'.length = w
  gens' : d.gens'.length = w

variable {w : ℕ}

/-- The outputs of a crossing have one entry for each point of the window. -/
theorem length_of_mem_output {c drop : ℕ} {X Y : Corner} {T : List ℕ} {J : List Bool}
    {o : List ℕ × List Bool} (h : o ∈ (output w c X Y T J drop).toList) :
    o.1.length = w ∧ o.2.length = w := by
  simp only [output] at h
  split_ifs at h
  · simp only [Option.toList_some, List.mem_singleton] at h
    simp [h]
  · simp at h

/-- The same for the operations with one input. -/
theorem length_of_mem_oneInput {c : ℕ} {X Y : Corner} {T : List ℕ} {J : List Bool}
    {o : List ℕ × List Bool} (h : o ∈ oneInput w c X Y T J) : o.1.length = w ∧ o.2.length = w := by
  unfold oneInput at h
  simp only at h
  split_ifs at h
  all_goals first
    | exact length_of_mem_output h
    | exact absurd h List.not_mem_nil
    | exact (List.mem_append.1 h).elim length_of_mem_output length_of_mem_output
    | exact (List.mem_append.1 h).elim length_of_mem_output fun h => absurd h List.not_mem_nil

/-- The same for the operations with two inputs. -/
theorem length_of_mem_twoInputs {c : ℕ} {X Y : Corner} {T T' : List ℕ} {J J' : List Bool}
    {o : List ℕ × List Bool} (h : o ∈ twoInputs w c X Y T J T' J') :
    o.1.length = w ∧ o.2.length = w := by
  unfold twoInputs at h
  simp only at h
  split_ifs at h
  · exact length_of_mem_output h
  · simp at h

/-- The same for the table of a word of crossings. -/
theorem hasWidth_crossTab (up : List Bool) :
    ∀ (st : List Cross) (i : ℕ), ∀ t ∈ rowAt (crossTab w up st) i, HasWidth w t.2
  | [], i, t, ht => by
    have hi : i < (gensOf w []).length := by
      by_contra h
      simp only [crossTab, letterTab, rowAt] at ht
      rw [List.getD_eq_default _ _ (by simpa using h)] at ht
      simp at ht
    rw [crossTab, letterTab, Frame.rowAt_map_range _ hi] at ht
    obtain ⟨s, -, ht⟩ := List.mem_flatMap.1 ht
    rw [pointTab, rowAt, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map] at ht
    obtain ⟨j, hj, ht⟩ := List.mem_flatMap.1 ht
    simp only at ht
    by_cases hc : (genNum (gensOf w []) j).corners = (gensOf w [])[i].corners
    · rw [if_pos hc] at ht
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht
      replace hd := (List.mem_filter.1 hd).1
      rw [List.mem_cons, List.mem_singleton] at hd
      rcases hd with rfl | rfl
      · constructor <;> simp [single, noGens]
      · split_ifs <;> constructor <;> simp [single, noGens, point]
    · rw [if_neg hc] at ht
      exact absurd ht List.not_mem_nil
  | x :: st, i, t, ht => by
    have hi : i < (gensOf w (x :: st)).length := by
      by_contra h
      simp only [crossTab, push, rowAt] at ht
      rw [List.getD_eq_default _ _ (by simpa using h)] at ht
      simp at ht
    rw [crossTab, push, rowAt, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map] at ht
    obtain ⟨j, hj, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht
    replace hd := (List.mem_filter.1 hd).1
    rcases List.mem_append.1 hd with hd | hd
    · split_ifs at hd
      · simp only [crossNone] at hd
        split_ifs at hd
        all_goals first
          | (obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hd
             obtain ⟨h1, h2⟩ := length_of_mem_output ho
             exact ⟨h1, h2, by simp, by simp [noGens]⟩)
          | simp at hd
      · simp at hd
    · obtain ⟨u, hu, hd⟩ := List.mem_flatMap.1 hd
      have hu' := hasWidth_crossTab up st _ u hu
      rcases List.mem_append.1 hd with hd | hd
      · split_ifs at hd
        · simp only [crossOne] at hd
          obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hd
          have h1 : o.1.length = w ∧ o.2.length = w := by
            split_ifs at ho <;> exact length_of_mem_oneInput ho
          exact ⟨h1.1, h1.2, hu'.wt', hu'.gens'⟩
        · simp at hd
      · obtain ⟨v, hv, hd⟩ := List.mem_flatMap.1 hd
        split_ifs at hd
        · simp only [crossTwo] at hd
          split_ifs at hd
          all_goals first
            | (obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hd
               obtain ⟨h1, h2⟩ := length_of_mem_twoInputs ho
               exact ⟨h1, h2, by simp [addWt], by simp [unionGens]⟩)
            | simp at hd
        · simp at hd

/-- The terms that are left when a row is reduced modulo two are those with odd multiplicity. -/
theorem nodup_reduceRow_and_mem_iff (l : List (ℕ × Data)) :
    (reduceRow l).Nodup ∧ ∀ t, t ∈ reduceRow l ↔ Odd (l.count t) := by
  induction l with
  | nil => simp [reduceRow]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih
    have he : reduceRow (a :: l) = toggle a (reduceRow l) := rfl
    rw [he, toggle]
    split_ifs with ha
    · refine ⟨h1.erase a, fun t => ?_⟩
      rw [h1.mem_erase_iff, h2]
      rcases eq_or_ne t a with rfl | hta
      · simp only [ne_eq, not_true, false_and, List.count_cons_self, false_iff]
        have := (h2 t).1 ha
        grind
      · rw [List.count_cons_of_ne (Ne.symm hta)]
        simp [hta]
    · refine ⟨List.nodup_cons.2 ⟨ha, h1⟩, fun t => ?_⟩
      rw [List.mem_cons, h2]
      rcases eq_or_ne t a with rfl | hta
      · have := (not_congr (h2 t)).1 ha
        rw [List.count_cons_self]
        grind
      · rw [List.count_cons_of_ne (Ne.symm hta)]
        simp [hta]

/-- A table vanishes modulo two when all terms have even multiplicity. -/
theorem isZero_iff (X : Tab) : isZero X = true ↔ ∀ i t, Even ((rowAt X i).count t) := by
  rw [isZero, List.all_eq_true]
  constructor
  · intro h i t
    rcases lt_or_ge i X.length with hi | hi
    · have h1 := List.isEmpty_iff.1 (h _ (List.getElem_mem hi))
      rw [rowAt, List.getD_eq_getElem _ _ hi, ← Nat.not_odd_iff_even,
        ← (nodup_reduceRow_and_mem_iff _).2, h1]
      exact List.not_mem_nil
    · rw [rowAt, List.getD_eq_default _ _ hi]
      simp
  · intro h l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    refine List.isEmpty_iff.2 (List.eq_nil_iff_forall_not_mem.2 fun t => ?_)
    rw [(nodup_reduceRow_and_mem_iff _).2, Nat.not_odd_iff_even]
    have := h i t
    rwa [rowAt, List.getD_eq_getElem _ _ hi] at this

variable {m : ℕ} {S S₂ : Finset ℕ}

/-- Weights in a window that contains the whole line are known from the weights of the line. -/
theorem eq_of_spreadWt_eq {T T' : List ℕ} (h : T.length = m) (h' : T'.length = m)
    (e : spreadWt 0 m T = spreadWt 0 m T') : T = T' := by
  refine List.ext_getElem (h.trans h'.symm) fun s h1 h2 => ?_
  have := congrFun e (s + 1)
  simpa [spreadWt, wtAt, List.getD_eq_getElem?_getD, h1, h2, show s + 1 ≤ m by omega] using this

/-- Exterior generators in a window that contains the whole line are known from those of the
line. -/
theorem eq_of_spreadGens_eq {J J' : List Bool} (h : J.length = m) (h' : J'.length = m)
    (e : spreadGens 0 m J = spreadGens 0 m J') : J = J' := by
  refine List.ext_getElem (h.trans h'.symm) fun s h1 h2 => ?_
  have := Finset.ext_iff.1 e (s + 1)
  simp only [mem_spreadGens, genAt] at this
  rw [Bool.eq_iff_iff]
  simpa [List.getD_eq_getElem?_getD, h1, h2, show s + 1 ≤ m by omega] using this

/-- Pure elements are known from their states, total weights and exterior generators. -/
theorem eq_of_totalWeight_eq {k : ℕ} {p q : PureElement m k S} (hl : p.left = q.left)
    (hr : p.right = q.right) (hw : p.totalWeight = q.totalWeight) (hg : p.gens = q.gens) :
    p = q := by
  refine PureElement.ext hl hr (funext fun t => ?_) hg
  have := congrFun hw t
  simpa only [PureElement.totalWeight, hg, Nat.add_right_cancel_iff] using this

open Classical in
/-- **Vanishing tables.** A table of surviving terms in a window that contains the whole line
vanishes modulo two if and only if its matrices over the tensor products vanish, for every number of
occupied intervals. -/
theorem isZero_iff_real_eq_zero {G : List Gen} (hG : G.Nodup) {Z : ℕ → Type*}
    (P : ∀ k, Frame m k 0 m G (Z k)) {upA upB : List Bool} (hs : Frame.Sees 0 m S₂ m S upA upB)
    {X : Tab} (hX : isTab m upA upB G G X = true)
    (hW : ∀ i, ∀ t ∈ rowAt X i, HasWidth m t.2) :
    isZero X = true ↔ ∀ k, ((P k).real (P k) X : Matrix _ _ (Coef m k S₂ S)) = 0 := by
  refine ⟨fun h k => Frame.real_eq_zero h, fun h => (isZero_iff X).2 fun i t => ?_⟩
  by_cases ht : t ∈ rowAt X i
  swap
  · rw [List.count_eq_zero.2 ht]
    exact Even.zero
  have hi : i < G.length := by
    simp only [isTab, Bool.and_eq_true, decide_eq_true_eq] at hX
    by_contra hi
    rw [rowAt, List.getD_eq_default _ _ (by omega)] at ht
    exact List.not_mem_nil ht
  obtain ⟨k, z, rfl⟩ : ∃ k z, (P k).num z = i := by
    let u : Finset ℕ := (Finset.range (m + 1)).filter fun a => bit G[i].top a = true
    obtain ⟨z, -, hz⟩ := (P u.card).exists_of _ (List.getElem_mem hi)
      ⟨u, Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, rfl⟩⟩ fun a ha => by
        simp [u, Nat.lt_succ_of_le ha]
    refine ⟨u.card, z, ?_⟩
    rw [Frame.num, Frame.code, hz]
    exact hG.idxOf_getElem _ _
  have hsurv := Frame.of_isTab (P := P k) hX z
  obtain ⟨y, ⟨hy, hso⟩, -⟩ :=
    Frame.existsUnique_end (Q := P k) hs z (hsurv t ht).1 (hsurv t ht).2 hG
  have hpure {d : Data} (hd : (t.1, d) ∈ rowAt X ((P k).num z)) :
      ∃ (p : PureElement m k S₂) (q : PureElement m (m + 1 - k) (Finset.Icc 1 m \ S)),
        (P k).termValue (P k) z y (t.1, d) = basisElem p ⊗ₜ[ZMod 2] basisElem q ∧
          p.left = (P k).bot z ∧ p.right = (P k).bot y ∧
          p.totalWeight = spreadWt 0 m d.wt ∧ p.gens = spreadGens 0 m d.gens ∧
          q.left = ((P k).top z).compl ∧ q.right = ((P k).top y).compl ∧
            q.totalWeight = spreadWt 0 m d.wt' ∧ q.gens = spreadGens 0 m d.gens' := by
    have h1 := Frame.isPure_of_survives hs (hy ▸ (hsurv _ hd).2)
    obtain ⟨-, p, hp, hp'⟩ := place_ne_zero ((P k).sameOutside_bot (P k) hso) hs.le h1.1
    obtain ⟨-, q, hq, hq1, hq2, hq'⟩ := place_ne_zero (Frame.sameOutside_compl hso) hs.le h1.2
    exact ⟨p, q, by rw [Frame.termValue, if_pos hy, hp, hq], hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2,
      hq1, hq2, hq'⟩
  obtain ⟨p, q, -, hp1, hp2, hp3, hp4, hq1, hq2, hq3, hq4⟩ := hpure (d := t.2) ht
  let φ : Coef m k S₂ S →ₗ[ZMod 2] ZMod 2 := TensorProduct.lift (extend fun a =>
    if a = p then extend fun b => if b = q then 1 else 0 else 0)
  have hφ (s : ℕ × Data) (hs' : s ∈ rowAt X ((P k).num z)) :
      φ ((P k).termValue (P k) z y s) = if s = t then 1 else 0 := by
    by_cases hst : s.1 = t.1
    swap
    · rw [Frame.termValue, if_neg fun e => hst (e.symm.trans hy), map_zero,
        if_neg fun e => hst (congrArg Prod.fst e)]
    obtain ⟨p', q', h1, hp1', hp2', hp3', hp4', hq1', hq2', hq3', hq4'⟩ :=
      hpure (d := s.2) (hst ▸ hs')
    rw [← hst] at h1
    rw [show (s.1, s.2) = s from rfl] at h1
    have hw := hW _ _ hs'
    have hw' := hW _ _ ht
    have hp : p' = p ↔ s.2.wt = t.2.wt ∧ s.2.gens = t.2.gens :=
      ⟨fun e => ⟨eq_of_spreadWt_eq hw.wt hw'.wt (by rw [← hp3', e, hp3]),
        eq_of_spreadGens_eq hw.gens hw'.gens (by rw [← hp4', e, hp4])⟩, fun e =>
        eq_of_totalWeight_eq (hp1'.trans hp1.symm) (hp2'.trans hp2.symm) (by rw [hp3', hp3, e.1])
          (by rw [hp4', hp4, e.2])⟩
    have hq : q' = q ↔ s.2.wt' = t.2.wt' ∧ s.2.gens' = t.2.gens' :=
      ⟨fun e => ⟨eq_of_spreadWt_eq hw.wt' hw'.wt' (by rw [← hq3', e, hq3]),
        eq_of_spreadGens_eq hw.gens' hw'.gens' (by rw [← hq4', e, hq4])⟩, fun e =>
        eq_of_totalWeight_eq (hq1'.trans hq1.symm) (hq2'.trans hq2.symm) (by rw [hq3', hq3, e.1])
          (by rw [hq4', hq4, e.2])⟩
    have hst' : s = t ↔ p' = p ∧ q' = q := by
      rw [hp, hq, Prod.ext_iff, and_iff_right hst]
      obtain ⟨-, ⟨a, b, c, d⟩⟩ := s
      obtain ⟨-, ⟨a', b', c', d'⟩⟩ := t
      simp [and_assoc]
    rw [h1, TensorProduct.lift.tmul, extend_basisElem]
    by_cases e1 : p' = p <;> by_cases e2 : q' = q <;> simp [hst', e1, e2]
  have h0 : (P k).real (P k) X z y = (0 : Coef m k S₂ S) := congrFun (congrFun (h k) z) y
  have hsum (l : List (ℕ × Data)) :
      (l.map fun s => if s = t then (1 : ZMod 2) else 0).sum = l.count t := by
    induction l with
    | nil => rfl
    | cons s l ih => by_cases e : s = t <;> simp [ih, e, add_comm]
  rw [Frame.real, if_pos hso] at h0
  have h1 := (map_list_sum φ _).symm.trans ((congrArg φ h0).trans (map_zero φ))
  rw [List.map_map] at h1
  exact ZMod.natCast_eq_zero_iff_even.1 ((hsum _).symm.trans
    ((congrArg List.sum (List.map_congr_left hφ)).symm.trans h1))

/-- The Maurer–Cartan table of a word consists of surviving terms of full width. -/
theorem isTab_and_hasWidth {upA upB : List Bool} {G : List DDWindow.Gen} {X : Tab}
    (hX : isTab w upA upB G G X = true) (hW : ∀ i, ∀ t ∈ rowAt X i, HasWidth w t.2) :
    isTab w upA upB G G
        (addTab G.length (diffTab w upA upB G G X) (mulTab w upA upB G G X X)) = true ∧
      ∀ i, ∀ t ∈ rowAt (addTab G.length (diffTab w upA upB G G X) (mulTab w upA upB G G X X)) i,
        HasWidth w t.2 := by
  have hX' := hX
  simp only [isTab, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hX'
  have key : ∀ i < G.length, ∀ t ∈ rowAt (addTab G.length (diffTab w upA upB G G X)
      (mulTab w upA upB G G X X)) i, (t.1 < G.length ∧
        survives w upA upB (genNum G i) (genNum G t.1) t.2 = true) ∧ HasWidth w t.2 := by
    intro i hi t ht
    rw [addTab, Frame.rowAt_map_range _ hi, diffTab, mulTab, Frame.rowAt_map_range _ hi,
      Frame.rowAt_map_range _ hi] at ht
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨s, hs, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨r, -, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht
      obtain ⟨hd, hd'⟩ := List.mem_filter.1 hd
      have h := hW i s hs
      refine ⟨⟨(hX'.2 i hi s hs).1, hd'⟩, ?_⟩
      rcases List.mem_append.1 hd with hd | hd
      · split_ifs at hd
        · obtain rfl := List.mem_singleton.1 hd
          exact ⟨h.wt, by simp, h.wt', h.gens'⟩
        · exact absurd hd List.not_mem_nil
      · split_ifs at hd
        · obtain rfl := List.mem_singleton.1 hd
          exact ⟨h.wt, h.gens, h.wt', by simp⟩
        · exact absurd hd List.not_mem_nil
    · obtain ⟨s, hs, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨r, hr, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht
      obtain ⟨hd, hd'⟩ := List.mem_filter.1 hd
      refine ⟨⟨(hX'.2 _ (hX'.2 i hi s hs).1 r hr).1, hd'⟩, ?_⟩
      simp only [mulData] at hd
      split_ifs at hd
      · obtain rfl := List.mem_singleton.1 hd
        constructor <;> simp [addWt, unionGens]
      · exact absurd hd List.not_mem_nil
  refine ⟨?_, fun i t ht => ?_⟩
  · simp only [isTab, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    exact ⟨by simp [addTab], fun i hi t ht => (key i hi t ht).1⟩
  · refine (key i ?_ t ht).2
    by_contra hi
    rw [rowAt, List.getD_eq_default _ _ (by simpa [addTab] using hi)] at ht
    exact List.not_mem_nil ht

/-- An element of a window lies between the idempotents of its states. -/
theorem idempotent_mul_place {o k : ℕ} (x y : IdemState m k) (T : List ℕ) (J : List Bool) :
    idempotent x * (place o w x y T J : SliceAlgebra m k S) * idempotent y = place o w x y T J := by
  rw [place, elemOf]
  rcases h : PureElement.ofData (S := S) x y
    (fun t => spreadWt o w T t - if t ∈ spreadGens o w J then 2 else 0)
      (spreadGens o w J) with _ | p
  · simp [ofOption]
  · obtain ⟨rfl, rfl, -⟩ := PureElement.data_of_ofData h
    have h1 : idempotent p.left * basisElem p = basisElem p :=
      (mulHom_basisElem _ _).trans (by rw [idem_mul, if_pos rfl]; rfl)
    have h2 : basisElem p * idempotent p.right = basisElem p :=
      (mulHom_basisElem _ _).trans (by rw [mul_idem, if_pos rfl]; rfl)
    exact (congrArg (· * idempotent p.right) h1).trans h2

variable {k : ℕ}

open Classical in
/-- The entries of the matrix of a table lie between the idempotents of the generators. -/
theorem idempotent_mul_real {o : ℕ} {G : List DDWindow.Gen} {Z : Type*} (P : Frame m k o w G Z)
    (X : Tab) (x y : Z) :
    (idempotent (P.bot x) ⊗ₜ[ZMod 2] idempotent (complement (P.top x)) * P.real P X x y *
      idempotent (P.bot y) ⊗ₜ[ZMod 2] idempotent (complement (P.top y)) : Coef m k S₂ S) =
        P.real P X x y := by
  rw [Frame.real]
  split_ifs
  swap
  · rw [mul_zero, zero_mul]
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [Frame.termValue]
  split_ifs
  · rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      idempotent_mul_place]
    exact congrArg _ (idempotent_mul_place _ _ _ _)
  · rw [mul_zero, zero_mul]

/-- **The structure equation of a word of crossings.** The test of the proofs for a word of
crossings, in a window that contains the whole line, succeeds if and only if the type `DD`
operations of the word satisfy the official structure equation, for every number of occupied
intervals. -/
theorem isFlat_iff {st : List (Bool × ℕ)} (hst : ∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ m) :
    isFlat m (upAt 0 m S) st = true ↔ ∀ k, (wordDD m k S st).IsDDBimodule := by
  classical
  choose P hb ht _ hP using fun k => wordDD_eq_crossTab (k := k) (S := S) hst
  have h0 : shiftWord 0 st = st := by simp [shiftWord]
  have hs : Frame.Sees 0 m (upwardBelow st S) m S (upBelowAll m st (upAt 0 m S))
      ((upAt 0 m S).map fun b => !b) :=
    ⟨(zero_add m).le, by rw [← upAt_upwardBelow hst, h0], (upAt_compl (zero_add m).le).symm⟩
  have hX := isTab_crossTab (w := m) (upAt 0 m S) st
  obtain ⟨h1, h2⟩ := isTab_and_hasWidth hX (hasWidth_crossTab (upAt 0 m S) st)
  refine (isZero_iff_real_eq_zero (nodup_gensOf st) P hs h1 h2).trans (forall_congr' fun k => ?_)
  rw [Frame.real_add_real le_rfl, ← Frame.map_dTensor_real hs hX,
    ← Frame.real_mul_real (P := P k) (Q := P k) (R := P k) hs (nodup_gensOf st) hX hX, hP,
    Kernel.crossTab_eq]
  constructor
  · intro h
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · have := idempotent_mul_real (S := S) (S₂ := upwardBelow st S) (P k)
        (crossTab m (upAt 0 m S) st) x y
      rw [hb, ht] at this
      exact this
    · exact congrFun (congrFun h x) y
  · intro h
    ext x y
    exact h.2 x y

end Published2.Links.BorderedKnot
