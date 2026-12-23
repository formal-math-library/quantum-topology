import Canon.LMO.IotaFormula
import Canon.Lemmas.LMO.GlueGraft
import Canon.Lemmas.LMO.UnionGraft
import Canon.Lemmas.LMO.Trees
import Canon.Lemmas.LMO.ForestRelations
import Canon.Lemmas.LMO.TreeRelations
import Canon.Lemmas.ChordDiagram.Code
import Canon.Lemmas.ChordDiagram.Order

/-!
# The formula for the map of Le, Murakami and Ohtsuki respects the four-term relations

The value of the formula for `ι_n` on a Gauss code is obtained by gluing, along the pairing of
the places that carry the same letter, the disjoint union of the elements `T_m^n` of the circles.
This file reduces the invariance of that value under the choices made in a Gauss code, and the
four-term relations, to two properties of the elements `T_m^n`: their invariance under rotating
the legs, and the relation between `T_{m+1}^n` and `T_m^n` with a grafted fork. Both properties
hold (Le, Murakami and Ohtsuki, Propositions 2.6, 2.7 and 2.8), so the formula respects the
four-term relations: it induces the map `ι_n` on the classes of chord diagrams, `LMO.iota`.

## Main definitions

* `LMO.partnerOn f p`: the other point with the same letter as `p`, on any set of points.
* `LMO.pairGlue R δ f`: gluing all legs along the pairing of equal letters, as a linear map.
* `LMO.codeList R δ n ws`: the value of the formula on a list of words.

## Main results

* `LMO.iota.value_mk`: the value of the formula on a chord diagram is its value on any Gauss code
  of the diagram.
* `LMO.iota.respects_of_forest`: the reduction to the two properties of the elements `T_m^n`.
* `LMO.iota.respects`: the formula vanishes on the four-term relations, for all numbers of
  circles and of chords.
-/

noncomputable section

namespace LMO

open Jacobi

section partnerOn

variable {P P' : Type*}

open Classical in
/-- The other point that carries the same letter as the point `p`, when there is exactly one
such point; otherwise `p` itself. This is `LMO.partner` on any set of points. -/
def partnerOn (f : P → ℕ) (p : P) : P :=
  if h : ∃ q, q ≠ p ∧ f q = f p ∧ ∀ r, r ≠ p → f r = f p → r = q then h.choose else p

/-- A point is the partner of `p` as soon as it is the only other point with the letter of
`p`. -/
theorem partnerOn_eq_of {f : P → ℕ} {p q : P} (hq : q ≠ p) (hf : f q = f p)
    (hu : ∀ r, r ≠ p → f r = f p → r = q) : partnerOn f p = q := by
  have h : ∃ q, q ≠ p ∧ f q = f p ∧ ∀ r, r ≠ p → f r = f p → r = q := ⟨q, hq, hf, hu⟩
  rw [partnerOn, dif_pos h]
  exact hu _ h.choose_spec.1 h.choose_spec.2.1

/-- A point without exactly one other point with its letter is its own partner. -/
theorem partnerOn_eq_self_of {f : P → ℕ} {p : P}
    (h : ¬ ∃ q, q ≠ p ∧ f q = f p ∧ ∀ r, r ≠ p → f r = f p → r = q) : partnerOn f p = p := by
  rw [partnerOn, dif_neg h]

/-- A partner other than the point itself carries the same letter and is the only other point
that does. -/
theorem partnerOn_spec {f : P → ℕ} {p : P} (h : partnerOn f p ≠ p) :
    f (partnerOn f p) = f p ∧ ∀ r, r ≠ p → f r = f p → r = partnerOn f p := by
  by_cases h' : ∃ q, q ≠ p ∧ f q = f p ∧ ∀ r, r ≠ p → f r = f p → r = q
  · rw [partnerOn, dif_pos h']
    exact h'.choose_spec.2
  · exact absurd (partnerOn_eq_self_of h') h

/-- Passing to the other point with the same letter is an involution. -/
theorem partnerOn_partnerOn (f : P → ℕ) (p : P) : partnerOn f (partnerOn f p) = p := by
  by_cases h : partnerOn f p = p
  · rw [h, h]
  · obtain ⟨h1, h2⟩ := partnerOn_spec h
    refine partnerOn_eq_of (Ne.symm h) h1.symm fun r hr hfr => ?_
    by_contra hrp
    exact hr (h2 r hrp (hfr.trans h1))

/-- The pairing of the points with equal letters is carried along a bijection of the points. -/
theorem partnerOn_comp_equiv (e : P ≃ P') (f' : P' → ℕ) (p : P) :
    partnerOn f' (e p) = e (partnerOn (f' ∘ e) p) := by
  by_cases h : partnerOn (f' ∘ e) p = p
  · rw [h]
    refine partnerOn_eq_self_of ?_
    rintro ⟨q, hq, hf, hu⟩
    have h3 : partnerOn (f' ∘ e) p = e.symm q := by
      refine partnerOn_eq_of (fun h' => hq (by rw [← h', e.apply_symm_apply])) (by simpa using hf)
        fun r hr hfr => ?_
      rw [← hu (e r) (fun h' => hr (e.injective h')) hfr, e.symm_apply_apply]
    rw [h] at h3
    exact hq (by rw [h3, e.apply_symm_apply])
  · obtain ⟨h1, h2⟩ := partnerOn_spec h
    refine partnerOn_eq_of (fun h' => h (e.injective h')) h1 fun r hr hfr => ?_
    rw [← h2 (e.symm r) (fun h' => hr (by rw [← h', e.apply_symm_apply])) (by simpa using hfr),
      e.apply_symm_apply]

/-- Renaming the letters, without identifying two letters that occur, does not change the
pairing of the points with equal letters. -/
theorem partnerOn_comp_of_injOn (f : P → ℕ) (g : ℕ → ℕ)
    (hg : ∀ p q, g (f p) = g (f q) → f p = f q) : partnerOn (g ∘ f) = partnerOn f := by
  funext p
  by_cases h : partnerOn f p = p
  · rw [h]
    refine partnerOn_eq_self_of ?_
    rintro ⟨q, hq, hf, hu⟩
    have h3 : partnerOn f p = q :=
      partnerOn_eq_of hq (hg _ _ hf) fun r hr hfr => hu r hr (congrArg g hfr)
    rw [h] at h3
    exact hq h3.symm
  · obtain ⟨h1, h2⟩ := partnerOn_spec h
    exact partnerOn_eq_of h (congrArg g h1) fun r hr hfr => h2 r hr (hg _ _ hfr)

/-- On the points `0, …, N - 1` the pairing of the points with equal letters is
`LMO.partner`. -/
theorem partner_eq_partnerOn {N : ℕ} (f : Fin N → ℕ) : partner f = partnerOn f := by
  funext p
  have hmem : ∀ r, r ∈ (List.finRange N).filter (fun q => q ≠ p ∧ f q = f p) ↔
      r ≠ p ∧ f r = f p := by
    intro r
    rw [List.mem_filter, decide_eq_true_eq]
    exact and_iff_right (List.mem_finRange r)
  rcases hF : (List.finRange N).filter (fun q => q ≠ p ∧ f q = f p) with _ | ⟨q, _ | ⟨q', t⟩⟩
  · have hp : partner f p = p := by unfold partner; rw [hF]
    rw [hp]
    refine (partnerOn_eq_self_of ?_).symm
    rintro ⟨q, hq, hf, -⟩
    have := (hmem q).2 ⟨hq, hf⟩
    rw [hF] at this
    simp at this
  · rw [partner_eq_of_filter f p q hF]
    have hq := (hmem q).1 (by rw [hF]; simp)
    refine (partnerOn_eq_of hq.1 hq.2 fun r hr hfr => ?_).symm
    have := (hmem r).2 ⟨hr, hfr⟩
    rw [hF] at this
    simpa using this
  · have hp : partner f p = p := by unfold partner; rw [hF]
    rw [hp]
    refine (partnerOn_eq_self_of ?_).symm
    rintro ⟨q₀, -, -, hu⟩
    have hnd : ((List.finRange N).filter (fun q => q ≠ p ∧ f q = f p)).Nodup :=
      (List.nodup_finRange N).filter _
    have h1 := (hmem q).1 (by rw [hF]; simp)
    have h2 := (hmem q').1 (by rw [hF]; simp)
    rw [hF, hu q h1.1 h1.2, hu q' h2.1 h2.2] at hnd
    simp at hnd

end partnerOn

variable (R : Type*) [CommRing R]

section pairGlue

variable {P P' : Type*} [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']

open Classical in
/-- Gluing all the legs of uni-trivalent graphs in pairs along an involution `m` of the legs,
every closed circle without vertices counting `δ`: a linear map from the space of diagrams with
legs `P` to the space of diagrams without legs. It is zero when `m` fixes a leg. -/
def glueAll (δ : R) (m : P → P) (hm : ∀ p, m (m p) = p) : Space R P →ₗ[R] Space R Empty :=
  if h : ∀ p, m p ≠ p then
    haveI : IsEmpty {p // m p = p} := ⟨fun p => h p.1 p.2⟩
    (Space.relabelLegs R (Equiv.equivEmpty _)).comp (Space.contract R δ m hm)
  else 0

/-- Gluing all the legs depends only on the involution. -/
theorem glueAll_congr (δ : R) {m m' : P → P} (hm : ∀ p, m (m p) = p) (hm' : ∀ p, m' (m' p) = p)
    (h : m = m') : glueAll R δ m hm = glueAll R δ m' hm' := by
  subst h
  rfl

/-- Gluing all the legs along an involution without fixed points: the contraction, with the
empty set of remaining legs. -/
theorem glueAll_of_forall_ne (δ : R) {m : P → P} (hm : ∀ p, m (m p) = p) (h : ∀ p, m p ≠ p)
    (X : Space R P) :
    haveI : IsEmpty {p // m p = p} := ⟨fun p => h p.1 p.2⟩
    glueAll R δ m hm X = Space.relabelLegs R (Equiv.equivEmpty _) (Space.contract R δ m hm X) := by
  rw [glueAll, dif_pos h]
  rfl

/-- Gluing all the legs along an involution that fixes a leg is zero. -/
theorem glueAll_of_not (δ : R) {m : P → P} (hm : ∀ p, m (m p) = p) (h : ¬ ∀ p, m p ≠ p) :
    glueAll R δ m hm = 0 := by
  rw [glueAll, dif_neg h]

/-- Gluing all the legs along an involution commutes with renaming the legs. -/
theorem glueAll_relabelLegs (δ : R) (e : P ≃ P') {m : P → P} {m' : P' → P'}
    (hm : ∀ p, m (m p) = p) (hm' : ∀ p, m' (m' p) = p) (hcomm : ∀ l, m' (e l) = e (m l))
    (X : Space R P) :
    glueAll R δ m' hm' (Space.relabelLegs R e X) = glueAll R δ m hm X := by
  by_cases h : ∀ p, m p ≠ p
  · have h' : ∀ p', m' p' ≠ p' := by
      intro p' hp'
      apply h (e.symm p')
      apply e.injective
      rw [← hcomm, e.apply_symm_apply, hp']
    rw [glueAll_of_forall_ne R δ hm h, glueAll_of_forall_ne R δ hm' h',
      Space.contract_relabelLegs R δ e hm hm' hcomm, relabelLegs_relabelLegs]
    congr 2
    exact Equiv.ext fun x => (h x.1 x.2).elim
  · have h' : ¬ ∀ p', m' p' ≠ p' := by
      intro h'
      apply h
      intro p hp
      apply h' (e p)
      rw [hcomm, hp]
    rw [glueAll_of_not R δ hm h, glueAll_of_not R δ hm' h']
    rfl

/-- Gluing all the legs in pairs along the pairing of the legs that carry the same letter, every
closed circle without vertices counting `δ`. It is zero unless every leg has exactly one
partner. -/
def pairGlue (δ : R) (f : P → ℕ) : Space R P →ₗ[R] Space R Empty :=
  glueAll R δ (partnerOn f) (partnerOn_partnerOn f)

/-- Gluing along the pairing of equal letters commutes with renaming the legs. -/
theorem pairGlue_relabelLegs (δ : R) (e : P ≃ P') (f' : P' → ℕ) (X : Space R P) :
    pairGlue R δ f' (Space.relabelLegs R e X) = pairGlue R δ (f' ∘ e) X :=
  glueAll_relabelLegs R δ e _ _ (partnerOn_comp_equiv e f') X

/-- Gluing along the pairing of equal letters does not change when the letters are renamed
without identifying two of them. -/
theorem pairGlue_comp_of_injOn (δ : R) (f : P → ℕ) (g : ℕ → ℕ)
    (hg : ∀ p q, g (f p) = g (f q) → f p = f q) : pairGlue R δ (g ∘ f) = pairGlue R δ f :=
  glueAll_congr R δ _ _ (partnerOn_comp_of_injOn f g hg)

end pairGlue

section codeList

variable [Algebra ℚ R]

/-- The value of the formula for `ι_n` on a list of words: the elements `T_m^n` of the words,
side by side, are glued along the pairing of the places that carry the same letter, every closed
circle without vertices counting `δ`. It is zero unless every letter occurs exactly twice. -/
def codeList (δ : R) (n : ℕ) (ws : List (List ℕ)) : Space R Empty :=
  pairGlue R δ (letters ws) (iota.forestCircles R n (ws.map List.length))

omit [Algebra ℚ R] in
/-- Gluing a disjoint union along the pairing of equal letters commutes with renaming the legs
of the second graph. -/
theorem pairGlue_union_relabelLegs (δ : R) {Q B B' : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] (g : Q → ℕ) (Y : Space R Q)
    (e : B ≃ B') (b' : B' → ℕ) (T : Space R B) :
    pairGlue R δ (Sum.elim g b') (Space.union R Y (Space.relabelLegs R e T)) =
      pairGlue R δ (Sum.elim g (b' ∘ e)) (Space.union R Y T) := by
  rw [Space.union_relabelLegs_right, pairGlue_relabelLegs]
  congr 2
  funext z
  rcases z with q | j <;> rfl

/-- The elements `T_m^n` do not depend on how the number of points is written. -/
theorem forest_finCongr (n : ℕ) {m m' : ℕ} (h : m = m') :
    Space.relabelLegs R (finCongr h) (forest R n (Fin m)) = forest R n (Fin m') := by
  subst h
  rw [finCongr_refl]
  exact relabelLegs_refl R _

/-- The elements `T_m^n` side by side do not depend on how the list of numbers of points is
written. -/
theorem iota.forestCircles_cast (n : ℕ) {ms ms' : List ℕ} (h : ms = ms') :
    Space.relabelLegs R (finCongr (congrArg List.sum h)) (iota.forestCircles R n ms) =
      iota.forestCircles R n ms' := by
  subst h
  rw [finCongr_refl]
  exact relabelLegs_refl R _

/-- The places of a list of words in which one word `u` is singled out: up to a bijection of
the places, the letters are those of a fixed family and those of `u`, and the elements `T_m^n`
side by side are the disjoint union of a fixed element and the element `T_m^n` of `u`. The place
`j` of `u` is the place number `j` after the places of the words before `u`. -/
theorem iota.forestCircles_split (n : ℕ) (ws₁ ws₂ : List (List ℕ)) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (g : Q → ℕ) (Y : Space R Q),
      ∀ u : List ℕ, ∃ Θ : Q ⊕ Fin u.length ≃ Fin (((ws₁ ++ u :: ws₂).map List.length).sum),
        (∀ z, letters (ws₁ ++ u :: ws₂) (Θ z) = Sum.elim g u.get z) ∧
        (∀ j, ((Θ (Sum.inr j) : Fin _) : ℕ) = (ws₁.map List.length).sum + j) ∧
        iota.forestCircles R n ((ws₁ ++ u :: ws₂).map List.length) =
          Space.relabelLegs R Θ (Space.union R Y (forest R n (Fin u.length))) := by
  induction ws₁ with
  | nil =>
    refine ⟨Fin ((ws₂.map List.length).sum), inferInstance, inferInstance, letters ws₂,
      iota.forestCircles R n (ws₂.map List.length), fun u => ?_⟩
    refine ⟨(Equiv.sumComm _ _).trans finSumFinEquiv, ?_, ?_, ?_⟩
    · intro z
      change Sum.elim (fun i : Fin u.length => u.get i) (letters ws₂)
        (finSumFinEquiv.symm (finSumFinEquiv ((Equiv.sumComm _ _) z))) = _
      rw [Equiv.symm_apply_apply]
      rcases z with q | j <;> rfl
    · intro j
      change ((finSumFinEquiv (Sum.inl j) : Fin (u.length + _)) : ℕ) = 0 + (j : ℕ)
      rw [finSumFinEquiv_apply_left, zero_add]
      rfl
    · change Space.relabelLegs R finSumFinEquiv (Space.union R (forest R n (Fin u.length))
        (iota.forestCircles R n (ws₂.map List.length))) = _
      rw [← Space.union_comm R (iota.forestCircles R n (ws₂.map List.length))
        (forest R n (Fin u.length)), relabelLegs_relabelLegs]
      rfl
  | cons a ws₁ ih =>
    obtain ⟨Q', _, _, g', Y', h⟩ := ih
    refine ⟨Fin a.length ⊕ Q', inferInstance, inferInstance, Sum.elim a.get g',
      Space.union R (forest R n (Fin a.length)) Y', fun u => ?_⟩
    obtain ⟨Θ', h1, h2, h3⟩ := h u
    refine ⟨(Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) Θ').trans
      finSumFinEquiv), ?_, ?_, ?_⟩
    · intro z
      change Sum.elim (fun i : Fin a.length => a.get i) (letters (ws₁ ++ u :: ws₂))
        (finSumFinEquiv.symm (finSumFinEquiv _)) = _
      rw [Equiv.symm_apply_apply]
      rcases z with (i | q) | j
      · rfl
      · exact h1 (Sum.inl q)
      · exact h1 (Sum.inr j)
    · intro j
      change ((finSumFinEquiv (Sum.inr (Θ' (Sum.inr j))) : Fin _) : ℕ) = _
      rw [finSumFinEquiv_apply_right, Fin.val_natAdd, h2]
      simp [add_assoc]
    · change Space.relabelLegs R finSumFinEquiv (Space.union R (forest R n (Fin a.length))
        (iota.forestCircles R n ((ws₁ ++ u :: ws₂).map List.length))) = _
      rw [h3, Space.union_relabelLegs_right, ← Space.union_assoc, relabelLegs_relabelLegs,
        relabelLegs_relabelLegs]
      rfl

/-- The value of the formula on a list of words in which one word `u` is singled out: a fixed
element is put beside the element `T_m^n` of `u`, and all legs are glued. -/
theorem codeList_split (δ : R) (n : ℕ) (ws₁ ws₂ : List (List ℕ)) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (g : Q → ℕ) (Y : Space R Q),
      ∀ u : List ℕ, codeList R δ n (ws₁ ++ u :: ws₂) =
        pairGlue R δ (Sum.elim g u.get) (Space.union R Y (forest R n (Fin u.length))) := by
  obtain ⟨Q, i1, i2, g, Y, h⟩ := iota.forestCircles_split R n ws₁ ws₂
  refine ⟨Q, i1, i2, g, Y, fun u => ?_⟩
  obtain ⟨Θ, h1, -, h3⟩ := h u
  rw [codeList, h3, pairGlue_relabelLegs]
  congr 2
  funext z
  exact h1 z

/-- The value of the formula does not change when one word is replaced by a word with the same
letters at the places that correspond under a bijection which carries the element `T_m^n` of the
first word to that of the second. -/
theorem codeList_congr_block (δ : R) (n : ℕ) (ws₁ ws₂ : List (List ℕ)) {u u' : List ℕ}
    (e : Fin u.length ≃ Fin u'.length) (he : ∀ i, u'.get (e i) = u.get i)
    (hT : Space.relabelLegs R e (forest R n (Fin u.length)) = forest R n (Fin u'.length)) :
    codeList R δ n (ws₁ ++ u' :: ws₂) = codeList R δ n (ws₁ ++ u :: ws₂) := by
  obtain ⟨Q, _, _, g, Y, h⟩ := codeList_split R δ n ws₁ ws₂
  rw [h u, h u', ← hT, pairGlue_union_relabelLegs]
  congr 2
  funext z
  rcases z with q | j
  · rfl
  · exact he j

omit [Algebra ℚ R] in
/-- The letter at a place of a list of words is the letter at that place of the concatenation
of the words. -/
theorem letters_eq_getElem (ws : List (List ℕ)) (p : Fin ((ws.map List.length).sum)) :
    letters ws p = ws.flatten[(p : ℕ)]'(by rw [List.length_flatten]; exact p.2) := by
  induction ws with
  | nil => exact p.elim0
  | cons u ws ih =>
    obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := u.length) (n := (ws.map List.length).sum)).surjective p
    change Sum.elim (fun i : Fin u.length => u.get i) (letters ws)
      (finSumFinEquiv.symm (finSumFinEquiv z)) = _
    rw [Equiv.symm_apply_apply]
    rcases z with i | q
    · simp [List.getElem_append_left]
    · simp [ih, List.getElem_append_right]

/-- The value of the formula does not change when the letters are renamed without identifying
two letters that occur. -/
theorem codeList_map (δ : R) (n : ℕ) (ws : List (List ℕ)) (g : ℕ → ℕ)
    (hg : ∀ a ∈ ws.flatten, ∀ b ∈ ws.flatten, g a = g b → a = b) :
    codeList R δ n (ws.map (List.map g)) = codeList R δ n ws := by
  have hlen : ws.map List.length = (ws.map (List.map g)).map List.length := by
    rw [List.map_map]
    exact List.map_congr_left fun u _ => (List.length_map g).symm
  have hfl : (ws.map (List.map g)).flatten = ws.flatten.map g := (List.map_flatten ..).symm
  have hmem : ∀ p : Fin ((ws.map List.length).sum), letters ws p ∈ ws.flatten := fun p => by
    rw [letters_eq_getElem]
    exact List.getElem_mem _
  rw [codeList, ← iota.forestCircles_cast R n hlen, pairGlue_relabelLegs]
  have hcomp : letters (ws.map (List.map g)) ∘ ⇑(finCongr (congrArg List.sum hlen)) =
      g ∘ letters ws := by
    funext p
    rw [Function.comp_apply, Function.comp_apply, letters_eq_getElem, letters_eq_getElem]
    simp only [finCongr_apply_coe]
    rw [List.getElem_of_eq hfl, List.getElem_map]
  rw [hcomp, pairGlue_comp_of_injOn R δ (letters ws) g
    (fun p q h => hg _ (hmem p) _ (hmem q) h)]
  rfl

end codeList

section rotate

variable [Algebra ℚ R] (δ : R) (n : ℕ)
  (hrot : ∀ m, Space.relabelLegs R (finRotate m) (forest R n (Fin m)) = forest R n (Fin m))

include hrot

/-- If the elements `T_m^n` are invariant under rotating the legs forwards, they are invariant
under rotating them backwards. -/
theorem forest_finRotate_symm (m : ℕ) :
    Space.relabelLegs R (finRotate m).symm (forest R n (Fin m)) = forest R n (Fin m) := by
  conv_lhs => rw [← hrot m]
  rw [relabelLegs_relabelLegs, Equiv.self_trans_symm]
  exact relabelLegs_refl R _

/-- If the elements `T_m^n` are invariant under rotating the legs, the value of the formula does
not change when the first letter of one word is moved to its end. -/
theorem codeList_rotate_one (ws₁ ws₂ : List (List ℕ)) (u : List ℕ) :
    codeList R δ n (ws₁ ++ u.rotate 1 :: ws₂) = codeList R δ n (ws₁ ++ u :: ws₂) := by
  rcases u with _ | ⟨x, t⟩
  · rfl
  · have hr : (x :: t).rotate 1 = t ++ [x] := by simp [List.rotate_cons_succ]
    rw [hr]
    have hlen : (x :: t).length = (t ++ [x]).length := by simp
    refine codeList_congr_block R δ n ws₁ ws₂ ((finRotate _).symm.trans (finCongr hlen)) ?_ ?_
    · intro i
      obtain ⟨i', rfl⟩ := (finRotate (t.length + 1)).surjective i
      by_cases hi : i' = Fin.last t.length
      · subst hi
        simp
      · have h2 : (i' : ℕ) < t.length := Fin.val_lt_last hi
        have h1 : ((i' + 1 : Fin (t.length + 1)) : ℕ) = i' + 1 := Fin.val_add_one_of_lt h2
        simp [List.get_eq_getElem, h1, List.getElem_append_left h2]
    · rw [← relabelLegs_relabelLegs, forest_finRotate_symm R n hrot, forest_finCongr]

/-- If the elements `T_m^n` are invariant under rotating the legs, the value of the formula does
not change when one word is rotated. -/
theorem codeList_rotate (ws₁ ws₂ : List (List ℕ)) (u : List ℕ) (r : ℕ) :
    codeList R δ n (ws₁ ++ u.rotate r :: ws₂) = codeList R δ n (ws₁ ++ u :: ws₂) := by
  induction r with
  | zero => rw [List.rotate_zero]
  | succ r ih => rw [← List.rotate_rotate, codeList_rotate_one R δ n hrot, ih]

end rotate

section fourTerm

/-- The letters of a word with a letter `b` put in at the place `p`: the new letter stands at
the place `p`, and the old letters follow in their order at the other places. -/
theorem get_insertIdx_graftEquiv (u : List ℕ) (p : Fin (u.length + 1)) (b : ℕ)
    (hl : u.length + 1 = (u.insertIdx p b).length) (z : Fin u.length ⊕ Unit) :
    (u.insertIdx p b).get (finCongr hl (graftEquiv p z)) = Sum.elim u.get (fun _ => b) z := by
  rcases z with i | _
  · rw [graftEquiv_inl, List.get_eq_getElem, List.getElem_insertIdx]
    by_cases h : i.castSucc < p
    · rw [Fin.succAbove_of_castSucc_lt p i h]
      have h' : (i : ℕ) < p := h
      simp [h']
    · rw [Fin.succAbove_of_le_castSucc p i (not_lt.mp h)]
      have h' : (p : ℕ) ≤ i := not_lt.mp h
      have h1 : ¬ ((i : ℕ) + 1 < p) := by omega
      have h2 : (i : ℕ) + 1 ≠ p := by omega
      simp [h1, h2]
  · rw [graftEquiv_inr, List.get_eq_getElem]
    simp

/-- Putting the letter `b` in just after the place `j` instead of just before it exchanges the
letters at the places `j` and `j + 1`. -/
theorem get_insertIdx_succ (u : List ℕ) (j : Fin u.length) (b : ℕ)
    (hm : u.length + 1 = (u.insertIdx j b).length)
    (hp : u.length + 1 = (u.insertIdx (j + 1) b).length) (q : Fin (u.length + 1)) :
    (u.insertIdx (j + 1) b).get (finCongr hp q) =
      (u.insertIdx j b).get (finCongr hm (Equiv.swap j.castSucc j.succ q)) := by
  have hj := j.2
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_insertIdx, List.getElem_insertIdx]
  by_cases h1 : q = j.castSucc
  · subst h1
    rw [Equiv.swap_apply_left]
    simp
  by_cases h2 : q = j.succ
  · subst h2
    rw [Equiv.swap_apply_right]
    simp
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have h1' : (q : ℕ) ≠ j := fun h => h1 (Fin.ext h)
    have h2' : (q : ℕ) ≠ j + 1 := fun h => h2 (Fin.ext h)
    by_cases h3 : (q : ℕ) < j
    · have h4 : (q : ℕ) < j + 1 := by omega
      simp [h3, h4]
    · have h4 : ¬ (q : ℕ) < j + 1 := by omega
      simp [h3, h4, h1', h2']

/-- The places of the words before a word `u₁` come before the places of the later words. -/
theorem sum_take_add_lt : ∀ {W : List (List ℕ)} {c₁ c₂ : ℕ} {u₁ : List ℕ},
    W[c₁]? = some u₁ → c₁ < c₂ → ∀ i, i < u₁.length →
      ((W.take c₁).map List.length).sum + i < ((W.take c₂).map List.length).sum
  | [], c₁, c₂, u₁, h₁, _, i, _ => by simp at h₁
  | v :: W, 0, c₂ + 1, u₁, h₁, _, i, hi => by
    have hv : v = u₁ := by simpa using h₁
    subst hv
    simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.take_succ_cons,
      List.map_cons, List.sum_cons]
    omega
  | v :: W, c₁ + 1, c₂ + 1, u₁, h₁, hc, i, hi => by
    have h₁' : W[c₁]? = some u₁ := by simpa using h₁
    have := sum_take_add_lt h₁' (Nat.lt_of_succ_lt_succ hc) i hi
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
    omega

variable [Algebra ℚ R] (δ : R) (n : ℕ)
  (hstu : ∀ (m : ℕ) (j : Fin m), forest R n (Fin (m + 1)) -
    Space.relabelLegs R (Equiv.swap j.castSucc j.succ) (forest R n (Fin (m + 1))) =
      Space.relabelLegs R (graftEquiv j.castSucc) (Space.graft R j (forest R n (Fin m))))

include hstu

/-- The difference of the values of the formula on two lists of words that differ by moving a
letter `b` across the place `j` of the word `u`: all legs of the elements `T_m^n` of the list
without this letter `b`, with a fork grafted at the leg of the place `j`, are glued, the new leg
carrying the letter `b`. -/
theorem codeList_insertIdx_sub (ws₁ ws₂ : List (List ℕ)) (u : List ℕ) (j : Fin u.length)
    (b : ℕ) :
    ∃ x : Fin (((ws₁ ++ u :: ws₂).map List.length).sum),
      (x : ℕ) = (ws₁.map List.length).sum + j ∧ letters (ws₁ ++ u :: ws₂) x = u.get j ∧
      codeList R δ n (ws₁ ++ u.insertIdx j b :: ws₂) -
          codeList R δ n (ws₁ ++ u.insertIdx (j + 1) b :: ws₂) =
        pairGlue R δ (Sum.elim (letters (ws₁ ++ u :: ws₂)) (fun _ : Unit => b))
          (Space.graft R x (iota.forestCircles R n ((ws₁ ++ u :: ws₂).map List.length))) := by
  obtain ⟨Q, _, _, g, Y, h⟩ := iota.forestCircles_split R n ws₁ ws₂
  obtain ⟨Θ, h1, h2, h3⟩ := h u
  obtain ⟨Θm, h1m, -, h3m⟩ := h (u.insertIdx j b)
  obtain ⟨Θp, h1p, -, h3p⟩ := h (u.insertIdx (j + 1) b)
  refine ⟨Θ (Sum.inr j), h2 j, h1 (Sum.inr j), ?_⟩
  have hlm : u.length + 1 = (u.insertIdx j b).length :=
    (List.length_insertIdx_of_le_length j.2.le b).symm
  have hlp : u.length + 1 = (u.insertIdx (j + 1) b).length :=
    (List.length_insertIdx_of_le_length j.2 b).symm
  have cm : codeList R δ n (ws₁ ++ u.insertIdx j b :: ws₂) =
      pairGlue R δ (Sum.elim g ((u.insertIdx j b).get ∘ finCongr hlm))
        (Space.union R Y (forest R n (Fin (u.length + 1)))) := by
    have hf : letters (ws₁ ++ u.insertIdx j b :: ws₂) ∘ Θm =
        Sum.elim g (u.insertIdx j b).get := funext h1m
    rw [codeList, h3m, pairGlue_relabelLegs, hf, ← forest_finCongr R n hlm,
      pairGlue_union_relabelLegs]
  have cp : codeList R δ n (ws₁ ++ u.insertIdx (j + 1) b :: ws₂) =
      pairGlue R δ (Sum.elim g ((u.insertIdx j b).get ∘ finCongr hlm))
        (Space.union R Y (Space.relabelLegs R (Equiv.swap j.castSucc j.succ)
          (forest R n (Fin (u.length + 1))))) := by
    have hf : letters (ws₁ ++ u.insertIdx (j + 1) b :: ws₂) ∘ Θp =
        Sum.elim g (u.insertIdx (j + 1) b).get := funext h1p
    have hsw : (u.insertIdx (j + 1) b).get ∘ finCongr hlp =
        ((u.insertIdx j b).get ∘ finCongr hlm) ∘ Equiv.swap j.castSucc j.succ :=
      funext fun q => get_insertIdx_succ u j b hlm hlp q
    rw [codeList, h3p, pairGlue_relabelLegs, hf, ← forest_finCongr R n hlp,
      pairGlue_union_relabelLegs, hsw, ← pairGlue_union_relabelLegs]
  have hins : ((u.insertIdx j b).get ∘ finCongr hlm) ∘ graftEquiv j.castSucc =
      Sum.elim u.get (fun _ => b) :=
    funext fun z => get_insertIdx_graftEquiv u j.castSucc b hlm z
  have hY : Space.union R Y (forest R n (Fin u.length)) = Space.relabelLegs R Θ.symm
      (iota.forestCircles R n ((ws₁ ++ u :: ws₂).map List.length)) := by
    rw [h3, relabelLegs_relabelLegs, Equiv.self_trans_symm]
    exact (relabelLegs_refl R _).symm
  have hg := Space.graft_relabelLegs R (Θ (Sum.inr j)) Θ.symm
    (iota.forestCircles R n ((ws₁ ++ u :: ws₂).map List.length))
  rw [Equiv.symm_apply_apply] at hg
  rw [cm, cp, ← map_sub, ← map_sub, hstu, pairGlue_union_relabelLegs, hins, Space.union_graft,
    pairGlue_relabelLegs, hY, hg, pairGlue_relabelLegs]
  congr 2
  funext z
  rcases z with p | _
  · change Sum.elim g (Sum.elim u.get fun _ => b)
      (Equiv.sumAssoc _ _ _ (Sum.inl (Θ.symm p))) = letters _ p
    have hp := h1 (Θ.symm p)
    rw [Θ.apply_symm_apply] at hp
    rw [hp]
    rcases Θ.symm p with q | i <;> rfl
  · rfl

/-- The same difference, for a list of words of which the word at the place `c` is `u`. -/
theorem codeList_set_insertIdx_sub (W : List (List ℕ)) {c : ℕ} {u : List ℕ}
    (hW : W[c]? = some u) (j : Fin u.length) (b : ℕ) :
    ∃ x : Fin ((W.map List.length).sum),
      (x : ℕ) = ((W.take c).map List.length).sum + j ∧ letters W x = u.get j ∧
      codeList R δ n (W.set c (u.insertIdx j b)) -
          codeList R δ n (W.set c (u.insertIdx (j + 1) b)) =
        pairGlue R δ (Sum.elim (letters W) (fun _ : Unit => b))
          (Space.graft R x (iota.forestCircles R n (W.map List.length))) := by
  obtain ⟨hc, hu⟩ := List.getElem?_eq_some_iff.mp hW
  obtain ⟨ws₁, ws₂, rfl, rfl⟩ : ∃ ws₁ ws₂, W = ws₁ ++ u :: ws₂ ∧ c = ws₁.length :=
    ⟨W.take c, W.drop (c + 1), by rw [← hu]; simp, by simp [hc.le]⟩
  have hset : ∀ v : List ℕ, (ws₁ ++ u :: ws₂).set ws₁.length v = ws₁ ++ v :: ws₂ := by
    intro v
    simp
  rw [hset, hset, List.take_left']
  · exact codeList_insertIdx_sub R δ n hstu ws₁ ws₂ u j b
  · rfl

/-- The four-term relation for the values of the formula on lists of words: if the places `j₁`
of the word at the place `c₁` and `j₂` of the word at the place `c₂` carry the same letter and
are different, then the differences of the values for a letter `b` put in just before and just
after these two places add up to zero. -/
theorem codeList_fourTerm (W : List (List ℕ)) (b : ℕ) {c₁ c₂ : ℕ} {u₁ u₂ : List ℕ}
    (h₁ : W[c₁]? = some u₁) (h₂ : W[c₂]? = some u₂) (j₁ : Fin u₁.length) (j₂ : Fin u₂.length)
    (ha : u₁.get j₁ = u₂.get j₂) (hne : (c₁, (j₁ : ℕ)) ≠ (c₂, (j₂ : ℕ))) :
    codeList R δ n (W.set c₁ (u₁.insertIdx j₁ b)) -
        codeList R δ n (W.set c₁ (u₁.insertIdx (j₁ + 1) b)) +
      (codeList R δ n (W.set c₂ (u₂.insertIdx j₂ b)) -
        codeList R δ n (W.set c₂ (u₂.insertIdx (j₂ + 1) b))) = 0 := by
  obtain ⟨x₁, hx₁, hl₁, e₁⟩ := codeList_set_insertIdx_sub R δ n hstu W h₁ j₁ b
  obtain ⟨x₂, hx₂, hl₂, e₂⟩ := codeList_set_insertIdx_sub R δ n hstu W h₂ j₂ b
  have hx : x₁ ≠ x₂ := by
    intro hxx
    have hv : ((W.take c₁).map List.length).sum + (j₁ : ℕ) =
        ((W.take c₂).map List.length).sum + (j₂ : ℕ) := by rw [← hx₁, ← hx₂, hxx]
    rcases Nat.lt_trichotomy c₁ c₂ with hc | hc | hc
    · have := sum_take_add_lt h₁ hc j₁ j₁.2
      omega
    · subst hc
      exact hne (by rw [Nat.add_left_cancel hv])
    · have := sum_take_add_lt h₂ hc j₂ j₂.2
      omega
  rw [e₁, e₂]
  by_cases h : ∀ p, partnerOn (Sum.elim (letters W) (fun _ : Unit => b)) p ≠ p
  · have hp : partnerOn (Sum.elim (letters W) (fun _ : Unit => b)) (Sum.inl x₁) = Sum.inl x₂ :=
      ((partnerOn_spec (h (Sum.inl x₁))).2 (Sum.inl x₂) (fun h' => hx (Sum.inl_injective h').symm)
        (by change letters W x₂ = letters W x₁; rw [hl₁, hl₂, ha])).symm
    rw [pairGlue, glueAll_of_forall_ne R δ _ h, glueAll_of_forall_ne R δ _ h, ← map_add,
      Space.contract_graft_add R δ _ _ hx hp, map_zero]
  · rw [pairGlue, glueAll_of_not R δ _ h]
    simp

end fourTerm

section value

open ChordDiagram

variable [Algebra ℚ R] (δ : R) (n : ℕ)

/-- The value of the formula on a code is its value on the list of the words of the code. -/
theorem iota.code_eq_codeList {k : ℕ} (w : Fin k → List ℕ) :
    iota.code R δ n w = codeList R δ n (List.ofFn w) := by
  rw [codeList, pairGlue, ← glueAll_congr R _ (partner_partner _) (partnerOn_partnerOn _)
    (partner_eq_partnerOn (letters (List.ofFn w)))]
  unfold iota.code glueAll
  split_ifs with h
  · rfl
  · rfl

omit [Algebra ℚ R] in
/-- Changing one word of a family changes one entry of the list of its words. -/
theorem ofFn_update {k : ℕ} (w : Fin k → List ℕ) (c : Fin k) (v : List ℕ) :
    List.ofFn (Function.update w c v) = (List.ofFn w).set c v := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_ofFn, List.getElem_set]
    by_cases hc : (c : ℕ) = i
    · rw [if_pos hc]
      have : (⟨i, by simpa using h1⟩ : Fin k) = c := Fin.ext hc.symm
      rw [this, Function.update_self]
    · rw [if_neg hc, List.getElem_ofFn, Function.update_of_ne]
      exact fun h => hc (by rw [← h])

variable
  (hrot : ∀ m, Space.relabelLegs R (finRotate m) (forest R n (Fin m)) = forest R n (Fin m))

include hrot

/-- If the elements `T_m^n` are invariant under rotating the legs, the value of the formula does
not change when the word at one place of a list is rotated. -/
theorem codeList_set_rotate (W : List (List ℕ)) {c : ℕ} {u : List ℕ} (hW : W[c]? = some u)
    (r : ℕ) : codeList R δ n (W.set c (u.rotate r)) = codeList R δ n W := by
  obtain ⟨hc, hu⟩ := List.getElem?_eq_some_iff.mp hW
  obtain ⟨ws₁, ws₂, rfl, rfl⟩ : ∃ ws₁ ws₂, W = ws₁ ++ u :: ws₂ ∧ c = ws₁.length :=
    ⟨W.take c, W.drop (c + 1), by rw [← hu]; simp, by simp [hc.le]⟩
  have hset : (ws₁ ++ u :: ws₂).set ws₁.length (u.rotate r) = ws₁ ++ u.rotate r :: ws₂ := by
    simp
  rw [hset]
  exact codeList_rotate R δ n hrot ws₁ ws₂ u r

/-- If the elements `T_m^n` are invariant under rotating the legs, the value of the formula does
not change when every word of a family is rotated. -/
theorem codeList_ofFn_rotate {k : ℕ} (w : Fin k → List ℕ) (r : Fin k → ℕ) :
    codeList R δ n (List.ofFn fun c => (w c).rotate (r c)) = codeList R δ n (List.ofFn w) := by
  have key : ∀ S : Finset (Fin k),
      codeList R δ n (List.ofFn fun c => if c ∈ S then (w c).rotate (r c) else w c) =
        codeList R δ n (List.ofFn w) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert c S hc ih =>
      have hupd : (fun c' => if c' ∈ insert c S then (w c').rotate (r c') else w c') =
          Function.update (fun c' => if c' ∈ S then (w c').rotate (r c') else w c') c
            ((w c).rotate (r c)) := by
        funext c'
        by_cases h : c' = c
        · subst h
          simp
        · rw [Function.update_of_ne h]
          simp [Finset.mem_insert, h]
      have hW : (List.ofFn fun c' => if c' ∈ S then (w c').rotate (r c') else w c')[(c : ℕ)]? =
          some (w c) := by
        rw [List.getElem?_ofFn, dif_pos c.2]
        simp [hc]
      rw [hupd, ofFn_update, codeList_set_rotate R δ n hrot _ hW, ih]
  simpa using key Finset.univ

/-- If the elements `T_m^n` are invariant under rotating the legs, the formula takes the same
value on all codes of a chord diagram. -/
theorem codeList_of_mem_codes {k : ℕ} (w : Fin k → List ℕ) {S : Fin k → List ℕ}
    (hS : S ∈ codes w) : codeList R δ n (List.ofFn S) = codeList R δ n (List.ofFn w) := by
  obtain ⟨v, hv, rfl⟩ := mem_codes.mp hS
  choose r hr using hv
  have hv' : v = fun c => (w c).rotate (r c) := funext fun c => (hr c).symm
  have hst : List.ofFn (standardize v) =
      (List.ofFn v).map (List.map fun a => (List.ofFn v).flatten.idxOf a) := by
    rw [List.map_ofFn]
    rfl
  rw [hst, codeList_map R δ n _ _ fun a ha b _ h => (List.idxOf_inj ha).1 h, hv']
  exact codeList_ofFn_rotate R δ n hrot w r

/-- If the elements `T_m^n` are invariant under rotating the legs, the value of the formula on a
chord diagram is its value on any code of the diagram. -/
theorem iota.value_mk {k : ℕ} (w : Fin k → List ℕ) (h : IsCode w) :
    iota.value R δ n (OnCircles.mk w h) = iota.code R δ n w := by
  have hall : ∀ S ∈ (OnCircles.mk w h).1, iota.code R δ n S = iota.code R δ n w := by
    intro S hS
    rw [iota.code_eq_codeList, iota.code_eq_codeList]
    exact codeList_of_mem_codes R δ n hrot w hS
  have hcard : ((OnCircles.mk w h).1.card : ℚ) ≠ 0 := by
    have : (OnCircles.mk w h).1.Nonempty := ⟨_, standardize_mem_codes w⟩
    exact_mod_cast this.card_pos.ne'
  rw [iota.value, Finset.sum_congr rfl hall, Finset.sum_const, ← Nat.cast_smul_eq_nsmul R,
    smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul, one_div, inv_mul_cancel₀ hcard,
    map_one, one_smul]

omit hrot in
/-- The formula for `ι_n` on one chord diagram. -/
theorem iota.free_single {k : ℕ} (D : OnCircles k) :
    iota.free R δ n k (Finsupp.single D 1) = iota.value R δ n D := by
  unfold iota.free
  rw [Finsupp.lift_apply, Finsupp.sum_single_index (by rw [zero_smul]), one_smul]

/-- If the elements `T_m^n` are invariant under rotating the legs, and the difference between
`T_{m+1}^n` and the same element with two neighbouring legs exchanged is `T_m^n` with a fork
grafted at a leg, then the formula for `ι_n` vanishes on the four-term relations, for chord
diagrams on any number of circles and with any number of chords. -/
theorem iota.respects_of_forest
    (hstu : ∀ (m : ℕ) (j : Fin m), forest R n (Fin (m + 1)) -
      Space.relabelLegs R (Equiv.swap j.castSucc j.succ) (forest R n (Fin (m + 1))) =
        Space.relabelLegs R (graftEquiv j.castSucc) (Space.graft R j (forest R n (Fin m))))
    (k : ℕ) : ChordDiagram.fourTerm R k ≤ LinearMap.ker (iota.free R δ n k) := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  simp only [map_sub, map_add, iota.free_single]
  obtain ⟨hi₁, hg₁⟩ := List.getElem?_eq_some_iff.mp ha₁
  obtain ⟨hi₂, hg₂⟩ := List.getElem?_eq_some_iff.mp ha₂
  rw [iota.value_mk R δ n hrot, iota.value_mk R δ n hrot, iota.value_mk R δ n hrot,
    iota.value_mk R δ n hrot, iota.code_eq_codeList, iota.code_eq_codeList,
    iota.code_eq_codeList, iota.code_eq_codeList]
  unfold insertAfter insertAt
  rw [ofFn_update, ofFn_update, ofFn_update, ofFn_update]
  have hW₁ : (List.ofFn w)[(c₁ : ℕ)]? = some (w c₁) := by
    rw [List.getElem?_ofFn, dif_pos c₁.2]
  have hW₂ : (List.ofFn w)[(c₂ : ℕ)]? = some (w c₂) := by
    rw [List.getElem?_ofFn, dif_pos c₂.2]
  have key := codeList_fourTerm R δ n hstu (List.ofFn w) b hW₁ hW₂ ⟨i₁, hi₁⟩
    ⟨i₂, hi₂⟩ (by rw [List.get_eq_getElem, List.get_eq_getElem, hg₁, hg₂]) (by
      intro h
      apply hne
      have h' := Prod.mk.inj h
      exact Prod.ext (Fin.ext h'.1) h'.2)
  rw [add_sub_assoc]
  exact key

end value

section respects

open ChordDiagram

variable [Algebra ℚ R] (δ : R) (n : ℕ)

/-- The formula for `ι_n` vanishes on the four-term relations, for chord diagrams on any number
of circles and with any number of chords, whatever the value `δ` of a circle without vertices:
the elements `T_m^n` are invariant under rotating the legs, and exchanging two neighbouring legs
changes them by a grafted fork (Le, Murakami and Ohtsuki, Propositions 2.6, 2.7 and 2.8). -/
theorem iota.respects (k : ℕ) :
    ChordDiagram.fourTerm R k ≤ LinearMap.ker (iota.free R δ n k) :=
  iota.respects_of_forest R δ n (forest_rotate R (relabelLegs_finRotate_tree R) n)
    (forest_sub_swap R (relabelLegs_finRotate_tree R) (tree_sub_swap R) n) k

/-- The value of the formula for `ι_n` on a chord diagram is its value on any Gauss code of the
diagram: the elements `T_m^n` of the circles, glued along the chords. -/
theorem iota.value_mk_code {k : ℕ} (w : Fin k → List ℕ) (h : IsCode w) :
    iota.value R δ n (OnCircles.mk w h) = iota.code R δ n w :=
  iota.value_mk R δ n (forest_rotate R (relabelLegs_finRotate_tree R) n) w h

end respects

end LMO

end
