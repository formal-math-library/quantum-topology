/-
Closed webs over any sequence of zeros and twos, from those over increasing ones.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Evaluation
import Canon.Lemmas.FoamCategories.Sl2.WeightedMoves

/-!
# Reordering zeros and twos

An opposite pair of thick rungs exchanges a `2` and a `0` and is, up to a sign, the identity of
the empty ladder.  Conjugating by them carries closed ladders over any sequence of zeros and twos
to closed ladders over the increasing one, with their circles, cups, caps and the faithfulness of
the model.

## Main results

* `FoamCat.Sl2.closedLabels_induction`: induction by exchanging a `2` and a `0`.
* `FoamCat.Sl2.exists_cupCap`: circles, a cup and a cap of every closed ladder.
* `FoamCat.Sl2.mem_foamIdeal_of_killed_closed`: the model is faithful on all closed ladders.
-/

noncomputable section

open PresentedBicategory

namespace FoamCat.Sl2

variable {m : ℕ}

/-- A property that holds for increasing sequences of zeros and twos and passes back along the
exchanges of a `2` on the left of a `0` holds for all sequences of zeros and twos. -/
theorem closedLabels_induction {P : Labels m → Prop}
    (hbase : ∀ ℓ : Labels m, (∀ j, ℓ j = 0 ∨ ℓ j = 2) → Monotone ℓ → P ℓ)
    (hstep : ∀ (ℓ ℓ' : Labels m) (a : Step m), (∀ j, ℓ j = 0 ∨ ℓ j = 2) →
      (∀ j, ℓ' j = 0 ∨ ℓ' j = 2) → ℓ a.source = 0 → ℓ a.target = 2 →
      wordAct Rung.act [.double a.reverse] (some ℓ) = some ℓ' → P ℓ' → P ℓ)
    (ℓ : Labels m) (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) : P ℓ := by
  induction h : ∑ j : Fin m, (m - j) * (ℓ j : ℕ) using Nat.strong_induction_on generalizing ℓ with
  | _ n ih =>
    rcases m with _ | k
    · exact hbase ℓ h02 fun i => i.elim0
    by_cases hmono : Monotone ℓ
    · exact hbase ℓ h02 hmono
    rw [Fin.monotone_iff_le_succ] at hmono
    push Not at hmono
    obtain ⟨i, hi⟩ := hmono
    let a : Step (k + 1) := (1, ⟨i.1, by omega⟩)
    have hl : a.target = i.castSucc := by simp [a, Step.target, Step.left, Fin.ext_iff]
    have hr : a.source = i.succ := by simp [a, Step.source, Step.right, Fin.succ]
    obtain ⟨hs, ht⟩ : ℓ a.source = 0 ∧ ℓ a.target = 2 := by
      rw [hl, hr]
      rcases h02 i.succ with e | e <;> rcases h02 i.castSucc with e' | e' <;>
        rw [e, e'] at hi <;> simp at hi
      exact ⟨e, e'⟩
    have hc : (Rung.double a.reverse).label ≤ (ℓ (Rung.double a.reverse).step.source : ℕ) ∧
        (ℓ (Rung.double a.reverse).step.target : ℕ) + (Rung.double a.reverse).label ≤ 2 := by
      simp [Rung.step, Rung.label, Step.source_reverse, Step.target_reverse, hs, ht]
    obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ', wordAct Rung.act [.double a.reverse] (some ℓ) = some ℓ' :=
      ⟨_, by rw [wordAct_cons, wordAct_nil, Rung.act, dif_pos hc]⟩
    have hne := a.source_ne_target
    have hval : ∀ j, (ℓ' j : ℕ) =
        if j = a.source then 2 else if j = a.target then 0 else (ℓ j : ℕ) := by
      intro j
      rw [wordAct_cons, wordAct_nil, Rung.act, dif_pos hc] at hℓ'
      obtain rfl := Option.some.inj hℓ'
      simp only [Rung.step, Step.source_reverse, Step.target_reverse]
      by_cases h₁ : j = a.source
      · subst h₁
        simp [Rung.label, hs]
      · by_cases h₂ : j = a.target
        · subst h₂
          simp [Rung.label, ht, hne.symm]
        · simp [h₁, h₂]
    refine hstep ℓ ℓ' a h02 (fun j => ?_) hs ht hℓ' (ih _ ?_ ℓ' (fun j => ?_) rfl)
    iterate 1
      have := hval j
      split_ifs at this
      · exact Or.inr (Fin.ext this)
      · exact Or.inl (Fin.ext this)
      · rw [← Fin.ext this.symm]
        exact h02 j
    · rw [← h, ← Finset.sum_erase_add _ _ (Finset.mem_univ a.source),
        ← Finset.sum_erase_add _ (fun j => (k + 1 - j.1) * (ℓ j : ℕ)) (Finset.mem_univ a.source)]
      have hmem : a.target ∈ Finset.univ.erase a.source := by simp [hne.symm]
      rw [← Finset.sum_erase_add _ _ hmem,
        ← Finset.sum_erase_add _ (fun j => (k + 1 - j.1) * (ℓ j : ℕ)) hmem,
        Finset.sum_congr rfl fun j hj => by
          simp only [Finset.mem_erase] at hj
          rw [hval, if_neg hj.2.1, if_neg hj.1]]
      rw [hval, hval, if_neg hne.symm, if_pos rfl, if_pos rfl, hs, ht, hl, hr, Fin.val_castSucc,
        Fin.val_succ]
      have := i.isLt
      simp
      omega
    · have := hval j
      split_ifs at this
      · exact Or.inr (Fin.ext this)
      · exact Or.inl (Fin.ext this)
      · rw [← Fin.ext this.symm]
        exact h02 j

open Colouring

variable {K : Type*} [Field K] {x : Bool → K} {ℓ ℓ' : Labels m} {a : Step m}

/-- A thick rung between two sequences of zeros and twos has the one colouring of its ends. -/
theorem nonempty_thickPath (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) (h02' : ∀ j, ℓ' j = 0 ∨ ℓ' j = 2)
    (h : wordAct Rung.act [.double a] (some ℓ) = some ℓ') :
    rungMove (Rung.double a) (baseColouring ℓ') (baseColouring ℓ) := by
  have h' := h
  rw [wordAct_cons, wordAct_nil, Rung.act] at h'
  split_ifs at h' with hc
  simp only [Rung.step, Rung.label] at hc
  have hs : ℓ a.source = 2 := by
    rcases h02 a.source with e | e <;> simp [e] at hc ⊢
  have ht : ℓ a.target = 0 := by
    rcases h02 a.target with e | e <;> simp [e] at hc ⊢
  have hp : ∀ p, CanMove a p (baseColouring ℓ) := fun p => by
    simp [CanMove, baseColouring, hs, ht]
  have hstep : rungMove (Rung.double a) (move a true (move a false (baseColouring ℓ)))
      (baseColouring ℓ) := ⟨false, hp _, hp _, rfl⟩
  rwa [← eq_baseColouring h02' (hasLabels_of_step ((rungStep_colour_iff _ _ _).2 hstep)
    (hasLabels_baseColouring h02) (by simpa using h))]

/-- The data of an exchange of a `2` and a `0`: the thick pair, its colouring, and two foams that
compose to a sign. -/
theorem exists_thickPair (hx : x false ≠ x true) (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (h02' : ∀ j, ℓ' j = 0 ∨ ℓ' j = 2) (hs : ℓ a.source = 0) (ht : ℓ a.target = 2)
    (hℓ' : wordAct Rung.act [.double a.reverse] (some ℓ) = some ℓ') :
    wordAct Rung.act [.double a] (some ℓ') = some ℓ ∧
    rungMove (Rung.double a) (baseColouring ℓ) (baseColouring ℓ') ∧
    rungMove (Rung.double a.reverse) (baseColouring ℓ') (baseColouring ℓ) ∧
    ∃ (f g : Cell m) (F G : K) (ε : ℤˣ),
      f ∈ foamCells (some ℓ) [] [.double a, .double a.reverse] ∧ f ∈ degreePart 0 ∧
      g ∈ foamCells (some ℓ) [.double a, .double a.reverse] [] ∧ g ∈ degreePart 0 ∧
      pathOp ℤ (genOp x) f (Finsupp.single [baseColouring ℓ] 1) =
        F • Finsupp.single [baseColouring ℓ, baseColouring ℓ', baseColouring ℓ] 1 ∧
      pathOp ℤ (genOp x) g
          (Finsupp.single [baseColouring ℓ, baseColouring ℓ', baseColouring ℓ] 1) =
        G • Finsupp.single [baseColouring ℓ] 1 ∧ F * G = ((ε : ℤ) : K) := by
  have hact : wordAct Rung.act [.double a] (some ℓ') = some ℓ := by
    rw [wordAct_cons, wordAct_nil, Rung.act] at hℓ'
    split_ifs at hℓ' with hc
    obtain rfl := Option.some.inj hℓ'
    rw [wordAct_cons, wordAct_nil, Rung.act, dif_pos]
    · congr 1
      funext j
      refine Fin.ext ?_
      by_cases h₁ : j = a.target
      · subst h₁
        simp [Rung.step, Rung.label, Step.source_reverse, Step.target_reverse,
          a.source_ne_target.symm, hs, ht]
      · by_cases h₂ : j = a.source
        · subst h₂
          simp [Rung.step, Rung.label, Step.source_reverse, Step.target_reverse,
            a.source_ne_target, hs]
        · simp [Rung.step, Step.source_reverse, Step.target_reverse, h₁, h₂]
    · simp [Rung.step, Rung.label, Step.source_reverse, Step.target_reverse,
        a.source_ne_target.symm, hs, ht]
  have hlow := nonempty_thickPath h02' h02 hact
  have hup := nonempty_thickPath h02 h02' hℓ'
  refine ⟨hact, hlow, hup, ?_⟩
  obtain ⟨e, -, f, g, F, G, ε, hf, hfd, hg, hgd, hfg⟩ :=
    exists_weighted_moveEquiv hx (LadderMove.cancelThick (μ := ℓ) a hs ht)
  have hB := hasLabels_baseColouring h02
  obtain ⟨h₁, h₂⟩ := hfg (baseColouring ℓ) (baseColouring ℓ) hB
  let t : ColouredPaths [Rung.double a, .double a.reverse] (baseColouring ℓ) (baseColouring ℓ) :=
    ⟨[baseColouring ℓ, baseColouring ℓ', baseColouring ℓ], isChain_colour_iff.2
      ⟨_, _, _, rfl, hlow, _, _, _, rfl, hup, _, rfl⟩, rfl, rfl⟩
  let t₀ : ColouredPaths ([] : List (Rung m)) (baseColouring ℓ) (baseColouring ℓ) :=
    ⟨[baseColouring ℓ], ⟨_, rfl⟩, rfl, rfl⟩
  have hemp : IsEmpty (Fin (circleCount false)) := Fin.isEmpty
  have he : ∀ z, (e _ _ hB).symm z = t := by
    have : Subsingleton ((Fin (circleCount false) → Bool) ×
        ColouredPaths ([] : List (Rung m)) (baseColouring ℓ) (baseColouring ℓ)) := by
      have : Subsingleton
          (ColouredPaths ([] : List (Rung m)) (baseColouring ℓ) (baseColouring ℓ)) :=
        Between.nilEquiv.subsingleton
      exact ⟨fun p q => Prod.ext (funext hemp.elim) (Subsingleton.elim _ _)⟩
    intro z
    rw [Subsingleton.elim z (e _ _ hB t), Equiv.symm_apply_apply]
  have he₂ : (e _ _ hB t).2 = t₀ :=
    (Between.nilEquiv (step := rungStep)).injective (Subsingleton.elim _ _)
  refine ⟨f, g, F t.1, G t.1, ε, hf, by simpa using hfd, hg, by simpa using hgd, ?_, ?_, ?_⟩
  · rw [h₁ t₀, Fintype.sum_unique, he]
  · rw [(h₂ t).1, he₂]
  · rw [(h₂ t).2]
    simp [cupWeight]

/-- The colourings of a closed ladder between two thick rungs are those of the ladder. -/
theorem exists_conjColourings (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hact : wordAct Rung.act [.double a] (some ℓ') = some ℓ)
    (h02' : ∀ j, ℓ' j = 0 ∨ ℓ' j = 2)
    (hlow : rungMove (Rung.double a) (baseColouring ℓ) (baseColouring ℓ'))
    (hup : rungMove (Rung.double a.reverse) (baseColouring ℓ') (baseColouring ℓ))
    {w : List (Rung m)} (hw : wordAct Rung.act w (some ℓ) = some ℓ) :
    ∃ σ : LadderColourings ℓ' ([.double a.reverse] ++ w ++ [.double a]) ≃ LadderColourings ℓ w,
      ∀ s, s.1 = [baseColouring ℓ'] ++ (σ s).1 ++ [baseColouring ℓ'] := by
  have hback : ∀ t : LadderColourings ℓ w,
      PresentedBicategory.IsChain rungStep
        (([Rung.double a.reverse] ++ w ++ [Rung.double a]).map Rung.colour)
        ([baseColouring ℓ'] ++ t.1 ++ [baseColouring ℓ']) := by
    intro t
    rw [isChain_colour_iff, List.append_assoc]
    refine isChain_append_iff.2 ⟨[baseColouring ℓ'], baseColouring ℓ,
      t.1.tail ++ [baseColouring ℓ'], ?_, ⟨_, _, _, rfl, hup, _, rfl⟩, ?_⟩
    · conv_lhs => rw [← t.cons_tail]
      simp
    · rw [← List.cons_append, t.cons_tail]
      refine isChain_append_iff.2 ⟨t.1.dropLast, baseColouring ℓ, [baseColouring ℓ'], ?_, ?_,
        ⟨_, _, _, rfl, hlow, _, rfl⟩⟩
      · conv_lhs => rw [← t.dropLast_append]
        simp
      · rw [t.dropLast_append]
        exact isChain_colour_iff.1 t.2.1
  let inv : LadderColourings ℓ w →
      LadderColourings ℓ' ([.double a.reverse] ++ w ++ [.double a]) := fun t =>
    ⟨[baseColouring ℓ'] ++ t.1 ++ [baseColouring ℓ'], hback t, by simp,
      by rw [List.getLast?_concat]⟩
  have hinj : Function.Injective inv := fun t t' h => by
    have := congrArg Subtype.val h
    exact Subtype.ext (by simpa [inv] using this)
  have hsurj : Function.Surjective inv := by
    intro s
    obtain ⟨M, N, p, b, d, hs⟩ := exists_split (splitWords [.double a.reverse] w [.double a] s)
    have hN : N = baseColouring ℓ :=
      eq_baseColouring h02 (hasLabels_of_between d (hasLabels_baseColouring h02') hact)
    subst hN
    have hM : M = baseColouring ℓ :=
      eq_baseColouring h02 (hasLabels_of_between b (hasLabels_baseColouring h02) hw)
    subst hM
    refine ⟨b, Subtype.ext ?_⟩
    have hv : s.1 = ((p.append b).append d).1 := congrArg Subtype.val hs
    have hp : p.1 = [baseColouring ℓ', baseColouring ℓ] := pair_of_one p
    have hd : d.1 = [baseColouring ℓ, baseColouring ℓ'] := pair_of_one d
    rw [hv, append_append_val, hp, hd]
    rfl
  refine ⟨(Equiv.ofBijective inv ⟨hinj, hsurj⟩).symm, fun s => ?_⟩
  conv_lhs => rw [← (Equiv.ofBijective inv ⟨hinj, hsurj⟩).apply_symm_apply s]
  rfl
where
  /-- A path of one rung is the pair of its ends. -/
  pair_of_one {l : Fin (m - 1) × Bool × ℕ} {L R : Colouring m}
      (p : Between rungStep [l] L R) : p.1 = [L, R] := by
    obtain ⟨c, d, r, e, -, r', e'⟩ := p.2.1
    have h₁ := p.2.2.1
    have h₂ := p.2.2.2
    rw [e, e'] at h₁ h₂ ⊢
    simp at h₁ h₂
    rw [h₁, h₂]

/-- **Circles, a cup and a cap** of a closed ladder over any sequence of zeros and twos. -/
theorem exists_cupCap (hx : x false ≠ x true) (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    {w : List (Rung m)} (hw : wordAct Rung.act w (some ℓ) = some ℓ) :
    ∃ (n : ℕ) (φ : LadderColourings ℓ w ≃ (Fin n → Bool)),
      IsCube ℓ w φ ∧ HasCupCap x ℓ w φ := by
  refine closedLabels_induction (P := fun ℓ => ∀ w, wordAct Rung.act w (some ℓ) = some ℓ →
    ∃ (n : ℕ) (φ : LadderColourings ℓ w ≃ (Fin n → Bool)), IsCube ℓ w φ ∧ HasCupCap x ℓ w φ)
    (fun ℓ h02 hmono w hw => exists_cube_hasCupCap hx h02 hmono hw) ?_ ℓ h02 w hw
  intro ℓ ℓ' a h02 h02' hs ht hℓ' ih w hw
  obtain ⟨hact, hlow, hup, f, g, F, G, ε, hf, hfd, hg, hgd, hfop, hgop, hFG⟩ :=
    exists_thickPair hx h02 h02' hs ht hℓ'
  obtain ⟨σ, hσ⟩ := exists_conjColourings h02 hact h02' hlow hup hw
  have hw' : wordAct Rung.act ([.double a.reverse] ++ w ++ [.double a]) (some ℓ') = some ℓ' := by
    rw [wordAct_append, wordAct_append, hact, hw, hℓ']
  obtain ⟨n, φ, hφ, cu, cv, U, V, ε₀, hcu, hcud, hcv, hcvd, hU, hV⟩ := ih _ hw'
  refine ⟨n, σ.symm.trans φ, ?_, ?_⟩
  · -- the circles
    intro p q hpq ν hν j hj
    have hq : wordAct Rung.act (q ++ [.double a]) (some ℓ') = some ν := by
      rw [wordAct_append, hact, hν]
    obtain ⟨i, e, he⟩ := hφ ([.double a.reverse] ++ p) (q ++ [.double a])
      (by simp [hpq]) ν hq j hj
    refine ⟨i, e, fun t => ?_⟩
    rw [Equiv.trans_apply, ← he]
    have hlen : p.length < t.1.length := by
      have := t.2.1.length_eq
      simp only [List.length_map, hpq, List.length_append] at this
      omega
    have ht := hσ (σ.symm t)
    rw [Equiv.apply_symm_apply] at ht
    simp only [regionAt, ht, List.length_append, List.length_singleton]
    rw [List.append_assoc, List.singleton_append, Nat.add_comm 1, List.getD_cons_succ,
      List.getD_append _ _ _ _ hlen]
    exact congrArg (fun R : Colouring m => R true j)
      ((List.getD_eq_getElem _ _ hlen).trans (List.getD_eq_getElem _ _ hlen).symm)
  -- the cup and the cap
  set P : List (Rung m) := [.double a, .double a.reverse]
  let u := f * whisk ℤ [.double a] [.double a.reverse] cu * whisk ℤ [] (w ++ P) g * whisk ℤ w [] g
  let v := whisk ℤ w [] f * whisk ℤ [] (w ++ P) f *
    whisk ℤ [.double a] [.double a.reverse] cv * g
  have hwP : wordAct Rung.act (w ++ P) (some ℓ) = some ℓ := by
    rw [wordAct_append, show P = [Rung.double a] ++ [Rung.double a.reverse] from rfl,
      wordAct_append, hℓ', hact, hw]
  have hwP' : wordAct Rung.act w (some ℓ) = some ℓ := hw
  have hc₁ : whisk ℤ [.double a] [.double a.reverse] cu ∈
      foamCells (some ℓ) P (P ++ w ++ P) := by
    rw [← hℓ'] at hcu
    exact Hom₂.whisk_mem_cells_of_eq _ _ rfl (by simp [P]) (by simp [P]) hcu
  have hc₂ : whisk ℤ [.double a] [.double a.reverse] cv ∈
      foamCells (some ℓ) (P ++ w ++ P) P := by
    rw [← hℓ'] at hcv
    exact Hom₂.whisk_mem_cells_of_eq _ _ rfl (by simp [P]) (by simp [P]) hcv
  have hg₁ : whisk ℤ [] (w ++ P) g ∈ foamCells (some ℓ) (P ++ w ++ P) (w ++ P) :=
    Hom₂.whisk_mem_cells_of_eq _ _ hwP (by simp [P]) (by simp) hg
  have hf₁ : whisk ℤ [] (w ++ P) f ∈ foamCells (some ℓ) (w ++ P) (P ++ w ++ P) :=
    Hom₂.whisk_mem_cells_of_eq _ _ hwP (by simp) (by simp [P]) hf
  have hg₂ : whisk ℤ w [] g ∈ foamCells (some ℓ) (w ++ P) w :=
    Hom₂.whisk_mem_cells_of_eq _ _ rfl (by simp [P]) (by simp) hg
  have hf₂ : whisk ℤ w [] f ∈ foamCells (some ℓ) w (w ++ P) :=
    Hom₂.whisk_mem_cells_of_eq _ _ rfl (by simp) (by simp [P]) hf
  -- the action of the four layers
  have act : ∀ t : LadderColourings ℓ w,
      embed K [baseColouring ℓ] [baseColouring ℓ] (Finsupp.single (σ.symm t).1 (1 : K)) =
        Finsupp.single
          ([baseColouring ℓ, baseColouring ℓ'] ++ t.1 ++ [baseColouring ℓ', baseColouring ℓ]) 1 ∧
      pathOp ℤ (genOp x) (whisk ℤ [] (w ++ P) g)
          (Finsupp.single
            ([baseColouring ℓ, baseColouring ℓ'] ++ t.1 ++ [baseColouring ℓ', baseColouring ℓ]) 1) =
        G • Finsupp.single (t.1 ++ [baseColouring ℓ', baseColouring ℓ]) 1 ∧
      pathOp ℤ (genOp x) (whisk ℤ w [] g)
          (Finsupp.single (t.1 ++ [baseColouring ℓ', baseColouring ℓ]) 1) =
        G • Finsupp.single t.1 1 ∧
      pathOp ℤ (genOp x) (whisk ℤ w [] f) (Finsupp.single t.1 1) =
        F • Finsupp.single (t.1 ++ [baseColouring ℓ', baseColouring ℓ]) 1 ∧
      pathOp ℤ (genOp x) (whisk ℤ [] (w ++ P) f)
          (Finsupp.single (t.1 ++ [baseColouring ℓ', baseColouring ℓ]) 1) =
        F • Finsupp.single
          ([baseColouring ℓ, baseColouring ℓ'] ++ t.1 ++ [baseColouring ℓ', baseColouring ℓ])
          1 := by
    intro t
    obtain ⟨A, hA⟩ : ∃ A, t.1 = A ++ [baseColouring ℓ] := ⟨_, t.dropLast_append.symm⟩
    obtain ⟨T, hT⟩ : ∃ T, t.1 = baseColouring ℓ :: T := ⟨_, t.cons_tail.symm⟩
    have hAlen : A.length = w.length := by
      have := t.2.1.length_eq
      simp [hA] at this
      omega
    have hTlen : (T ++ [baseColouring ℓ', baseColouring ℓ]).length = (w ++ P).length := by
      have := t.2.1.length_eq
      simp [hT] at this
      simp [P, this]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := hσ (σ.symm t)
      rw [Equiv.apply_symm_apply] at this
      rw [this, embed_single]
      simp
    · have h := DFunLike.congr_fun (pathOp_whisk_comp_embed (K := K) (genOp x) [] (w ++ P)
        (pre := []) rfl hTlen g)
          (Finsupp.single [baseColouring ℓ, baseColouring ℓ', baseColouring ℓ] 1)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hgop, map_smul, embed_single,
        embed_single] at h
      simpa [hT] using h
    · have h := DFunLike.congr_fun (pathOp_whisk_comp_embed (K := K) (genOp x) w []
        (post := []) hAlen rfl g)
          (Finsupp.single [baseColouring ℓ, baseColouring ℓ', baseColouring ℓ] 1)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hgop, map_smul, embed_single,
        embed_single] at h
      simpa [hA] using h
    · have h := DFunLike.congr_fun (pathOp_whisk_comp_embed (K := K) (genOp x) w []
        (post := []) hAlen rfl f) (Finsupp.single [baseColouring ℓ] 1)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hfop, map_smul, embed_single,
        embed_single] at h
      simpa [hA] using h
    · have h := DFunLike.congr_fun (pathOp_whisk_comp_embed (K := K) (genOp x) [] (w ++ P)
        (pre := []) rfl hTlen f) (Finsupp.single [baseColouring ℓ] 1)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hfop, map_smul, embed_single,
        embed_single] at h
      simpa [hT] using h
  have hwhisk : ∀ (c : Cell m) (s : List (Colouring m)),
      pathOp ℤ (genOp x) (whisk ℤ [.double a] [.double a.reverse] c)
          (embed K [baseColouring ℓ] [baseColouring ℓ] (Finsupp.single s 1)) =
        embed K [baseColouring ℓ] [baseColouring ℓ] (pathOp ℤ (genOp x) c (Finsupp.single s 1)) :=
    fun c s =>
    DFunLike.congr_fun (pathOp_whisk_comp_embed (K := K) (genOp x) [Rung.double a]
      [Rung.double a.reverse] (pre := [baseColouring ℓ]) (post := [baseColouring ℓ]) rfl rfl c) _
  refine ⟨u, v, fun t => F * U (σ.symm t) * G * G, fun t => F * F * V (σ.symm t) * G,
    ε * ε₀, mul_mem_cells (mul_mem_cells (mul_mem_cells hf hc₁) hg₁) hg₂, ?_,
    mul_mem_cells (mul_mem_cells (mul_mem_cells hf₂ hf₁) hc₂) hg, ?_, ?_, fun t => ⟨?_, ?_⟩⟩
  · exact mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart hfd (whisk_mem_homogeneousPart _ _ hcud))
      (whisk_mem_homogeneousPart _ _ hgd)) (whisk_mem_homogeneousPart _ _ hgd)) (by simp)
  · exact mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart (whisk_mem_homogeneousPart _ _ hfd)
        (whisk_mem_homogeneousPart _ _ hfd)) (whisk_mem_homogeneousPart _ _ hcvd)) hgd)
      (by simp)
  · have e : Finsupp.single [baseColouring ℓ, baseColouring ℓ', baseColouring ℓ] (1 : K) =
        embed K [baseColouring ℓ] [baseColouring ℓ] (Finsupp.single [baseColouring ℓ'] 1) := by simp
    simp only [u, pathOp_mul, LinearMap.comp_apply, hfop, map_smul, e, hwhisk, hU, map_sum]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    obtain ⟨s, rfl⟩ : ∃ s, φ s = t := ⟨_, φ.apply_symm_apply t⟩
    obtain ⟨t, rfl⟩ : ∃ t, σ.symm t = s := ⟨_, σ.symm_apply_apply s⟩
    simp only [Equiv.symm_apply_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply, (act t).1, (act t).2.1, (act t).2.2.1, map_smul, smul_smul,
      mul_assoc]
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := act t
    simp only [v, pathOp_mul, LinearMap.comp_apply, h₄, map_smul, h₅]
    rw [← h₁, hwhisk, (hV _).1, map_smul, embed_single, map_smul]
    simp only [List.cons_append, List.nil_append]
    rw [hgop, smul_smul, smul_smul, smul_smul]
  · have h := (hV (σ.symm t)).2
    show F * U (σ.symm t) * G * G * (F * F * V (σ.symm t) * G) = _
    rw [Units.val_mul, Int.cast_mul, Equiv.trans_apply]
    have hε : ((ε : ℤ) : K) * ((ε : ℤ) : K) = 1 := by
      rcases Int.units_eq_one_or ε with e | e <;> simp [e]
    linear_combination (F * G) ^ 3 * h +
      ((ε₀ : ℤ) : K) * cupWeight (circleWeight x) (φ (σ.symm t)) *
        (((F * G) ^ 2 + F * G * ((ε : ℤ) : K) + ((ε : ℤ) : K) ^ 2) * hFG + ((ε : ℤ) : K) * hε)

/-- A foam is a relation when it is one beside a thick pair on the left and the pair is, up to a
sign, the empty ladder. -/
theorem mem_foamIdeal_of_whisk_left {B : Option (Labels m)} {P w w' : List (Rung m)}
    {f g c : Cell m} {ε : ℤˣ} (hw : wordAct Rung.act w' B = B) (hw₀ : wordAct Rung.act w B = B)
    (hf : f ∈ foamCells B [] P) (hg : g ∈ foamCells B P [])
    (hfg : f * g - (ε : ℤ) • 1 ∈ foamIdeal B [] []) (hc : c ∈ foamCells B w w')
    (h : whisk ℤ P [] c ∈ foamIdeal B (P ++ w) (P ++ w')) : c ∈ foamIdeal B w w' := by
  have hf' : whisk ℤ [] w' f ∈ foamCells B w' (P ++ w') :=
    Hom₂.whisk_mem_cells_of_eq _ _ hw (by simp) (by simp) hf
  have hg' : whisk ℤ [] w' g ∈ foamCells B (P ++ w') w' :=
    Hom₂.whisk_mem_cells_of_eq _ _ hw (by simp) (by simp) hg
  have hf₀ : whisk ℤ [] w f ∈ foamCells B w (P ++ w) :=
    Hom₂.whisk_mem_cells_of_eq _ _ hw₀ (by simp) (by simp) hf
  rw [← hw₀] at hf
  have hex := exchange_mem_ideal (R := relations) hc (p := []) (q := P) hf
  simp only [whisk_nil, List.nil_append] at hex
  have h₁ : c * whisk ℤ [] w' f ∈ foamIdeal B w (P ++ w') := by
    have := sub_mem (mul_mem_ideal_of_mem_cells' (R := relations) hf₀ h) hex
    rwa [sub_sub_cancel] at this
  have h₂ : c * whisk ℤ [] w' (f * g) ∈ foamIdeal B w w' := by
    rw [map_mul, ← mul_assoc]
    exact mul_mem_ideal_of_mem_cells h₁ hg'
  have h₃ : c * (whisk ℤ [] w' (f * g) - (ε : ℤ) • 1) ∈ foamIdeal B w w' := by
    refine mul_mem_ideal_of_mem_cells' hc ?_
    rw [← hw] at hfg
    have := whisk_mem_ideal (R := relations) ([] : List (Rung m)) w' hfg
    rwa [map_sub, map_zsmul, map_one] at this
  have h₄ := sub_mem h₂ h₃
  rw [mul_sub, sub_sub_cancel, mul_smul_comm, mul_one] at h₄
  have := Submodule.smul_mem _ ((ε : ℤ)) h₄
  rwa [smul_smul, Int.units_coe_mul_self, one_smul] at this

/-- A foam is a relation when it is one beside a thick pair on the right and the pair is, up to a
sign, the empty ladder. -/
theorem mem_foamIdeal_of_whisk_right {B : Option (Labels m)} {P w w' : List (Rung m)}
    {f g c : Cell m} {ε : ℤˣ} (hf : f ∈ foamCells B [] P) (hg : g ∈ foamCells B P [])
    (hfg : f * g - (ε : ℤ) • 1 ∈ foamIdeal B [] []) (hc : c ∈ foamCells B w w')
    (h : whisk ℤ [] P c ∈ foamIdeal B (w ++ P) (w' ++ P)) : c ∈ foamIdeal B w w' := by
  have hw' : ∀ (v : List (Rung m)) {y z} {k : Cell m}, k ∈ foamCells B y z →
      whisk ℤ v [] k ∈ foamCells B (v ++ y) (v ++ z) := fun v _ _ _ hk => whisk_left_mem_cells v hk
  have hf₀ : whisk ℤ w [] f ∈ foamCells B w (w ++ P) := by simpa using hw' w hf
  have hg₀ : whisk ℤ w' [] g ∈ foamCells B (w' ++ P) w' := by simpa using hw' w' hg
  have hex := exchange_mem_ideal (R := relations) hf (n := c) (p := w) (q := w') hc
  simp only [whisk_nil, List.append_nil] at hex
  have h₁ : c * whisk ℤ w' [] f ∈ foamIdeal B w (w' ++ P) := by
    have := add_mem hex (mul_mem_ideal_of_mem_cells' (R := relations) hf₀ h)
    rwa [sub_add_cancel] at this
  have h₂ : c * whisk ℤ w' [] (f * g) ∈ foamIdeal B w w' := by
    rw [map_mul, ← mul_assoc]
    exact mul_mem_ideal_of_mem_cells h₁ hg₀
  have h₃ : c * (whisk ℤ w' [] (f * g) - (ε : ℤ) • 1) ∈ foamIdeal B w w' := by
    refine mul_mem_ideal_of_mem_cells' hc ?_
    have := whisk_mem_ideal (R := relations) w' ([] : List (Rung m)) hfg
    rw [map_sub, map_zsmul, map_one] at this
    simpa using this
  have h₄ := sub_mem h₂ h₃
  rw [mul_sub, sub_sub_cancel, mul_smul_comm, mul_one] at h₄
  have := Submodule.smul_mem _ ((ε : ℤ)) h₄
  rwa [smul_smul, Int.units_coe_mul_self, one_smul] at this

/-- **The model is faithful on closed ladders** over any sequence of zeros and twos, as soon as
the endomorphisms of the empty ladder are decorations. -/
theorem mem_foamIdeal_of_killed_closed (hx : x false ≠ x true) (hs' : x false + x true = 0)
    (hval : ∀ f : Polynomial ℤ, f.eval₂ (Int.castRingHom K) (x false ^ 2) = 0 → f = 0)
    (hend : ∀ (b : Option (Labels m)), ∀ c ∈ foamCells b [] [], Bottom b c)
    (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {u v : List (Rung m)}
    (hu : wordAct Rung.act u (some ℓ) = some ℓ) (hv : wordAct Rung.act v (some ℓ) = some ℓ)
    {c : Cell m} (hc : c ∈ foamCells (some ℓ) u v)
    (hk : ∀ s, IsPath fits rungMove (some ℓ) u s →
      pathOp ℤ (genOp x) c (Finsupp.single s 1) = 0) :
    c ∈ foamIdeal (some ℓ) u v := by
  refine closedLabels_induction (P := fun ℓ => ∀ (u v : List (Rung m)) (c : Cell m),
    wordAct Rung.act u (some ℓ) = some ℓ → wordAct Rung.act v (some ℓ) = some ℓ →
    c ∈ foamCells (some ℓ) u v → (∀ s, IsPath fits rungMove (some ℓ) u s →
      pathOp ℤ (genOp x) c (Finsupp.single s 1) = 0) → c ∈ foamIdeal (some ℓ) u v)
    (fun ℓ h02 hmono u v c hu hv hc hk => mem_foamIdeal_of_evaluation hx hs' hval h02 hmono
      (hend _) hu hv hc hk) ?_ ℓ h02 u v c hu hv hc hk
  intro ℓ ℓ' a h02 h02' hs ht hℓ' ih u v c hu hv hc hk
  obtain ⟨hact, hlow, hup, f, g, F, G, ε, hf, -, hg, -, hfop, hgop, hFG⟩ :=
    exists_thickPair hx h02 h02' hs ht hℓ'
  have hconj : ∀ {w : List (Rung m)}, wordAct Rung.act w (some ℓ) = some ℓ →
      wordAct Rung.act ([.double a.reverse] ++ w ++ [.double a]) (some ℓ') = some ℓ' :=
    fun hw => by rw [wordAct_append, wordAct_append, hact, hw, hℓ']
  have hmem : whisk ℤ [.double a.reverse] [.double a] c ∈
      foamCells (some ℓ') ([.double a.reverse] ++ u ++ [.double a])
        ([.double a.reverse] ++ v ++ [.double a]) :=
    Hom₂.whisk_mem_cells_of_eq _ _ hact rfl rfl hc
  have hzero : whisk ℤ [.double a.reverse] [.double a] c ∈
      foamIdeal (some ℓ') ([.double a.reverse] ++ u ++ [.double a])
        ([.double a.reverse] ++ v ++ [.double a]) := by
    refine ih _ _ _ (hconj hu) (hconj hv) hmem fun s hsp => ?_
    obtain ⟨pre, t, post, rfl, hpre, hpost, ht', -⟩ := hsp.exists_context fits_step
    rw [hact] at ht'
    have h := DFunLike.congr_fun (pathOp_whisk_comp_embed (K := K) (genOp x)
      [Rung.double a.reverse] [Rung.double a] hpre hpost c) (Finsupp.single t 1)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, embed_single, hk t ht', map_zero] at h
    exact h
  have hfg : f * g - (ε : ℤ) • 1 ∈ foamIdeal (some ℓ) [] [] := by
    have hfg' := mul_mem_cells hf hg
    refine mem_foamIdeal_of_bottom hx hs' hval
      (fun j hj => by rcases h02 j with e | e <;> simp [e] at hj)
      (hend _ _ (sub_mem hfg' (Submodule.smul_mem _ _ (one_mem_cells _ _)))) fun s hsp => ?_
    obtain ⟨⟨R, rfl⟩, R', hR', hok⟩ := hsp
    obtain rfl : R = R' := by simpa using hR'
    obtain rfl : R = baseColouring ℓ :=
      eq_baseColouring h02 (labels_eq_iff.1 (Option.some.inj hok).symm)
    rw [map_sub, LinearMap.sub_apply, map_zsmul, pathOp_one, LinearMap.smul_apply,
      LinearMap.id_apply, pathOp_mul, LinearMap.comp_apply, hfop, map_smul, hgop, smul_smul, hFG,
      ← Int.cast_smul_eq_zsmul K, sub_self]
  set P : List (Rung m) := [.double a, .double a.reverse]
  have hP : wordAct Rung.act P (some ℓ) = some ℓ := by
    rw [show P = [Rung.double a] ++ [Rung.double a.reverse] from rfl, wordAct_append, hℓ', hact]
  refine mem_foamIdeal_of_whisk_left hv hu hf hg hfg hc ?_
  have hc₂ : whisk ℤ P [] c ∈ foamCells (some ℓ) (P ++ u) (P ++ v) := whisk_left_mem_cells P hc
  refine mem_foamIdeal_of_whisk_right hf hg hfg hc₂ ?_
  rw [← hℓ'] at hzero
  have h := whisk_mem_ideal (R := relations) [Rung.double a] [Rung.double a.reverse] hzero
  simp only [P, whisk_whisk, List.append_assoc, List.cons_append, List.nil_append] at h ⊢
  exact h

end FoamCat.Sl2
