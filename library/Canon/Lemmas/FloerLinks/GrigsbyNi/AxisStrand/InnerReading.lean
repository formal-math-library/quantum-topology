/-
Reading a word with a further innermost strand, and a strand passing inwards.
-/
import Canon.Lemmas.Braid.ConfLoop.Jump
import Canon.Lemmas.Braid.LiftLetter
import Canon.Lemmas.FloerLinks.GrigsbyNi.AxisStrand.Word

/-!
# A further strand inside, or passing inwards

A loop that reads a word reads its lift to one more strand when a further strand stays inside all
others.  A strand that moves inwards past resting strands, under the first `n` of them and over
the others, reads `FloerLinks.GrigsbyNi.inwardWord`.

## Main definitions and results

* `FloerLinks.GrigsbyNi.innerSlots`, `outerSlots`: the slots with the further strand innermost
  or outermost.
* `FloerLinks.GrigsbyNi.readsOn_liftLetter`, `readsOn_inward`.
-/

open Braid

namespace FloerLinks.GrigsbyNi

variable {A : Type*} {N : ℕ}

/-- The slots with a further strand innermost. -/
def innerSlots (e : A ≃ Fin N) : Option A ≃ Fin (N + 1) :=
  (Equiv.optionCongr e).trans finSuccEquivLast.symm

/-- The slots with a further strand outermost. -/
def outerSlots (e : A ≃ Fin N) : Option A ≃ Fin (N + 1) :=
  (Equiv.optionCongr e).trans (finSuccEquiv N).symm

/-- The further strand is in the last slot. -/
theorem innerSlots_none (e : A ≃ Fin N) : innerSlots e none = Fin.last N := by
  simp [innerSlots]

/-- The old strands keep their slots. -/
theorem innerSlots_some (e : A ≃ Fin N) (a : A) : innerSlots e (some a) = (e a).castSucc := by
  simp [innerSlots]

/-- A lifted letter exchanges the same slots. -/
theorem innerSlots_trans_slotSwap (e : A ≃ Fin N) (l : Fin (N - 1) × Bool) :
    (innerSlots e).trans (slotSwap (liftLetter l).1) = innerSlots (e.trans (slotSwap l.1)) := by
  refine Equiv.ext fun o => Fin.ext ?_
  rw [slotSwap_trans_val]
  rcases o with - | a
  · have := l.1.isLt
    simp only [innerSlots_none, Fin.val_last, liftLetter]
    rw [if_neg (by omega), if_neg (by omega)]
  · simp only [innerSlots_some, Fin.val_castSucc, slotSwap_trans_val, liftLetter]

/-- After a lifted word the further strand is still innermost. -/
theorem slotsAfter_map_liftLetter :
    ∀ (w : List (Fin (N - 1) × Bool)) (e : A ≃ Fin N),
      slotsAfter (w.map liftLetter) (innerSlots e) = innerSlots (slotsAfter w e)
  | [], _ => rfl
  | l :: w, e => by
    rw [List.map_cons, slotsAfter, innerSlots_trans_slotSwap, slotsAfter_map_liftLetter w]
    rfl

/-- Idle strands with one strand inside are idle. -/
theorem idleOn_innerSlots {R : Option A → ℝ → ℝ} {e : A ≃ Fin N} {α β : ℝ}
    (h : IdleOn (fun a => R (some a)) e α β)
    (hin : ∀ θ ∈ Set.Icc α β, ∀ a, R none θ < R (some a) θ) : IdleOn R (innerSlots e) α β := by
  intro θ hθ a b hab
  rcases a with - | a <;> rcases b with - | b <;>
    simp only [innerSlots_none, innerSlots_some] at hab
  · exact absurd hab (lt_irrefl _)
  · exact absurd hab (Fin.le_last _).not_gt
  · exact hin θ hθ a
  · exact h θ hθ a b (Fin.castSucc_lt_castSucc_iff.1 hab)

/-- **A loop with a further innermost strand reads the lifted word.** -/
theorem readsOn_liftLetter {R Z : Option A → ℝ → ℝ} :
    ∀ {w : List (Fin (N - 1) × Bool)} {e : A ≃ Fin N} {α β : ℝ},
      ReadsOn (fun a => R (some a)) (fun a => Z (some a)) w e α β →
      (∀ θ ∈ Set.Icc α β, ∀ a, R none θ < R (some a) θ) →
      ReadsOn R Z (w.map liftLetter) (innerSlots e) α β
  | [], _, _, _, h, hin => ⟨h.1, idleOn_innerSlots h.2 hin⟩
  | l :: w, e, α, β, ⟨t, s, h1, h2, h3, h4, h5, h6⟩, hin => by
    refine ⟨t, s, h1, h2, h3, idleOn_innerSlots h4 fun θ hθ => hin θ
        ⟨hθ.1, hθ.2.trans (h2.trans h3).le⟩, fun θ hθ => ⟨fun a b hab hn => ?_,
        fun a b ha hb => ?_⟩, ?_⟩
    · have hθ' : θ ∈ Set.Icc α β := ⟨h1.le.trans hθ.1, hθ.2.trans h3.le⟩
      rcases a with - | a <;> rcases b with - | b <;>
        simp only [innerSlots_none, innerSlots_some] at hab hn
      · exact absurd hab (lt_irrefl _)
      · exact absurd hab (Fin.le_last _).not_gt
      · exact hin θ hθ' a
      · exact (h5 θ hθ).1 a b (Fin.castSucc_lt_castSucc_iff.1 hab) hn
    · have := l.1.isLt
      rcases a with - | a
      · simp [innerSlots_none, liftLetter] at ha
        omega
      rcases b with - | b
      · simp [innerSlots_none, liftLetter] at hb
        omega
      exact (h5 θ hθ).2 a b (by simpa [innerSlots_some, liftLetter] using ha)
        (by simpa [innerSlots_some, liftLetter] using hb)
    · rw [innerSlots_trans_slotSwap]
      exact readsOn_liftLetter h6 fun θ hθ => hin θ ⟨(h1.trans h2).le.trans hθ.1, hθ.2⟩

variable {m : ℕ}

/-- **A strand passing inwards.**  Over `[0, β]` the strand `some k` rests at the distance
`m - k`, and the strand `none` moves strictly inwards from outside all of them to the inside,
under the first `n` and over the others.  The loop reads `inwardWord m n`. -/
theorem readsOn_inward {R Z : Option (Fin m) → ℝ → ℝ} {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (hc : Continuous (R none)) (hmono : StrictAntiOn (R none) (Set.Icc 0 β))
    (hout : (m : ℝ) < R none 0) (hin : R none β < 1)
    (hrest : ∀ θ ∈ Set.Icc 0 β, ∀ k : Fin m, R (some k) θ = (m : ℝ) - (k : ℕ))
    (hz : ∀ θ ∈ Set.Ioc 0 β, ∀ k : Fin m,
      if (k : ℕ) < n then Z none θ < Z (some k) θ else Z (some k) θ < Z none θ) :
    ReadsOn R Z (inwardWord m n) (outerSlots (Equiv.refl (Fin m))) 0 β ∧
      slotsAfter (inwardWord m n) (outerSlots (Equiv.refl (Fin m))) =
        innerSlots (Equiv.refl (Fin m)) := by
  suffices H : ∀ (d j : ℕ), j + d = m → ∀ (α : ℝ) (e : Option (Fin m) ≃ Fin (m + 1)),
      0 ≤ α → α < β → (e none : ℕ) = j →
      (∀ k : Fin m, (e (some k) : ℕ) = if (k : ℕ) < j then (k : ℕ) else (k : ℕ) + 1) →
      (m : ℝ) - j < R none α → (0 < j → R none α < (m : ℝ) - j + 1) →
      ReadsOn R Z ((inwardWord m n).drop j) e α β ∧
        slotsAfter ((inwardWord m n).drop j) e =
          innerSlots (Equiv.refl (Fin m)) by
    simpa using H m 0 (zero_add m) 0 (outerSlots (Equiv.refl (Fin m))) le_rfl hβ
      (by simp [outerSlots]) (fun k => by simp [outerSlots]) (by simpa using hout)
      (fun h => absurd h (lt_irrefl 0))
  intro d
  induction d with
  | zero =>
    intro j hj α e hα hαβ he0 he hlo hhi
    obtain rfl : j = m := by omega
    have hinner : e = innerSlots (Equiv.refl (Fin j)) := Equiv.ext fun o => Fin.ext (by
      rcases o with - | k
      · simp [innerSlots_none, he0]
      · simp [innerSlots_some, he k])
    rw [List.drop_eq_nil_of_le (by simp [inwardWord])]
    refine ⟨⟨hαβ, fun θ hθ a b hab => ?_⟩, hinner⟩
    have hθ' : θ ∈ Set.Icc 0 β := ⟨hα.trans hθ.1, hθ.2⟩
    rw [hinner] at hab
    rcases a with - | a <;> rcases b with - | b <;>
      simp only [innerSlots_none, innerSlots_some] at hab
    · exact absurd hab (lt_irrefl _)
    · exact absurd hab (Fin.le_last _).not_gt
    · have h1 : R none θ ≤ R none α :=
        hmono.antitoneOn ⟨hα, hαβ.le⟩ hθ' hθ.1
      have h2 : ((a : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast a.isLt
      rw [hrest θ hθ']
      have := hhi (by omega)
      linarith
    · have h2 : ((a : ℕ) : ℝ) + 1 ≤ (b : ℕ) := by
        exact_mod_cast Fin.castSucc_lt_castSucc_iff.1 hab
      rw [hrest θ hθ', hrest θ hθ']
      linarith
  | succ d ih =>
    intro j hj α e hα hαβ he0 he hlo hhi
    have hjm : j < m := by omega
    have hjm' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hjm
    set L := (max (R none β) ((m : ℝ) - j - 1) + ((m : ℝ) - j)) / 2 with hL
    have hLlo : R none β < L ∧ (m : ℝ) - j - 1 < L ∧ L < (m : ℝ) - j := by
      have h1 := le_max_left (R none β) ((m : ℝ) - j - 1)
      have h2 := le_max_right (R none β) ((m : ℝ) - j - 1)
      have h3 : max (R none β) ((m : ℝ) - j - 1) < (m : ℝ) - j :=
        max_lt (by linarith) (by linarith)
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    have hivt : ∀ y, R none β < y → y < R none α → ∃ x ∈ Set.Ioo α β, R none x = y :=
      fun y h1 h2 => intermediate_value_Ioo' hαβ.le hc.continuousOn ⟨h1, h2⟩
    obtain ⟨γ, hγ, hγL⟩ := hivt L hLlo.1 (hLlo.2.2.trans hlo)
    obtain ⟨t, ht, htL⟩ := hivt ((R none α + ((m : ℝ) - j)) / 2) (by linarith) (by linarith)
    obtain ⟨s, hs, hsL⟩ := hivt ((L + ((m : ℝ) - j)) / 2) (by linarith) (by linarith)
    have hαm : α ∈ Set.Icc 0 β := ⟨hα, hαβ.le⟩
    have hm' : ∀ {x}, x ∈ Set.Ioo α β → x ∈ Set.Icc 0 β := fun hx =>
      ⟨hα.trans hx.1.le, hx.2.le⟩
    have hts : t < s := by
      by_contra hle
      have := hmono.antitoneOn (hm' hs) (hm' ht) (not_lt.1 hle)
      linarith
    have hsγ : s < γ := by
      by_contra hle
      have := hmono.antitoneOn (hm' hγ) (hm' hs) (not_lt.1 hle)
      linarith
    have hsub : ∀ {θ}, θ ∈ Set.Icc α γ → θ ∈ Set.Icc 0 β := fun hθ =>
      ⟨hα.trans hθ.1, hθ.2.trans hγ.2.le⟩
    let p : Fin (m + 1 - 1) := ⟨j, hjm⟩
    have hp : (p, decide (j < n)).1.val = j := rfl
    have hy : (e (some (⟨j, hjm⟩ : Fin m)) : ℕ) = j + 1 := by simp [he]
    have hread : ReadsOn R Z [(p, decide (j < n))] e α γ := by
      refine readsOn_singleton_of_pass (p, decide (j < n)) none (some ⟨j, hjm⟩) he0 hy ht.1 hts
        hsγ ?_ ?_ ?_ ?_
      · intro θ hθ a b hab hne
        have h1 : R none θ ≤ R none α := hmono.antitoneOn hαm (hsub hθ) hθ.1
        have h2 : L ≤ R none θ := hγL ▸ hmono.antitoneOn (hsub hθ) (hm' hγ) hθ.2
        rcases a with - | a <;> rcases b with - | b
        · exact absurd hab (lt_irrefl _)
        · rw [hrest θ (hsub hθ)]
          rw [Fin.lt_def, he0, he] at hab
          have hb : (b : ℕ) ≠ j := fun hb => hne ⟨rfl, congrArg some (Fin.ext hb)⟩
          have hb' : (j : ℝ) + 1 ≤ (b : ℕ) := by
            split_ifs at hab <;> exact_mod_cast (show j + 1 ≤ (b : ℕ) by omega)
          linarith
        · rw [hrest θ (hsub hθ)]
          rw [Fin.lt_def, he0, he] at hab
          have ha' : ((a : ℕ) : ℝ) + 1 ≤ j := by
            split_ifs at hab <;> exact_mod_cast (show (a : ℕ) + 1 ≤ j by omega)
          have := hhi (by split_ifs at hab <;> omega)
          linarith
        · rw [hrest θ (hsub hθ), hrest θ (hsub hθ)]
          rw [Fin.lt_def, he, he] at hab
          have h3 : ((a : ℕ) : ℝ) + 1 ≤ (b : ℕ) := by
            split_ifs at hab <;> exact_mod_cast (show (a : ℕ) + 1 ≤ (b : ℕ) by omega)
          linarith
      · intro θ hθ
        have h1 := hmono.antitoneOn (hsub ⟨hθ.1, hθ.2.trans (hts.trans hsγ).le⟩) (hm' ht) hθ.2
        rw [hrest θ (hsub ⟨hθ.1, hθ.2.trans (hts.trans hsγ).le⟩)]
        simp only
        linarith
      · intro θ hθ
        have h1 := hz θ ⟨lt_of_lt_of_le (lt_of_le_of_lt hα ht.1) hθ.1, hθ.2.trans hs.2.le⟩
          ⟨j, hjm⟩
        by_cases hjn : j < n <;> simp [hjn] at h1 ⊢ <;> exact h1
      · intro θ hθ
        have hmem : θ ∈ Set.Icc α γ := ⟨hs.1.le.trans hθ.1, hθ.2⟩
        have h1 := hmono.antitoneOn (hm' hs) (hsub hmem) hθ.1
        rw [hrest θ (hsub hmem)]
        simp only
        linarith
    have hdrop : (inwardWord m n).drop j =
        [(p, decide (j < n))] ++ (inwardWord m n).drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (show j < (inwardWord m n).length by simpa [inwardWord]),
        List.singleton_append]
      simp [inwardWord, p]
    obtain ⟨hrec, hslots⟩ := ih (j + 1) (by omega) γ (e.trans (slotSwap p)) (hα.trans hγ.1.le) hγ.2
      (by rw [slotSwap_trans_val]; simp [he0, p])
      (fun k => by
        rw [slotSwap_trans_val, he]
        simp only [p]
        split_ifs <;> omega)
      (by rw [hγL]; push_cast; linarith [hLlo.2.1])
      (fun _ => by rw [hγL]; push_cast; linarith [hLlo.2.2])
    rw [hdrop]
    refine ⟨hread.append hrec, ?_⟩
    rw [slotsAfter_append]
    exact hslots

end FloerLinks.GrigsbyNi
