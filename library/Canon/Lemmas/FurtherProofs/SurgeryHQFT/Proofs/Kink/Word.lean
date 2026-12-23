/-
The word read by the loop with a kink, between drawings with standing strands.
-/
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Kink.Loop
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Kink.Standing
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Kink.Window

/-!
# The drawing with a kink

For a drawing on `n` slots with standing strands, moved away from the axis by one slot, a kink
gives a word on `n + 1` slots.  The loop with the arc is homotopic to the old drawing and the
kinked one to the new drawing, both out of the rectangle with holes about the standing strands,
and the diagonal of the linking matrix changes by the sign of the kink at one component.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_kinkedDrawing`: the word, the loops and the change of angle.
-/

open Set Function
open Braid Braid.ClosedBraid ReshetikhinTuraev FieldTheoryResults.Orbifold
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {n g : ℕ}

/-- **The drawing with a kink** of the sign `b` on the strand through the slot `k`. -/
theorem exists_kinkedDrawing (w : List (Fin (n - 1) × Bool)) (k : Fin n) (b : Bool) {hi : ℝ}
    (hlo : 3 / 2 ≤ hi - g) {σ : Fin g → Fin n}
    (hσ : ∀ j, (n : ℝ) + 1 - (σ j).val = hi - 1 / 2 - j.val)
    (hout : ∀ i, i ∉ range σ → (n : ℝ) + 1 - i.val ∉ Icc (hi - g) hi) :
    ∃ (w' : List (Fin (n + 1 - 1) × Bool)) (r₁ z₁ : Fin n → ℝ → ℝ)
      (r' z' : Fin (n + 1) → ℝ → ℝ) (Ψ : Fin n → ℝ → ℝ),
      RestHomotopic (holedPage g hi) (strandPerm w)
        (fun i θ => (pagePos n (drawnPoint w i θ)).1 + 1)
        (fun i θ => (pagePos n (drawnPoint w i θ)).2) r₁ z₁ ∧
      RestHomotopic (holedPage g hi) (strandPerm w') r' z'
        (fun i θ => (pagePos (n + 1) (drawnPoint w' i θ)).1)
        (fun i θ => (pagePos (n + 1) (drawnPoint w' i θ)).2) ∧
      IsStanding hi σ (Real.pi / 2) (fun i θ => (pagePos n (drawnPoint w i θ)).1 + 1)
        (fun i θ => (pagePos n (drawnPoint w i θ)).2) ∧
      IsStanding hi σ (Real.pi / 2) r₁ z₁ ∧
      IsStanding hi (Fin.castSucc ∘ σ) (Real.pi / 2) r' z' ∧
      IsStanding hi (Fin.castSucc ∘ σ) (Real.pi / 2)
        (fun i θ => (pagePos (n + 1) (drawnPoint w' i θ)).1)
        (fun i θ => (pagePos (n + 1) (drawnPoint w' i θ)).2) ∧
      strandPerm w' k.castSucc = Fin.last n ∧
      (∀ i, linkingMatrix w' (Component.mk _ i.castSucc) (Component.mk _ i.castSucc) =
        linkingMatrix w (Component.mk _ i) (Component.mk _ i) +
          if (strandPerm w).SameCycle i k then if b then 1 else -1 else 0) ∧
      (∀ i, ContDiff ℝ ∞ (Ψ i) ∧ ∀ θ, 0 < deriv (Ψ i) θ) ∧
      (∀ i θ, Ψ i (θ + 2 * Real.pi) =
        Ψ (strandPerm w i) θ + 2 * Real.pi * (1 + if i = k then 1 else 0)) ∧
      (∀ i θ, r' i.castSucc (Ψ i θ) = r₁ i θ ∧ z' i.castSucc (Ψ i θ) = z₁ i θ) ∧
      (∀ θ, -2 < θ → θ < 2 * Real.pi →
        Ψ k θ = θ + 2 * Real.pi * step (29 / 10) (31 / 10) θ) ∧
      (∀ i θ, 1 / 2 < r₁ i θ → ∃ m : ℤ, Ψ i θ = θ + m * (2 * Real.pi)) ∧
      (∀ i θ, r₁ i θ ≤ 1 / 2 → ∃ m : ℤ, (strandPerm w ^ m) i = k ∧
        θ - m * (2 * Real.pi) ∈ Icc (14 / 5 : ℝ) (16 / 5)) ∧
      ∀ θ ∈ Icc (14 / 5 : ℝ) (16 / 5), 0 < (if b then 1 else -1 : ℝ) * deriv (z₁ k) θ := by
  classical
  have hpi := Real.pi_lt_d2
  have hpi' := Real.pi_gt_three
  have hS : ∀ i : Fin n, ((n : ℝ) + 1 - i.val, (0 : ℝ)) ∉ holedPage g hi := fun i => by
    by_cases h : i ∈ range σ
    · obtain ⟨j, rfl⟩ := h
      exact notMem_holedPage j (by rw [hσ j]; norm_num) (by norm_num)
    · exact fun hm => hout i h hm.1.1
  obtain ⟨A, B, r, z, hom, hperm, hconf, hA, hB, hlast, hwin, hstd, hidle, hlow⟩ :=
    exists_windowLoop (g := g) w k (hi := hi) hS
  set π := strandPerm w with hπ
  set e₁ := slotsAfter A (Equiv.refl (Fin n)) with he₁
  have hk1 : ∀ j : Fin n, (j.val : ℝ) + 1 ≤ n := fun j => by exact_mod_cast j.isLt
  obtain ⟨π', r₁, z₁, r', z', Ψ, hπk, hrem, hc', hom₁, hnear, hwB, hwC, hΨ, hΨp, hΨl, hΨk, hΨi,
    hwinI, hder⟩ := exists_kinkedLoop hom.right.1 k b hlow fun θ hθ => by
      obtain ⟨h1, h2, h3⟩ := hwin θ hθ
      exact ⟨h1, h2, fun j hj => by rw [h3 j hj]; linarith [hk1 j]⟩
  -- the loop with the kink on the slots
  let e : Option (Fin n) ≃ Fin (n + 1) := finSuccEquivLast.symm
  have hes : ∀ j, e (some j) = j.castSucc := fun j => finSuccEquivLast_symm_some j
  have hen : e none = Fin.last n := finSuccEquivLast_symm_none
  have hes' : ∀ j : Fin n, e.symm j.castSucc = some j := fun j => e.symm_apply_eq.2 (hes j).symm
  have hen' : e.symm (Fin.last n) = none := e.symm_apply_eq.2 hen.symm
  set π'' : Equiv.Perm (Fin (n + 1)) := (e.symm.trans π').trans e with hπ''
  have hc'' : IsConfLoop π'' (fun x => r' (e.symm x)) (fun x => z' (e.symm x)) :=
    ⟨fun x => hc'.contDiff_r _, fun x => hc'.contDiff_z _, fun x θ => hc'.pos _ θ,
      fun θ x y h₁ h₂ => e.symm.injective (hc'.inj θ _ _ h₁ h₂),
      fun x θ => by simp [hπ'', hc'.shift_r], fun x θ => by simp [hπ'', hc'.shift_z]⟩
  have h02 : ∀ θ ∈ Icc (0 : ℝ) 2, |θ| ≤ 2 := fun θ hθ => by
    rw [abs_of_nonneg hθ.1]; exact hθ.2
  -- the word that it reads
  have hrA : ReadsOn r' z' (A.map liftLetter) e 0 2 := by
    refine readsOn_map_liftLetter some none (e := Equiv.refl (Fin n))
      (fun j => by simp [hes]) (by simp [hen]) ?_ fun θ hθ j => ?_
    · exact hA.congr (fun θ hθ j => ((hnear θ (h02 θ hθ)).2 j).2.2.1)
        fun θ hθ j => ((hnear θ (h02 θ hθ)).2 j).2.2.2
    · rw [(hnear θ (h02 θ hθ)).1, ((hnear θ (h02 θ hθ)).2 j).2.2.1]
      linarith [hlow j θ]
  have hsl := slotsAfter_map_liftLetter A (e' := e) (e := Equiv.refl (Fin n))
    (fun j => by simp [hes]) (by simp [hen])
  set e'₁ := slotsAfter (A.map liftLetter) e with he'₁
  let l : Fin (n + 1 - 1) × Bool := (⟨(e₁ k).val, by omega⟩, b)
  have hrC : ReadsOn r' z' [l] e'₁ 2 4 := by
    refine readsOn_singleton_of_pass l (some k) none (hsl.1 k) (by rw [hsl.2]; exact hlast.symm)
      (t := 11 / 4) (s := 13 / 4) (by norm_num) (by norm_num) (by norm_num)
      (fun θ hθ x y hxy hn => ?_) (fun θ hθ => (hwC θ ⟨hθ.1, by linarith [hθ.2]⟩).2.2.2.1 hθ.2)
      (fun θ hθ => (hwC θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).2.2.2.2.2 hθ)
      (fun θ hθ => (hwC θ ⟨by linarith [hθ.1], hθ.2⟩).2.2.2.2.1 hθ.1)
    obtain ⟨hj, hbk, hbn, -⟩ := hwC θ hθ
    rw [Fin.lt_def] at hxy
    cases x with
    | none =>
      have h1 := hsl.2
      have h2 := (e'₁ y).isLt
      omega
    | some i =>
      have hi' : i ≠ k := fun h => by
        subst h
        cases y with
        | none => exact hn ⟨rfl, rfl⟩
        | some j =>
          rw [hsl.1, hsl.1] at hxy
          have := (e₁ j).isLt
          rw [he₁] at this hlast
          omega
      have h2i : 2 ≤ r i θ := by
        rw [(hwin θ hθ).2.2 i hi']
        linarith [hk1 i]
      rw [hj i hi']
      cases y with
      | none => linarith
      | some j =>
        by_cases hjk : j = k
        · subst hjk; linarith
        · rw [hj j hjk]
          rw [hsl.1, hsl.1] at hxy
          exact hidle θ hθ i j hxy
  have hrB : ReadsOn r' z' (B.map liftLetter) (e'₁.trans (slotSwap l.1)) 4 (2 * Real.pi) := by
    let ι : Fin n → Option (Fin n) := fun j => if j = k then none else some j
    refine readsOn_map_liftLetter ι (some k) (e := e₁) (fun j => ?_) ?_ ?_ fun θ hθ j => ?_
    · simp only [ι]
      rw [slotSwap_trans_val]
      by_cases hj : j = k
      · subst hj
        rw [if_pos rfl, hsl.2, if_neg (by simp only [l]; omega), if_pos (by simp only [l]; omega)]
      · rw [if_neg hj, hsl.1]
        have h1 : (e₁ j).val ≠ (e₁ k).val := fun h => hj (e₁.injective (Fin.ext h))
        have h2 := (e₁ j).isLt
        rw [he₁] at h1 h2 hlast
        rw [if_neg (by simp only [l]; omega), if_neg (by simp only [l]; omega)]
    · rw [slotSwap_trans_val, hsl.1, if_pos rfl]
      exact hlast
    · refine hB.congr (fun θ hθ j => ?_) fun θ hθ j => ?_
      · simp only [ι]
        split_ifs with hj
        · subst hj; exact (hwB θ hθ).2.1
        · exact ((hwB θ hθ).2.2.2 j hj).1
      · simp only [ι]
        split_ifs with hj
        · subst hj; exact (hwB θ hθ).2.2.1
        · exact ((hwB θ hθ).2.2.2 j hj).2
    · simp only [ι]
      rw [(hwB θ hθ).1]
      split_ifs with hj
      · rw [(hwB θ hθ).2.1]; linarith [hlow k θ]
      · rw [((hwB θ hθ).2.2.2 j hj).1]; linarith [hlow j θ]
  have hread : ReadsOn (fun x => r' (e.symm x)) (fun x => z' (e.symm x))
      (kinkWord A B ⟨(e₁ k).val, by omega⟩ b) (Equiv.refl (Fin (n + 1))) 0 (2 * Real.pi) := by
    have hrw : ReadsOn r' z' (A.map liftLetter ++ ([l] ++ B.map liftLetter)) e 0 (2 * Real.pi) :=
      hrA.append (hrC.append hrB)
    have h := hrw.relabel e
    rwa [Equiv.symm_trans_self] at h
  set w' := kinkWord A B ⟨(e₁ k).val, by omega⟩ b with hw'
  have hperm' : strandPerm w' = π'' := strandPerm_eq_of_readsOn hc'' hread
  have hlast0 : ∀ u ∈ Icc (0 : ℝ) 1, ((1 - u) * (1 / 2) + u * 1 : ℝ) ∉ Icc (hi - g) hi :=
    fun u hu h => by linarith [h.1, hu.2]
  -- to the new drawing
  have hS' : ∀ i : Fin (n + 1), (((n + 1 : ℕ) : ℝ) - i.val, (0 : ℝ)) ∉ holedPage g hi := fun i => by
    induction i using Fin.lastCases with
    | last =>
      intro h
      have h' := h.1.1
      simp only [Fin.val_last] at h'
      push_cast at h'
      exact hlast0 1 ⟨zero_le_one, le_rfl⟩ (by simpa using h')
    | cast j => simpa using hS j
  have hrest := restHomotopic_strandPos_of_readsOn (S := holedPage g hi) hc'' hread fun x u hu => by
    induction x using Fin.lastCases with
    | last =>
      intro h
      have h' := h.1.1
      simp only [hen', (hnear 0 (by norm_num)).1, Fin.val_last] at h'
      push_cast at h'
      exact hlast0 u hu (by simpa using h')
    | cast j =>
      obtain ⟨e1, e2⟩ := hstd 0 (by rw [abs_zero]; positivity) j
      obtain ⟨-, -, e3, e4⟩ := (hnear 0 (by norm_num)).2 j
      simp only [hes', e3, e4, e1, e2, Fin.val_castSucc]
      convert hS j using 3 <;> push_cast <;> ring
  have hh' : RestHomotopic (holedPage g hi) (strandPerm w') (fun x => r' (e.symm x))
      (fun x => z' (e.symm x)) (fun i θ => (pagePos (n + 1) (drawnPoint w' i θ)).1)
      (fun i θ => (pagePos (n + 1) (drawnPoint w' i θ)).2) := by
    rw [← hperm'] at hrest
    exact hrest.trans (restHomotopic_drawnPoint w' hS').symm
  have hp2 : ∀ θ, |θ| ≤ Real.pi / 2 → |θ| ≤ 2 := fun θ h => h.trans (by linarith)
  have hstdσ : ∀ {r₀ z₀ : Fin n → ℝ → ℝ},
      (∀ θ, |θ| ≤ Real.pi / 2 → ∀ i, r₀ i θ = (n : ℝ) + 1 - i.val ∧ z₀ i θ = 0) →
      IsStanding hi σ (Real.pi / 2) r₀ z₀ := fun h θ hθ =>
    ⟨fun j => ⟨(h θ hθ _).1.trans (hσ j), (h θ hθ _).2⟩,
      fun i hi' hm => hout i hi' ((h θ hθ i).1 ▸ hm.1)⟩
  have hstdσ' : ∀ {r₀ z₀ : Fin (n + 1) → ℝ → ℝ} (c : ℝ), c ≤ 1 →
      (∀ θ, |θ| ≤ Real.pi / 2 → r₀ (Fin.last n) θ = c ∧
        ∀ i : Fin n, r₀ i.castSucc θ = (n : ℝ) + 1 - i.val ∧ z₀ i.castSucc θ = 0) →
      IsStanding hi (Fin.castSucc ∘ σ) (Real.pi / 2) r₀ z₀ := fun c hc h θ hθ => by
    refine ⟨fun j => ⟨((h θ hθ).2 _).1.trans (hσ j), ((h θ hθ).2 _).2⟩, fun x hx hm => ?_⟩
    induction x using Fin.lastCases with
    | last => linarith [((h θ hθ).1 ▸ hm.1).1]
    | cast i =>
      refine hout i (fun ⟨j, hj⟩ => hx ⟨j, by simp [hj]⟩) (((h θ hθ).2 i).1 ▸ hm.1)
  refine ⟨w', r₁, z₁, fun x => r' (e.symm x), fun x => z' (e.symm x), Ψ,
    hom.trans (hom₁ _ hom.right.2), hh',
    hstdσ fun θ hθ i => by simp [pagePos_drawnPoint_of_abs_le w i hθ]; ring,
    hstdσ fun θ hθ i => ?_, hstdσ' (1 / 2) (by norm_num) fun θ hθ => ?_,
    hstdσ' 1 le_rfl fun θ hθ => ⟨by simp [pagePos_drawnPoint_of_abs_le w' _ hθ],
      fun i => by simp [pagePos_drawnPoint_of_abs_le w' _ hθ]⟩,
    ?_, fun i => ?_, hΨ, hΨp, fun i θ => by simp only [hes']; exact hΨl i θ, hΨk, hΨi, hwinI, hder⟩
  · obtain ⟨e1, e2, -⟩ := (hnear θ (hp2 θ hθ)).2 i
    rw [e1, e2]
    exact hstd θ hθ i
  · refine ⟨by simp only [hen']; exact (hnear θ (hp2 θ hθ)).1, fun i => ?_⟩
    obtain ⟨-, -, e1, e2⟩ := (hnear θ (hp2 θ hθ)).2 i
    simp only [hes', e1, e2]
    exact hstd θ hθ i
  · rw [hperm', hπ'']
    simp only [Equiv.trans_apply, hes', hπk, hen]
  · -- the diagonal
    obtain ⟨m, f, hf⟩ := exists_cycle_bases π
    obtain ⟨c, hc, -⟩ := hf i
    have hcyc : ∀ x, ∃! c, π''.SameCycle (f c).castSucc x := fun x => by
      simp only [← hes, hπ'', sameCycle_conj_iff]
      exact Equiv.Perm.existsUnique_sameCycle_some hπk (by rw [hrem]; exact hf) _
    have hf' : ∀ x, ∃! c, (strandPerm w').SameCycle (f c).castSucc x := by rwa [hperm']
    have hc1 : (strandPerm w').SameCycle (f c).castSucc i.castSucc := by
      rw [hperm', ← hes, ← hes, hπ'', sameCycle_conj_iff, Equiv.symm_apply_apply,
        Equiv.Perm.sameCycle_some_some_iff hπk, hrem]
      simpa using hc
    have hiff : π.SameCycle (f c) k ↔ π.SameCycle i k :=
      ⟨fun h => hc.symm.trans h, fun h => hc.trans h⟩
    rw [show Component.mk w' i.castSucc = Component.mk w' (f c).castSucc from
        (Quotient.sound hc1).symm,
      show Component.mk w i = Component.mk w (f c) from (Quotient.sound hc).symm,
      ← linkingMatrix_eq_of_confHomotopic hconf hperm hf c, hw',
      linkingMatrix_kinkWord (A := A) (B := B) (f := f) (by rw [hperm]; exact hf) (e₁ k)
        hlast b hf' c, hperm]
    rw [show (strandPerm A)⁻¹ (e₁ k) = k by
      rw [he₁, GridPosition.slotsAfter_eq_trans_strandPerm]
      simp]
    simp only [hiff]

end FieldTheoryResults.SurgeryHQFT

end
