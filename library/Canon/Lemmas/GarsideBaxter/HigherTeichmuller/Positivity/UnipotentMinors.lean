/-
Criteria for total positivity of triangular matrices through solid and through final minors.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.TotalPositivity
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.CornerRatio
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Criteria for total positivity of upper triangular matrices

A minor of an upper triangular matrix vanishes unless each of its rows is bounded by the column in
the same place.  If these minors are positive on consecutive columns they are all positive; so it
is enough that the solid minors (consecutive rows and columns) are positive, and also that the
minors on the last columns are.

## Main statements

* `GarsideBaxter.HigherTeichmuller.minor_pos_of_consecutive`
* `GarsideBaxter.HigherTeichmuller.isTotallyPositiveUpperTriangular_of_solid`
* `GarsideBaxter.HigherTeichmuller.isTotallyPositiveUpperTriangular_of_final`
-/

open Matrix

namespace GarsideBaxter.HigherTeichmuller

variable {m : ℕ}

/-! ### The minors that the triangle allows -/

/-- A minor of an upper triangular matrix vanishes when one of its rows exceeds the column in the
same place. -/
theorem det_submatrix_eq_zero_of_lt {R : Type*} [CommRing R] {A : Matrix (Fin m) (Fin m) R}
    (hA : A.IsUpperTriangular) {k : ℕ} {r c : Fin k → Fin m} (hr : StrictMono r)
    (hc : StrictMono c) {i : Fin k} (hi : c i < r i) : (A.submatrix r c).det = 0 := by
  rw [det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  obtain ⟨b, hb, hσb⟩ : ∃ b, b ≤ i ∧ i ≤ σ b := by
    by_contra h
    simp only [not_exists, not_and, not_le] at h
    have hcard := Finset.card_le_card_of_injOn σ (s := Finset.Iic i) (t := Finset.Iio i)
      (fun b hb => Finset.mem_Iio.2 (h b (Finset.mem_Iic.1 hb)))
      σ.injective.injOn
    rw [Fin.card_Iic, Fin.card_Iio] at hcard
    omega
  have h0 : A (r (σ b)) (c b) = 0 :=
    hA (lt_of_le_of_lt (hc.monotone hb) (hi.trans_le (hr.monotone hσb)))
  rw [Finset.prod_eq_zero (Finset.mem_univ b) (by rw [submatrix_apply, h0]), smul_zero]

/-- It is enough for total positivity that the minors with each row bounded by the column in the
same place are positive. -/
theorem isTotallyPositiveUpperTriangular_of_minor_pos {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsUpperTriangular) (h : ∀ (k : ℕ) (r c : Fin k → Fin m), StrictMono r → StrictMono c →
      (∀ i, r i ≤ c i) → 0 < (A.submatrix r c).det) : A.IsTotallyPositiveUpperTriangular :=
  ⟨hA, fun k r c hr hc hB => h k r c hr hc fun _ => le_of_not_gt fun hi =>
    let ⟨_, hBt, hB0⟩ := hB
    hB0 (det_submatrix_eq_zero_of_lt hBt hr hc hi)⟩

/-- A minor of an upper triangular matrix whose columns in front lie before its rows at the back
is the product of the two diagonal minors. -/
theorem det_submatrix_eq_mul_of_lt {R : Type*} [CommRing R] {A : Matrix (Fin m) (Fin m) R}
    (hA : A.IsUpperTriangular) {s l : ℕ} (r c : Fin (s + l) → Fin m)
    (h : ∀ (a : Fin s) (b : Fin l), c (Fin.castAdd l a) < r (Fin.natAdd s b)) :
    (A.submatrix r c).det = (A.submatrix (r ∘ Fin.castAdd l) (c ∘ Fin.castAdd l)).det *
      (A.submatrix (r ∘ Fin.natAdd s) (c ∘ Fin.natAdd s)).det := by
  rw [← det_fromBlocks_zero₂₁ _ (A.submatrix (r ∘ Fin.castAdd l) (c ∘ Fin.natAdd s)),
    ← det_submatrix_equiv_self finSumFinEquiv (A.submatrix r c)]
  congr 1
  ext (i | i) (j | j) <;> simp only [submatrix_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right, Function.comp_apply, Matrix.zero_apply]
  exact hA (h j i)

/-! ### From consecutive columns to all columns -/

/-- A window inside a window is a window. -/
theorem window_comp_window {k l s a : ℕ} (ha : a + k ≤ m) (hs : s + l ≤ k) :
    window k a ha ∘ window l s hs = window l (a + s) (by omega) :=
  funext fun i => Fin.ext (by simp [window]; omega)

/-- **From consecutive columns to all columns.**  A minor of an upper triangular matrix, each row
bounded by the column in the same place, is positive if all such minors are positive that have a
segment of its rows and consecutive columns. -/
theorem minor_pos_of_consecutive {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsUpperTriangular)
    {k : ℕ} {r c : Fin k → Fin m} (hr : StrictMono r) (hc : StrictMono c)
    (hrc : ∀ i, r i ≤ c i)
    (h : ∀ (l s : ℕ) (hs : s + l ≤ k) (a : ℕ) (ha : a + l ≤ m),
      (∀ i, (r (window l s hs i) : ℕ) ≤ a + i) → 0 < windowMinor A (r ∘ window l s hs) a ha) :
    0 < (A.submatrix r c).det := by
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  suffices ∀ (N : ℕ) (c : Fin k → Fin m), StrictMono c → (∀ i, r i ≤ c i) →
      (∀ i j, (c j : ℕ) ≤ c i + N) → 0 < (A.submatrix r c).det from
    this m c hc hrc fun i j => by omega
  clear hc hrc c
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
  intro c hc hrc hN
  match k, r, hr, h, ihk, c, hc, hrc, hN, ihN with
  | 0, r, _, _, _, c, _, _, _, _ => simp
  | k + 1, r, hr, h, ihk, c, hc, hrc, hN, ihN =>
    by_cases hcons : ∀ p : Fin k, (c p.succ : ℕ) = c p.castSucc + 1
    · have hc' : ∀ i, (c i : ℕ) = c 0 + i := fun i => by
        induction i using Fin.induction with
        | zero => simp
        | succ i hi => rw [hcons, hi, Fin.val_succ, Fin.val_castSucc, add_assoc]
      have ha : (c 0 : ℕ) + (k + 1) ≤ m := by
        have := hc' (Fin.last k)
        simp only [Fin.val_last] at this
        omega
      have e : c = window (k + 1) (c 0) ha := funext fun i => Fin.ext (hc' i)
      have hw : r ∘ window (k + 1) 0 (by omega) = r :=
        funext fun i => congrArg r (Fin.ext (by simp [window]))
      have := h (k + 1) 0 (by omega) (c 0) ha fun i => by
        rw [← hc', show window (k + 1) 0 (by omega) i = i from Fin.ext (by simp [window])]
        exact hrc i
      rwa [hw, windowMinor, ← e] at this
    by_cases hsplit : ∃ i : Fin k, c i.castSucc < r i.succ
    · obtain ⟨i, hi⟩ := hsplit
      obtain ⟨l, hl⟩ : ∃ l, k + 1 = (i : ℕ) + 1 + l := ⟨k - i, by omega⟩
      obtain ⟨r', rfl⟩ : ∃ r' : Fin ((i : ℕ) + 1 + l) → Fin m, r' ∘ Fin.cast hl = r :=
        ⟨r ∘ Fin.cast hl.symm, rfl⟩
      obtain ⟨c', rfl⟩ : ∃ c' : Fin ((i : ℕ) + 1 + l) → Fin m, c' ∘ Fin.cast hl = c :=
        ⟨c ∘ Fin.cast hl.symm, rfl⟩
      have hr' : StrictMono r' := fun a b hab =>
        hr (a := Fin.cast hl.symm a) (b := Fin.cast hl.symm b) hab
      have hc' : StrictMono c' := fun a b hab =>
        hc (a := Fin.cast hl.symm a) (b := Fin.cast hl.symm b) hab
      rw [show (A.submatrix (r' ∘ Fin.cast hl) (c' ∘ Fin.cast hl)).det = (A.submatrix r' c').det
          from det_submatrix_equiv_self (finCongr hl) (A.submatrix r' c'),
        det_submatrix_eq_mul_of_lt hA r' c' fun a b =>
          lt_of_le_of_lt (hc'.monotone (a := Fin.castAdd l a) (b := Fin.cast hl i.castSucc)
            (by simp [Fin.le_def]; omega)) (hi.trans_le (hr'.monotone
              (show Fin.cast hl i.succ ≤ Fin.natAdd ((i : ℕ) + 1) b by simp [Fin.le_def])))]
      refine mul_pos ?_ ?_
      · refine ihk _ (by omega) (hr'.comp (Fin.strictMono_castAdd l))
          (hc'.comp (Fin.strictMono_castAdd l)) (fun a => hrc (Fin.cast hl.symm (Fin.castAdd l a)))
          fun l' s hs a ha hle => ?_
        have e : (r' ∘ Fin.cast hl) ∘ window l' s (by omega) =
            (r' ∘ Fin.castAdd l) ∘ window l' s hs :=
          funext fun j => congrArg r' (Fin.ext (by simp [window]))
        have := h l' s (by omega) a ha fun j => by
          rw [show (r' ∘ Fin.cast hl) (window l' s _ j) = (r' ∘ Fin.castAdd l) (window l' s hs j)
            from congrFun e j]
          exact hle j
        rwa [e] at this
      · refine ihk _ (by omega) (hr'.comp (Fin.strictMono_natAdd _))
          (hc'.comp (Fin.strictMono_natAdd _))
          (fun a => hrc (Fin.cast hl.symm (Fin.natAdd _ a)))
          fun l' s hs a ha hle => ?_
        have e : (r' ∘ Fin.cast hl) ∘ window l' ((i : ℕ) + 1 + s) (by omega) =
            (r' ∘ Fin.natAdd ((i : ℕ) + 1)) ∘ window l' s hs :=
          funext fun j => congrArg r' (Fin.ext (by simp [window]; omega))
        have := h l' ((i : ℕ) + 1 + s) (by omega) a ha fun j => by
          rw [show (r' ∘ Fin.cast hl) (window l' _ _ j) =
            (r' ∘ Fin.natAdd ((i : ℕ) + 1)) (window l' s hs j) from congrFun e j]
          exact hle j
        rwa [e] at this
    simp only [not_exists, not_lt] at hsplit
    obtain ⟨p, hp⟩ := not_forall.1 hcons
    match k, r, hr, h, ihk, c, hc, hrc, hN, ihN, hsplit, p, hp with
    | k + 1, r, hr, h, ihk, c, hc, hrc, hN, ihN, hsplit, p, hp =>
    have hlt : (c p.castSucc : ℕ) < c p.succ := hc p.castSucc_lt_succ
    set j : Fin m := ⟨c p.castSucc + 1, by omega⟩
    set q : Fin (k + 3) := p.castSucc.succ with hq
    set e : Fin (k + 3) → Fin m := q.insertNth j c with he'
    have he : StrictMono e := Fin.strictMono_insertNth hc p j
      (by simp [j, Fin.lt_def]) (by simp [j, Fin.lt_def]; omega)
    have hce : ∀ i, e (q.succAbove i) = c i := fun i => by simp [e]
    have hqv : ∀ i : Fin (k + 2), (q.succAbove i : ℕ) = if (i : ℕ) < p + 1 then (i : ℕ)
        else i + 1 :=
      fun i => by
        simp only [Fin.succAbove, q, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> simp
    have hspan : ∀ i i' : Fin (k + 3), (e i' : ℕ) ≤ e i + N := by
      intro i i'
      have h0 : e 0 = c 0 := by
        rw [← hce, show q.succAbove 0 = 0 from Fin.ext (by rw [hqv]; simp)]
      have h1 : e (Fin.last (k + 2)) = c (Fin.last (k + 1)) := by
        rw [← hce, show q.succAbove (Fin.last (k + 1)) = Fin.last (k + 2) from Fin.ext (by
          rw [hqv, Fin.val_last, Fin.val_last, if_neg (by omega)])]
      have h2 := Fin.le_def.1 (he.monotone (Fin.zero_le i))
      have h3 := Fin.le_def.1 (he.monotone (Fin.le_last i'))
      have h4 := hN 0 (Fin.last (k + 1))
      rw [h0] at h2
      rw [h1] at h3
      omega
    have key : ∀ (f : Fin (k + 2) → Fin (k + 3)), StrictMono f → (∀ i, r i ≤ e (f i)) →
        (∀ i, f i ≠ 0) ∨ (∀ i, f i ≠ Fin.last (k + 2)) → 0 < (A.submatrix r (e ∘ f)).det := by
      intro f hf hle hend
      refine ihN (N - 1) ?_ (e ∘ f) (he.comp hf) hle fun i i' => ?_
      · have h1 := hspan 0 (Fin.last (k + 2))
        have h2 := Fin.lt_def.1 (he
          (show (0 : Fin (k + 3)) < Fin.last (k + 2) by simp [Fin.lt_def]))
        omega
      simp only [Function.comp_apply]
      rcases hend with hend | hend
      · have h1 := Fin.lt_def.1 (he (Fin.pos_iff_ne_zero.2 (hend i)))
        have h2 := hspan 0 (f i')
        omega
      · have h1 := Fin.lt_def.1 (he (Fin.lt_last_iff_ne_last.2 (hend i')))
        have h2 := hspan (f i) (Fin.last (k + 2))
        omega
    have key₁ : ∀ f : Fin (k + 1) → Fin (k + 3), StrictMono f → (∀ i, r i.succ ≤ e (f i)) →
        0 < (A.submatrix (r ∘ Fin.succ) (e ∘ f)).det := by
      intro f hf hle
      refine ihk (k + 1) (by omega) (hr.comp Fin.strictMono_succ) (he.comp hf) hle
        fun l s hs a ha hw => ?_
      have e' : r ∘ window l (s + 1) (by omega) = (r ∘ Fin.succ) ∘ window l s hs :=
        funext fun i => congrArg r (Fin.ext (by simp [window]; omega))
      have := h l (s + 1) (by omega) a ha fun i => by
        rw [show r (window l (s + 1) _ i) = (r ∘ Fin.succ) (window l s hs i) from congrFun e' i]
        exact hw i
      rwa [e'] at this
    set g : Fin k → Fin (k + 3) := fun l => (p.succAbove l).castSucc.succ
    have hg : StrictMono g :=
      Fin.strictMono_succ.comp (Fin.strictMono_castSucc.comp (Fin.strictMono_succAbove p))
    have hgv : ∀ l, (g l : ℕ) = if (l : ℕ) < p then (l : ℕ) + 1 else l + 2 := fun l => by
      simp only [g, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> simp
    have hmid := key₁ (fun l => l.castSucc.succ)
      (Fin.strictMono_succ.comp Fin.strictMono_castSucc) fun i => (hsplit i).trans
      ((hce i.castSucc).symm.trans_le (he.monotone (Fin.le_def.2 (by
        rw [hqv]; simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega))))
    have hfst := key Fin.succ Fin.strictMono_succ (fun i => (hrc i).trans
      ((hce i).symm.trans_le (he.monotone (Fin.le_def.2 (by
        rw [hqv]; simp only [Fin.val_succ]; split_ifs <;> omega)))))
      (.inl fun _ => Fin.succ_ne_zero _)
    have hlef := key₁ (Fin.cons 0 g) (Fin.strictMono_cons.2 ⟨fun l => Fin.succ_pos _, hg⟩)
      fun i => (hsplit i).trans ((hce i.castSucc).symm.trans_le (he.monotone (Fin.le_def.2 (by
        rw [hqv]
        cases i using Fin.cases with
        | zero => simp
        | succ i =>
          rw [Fin.cons_succ, hgv]
          simp only [Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> omega))))
    have hrgt := key₁ (Fin.snoc g (Fin.last (k + 2))) (by
        rw [← Fin.insertNth_last', Fin.strictMono_insertNth_iff]
        refine ⟨hg, fun i _ => ?_, fun i hi => absurd hi (Fin.castSucc_lt_last i).not_ge⟩
        rw [Fin.lt_def, hgv, Fin.val_last]
        split_ifs <;> omega)
      fun i => (hrc i.succ).trans ((hce i.succ).symm.trans_le (he.monotone (Fin.le_def.2 (by
        rw [hqv]
        cases i using Fin.lastCases with
        | last => simp only [Fin.snoc_last, Fin.val_succ, Fin.val_last]; split_ifs <;> omega
        | cast i =>
          rw [Fin.snoc_castSucc, hgv]
          simp only [Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> omega))))
    have hlst : 0 ≤ (A.submatrix r (e ∘ Fin.castSucc)).det := by
      by_cases hle : ∀ i, r i ≤ e (Fin.castSucc i)
      · exact (key _ Fin.strictMono_castSucc hle (.inr fun i => (Fin.castSucc_lt_last i).ne)).le
      · simp only [not_forall, not_le] at hle
        obtain ⟨i, hi⟩ := hle
        exact (det_submatrix_eq_zero_of_lt hA hr (he.comp Fin.strictMono_castSucc) hi).ge
    have hid := det_three_term (A.submatrix r e) p
    have hce' : e ∘ q.succAbove = c := funext hce
    simp only [submatrix_submatrix, Function.comp_id, q] at hid hce'
    rw [hce'] at hid
    have hpos := add_pos_of_pos_of_nonneg (mul_pos hfst hlef) (mul_nonneg hlst hrgt.le)
    rw [← hid] at hpos
    exact pos_of_mul_pos_left hpos hmid.le

/-! ### Solid and final minors -/

/-- The reflection in the antidiagonal turns a minor into a minor. -/
theorem det_submatrix_antiTranspose {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin m) R)
    {k : ℕ} (r c : Fin k → Fin m) :
    ((A.submatrix Fin.rev Fin.rev)ᵀ.submatrix r c).det =
      (A.submatrix (Fin.rev ∘ c ∘ Fin.rev) (Fin.rev ∘ r ∘ Fin.rev)).det := by
  rw [← det_submatrix_equiv_self Fin.revPerm, ← det_transpose]
  rfl

/-- **Total positivity from solid minors**: it is enough that the minors on consecutive rows and
consecutive columns not before them are positive. -/
theorem isTotallyPositiveUpperTriangular_of_solid {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsUpperTriangular) (h : ∀ (k a b : ℕ) (ha : a + k ≤ m) (hb : b + k ≤ m), a ≤ b →
      0 < windowMinor A (window k a ha) b hb) : A.IsTotallyPositiveUpperTriangular := by
  have hrows : ∀ (k a : ℕ) (ha : a + k ≤ m) (c : Fin k → Fin m), StrictMono c →
      (∀ i, (a : ℕ) + i ≤ c i) → 0 < (A.submatrix (window k a ha) c).det := by
    intro k a ha c hc hle
    refine minor_pos_of_consecutive hA (strictMono_window ha) hc (fun i => Fin.le_def.2 (hle i))
      fun l s hs b hb hab => ?_
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp [windowMinor]
    rw [window_comp_window]
    refine h l (a + s) b (by omega) hb ?_
    have := hab ⟨0, hl⟩
    simp only [window] at this
    omega
  refine isTotallyPositiveUpperTriangular_of_minor_pos hA fun k r c hr hc hrc => ?_
  set B := (A.submatrix Fin.rev Fin.rev)ᵀ with hB
  have hBt : B.IsUpperTriangular := fun i j hij => hA (by simpa using hij)
  have e : (A.submatrix r c).det =
      (B.submatrix (Fin.rev ∘ c ∘ Fin.rev) (Fin.rev ∘ r ∘ Fin.rev)).det := by
    rw [det_submatrix_antiTranspose]
    simp [Function.comp_def]
  rw [e]
  refine minor_pos_of_consecutive hBt
    (fun i j hij => by simpa using hc (Fin.rev_lt_rev.2 hij))
    (fun i j hij => by simpa using hr (Fin.rev_lt_rev.2 hij))
    (fun i => by simpa using hrc i.rev) fun l s hs b hb hle => ?_
  set ρ := (Fin.rev ∘ c ∘ Fin.rev) ∘ window l s hs
  have hρ : StrictMono ρ := fun i j hij => by
    simpa [ρ] using hc (Fin.rev_lt_rev.2 (strictMono_window hs hij))
  have e' : Fin.rev ∘ window l b hb ∘ Fin.rev = window l (m - b - l) (by omega) :=
    funext fun i => Fin.ext (by simp [window, Fin.val_rev]; omega)
  rw [windowMinor, det_submatrix_antiTranspose, e']
  refine hrows _ _ _ _ (fun i j hij => by simpa using hρ (Fin.rev_lt_rev.2 hij)) fun i => ?_
  have := hle i.rev
  simp only [ρ, Function.comp_apply, Fin.val_rev] at this ⊢
  omega

/-- **Total positivity from final minors**: it is enough that all minors on the last columns are
positive. -/
theorem isTotallyPositiveUpperTriangular_of_final {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsUpperTriangular) (h : ∀ (k t : ℕ) (ht : t + k = m) (r : Fin k → Fin m),
      StrictMono r → 0 < windowMinor A r t ht.le) : A.IsTotallyPositiveUpperTriangular := by
  refine isTotallyPositiveUpperTriangular_of_minor_pos hA fun k r c hr hc hrc =>
    minor_pos_of_consecutive hA hr hc hrc fun l s hs a ha hle => ?_
  set ρ := r ∘ window l s hs
  have hρ : StrictMono ρ := hr.comp (strictMono_window hs)
  obtain ⟨l', hl'⟩ : ∃ l', a + (l + l') = m := ⟨m - a - l, by omega⟩
  set R : Fin (l + l') → Fin m := Fin.append ρ (window l' (a + l) (by omega))
  have hR : StrictMono R := by
    intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => simpa [R] using hρ ((Fin.strictMono_castAdd l').lt_iff_lt.1 hij)
      | right j =>
        simp only [R, Fin.append_left, Fin.append_right, Fin.lt_def, window]
        have := hle i
        simp only [ρ, Function.comp_apply] at this ⊢
        omega
    | right i =>
      induction j using Fin.addCases with
      | left j => simp [Fin.lt_def] at hij; omega
      | right j =>
        simpa [R] using strictMono_window (k := l') (t := a + l) (by omega)
          ((Fin.strictMono_natAdd l).lt_iff_lt.1 hij)
  have hbig := h (l + l') a hl' R hR
  have hend := h l' (a + l) (by omega) _ (strictMono_window (t := a + l) (by omega))
  rw [windowMinor, det_submatrix_eq_mul_of_lt hA _ _ fun i j => by
    simp [R, window, Fin.lt_def]; omega] at hbig
  have e1 : R ∘ Fin.castAdd l' = ρ := funext fun i => by simp [R]
  have e2 : R ∘ Fin.natAdd l = window l' (a + l) (by omega) := funext fun i => by simp [R]
  have e3 : window (l + l') a hl'.le ∘ Fin.castAdd l' = window l a ha :=
    funext fun i => Fin.ext (by simp [window])
  have e4 : window (l + l') a hl'.le ∘ Fin.natAdd l = window l' (a + l) (by omega) :=
    funext fun i => Fin.ext (by simp [window]; omega)
  rw [e1, e2, e3, e4] at hbig
  exact pos_of_mul_pos_left hbig hend.le

end GarsideBaxter.HigherTeichmuller
