/-
The word of a disc near a chain of discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.ChainDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Words
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Levels

/-!
# The word of a chain of discs

Discs that converge to a chain have its word: each disc of the chain has the word of the next one in
the place of its last letter.

## Main results

* `KnotContact.Compactness.IsFramedSetting.carries_chain`
* `KnotContact.Compactness.IsFramedSetting.chain_word_eq`
-/

open Set Filter Topology
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact.Compactness

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {k m : ℕ} {T : ℕ → Target}
  {a : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase} {c : ι} {e : Fin k → ι}

/-- The ends of a disc of a chain, from all punctures and joints. -/
abbrev ChainLimit.ends (s : ChainLimit 𝒯 L R V m T a u c e) {α : Type*} (f : Fin k → α)
    (g : Fin m → α) (l : Fin (m + 1)) :
    {j // s.level j = l} ⊕ {i : Fin m // i.castSucc = l} → α :=
  Sum.elim (fun j => f j) fun i => g i

/-- **Discs near a chain have its word**: each disc has the word of the next one as a letter. -/
theorem IsFramedSetting.carries_chain (h : IsFramedSetting 𝒯 L R V F)
    (s : ChainLimit 𝒯 L R V m T a u c e) (hu : ∀ n, IsEndDisc (T n) L R V (a n) c e (u n))
    {N : Fin (m + 1) → ℕ}
    (σ : ∀ l, Fin (N l) ≃ {j // s.level j = l} ⊕ {i : Fin m // i.castSucc = l})
    (hσ : ∀ l, StrictMono fun k => s.ends s.point s.joint l (σ l k))
    {A : ∀ l, Fin (N l + 1) → Fin 3 → ℤ}
    (hA : ∀ l, S.HasClasses (s.map l) (fun k => s.ends s.point s.joint l (σ l k))
      (fun k => F (s.ends e s.chord l (σ l k))) (F ((Fin.cons c s.chord : Fin (m + 1) → ι) l))
        (A l)) :
    ∀ᶠ n in atTop, ∀ᶠ ρ in atTop, ∀ {W : Type} [Monoid W]
      (κ : Multiplicative (Fin 3 → ℤ) →* W) (letter : Fin k → W) (v : Fin (m + 1) → W),
      (∀ l, v l = arcWord κ (A l) fun k => s.ends letter (fun i => v i.succ) l (σ l k)) →
        S.Carries κ (u (s.index n)) (a (s.index n)) (fun j => F (e j)) letter 0 ρ (F c) (v 0) := by
  have ht := s.tendstoChain.pos.1
  -- the punctures of the later discs
  have h₁ (l) (j) (hj : l ≤ s.level j) : ∃ y, Tendsto
      (fun n => (a (s.index n) j - s.place n l) / s.unit n l) atTop (𝓝 y) := by
    obtain rfl | hj := hj.eq_or_lt
    · exact ⟨_, (s.tendstoChain.tendsto _).tendsto_point (.inl ⟨j, rfl⟩)⟩
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hj.trans_le (Fin.le_last _)).ne
      exact ⟨_, s.tendsto_puncture hj⟩
  have h₂ (i : Fin m) (j) (hj : i.succ ≤ s.level j) :
      ∀ᶠ n in atTop, |a (s.index n) j - s.place n i.succ| ≤ s.radius n i := by
    obtain ⟨y, hy⟩ := h₁ _ j hj
    filter_upwards [hy.abs.eventually_lt_const (lt_add_one _),
      (s.tendstoChain.tendsto_radius i).2.eventually_ge_atTop (|y| + 1)] with n h₂ h₃
    rw [abs_div, abs_of_pos (ht n _).1] at h₂
    exact (div_le_div_iff_of_pos_right (ht n _).1).1 (h₂.le.trans h₃)
  -- the radii of the half discs
  let ρ (l : Fin (m + 1)) (n : ℕ) : ℝ := Fin.cases (n * s.unit n 0) (s.radius n) l
  have hρ (l) : Tendsto (fun n => ρ l n / s.unit n l) atTop atTop := by
    refine Fin.cases ?_ (fun i => (s.tendstoChain.tendsto_radius i).2) l
    exact tendsto_natCast_atTop_atTop.congr fun n =>
      (mul_div_cancel_right₀ _ (ht n 0).1.ne').symm
  let Q (l : Fin (m + 1)) {W : Type} [Monoid W] (κ : Multiplicative (Fin 3 → ℤ) →* W)
    (letter : Fin k → W) (v : W) : Prop := ∃ v' : Fin (m + 1) → W, (∀ l, v' l = arcWord κ (A l)
      fun k => s.ends letter (fun i => v' i.succ) l (σ l k)) ∧ v = v' l
  let P (l : Fin (m + 1)) : Prop := S.CarriesNear (fun n => u (s.index n)) (fun n => a (s.index n))
    (fun j => F (e j)) (F ((Fin.cons c s.chord : Fin (m + 1) → ι) l)) (fun n => s.place n l) (ρ l)
    {j | l ≤ s.level j} (Q l)
  have hlim (l) := s.tendstoChain.tendsto l
  have hpt (l : Fin (m + 1)) : (fun n => Sum.elim (fun j : {j // s.level j = l} =>
      (a (s.index n) j - s.place n l) / s.unit n l) fun i : {i : Fin m // i.castSucc = l} =>
        (s.place n i.1.succ - s.place n l) / s.unit n l) = fun n i => (Sum.elim
          (fun (j : {j // s.level j = l}) n => a (s.index n) j)
            (fun (i : {i : Fin m // i.castSucc = l}) n => s.place n i.1.succ) i n - s.place n l) /
              s.unit n l :=
    funext₂ fun n i => by cases i <;> rfl
  simp only [hpt] at hlim
  have step (l) (ih : ∀ i : Fin m, i.castSucc = l → P i.succ) : P l := by
    refine LinkCoordinates.HasClasses.carriesNear
      (ρ' := Sum.elim 0 fun i n => s.radius n i)
      (J' := Sum.elim (fun j => {j.1}) fun i => {j | i.1.succ ≤ s.level j})
      (Q := Sum.elim (fun j _ _ _ letter v => v = letter j) fun i => Q i.1.succ)
      (fun n => h.isFramedDisc (hu (s.index n))) (h.isFramedDisc (s.isEndDisc l)) (σ l) (hσ l)
      (hA l) (fun n => ht n l) (hlim l) ?_ (hρ l) ?_ ?_ ?_ ?_ ?_ ?_
    · have h₃ : ∀ᶠ n in atTop, ∀ (i : Fin m) j, i.succ ≤ s.level j →
          |a (s.index n) j - s.place n i.succ| ≤ s.radius n i := eventually_all.2 fun i =>
        eventually_all.2 fun j => eventually_imp_distrib_left.2 (h₂ i j)
      filter_upwards [h₃] with n h₃ z hz hzρ hzi hzj
      refine ⟨hz, fun j hj => ?_, ?_, fun i hi => (hzi (.inr ⟨i, hi⟩)).le⟩
      · obtain hl | rfl | hl := lt_trichotomy l (s.level j)
        · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hl.trans_le (Fin.le_last _)).ne
          have h₄ := hzi (.inr ⟨i, rfl⟩)
          rw [hj, Sum.elim_inr, Sum.elim_inr, ← Complex.ofReal_sub, Complex.norm_real] at h₄
          exact h₄.not_ge (h₃ i j (Fin.castSucc_lt_iff_succ_le.1 hl))
        · have h₄ := hzi (.inl ⟨j, rfl⟩)
          rw [hj, Sum.elim_inl, Sum.elim_inl, sub_self, norm_zero] at h₄
          exact h₄.false
        · exact hzj j hl.not_ge hj
      · rintro i rfl
        exact hzρ
    · rintro (j | i) n
      · exact le_rfl
      · exact (s.tendstoChain.pos.2 n i).le
    · rintro (j | ⟨i, rfl⟩)
      · simp
      · exact (s.tendstoChain.tendsto_radius i).1
    · intro j (hj : l ≤ s.level j)
      obtain hj | hj := hj.eq_or_lt
      · exact ⟨.inl ⟨j, hj.symm⟩, rfl⟩
      · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hj.trans_le (Fin.le_last _)).ne
        exact ⟨.inr ⟨i, rfl⟩, Fin.castSucc_lt_iff_succ_le.1 hj⟩
    · rintro (j | i) j' hj'
      · obtain rfl := hj'
        simp
      · exact h₂ i j' hj'
    · rintro (j | i)
      · exact LinkCoordinates.carriesNear_letter (fun n => h.isFramedDisc (hu (s.index n))) rfl
          fun _ _ _ => id
      · exact ih i i.2
    · rintro W _ κ letter _ ⟨v', hv', rfl⟩
      refine ⟨s.ends letter (fun i => v' i.succ) l, ?_, hv' l⟩
      rintro (j | i)
      · rfl
      · exact ⟨v', hv', rfl⟩
  have key : P 0 := Fin.reverseInduction (step _ fun i hi => absurd hi i.castSucc_lt_last.ne)
    (fun i ih => step _ fun i' hi => Fin.castSucc_injective _ hi ▸ ih) 0
  have h₃ := LinkCoordinates.CarriesNear.carries (h.isFramedDisc (s.isEndDisc 0)) (fun n => ht n 0)
    (hlim 0) ?_ (hρ 0) (fun j => Fin.zero_le _) key
  · exact h₃.mono fun n h₃ => h₃.mono fun r h₃ W _ κ letter v hv => h₃ κ letter _ ⟨v, hv, rfl⟩
  -- far away there are no punctures
  choose y hy using fun j => h₁ 0 j (Fin.zero_le _)
  have h₄ : ∀ᶠ n : ℕ in atTop, ∀ i : Fin m, i.castSucc = 0 →
      |(s.place n i.succ - s.place n 0) / s.unit n 0| + s.radius n i / s.unit n 0 < n := by
    refine eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi => ?_
    have h₅ := (((hlim 0).tendsto_point (.inr ⟨i, hi⟩)).abs.add
      (hi ▸ (s.tendstoChain.tendsto_radius i).1)).eventually_lt_const (lt_add_one _)
    filter_upwards [h₅, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _] with n h₅ h₆
    exact h₅.trans_le h₆
  filter_upwards [h₄, eventually_all.2 fun j => (hy j).abs.eventually_lt_const (lt_add_one _),
    eventually_all.2 fun j => tendsto_natCast_atTop_atTop.eventually_ge_atTop (|y j| + 1)]
    with n h₄ h₅ h₆ z hz hzn
  have ht₀ := (ht n 0).1
  have hzn' : n * s.unit n 0 < s.unit n 0 * ‖z‖ := hzn
  rw [mul_comm, mul_lt_mul_iff_right₀ ht₀] at hzn'
  refine ⟨hz, fun j hj => ?_, fun i hi => absurd hi i.succ_ne_zero, fun i hi => ?_⟩
  · have h₇ := norm_sub_affine ht₀ z (a (s.index n) j) (s.place n 0)
    rw [hj, sub_self, norm_zero, zero_div, norm_eq_zero, sub_eq_zero] at h₇
    rw [h₇, Complex.norm_real, Real.norm_eq_abs] at hzn'
    linarith [h₅ j, h₆ j]
  · have h₇ := norm_le_norm_sub_add z ((s.place n i.succ - s.place n 0) / s.unit n 0 : ℝ)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_sub_affine ht₀] at h₇
    exact ((div_lt_div_iff_of_pos_right ht₀).1 (by linarith [h₄ i hi])).le

/-- The ends of a disc of a chain in their order. -/
theorem ChainLimit.exists_ends_eq_snoc (s : ChainLimit 𝒯 L R V m T a u c e) {q : ℕ} (l : Fin m)
    (σ : Fin q ≃ {j // s.level j = l.castSucc}) :
    ∃ ψ : Fin (q + 1) ≃ {j // s.level j = l.castSucc} ⊕ {i : Fin m // i.castSucc = l.castSucc},
      ∀ {α : Type} (f : Fin k → α) (g : Fin m → α), (fun i => s.ends f g l.castSucc (ψ i)) =
        (Fin.snoc (fun i => f (σ i)) (g l) : Fin (q + 1) → α) := by
  let ψ : Fin (q + 1) → {j // s.level j = l.castSucc} ⊕ {i : Fin m // i.castSucc = l.castSucc} :=
    Fin.snoc (fun i => .inl (σ i)) (.inr ⟨l, rfl⟩)
  have hψ : Function.Bijective ψ := by
    refine ⟨Fin.snoc_injective_of_injective (Sum.inl_injective.comp σ.injective) (by simp), ?_⟩
    rintro (j | ⟨i, hi⟩)
    · exact ⟨(σ.symm j).castSucc, by simp [ψ]⟩
    · obtain rfl := Fin.castSucc_injective _ hi
      exact ⟨Fin.last q, by simp [ψ]⟩
  exact ⟨.ofBijective ψ hψ, fun f g => funext (Fin.lastCases (by simp [ψ]) fun i => by simp [ψ])⟩

/-- **The word of a chain** is that of the discs of the sequence: each disc has that of the next one
as its last letter. -/
theorem IsFramedSetting.chain_word_eq (h : IsFramedSetting 𝒯 L R V F)
    (s : ChainLimit 𝒯 L R V m T a u c e) (ha : ∀ n, StrictMono (a n))
    (hu : ∀ n, IsEndDisc (T n) L R V (a n) c e (u n)) {B : ℕ → Fin (k + 1) → Fin 3 → ℤ}
    (hB : ∀ n, S.HasClasses (u n) (a n) (fun j => F (e j)) (F c) (B n)) {q : Fin (m + 1) → ℕ}
    (σ : ∀ l, Fin (q l) ≃o {j // s.level j = l})
    {A : ∀ l : Fin m, Fin (q l.castSucc + 1 + 1) → Fin 3 → ℤ}
    (hA : ∀ l : Fin m, S.HasClasses (s.map l.castSucc)
      (Fin.snoc (fun i => s.point (σ _ i)) (s.joint l) : Fin (q l.castSucc + 1) → ℝ)
      (fun i => F ((Fin.snoc (fun i => e (σ _ i)) (s.chord l) : Fin (q l.castSucc + 1) → ι) i))
      (F ((Fin.cons c s.chord : Fin (m + 1) → ι) l.castSucc)) (A l))
    {A' : Fin (q (Fin.last m) + 1) → Fin 3 → ℤ}
    (hA' : S.HasClasses (s.map (Fin.last m)) (fun i => s.point (σ _ i)) (fun i => F (e (σ _ i)))
      (F ((Fin.cons c s.chord : Fin (m + 1) → ι) (Fin.last m))) A') :
    ∀ᶠ n in atTop, ∀ {Y : Type} (y : Fin k → Y) (v : Fin (m + 1) → ChordWord Y),
      v (Fin.last m) = alternatingWord (fun j => ofAdd (A' j 0, A' j 1)) (fun i => y (σ _ i)) →
      (∀ l : Fin m, v l.castSucc = substWord (fun j => ofAdd (A l j 0, A l j 1))
        (Fin.snoc (fun i => chordLetter (y (σ _ i))) (v l.succ) :
          Fin (q l.castSucc + 1) → ChordWord Y)) →
        alternatingWord (fun j => ofAdd (B (s.index n) j 0, B (s.index n) j 1)) y = v 0 := by
  have h₁ (l) : ∃ (N : ℕ) (ψ : Fin N ≃ {j // s.level j = l} ⊕ {i : Fin m // i.castSucc = l})
      (C : Fin (N + 1) → Fin 3 → ℤ), StrictMono (fun k => s.ends s.point s.joint l (ψ k)) ∧
      S.HasClasses (s.map l) (fun k => s.ends s.point s.joint l (ψ k))
        (fun k => F (s.ends e s.chord l (ψ k))) (F ((Fin.cons c s.chord : Fin (m + 1) → ι) l)) C ∧
      ∀ {Y : Type} (y : Fin k → Y) (v : Fin (m + 1) → ChordWord Y),
        v (Fin.last m) = alternatingWord (fun j => ofAdd (A' j 0, A' j 1)) (fun i => y (σ _ i)) →
        (∀ l : Fin m, v l.castSucc = substWord (fun j => ofAdd (A l j 0, A l j 1))
          (Fin.snoc (fun i => chordLetter (y (σ _ i))) (v l.succ) :
            Fin (q l.castSucc + 1) → ChordWord Y)) →
          v l = substWord (fun j => ofAdd (C j 0, C j 1)) fun k =>
            s.ends (fun j => chordLetter (y j)) (fun i => v i.succ) l (ψ k) := by
    refine Fin.lastCases ?_ (fun l => ?_) l
    · have : IsEmpty {i : Fin m // i.castSucc = Fin.last m} :=
        ⟨fun i => i.1.castSucc_lt_last.ne i.2⟩
      refine ⟨_, (σ _).toEquiv.trans (.symm (.sumEmpty _ _)), A', (s.isEndDisc_last ha (σ _)).1,
        hA', fun y v hv _ => ?_⟩
      rw [hv, ← substWord_chordLetter]
      rfl
    · obtain ⟨ψ, hψ⟩ := s.exists_ends_eq_snoc l (σ _).toEquiv
      refine ⟨_, ψ, A l, ?_, ?_, fun y v _ hv => ?_⟩
      · rw [hψ]
        exact (s.isEndDisc_snoc ha l (σ _)).1
      · simp only [hψ, fun i => congrFun (hψ e s.chord) i]
        exact hA l
      · rw [hv, hψ]
        rfl
  choose N ψ C hψ hC hv using h₁
  filter_upwards [h.carries_chain s hu ψ hψ hC] with n hn Y y v h₂ h₃
  have h₄ := (hB (s.index n)).arcWord_eq (ha _) (h.isFramedDisc (hu _)) (Equiv.refl _)
    (fun _ => rfl) (fun _ => rfl) (commute_wordValue 0) (.inl (wordValue_fibre 0 Y))
      (hn.mono fun r hr => hr (wordValue 0 Y) (fun j => (chordLetter (y j), ofAdd 0))
        (fun l => (v l, ofAdd 0)) ?_).frequently
  · rw [arcWord_wordValue] at h₄
    exact congrArg Prod.fst h₄
  · intro l
    have h₅ : (fun i => s.ends (fun j => (chordLetter (y j), ofAdd (0 : ℤ)))
        (fun i => (v i.succ, ofAdd (0 : ℤ))) l (ψ l i)) = fun i =>
          (s.ends (fun j => chordLetter (y j)) (fun i => v i.succ) l (ψ l i), ofAdd (0 : ℤ)) := by
      funext i
      cases ψ l i <;> rfl
    rw [h₅, arcWord_wordValue, ← hv l y v h₂ h₃]
    simp

end KnotContact.Compactness
