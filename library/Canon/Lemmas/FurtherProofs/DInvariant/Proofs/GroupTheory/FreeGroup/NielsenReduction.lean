import Canon.Lemmas.FloerAnalysis.MOV.Proofs.CutJoined
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.GroupTheory.FreeGroup.WhiteheadMove

/-!
# Nielsen's theorem: elementary automorphisms generate

Every automorphism of a free group of finite rank is a product of automorphisms that permute the
letters and of automorphisms `x ↦ x * y` fixing the other generators.

Among all products of an automorphism with elementary ones choose one for which the images of the
letters have least total length and, for that length, least sum of the codes of their first
halves. In such a system no letter image is swallowed by its neighbours in a product, so a product
of `n` of them has length at least `n` and every letter is the image of a letter.

## Main definitions

* `FurtherProofs.DInvariant.FreeGroup.IsElementaryNielsen`

## Main results

* `FurtherProofs.DInvariant.FreeGroup.closure_isElementaryNielsen_eq_top`
-/

namespace FurtherProofs.DInvariant.FreeGroup

open _root_.FreeGroup

open FurtherProofs.DInvariant

variable {α : Type*}

/-- An automorphism that permutes the letters, or multiplies one generator on the right by
another and fixes the rest. -/
def IsElementaryNielsen (φ : MulAut (FreeGroup α)) : Prop :=
  (∃ σ : α × Bool → α × Bool, ∀ l, φ (letterVal l) = letterVal (σ l)) ∨
    ∃ i j : α, i ≠ j ∧ φ (of i) = of i * of j ∧ ∀ x, x ≠ i → φ (of x) = of x

/-- The number whose digits to the given base are the codes of the letters of a word. -/
def wordCode {β : Type*} {B : ℕ} (e : β → Fin B) : List β → ℕ
  | [] => 0
  | x :: L => (e x : ℕ) * B ^ L.length + wordCode e L

section Code

variable {β : Type*} {B : ℕ} {e : β → Fin B}

/-- The code of a word is less than the base to the power of its length. -/
theorem wordCode_lt (L : List β) : wordCode e L < B ^ L.length := by
  induction L with
  | nil => simp [wordCode]
  | cons x L ih =>
    calc wordCode e (x :: L) < (e x : ℕ) * B ^ L.length + B ^ L.length := by
          simpa [wordCode] using ih
      _ = ((e x : ℕ) + 1) * B ^ L.length := by ring
      _ ≤ B * B ^ L.length := Nat.mul_le_mul_right _ (e x).2
      _ = B ^ (x :: L).length := by rw [List.length_cons, pow_succ']

/-- The code of a concatenation is the first code shifted by the length of the second word plus the
second code. -/
theorem wordCode_append (L M : List β) :
    wordCode e (L ++ M) = wordCode e L * B ^ M.length + wordCode e M := by
  induction L with
  | nil => simp [wordCode]
  | cons x L ih =>
    simp only [List.cons_append, wordCode, List.length_append, ih, pow_add]
    ring

/-- Words of one length with equal codes are equal. -/
theorem eq_of_wordCode_eq (he : Function.Injective e) :
    ∀ {L M : List β}, L.length = M.length → wordCode e L = wordCode e M → L = M
  | [], [], _, _ => rfl
  | x :: L, y :: M, hlen, h => by
    simp only [List.length_cons, add_left_inj] at hlen
    simp only [wordCode, ← hlen] at h
    have hL := wordCode_lt (e := e) L
    have hM := wordCode_lt (e := e) M
    rw [← hlen] at hM
    have hxy : (e x : ℕ) = e y := by
      rcases Nat.lt_trichotomy (e x : ℕ) (e y) with hlt | heq | hgt
      · have := Nat.mul_le_mul_right (B ^ L.length) (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul] at this
        omega
      · exact heq
      · have := Nat.mul_le_mul_right (B ^ L.length) (Nat.succ_le_of_lt hgt)
        rw [Nat.succ_mul] at this
        omega
    rw [hxy, Nat.add_left_cancel_iff] at h
    rw [he (Fin.ext hxy), eq_of_wordCode_eq he hlen h]

end Code

section Words

variable [DecidableEq α]

omit [DecidableEq α] in
/-- A letter before a non-empty word and a further word gives a reduced word when both overlaps are
reduced. -/
theorem isReduced_cons_append {x : α × Bool} {a b : List (α × Bool)} (ha : a ≠ [])
    (hxa : FreeGroup.IsReduced (x :: a)) (hab : FreeGroup.IsReduced
        (a ++ b)) : FreeGroup.IsReduced (x :: (a ++ b)) := by
  rcases a with - | ⟨y, a⟩
  · exact absurd rfl ha
  · rw [List.cons_append] at hab ⊢
    exact isReduced_cons_cons.2 ⟨(isReduced_cons_cons.1 hxa).1, hab⟩

/-- The reduced word of a product: a common piece of the two words cancels. -/
theorem exists_cancel_aux : ∀ a b : List (α × Bool), FreeGroup.IsReduced a → FreeGroup.IsReduced b →
    ∃ a' c b', a = a' ++ c ∧ b = invRev c ++ b' ∧ FreeGroup.IsReduced (a' ++ b')
  | [], b, _, hb => ⟨[], [], b, rfl, by simp, hb⟩
  | x :: a, b, ha, hb => by
    obtain ⟨a', c, b', rfl, rfl, hr⟩ := exists_cancel_aux a b (ha.infix ⟨[x], [], by simp⟩) hb
    rcases a' with - | ⟨y, a'⟩
    · rw [List.nil_append] at hr
      rcases b' with - | ⟨z, b'⟩
      · exact ⟨[x], c, [], rfl, by simp, IsReduced.singleton⟩
      · by_cases hz : z = flipLetter x
        · subst hz
          refine ⟨[], x :: c, b', rfl, ?_, hr.infix ⟨[flipLetter x], [], by simp⟩⟩
          simp [invRev, flipLetter]
        · refine ⟨[x], c, z :: b', rfl, rfl, ?_⟩
          rw [List.singleton_append, isReduced_cons_iff]
          exact ⟨fun h hh => by simp only [List.head?_cons, Option.mem_some_iff] at hh; rwa [← hh],
            hr⟩
    · refine ⟨x :: y :: a', c, b', rfl, rfl, ?_⟩
      exact isReduced_cons_append (List.cons_ne_nil _ _) (ha.infix ⟨[], c, by simp⟩) hr

/-- In a product of two reduced words a common middle part cancels. -/
theorem exists_cancel (u v : FreeGroup α) :
    ∃ a c b, u.toWord = a ++ c ∧ v.toWord = invRev c ++ b ∧ (u * v).toWord = a ++ b := by
  obtain ⟨a, c, b, ha, hb, hr⟩ :=
    exists_cancel_aux u.toWord v.toWord isReduced_toWord isReduced_toWord
  refine ⟨a, c, b, ha, hb, ?_⟩
  rw [← mk_toWord (x := u), ← mk_toWord (x := v), ha, hb, ← mul_mk, ← mul_mk,
    ← inv_mk (L := c), mul_assoc, mul_inv_cancel_left, mul_mk, toWord_mk, hr.reduce_eq]

/-- The number of letters that cancel in a product. -/
def overlap (u v : FreeGroup α) : ℕ := (FreeGroup.norm u + FreeGroup.norm v - FreeGroup.norm
    (u * v)) / 2

/-- The overlap is at most both lengths and describes the cancellation in a product. -/
theorem toWord_mul_eq (u v : FreeGroup α) :
    overlap u v ≤ FreeGroup.norm u ∧ overlap u v ≤ FreeGroup.norm v ∧
      FreeGroup.norm (u * v) + 2 * overlap u v = FreeGroup.norm u + FreeGroup.norm v ∧
      v.toWord.take (overlap u v) = invRev (u.toWord.drop (FreeGroup.norm u - overlap u v)) ∧
      (u * v).toWord =
        u.toWord.take (FreeGroup.norm u - overlap u v) ++ v.toWord.drop (overlap u v) := by
  obtain ⟨a, c, b, ha, hb, hab⟩ := exists_cancel u v
  have h1 : FreeGroup.norm u = a.length + c.length := by rw [FreeGroup.norm, ha, List.length_append]
  have h2 : FreeGroup.norm v = c.length + b.length := by rw [FreeGroup.norm, hb, List.length_append,
      invRev_length]
  have h3 : FreeGroup.norm (u * v) = a.length + b.length := by rw [FreeGroup.norm, hab,
      List.length_append]
  have hk : overlap u v = c.length := by rw [overlap]; omega
  have hlen : FreeGroup.norm u - overlap u v = a.length := by omega
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · rw [hlen, ha, hb, hk, List.drop_left, ← invRev_length (L₁ := c), List.take_left]
  · rw [hlen, ha, hb, hk, hab, List.take_left, ← invRev_length (L₁ := c), List.drop_left]

/-- The square of a non-trivial element is longer than it. -/
theorem norm_lt_norm_mul_self {u : FreeGroup α} (hu : u ≠ 1) : FreeGroup.norm u < FreeGroup.norm (u
    * u) := by
  have h := reduceCyclically.reduce_flatten_replicate_succ (isReduced_toWord (x := u)) 1
  have hsq : (u * u).toWord = reduce (List.replicate (1 + 1) u.toWord).flatten := by
    simp [toWord_mul, List.replicate_succ]
  have hc := congrArg List.length (reduceCyclically.conj_conjugator_reduceCyclically u.toWord)
  have hpos : (reduceCyclically u.toWord) ≠ [] := by
    intro h0
    refine hu ?_
    have := reduceCyclically.conj_conjugator_reduceCyclically u.toWord
    rw [h0, List.append_nil] at this
    rw [← mk_toWord (x := u), ← this, ← mul_mk, ← inv_mk, mul_inv_cancel]
  rw [FreeGroup.norm, FreeGroup.norm, hsq, h]
  simp only [List.length_append, invRev_length, List.replicate_succ, List.replicate_zero,
    List.flatten_cons, List.flatten_nil, List.append_nil] at hc ⊢
  have := List.length_pos_iff.2 hpos
  omega

/-- The half of a word that begins it, the middle letter included. -/
def firstHalf (u : FreeGroup α) : List (α × Bool) := u.toWord.take ((FreeGroup.norm u + 1) / 2)

/-- A system of images of the letters in which no image is cancelled by more than half by a
neighbour, nor wholly by its two neighbours. -/
structure IsReducedSystem (Y : α × Bool → FreeGroup α) : Prop where
  ne_one : ∀ l, Y l ≠ 1
  two_mul_overlap_le : ∀ l m, m ≠ flipLetter l →
    2 * overlap (Y l) (Y m) ≤ FreeGroup.norm (Y l) ∧ 2 * overlap (Y l) (Y m) ≤ FreeGroup.norm (Y m)
  overlap_add_lt : ∀ l m r, m ≠ flipLetter l → r ≠ flipLetter m →
    overlap (Y l) (Y m) + overlap (Y m) (Y r) < FreeGroup.norm (Y m)

/-- In a reduced system a product keeps at least one letter of each factor. -/
theorem IsReducedSystem.exists_prefix {Y : α × Bool → FreeGroup α} (hY : IsReducedSystem Y) :
    ∀ (ls : List (α × Bool)) (l : α × Bool), FreeGroup.IsReduced (l :: ls) →
      ∃ (j : ℕ) (R : List (α × Bool)), j ≤ FreeGroup.norm (Y l) ∧ 0 < j ∧
        (∀ r ∈ ls.head?, j = FreeGroup.norm (Y l) - overlap (Y l) (Y r)) ∧
        (ls = [] → j = FreeGroup.norm (Y l)) ∧
        (((l :: ls).map Y).prod).toWord = (Y l).toWord.take j ++ R ∧ ls.length ≤ R.length
  | [], l, _ => by
    refine ⟨FreeGroup.norm (Y l), [], le_rfl, Nat.pos_of_ne_zero fun h => hY.ne_one l
        (FreeGroup.norm_eq_zero.1 h),
      by simp, fun _ => rfl, ?_, le_rfl⟩
    simp [FreeGroup.norm]
  | m :: ls, l, hls => by
    obtain ⟨j, R, hj, -, hhead, hnil, hP, hR⟩ := hY.exists_prefix ls m
      (hls.infix ⟨[l], [], by simp⟩)
    have hm : m ≠ flipLetter l := (isReduced_cons_iff.1 hls).1 m (by simp)
    obtain ⟨hk1, hk2, -, htake, hlm⟩ := toWord_mul_eq (Y l) (Y m)
    set k := overlap (Y l) (Y m)
    have hk := hY.two_mul_overlap_le l m hm
    have hkj : k < j := by
      rcases ls with - | ⟨r, ls⟩
      · rw [hnil rfl]
        have := FreeGroup.norm_eq_zero.not.2 (hY.ne_one m)
        omega
      · have hr : r ≠ flipLetter m :=
          (isReduced_cons_iff.1 (hls.infix (L₁ := m :: r :: ls) ⟨[l], [], by simp⟩)).1 r (by simp)
        have h1 := hY.overlap_add_lt l m r hm hr
        have h2 := hhead r (by simp)
        omega
    have hl0 : FreeGroup.norm (Y l) ≠ 0 := FreeGroup.norm_eq_zero.not.2 (hY.ne_one l)
    refine ⟨FreeGroup.norm (Y l) - k, ((Y m).toWord.take j).drop k ++ R, Nat.sub_le _ _, by omega,
      fun r hr => by
        simp only [List.head?_cons, Option.mem_some_iff] at hr
        rw [← hr], by simp, ?_, ?_⟩
    · set D := ((Y m).toWord.take j).drop k with hD
      have hDne : D ≠ [] := by
        rw [ne_eq, ← List.length_eq_zero_iff, hD, List.length_drop, List.length_take]
        simp only [FreeGroup.norm] at hj hk2 ⊢
        omega
      have hsplit : (Y m).toWord.take j = (Y m).toWord.take k ++ D := by
        conv_lhs => rw [← List.take_append_drop k ((Y m).toWord.take j)]
        rw [List.take_take, min_eq_left hkj.le]
      have hred1 : FreeGroup.IsReduced ((Y l).toWord.take (FreeGroup.norm (Y l) - k) ++ D) := by
        have h := isReduced_toWord (x := Y l * Y m)
        rw [hlm] at h
        refine h.infix ⟨[], (Y m).toWord.drop j, ?_⟩
        rw [List.nil_append, List.append_assoc]
        congr 1
        conv_rhs => rw [← List.take_append_drop j (Y m).toWord]
        rw [List.drop_append_of_le_length]
        simp only [FreeGroup.norm] at hj
        rw [List.length_take]
        omega
      have hred2 : FreeGroup.IsReduced (D ++ R) := by
        have h := isReduced_toWord (x := ((m :: ls).map Y).prod)
        rw [hP, hsplit] at h
        exact h.infix ⟨(Y m).toWord.take k, [], by simp⟩
      rw [List.map_cons, List.prod_cons, ← List.append_assoc]
      conv_lhs => rw [← mk_toWord (x := Y l), ← mk_toWord (x := ((m :: ls).map Y).prod),
        ← List.take_append_drop (FreeGroup.norm (Y l) - k) (Y l).toWord, hP, hsplit, htake]
      simp only [← mul_mk, ← inv_mk, mul_assoc, mul_inv_cancel_left]
      rw [mul_mk, mul_mk, toWord_mk, ← List.append_assoc,
        (hred1.append_overlap hred2 hDne).reduce_eq]
    · rw [List.length_append, List.length_cons, List.length_drop, List.length_take]
      simp only [FreeGroup.norm] at hj
      omega

/-- A product along a reduced word in a reduced system is at least as long as the word. -/
theorem IsReducedSystem.length_le_norm_prod {Y : α × Bool → FreeGroup α}
    (hY : IsReducedSystem Y) {L : List (α × Bool)} (hL : FreeGroup.IsReduced L) :
    L.length ≤ FreeGroup.norm (L.map Y).prod := by
  rcases L with - | ⟨l, ls⟩
  · simp
  · obtain ⟨j, R, hj, hj0, -, -, hP, hR⟩ := hY.exists_prefix ls l hL
    rw [FreeGroup.norm, hP, List.length_append, List.length_take, List.length_cons]
    simp only [FreeGroup.norm] at hj
    omega

end Words

section Generation

variable [DecidableEq α]

/-- The automorphism that multiplies one letter on the right by another letter. -/
theorem exists_transvection {l a : α × Bool} (h : l.1 ≠ a.1) :
    ∃ τ : MulAut (FreeGroup α), τ (letterVal l) = letterVal l * letterVal a ∧
      ∀ k : α × Bool, k.1 ≠ l.1 → τ (letterVal k) = letterVal k := by
  let m : WhiteheadMove α :=
    ⟨{l, a}, a, by simp, by
      simp only [Finset.mem_insert, Finset.mem_singleton, flipLetter_ne, or_false]
      exact fun h' => h (h' ▸ rfl)⟩
  refine ⟨m.aut, ?_, fun k hk => ?_⟩
  · rw [m.aut_letterVal, m.value_of_fst_ne (by exact h)]
    have h1 : flipLetter l ∉ m.set := by
      simp only [m, Finset.mem_insert, Finset.mem_singleton, flipLetter_ne, false_or]
      exact fun h' => h (h' ▸ rfl)
    simp [WhiteheadMove.mult, h1, m]
  · rw [m.aut_letterVal]
    by_cases hka : k.1 = a.1
    · exact m.value_of_fst_eq hka
    · rw [m.value_of_fst_ne (by exact hka)]
      have h1 : k ∉ m.set := by
        simp only [m, Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl)
        exacts [hk rfl, hka rfl]
      have h2 : flipLetter k ∉ m.set := by
        simp only [m, Finset.mem_insert, Finset.mem_singleton]
        rintro (h' | h')
        exacts [hk (h' ▸ rfl), hka (h' ▸ rfl)]
      simp [WhiteheadMove.mult, h1, h2]

/-- Automorphisms that agree on one letter and on all other generators are equal. -/
theorem mulAut_eq_of_transvection {l : α × Bool} {f g : MulAut (FreeGroup α)}
    (hl : f (letterVal l) = g (letterVal l))
    (ho : ∀ k : α × Bool, k.1 ≠ l.1 → f (letterVal k) = g (letterVal k)) : f = g :=
  mulAut_ext_letters fun k => by
    by_cases hk : k.1 = l.1
    · rcases fst_eq_fst_iff.1 hk with rfl | rfl
      · exact hl
      · rw [letterVal_flipLetter, _root_.map_inv, _root_.map_inv, hl]
    · exact ho k hk

/-- Transvections of letters are products of elementary automorphisms. -/
theorem transvection_mem {l a : α × Bool} (h : l.1 ≠ a.1) {τ : MulAut (FreeGroup α)}
    (hl : τ (letterVal l) = letterVal l * letterVal a)
    (ho : ∀ k : α × Bool, k.1 ≠ l.1 → τ (letterVal k) = letterVal k) :
    τ ∈ Subgroup.closure {φ : MulAut (FreeGroup α) | IsElementaryNielsen φ} := by
  set S := Subgroup.closure {φ : MulAut (FreeGroup α) | IsElementaryNielsen φ}
  -- both exponents positive
  have hpos : ∀ (x y : α) (τ : MulAut (FreeGroup α)), x ≠ y →
      τ (of x) = of x * of y → (∀ z, z ≠ x → τ (of z) = of z) → τ ∈ S := fun x y τ hxy h1 h2 =>
    Subgroup.subset_closure (Or.inr ⟨x, y, hxy, h1, h2⟩)
  -- an arbitrary second letter
  have hright : ∀ (x : α) (a : α × Bool) (τ : MulAut (FreeGroup α)), x ≠ a.1 →
      τ (of x) = of x * letterVal a →
      (∀ k : α × Bool, k.1 ≠ x → τ (letterVal k) = letterVal k) → τ ∈ S := by
    rintro x ⟨y, b⟩ τ hxy h1 h2
    cases b
    · obtain ⟨σ, hσl, hσo⟩ := exists_transvection (l := (x, true)) (a := (y, true)) hxy
      have hσ : σ ∈ S := hpos x y σ hxy hσl fun z hz => hσo (z, true) hz
      have : τ = σ⁻¹ := by
        refine eq_inv_of_mul_eq_one_left (mulAut_eq_of_transvection (l := (x, true)) ?_ ?_)
        · rw [MulAut.mul_apply, hσl, MulAut.one_apply, _root_.map_mul, h2 (y, true) (Ne.symm hxy)]
          change τ (of x) * _ = _
          rw [h1, mul_assoc, show ((y, false) : α × Bool) = flipLetter (y, true) from rfl,
            letterVal_flipLetter, inv_mul_cancel, mul_one]
          rfl
        · intro k hk
          rw [MulAut.mul_apply, hσo k hk, MulAut.one_apply, h2 k hk]
      exact this ▸ S.inv_mem hσ
    · exact hpos x y τ hxy h1 fun z hz => h2 (z, true) hz
  rcases l with ⟨x, b⟩
  cases b
  · -- conjugate by the inversion of `x`
    let σ : α × Bool → α × Bool := fun k => if k.1 = x then flipLetter k else k
    have hσσ : ∀ k, σ (σ k) = k := fun ⟨y, b⟩ => by
      by_cases hk : y = x
      · subst hk
        simp [σ, flipLetter]
      · simp [σ, hk]
    have hσflip : ∀ k, σ (flipLetter k) = flipLetter (σ k) := fun k => by
      by_cases hk : k.1 = x <;> simp [σ, hk, flipLetter]
    have hlift : ∀ k, liftLetters (letterVal ∘ σ) (letterVal k) = letterVal (σ k) := fun k =>
      liftLetters_letterVal (fun k => by simp [hσflip]) k
    let ι : MulAut (FreeGroup α) := autOfLetters (letterVal ∘ σ) (letterVal ∘ σ)
      (fun y => by simp only [Function.comp_apply, hlift, hσσ]; rfl)
      (fun y => by simp only [Function.comp_apply, hlift, hσσ]; rfl)
    have hι : ∀ k, ι (letterVal k) = letterVal (σ k) := fun k => by
      rw [autOfLetters_apply, hlift]
    have hιmem : ι ∈ S := Subgroup.subset_closure (Or.inl ⟨σ, hι⟩)
    have hιι : ι * ι = 1 := mulAut_ext_letters fun k => by
      rw [MulAut.mul_apply, hι, hι, hσσ, MulAut.one_apply]
    have ha : ι (letterVal a) = letterVal a := by rw [hι]; simp [σ, Ne.symm h]
    have hmem : ι * τ * ι ∈ S := by
      refine hright x a _ h ?_ ?_
      · change ι (τ (ι (letterVal (x, true)))) = _
        rw [hι, show σ (x, true) = (x, false) by simp [σ, flipLetter], hl, _root_.map_mul, hι, ha]
        simp [σ, flipLetter, letterVal]
        rfl
      · intro k hk
        rw [MulAut.mul_apply, MulAut.mul_apply, hι k, show σ k = k by simp [σ, hk], ho k hk, hι,
          show σ k = k by simp [σ, hk]]
    have : τ = ι * (ι * τ * ι) * ι := by
      simp [← mul_assoc, hιι]
      simp [mul_assoc, hιι]
    rw [this]
    exact S.mul_mem (S.mul_mem hιmem hmem) hιmem
  · exact hright x a τ h hl ho

variable [Fintype α]

/-- The total length of the images of the letters, and the sum of the codes of their first
halves. -/
def systemSize {B : ℕ} (e : α × Bool → Fin B) (φ : MulAut (FreeGroup α)) : ℕ ×ₗ ℕ :=
  toLex (∑ l, FreeGroup.norm (φ (letterVal l)), ∑ l, wordCode e (firstHalf (φ (letterVal l))))

/-- A sum over letters falls when only the terms at one pair of inverse letters change and their sum
falls. -/
theorem sum_lt_sum_of_pair {f g : α × Bool → ℕ} {l : α × Bool}
    (ho : ∀ k : α × Bool, k.1 ≠ l.1 → g k = f k)
    (h : g l + g (flipLetter l) < f l + f (flipLetter l)) : ∑ k, g k < ∑ k, f k := by
  have hsplit : ∀ F : α × Bool → ℕ,
      ∑ k, F k = F l + F (flipLetter l) +
        ∑ k ∈ (Finset.univ.erase l).erase (flipLetter l), F k := fun F => by
    rw [← Finset.add_sum_erase _ F (Finset.mem_univ l), ← Finset.add_sum_erase _ F
      (Finset.mem_erase.2 ⟨flipLetter_ne l, Finset.mem_univ _⟩), add_assoc]
  have hrest : ∀ k ∈ (Finset.univ.erase l).erase (flipLetter l), g k = f k := fun k hk => by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    exact ho k fun hk' => (fst_eq_fst_iff.1 hk').elim hk.2 hk.1
  rw [hsplit f, hsplit g, Finset.sum_congr rfl hrest]
  exact Nat.add_lt_add_right h _

/-- An automorphism of least size in its class gives a reduced system. -/
theorem isReducedSystem_of_minimal {B : ℕ} {e : α × Bool → Fin B} (he : Function.Injective e)
    (φ : MulAut (FreeGroup α))
    (hmin : ∀ τ ∈ Subgroup.closure {φ : MulAut (FreeGroup α) | IsElementaryNielsen φ},
      ¬systemSize e (φ * τ) < systemSize e φ) :
    IsReducedSystem fun l => φ (letterVal l) := by
  set Y : α × Bool → FreeGroup α := fun l => φ (letterVal l) with hYdef
  have hne : ∀ l, Y l ≠ 1 := fun l => by simp [hYdef]
  have hflip : ∀ l, Y (flipLetter l) = (Y l)⁻¹ := fun l => by simp [hYdef]
  -- no transvection shortens
  have hlen : ∀ l a : α × Bool, l.1 ≠ a.1 → FreeGroup.norm (Y l) ≤ FreeGroup.norm (Y l * Y a) := by
    intro l a hla
    by_contra! hlt
    obtain ⟨τ, hτl, hτo⟩ := exists_transvection hla
    refine hmin τ (transvection_mem hla hτl hτo) (Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_))
    refine sum_lt_sum_of_pair (l := l) (fun k hk => by rw [MulAut.mul_apply, hτo k hk]) ?_
    rw [MulAut.mul_apply, MulAut.mul_apply, letterVal_flipLetter, _root_.map_inv, hτl,
      _root_.map_inv, _root_.map_inv, _root_.map_mul, norm_inv_eq, norm_inv_eq]
    simp only [hYdef] at hlt
    omega
  have hN1 : ∀ l m, m ≠ flipLetter l →
      2 * overlap (Y l) (Y m) ≤ FreeGroup.norm (Y l) ∧ 2 * overlap (Y l) (Y m) ≤ FreeGroup.norm (Y
          m) := by
    intro l m hm
    have hk := (toWord_mul_eq (Y l) (Y m)).2.2.1
    by_cases hlm : l.1 = m.1
    · have e : m = l := (fst_eq_fst_iff.1 hlm.symm).resolve_right hm
      rw [e] at hk ⊢
      have := norm_lt_norm_mul_self (hne l)
      omega
    · have h1 := hlen l m hlm
      have h2 := hlen (flipLetter m) (flipLetter l) (Ne.symm hlm)
      rw [hflip, hflip, ← mul_inv_rev, norm_inv_eq, norm_inv_eq] at h2
      omega
  -- no transvection lowers the code of the first halves
  have htie : ∀ (m r : α × Bool) (p q b : List (α × Bool)), m.1 ≠ r.1 →
      (Y m).toWord = p ++ invRev q → (Y r).toWord = q ++ b → p.length = q.length →
      2 * q.length ≤ FreeGroup.norm (Y r) → (Y m * Y r).toWord = p ++ b →
      ¬wordCode e p < wordCode e q := by
    intro m r p q b hmr _ hr hpq hq hmr' hlt
    obtain ⟨τ, hτl, hτo⟩ :=
      exists_transvection (l := flipLetter r) (a := flipLetter m) (Ne.symm hmr)
    have hnew : (φ * τ) (letterVal (flipLetter r)) = (Y m * Y r)⁻¹ := by
      rw [MulAut.mul_apply, hτl, _root_.map_mul, mul_inv_rev, ← hflip, ← hflip]
    have hnew' : (φ * τ) (letterVal r) = Y m * Y r := by
      rw [← inv_inj, ← hnew, letterVal_flipLetter, _root_.map_inv]
    have hnorm : FreeGroup.norm (Y m * Y r) = FreeGroup.norm (Y r) := by
      simp only [FreeGroup.norm, hmr', hr, List.length_append, hpq]
    refine hmin τ (transvection_mem (l := flipLetter r) (a := flipLetter m) (Ne.symm hmr) hτl hτo)
      (Prod.Lex.toLex_lt_toLex.2 (Or.inr ?_))
    refine ⟨?_, ?_⟩
    · refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k.1 = r.1
      · rcases fst_eq_fst_iff.1 hk with rfl | rfl
        · rw [hnew', hnorm]
        · rw [hnew, norm_inv_eq, hnorm]
          change _ = FreeGroup.norm (Y (flipLetter r))
          rw [hflip, norm_inv_eq]
      · rw [MulAut.mul_apply, hτo k (by simpa [flipLetter] using hk)]
    · refine sum_lt_sum_of_pair (l := r)
        (fun k hk => by rw [MulAut.mul_apply, hτo k (by simpa [flipLetter] using hk)]) ?_
      change _ < wordCode e (firstHalf (Y r)) + wordCode e (firstHalf (Y (flipLetter r)))
      rw [hnew', hnew, hflip]
      simp only [FreeGroup.norm] at hq hnorm
      rw [hr, List.length_append] at hq
      have hin : firstHalf (Y m * Y r)⁻¹ = firstHalf (Y r)⁻¹ := by
        simp only [firstHalf, FreeGroup.norm, toWord_inv, invRev_length, hmr', hr, invRev_append,
          List.length_append]
        have hle : (p.length + b.length + 1) / 2 ≤ (invRev b).length := by
          rw [invRev_length]
          omega
        have hle' : (q.length + b.length + 1) / 2 ≤ (invRev b).length := hpq ▸ hle
        rw [add_comm b.length, add_comm b.length, List.take_append_of_le_length hle,
          List.take_append_of_le_length hle', hpq]
      rw [hin]
      refine Nat.add_lt_add_right ?_ _
      simp only [firstHalf, FreeGroup.norm, hnorm]
      rw [hmr', hr, List.length_append]
      have hple : p.length ≤ (q.length + b.length + 1) / 2 := by omega
      have hqle : q.length ≤ (q.length + b.length + 1) / 2 := by omega
      rw [List.take_append, List.take_append, List.take_of_length_le hple,
        List.take_of_length_le hqle, wordCode_append, wordCode_append, hpq]
      refine Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hlt ?_) _
      exact pow_pos (Nat.zero_lt_of_lt (e r).2) _
  refine ⟨hne, hN1, fun l m r hm hr => ?_⟩
  by_contra! hge
  have h1 := hN1 l m hm
  have h2 := hN1 m r hr
  have hm0 : FreeGroup.norm (Y m) ≠ 0 := FreeGroup.norm_eq_zero.not.2 (hne m)
  obtain ⟨-, -, hl3, hlm, hlm'⟩ := toWord_mul_eq (Y l) (Y m)
  obtain ⟨-, -, hr3, hmr, hmr'⟩ := toWord_mul_eq (Y m) (Y r)
  have hlm1 : m.1 ≠ l.1 := fun h => by
    rw [(fst_eq_fst_iff.1 h).resolve_right hm] at h1 h2 hge hl3 hr3 hm0
    have := norm_lt_norm_mul_self (hne l)
    omega
  have hmr1 : m.1 ≠ r.1 := fun h => by
    rw [(fst_eq_fst_iff.1 h.symm).resolve_right hr] at h2 hge hr3
    have := norm_lt_norm_mul_self (hne m)
    omega
  set k := overlap (Y m) (Y r) with hk
  have hk' : overlap (Y l) (Y m) = k := by omega
  have hkm : FreeGroup.norm (Y m) - k = k := by omega
  rw [hkm] at hmr hmr'
  rw [hk'] at hlm hlm'
  set p := (Y m).toWord.take k with hp
  set c := (Y m).toWord.drop k with hc
  have hY : (Y m).toWord = p ++ c := (List.take_append_drop _ _).symm
  have hpl : p.length = k := by
    rw [hp, List.length_take]
    simp only [FreeGroup.norm] at hkm
    omega
  have hcl : c.length = k := by
    rw [hc, List.length_drop]
    simp only [FreeGroup.norm] at hkm
    omega
  have hne' : p ≠ invRev c := fun h => hne m (by
    rw [← mk_toWord (x := Y m), hY, h, ← mul_mk, ← inv_mk, inv_mul_cancel])
  have hrw : (Y r).toWord = invRev c ++ (Y r).toWord.drop k := by
    conv_lhs => rw [← List.take_append_drop k (Y r).toWord]
    rw [hmr]
  have hge1 := htie m r p (invRev c) _ hmr1 (by rw [invRev_invRev]; exact hY) hrw
    (by rw [invRev_length, hpl, hcl]) (by rw [invRev_length, hcl]; omega) hmr'
  -- the same for the reversed triple
  set u := (Y l).toWord.take (FreeGroup.norm (Y l) - k) with hu
  have hl' : (Y l).toWord = u ++ invRev p := by
    conv_lhs => rw [← List.take_append_drop (FreeGroup.norm (Y l) - k) (Y l).toWord]
    rw [hlm, invRev_invRev]
  have hge2 := htie (flipLetter m) (flipLetter l) (invRev c) p (invRev u) hlm1
    (by rw [hflip, toWord_inv, hY, invRev_append])
    (by rw [hflip, toWord_inv, hl', invRev_append, invRev_invRev])
    (by rw [invRev_length, hpl, hcl]) (by rw [hflip, norm_inv_eq, hpl]; omega)
    (by rw [hflip, hflip, ← mul_inv_rev, toWord_inv, hlm', invRev_append])
  refine hne' (eq_of_wordCode_eq he (by rw [invRev_length, hpl, hcl]) ?_)
  omega

omit [DecidableEq α] [Fintype α] in
/-- Nielsen's theorem: elementary automorphisms generate the automorphism group of a free group
of finite rank. -/
theorem closure_isElementaryNielsen_eq_top [Finite α] :
    Subgroup.closure {φ : MulAut (FreeGroup α) | IsElementaryNielsen φ} = ⊤ := by
  classical
  have := Fintype.ofFinite α
  rw [eq_top_iff]
  intro φ _
  set S := Subgroup.closure {φ : MulAut (FreeGroup α) | IsElementaryNielsen φ}
  set e := Fintype.equivFin (α × Bool)
  obtain ⟨_, ⟨s, hs, rfl⟩, hmin⟩ := wellFounded_lt.has_min
    ((fun s => systemSize e (φ * s)) '' (S : Set (MulAut (FreeGroup α))))
    ⟨_, 1, S.one_mem, rfl⟩
  have hY := isReducedSystem_of_minimal (e := e) e.injective (φ * s) fun τ hτ hlt =>
    hmin _ ⟨s * τ, S.mul_mem hs hτ, rfl⟩ (by simpa only [mul_assoc] using hlt)
  -- the preimage of a letter is a letter
  have hletter : ∀ l, ∃ k, (φ * s)⁻¹ (letterVal l) = letterVal k := by
    intro l
    set z := (φ * s)⁻¹ (letterVal l) with hz
    have happ : (φ * s) z = letterVal l := by simp [hz]
    have hlen : z.toWord.length ≤ FreeGroup.norm (letterVal l) := by
      have h := hY.length_le_norm_prod (isReduced_toWord (x := z))
      have h2 : (φ * s) (mk z.toWord) =
          (z.toWord.map fun k => (φ * s) (letterVal k)).prod :=
        map_mk_eq_prod (φ * s).toMonoidHom z.toWord
      rwa [← h2, mk_toWord, happ] at h
    have hl : FreeGroup.norm (letterVal l) = 1 := by simp [FreeGroup.norm, letterVal, toWord_mk]
    rw [hl] at hlen
    match hw : z.toWord, hlen with
    | [], _ =>
      refine absurd ?_ (letterVal_ne_one l)
      rw [← happ, toWord_eq_nil_iff.1 hw, _root_.map_one]
    | [k], _ => exact ⟨k, by rw [← mk_toWord (x := z), hw]; rfl⟩
  choose σ hσ using hletter
  have h1 : (φ * s)⁻¹ ∈ S := Subgroup.subset_closure (Or.inl ⟨σ, hσ⟩)
  rw [Subgroup.inv_mem_iff] at h1
  exact (S.mul_mem_cancel_right hs).1 h1

end Generation

end FurtherProofs.DInvariant.FreeGroup
