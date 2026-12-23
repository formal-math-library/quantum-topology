/-
The four-term relation for words on lines and for chord diagrams on strands.
-/
import Canon.Lemmas.Links2.ChordWord.Strand
import Canon.Lemmas.StrandChord.RawFourTerm

/-!
# The four-term relation for words and for diagrams on strands

A configuration of the four-term relation is given by words in which one end of a chord is missing.
Putting it in at the four places next to the ends of the fixed chord gives four chord diagrams. On
lines they are the four diagrams of a four-term relation of the library's chord diagrams on strands,
and every relation there comes from such a configuration.

## Main results

* `Published2.ChordWord.isFourTermQuad_strand_insert`: the four diagrams of a configuration.
* `Published2.ChordWord.exists_strand_insert_eq_fourTerm`: every relation comes from one.
-/

namespace Published2.ChordWord

open StrandChord

variable {L α : Type*} [DecidableEq L]

/-- The places of the letters after a letter is put into the word of the line `c` at the place
`j`. -/
def shift (c : L) (j : ℕ) (x : L × ℕ) : L × ℕ :=
  (x.1, if x.1 = c ∧ j ≤ x.2 then x.2 + 1 else x.2)

/-- The letters after the letter `b` is put into the word of the line `c` at the place `j`. -/
theorem letter_update {v : L → List α} {c : L} {j : ℕ} (hj : j ≤ (v c).length) {a b : α}
    {z : L × ℕ} : letter (Function.update v c ((v c).insertIdx j b)) z = some a ↔
      (∃ x, shift c j x = z ∧ letter v x = some a) ∨ z = (c, j) ∧ b = a := by
  obtain ⟨l, i⟩ := z
  simp only [letter, shift, Prod.exists, Prod.mk.injEq]
  by_cases hl : l = c
  · subst hl
    rw [Function.update_self, List.getElem?_insertIdx]
    constructor
    · intro h
      rcases lt_trichotomy i j with h1 | rfl | h1
      · rw [if_pos h1] at h
        exact .inl ⟨l, i, ⟨rfl, if_neg fun h2 => h1.not_ge h2.2⟩, h⟩
      · rw [if_neg (lt_irrefl _), if_pos rfl, if_pos hj] at h
        exact .inr ⟨⟨rfl, rfl⟩, Option.some_inj.1 h⟩
      · rw [if_neg h1.not_gt, if_neg h1.ne'] at h
        exact .inl ⟨l, i - 1, ⟨rfl, by rw [if_pos ⟨rfl, by omega⟩]; omega⟩, h⟩
    · rintro (⟨_, i', ⟨rfl, rfl⟩, h⟩ | ⟨⟨-, rfl⟩, rfl⟩)
      · split_ifs <;> first | omega | simp_all
      · simp [hj]
  · rw [Function.update_of_ne hl]
    constructor
    · exact fun h => .inl ⟨l, i, ⟨rfl, if_neg fun h2 => hl h2.1⟩, h⟩
    · rintro (⟨_, i', ⟨rfl, rfl⟩, h⟩ | ⟨⟨rfl, -⟩, -⟩)
      · rwa [if_neg fun h2 => hl h2.1]
      · exact absurd rfl hl

/-- Different places go to different places. -/
theorem shift_injective (c : L) (j : ℕ) : Function.Injective (shift c j) := by
  rintro ⟨l, i⟩ ⟨l', i'⟩ h
  simp only [shift, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  by_cases hl : l = c
  · simp only [hl, true_and] at h
    split_ifs at h <;> simp only [Prod.mk.injEq, true_and] <;> omega
  · simpa only [hl, false_and, if_false, Prod.mk.injEq, true_and] using h

/-- The shift keeps the order of the places on a line. -/
theorem lt_of_shift_lt {c : L} {j : ℕ} {x y : L × ℕ} (h : x.1 = y.1)
    (hs : (shift c j x).2 < (shift c j y).2) : x.2 < y.2 := by
  by_cases hc : y.1 = c
  · simp only [shift, h, hc, true_and] at hs
    split_ifs at hs <;> omega
  · simpa [shift, h, hc] using hs

/-- The shift on the line of the new letter. -/
theorem shift_snd (c : L) (j i : ℕ) : (shift c j (c, i)).2 = if j ≤ i then i + 1 else i := by
  simp [shift]

/-- The place of the new letter is not the place of an old one. -/
theorem shift_ne (c : L) (j : ℕ) (x : L × ℕ) : shift c j x ≠ (c, j) := by
  intro h
  simp only [shift, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  split_ifs at h2 with h3
  · omega
  · exact h3 ⟨h1, h2.ge⟩

omit [DecidableEq L] in
/-- The chords of the image of a raw chord set. -/
theorem mk_mem_image_map {M : Type*} [DecidableEq M] {T : Finset (Sym2 (L × ℕ))}
    {φ : L × ℕ → M × ℕ} {x y : M × ℕ} : s(x, y) ∈ T.image (Sym2.map φ) ↔
      ∃ u v, s(u, v) ∈ T ∧ φ u = x ∧ φ v = y := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨u, v⟩, h, e⟩
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨u, v, h, rfl, rfl⟩, ⟨v, u, Sym2.eq_swap ▸ h, rfl, rfl⟩]
  · rintro ⟨u, v, h, rfl, rfl⟩
    exact ⟨_, h, rfl⟩

variable [DecidableEq α] [Fintype L] [Fintype α]

/-- The chords after a new letter is put into the words. -/
theorem chordSet_update_of_forall_ne {v : L → List α} {c : L} {j : ℕ} (hj : j ≤ (v c).length)
    {b : α} (hb : ∀ x, letter v x ≠ some b) : chordSet (Function.update v c ((v c).insertIdx j b)) =
      (chordSet v).image (Sym2.map (shift c j)) := by
  ext ⟨x, y⟩
  refine mk_mem_chordSet.trans (Iff.trans ?_ mk_mem_image_map.symm)
  simp only [mk_mem_chordSet, letter_update hj]
  constructor
  · rintro ⟨hxy, a, ⟨x, rfl, hx⟩ | ⟨rfl, rfl⟩, ⟨y, rfl, hy⟩ | ⟨rfl, e⟩⟩
    · exact ⟨x, y, ⟨fun h => hxy (h ▸ rfl), a, hx, hy⟩, rfl, rfl⟩
    · exact absurd (e ▸ hx) (hb x)
    · exact absurd hy (hb y)
    · exact absurd rfl hxy
  · rintro ⟨x, y, ⟨hxy, a, hx, hy⟩, rfl, rfl⟩
    exact ⟨(shift_injective c j).ne hxy, a, .inl ⟨x, rfl, hx⟩, .inl ⟨y, rfl, hy⟩⟩

/-- The chords after the second end of a chord `b` is put into the words. -/
theorem chordSet_update {v : L → List α} {c : L} {j : ℕ} (hj : j ≤ (v c).length) {b : α}
    {x₀ : L × ℕ} (hb : ∀ x, letter v x = some b ↔ x = x₀) :
    chordSet (Function.update v c ((v c).insertIdx j b)) =
      insert s(shift c j x₀, (c, j)) ((chordSet v).image (Sym2.map (shift c j))) := by
  ext ⟨x, y⟩
  refine mk_mem_chordSet.trans (Iff.trans ?_ (Finset.mem_insert.trans
    (or_congr_right mk_mem_image_map)).symm)
  simp only [mk_mem_chordSet, letter_update hj]
  constructor
  · rintro ⟨hxy, a, ⟨x, rfl, hx⟩ | ⟨rfl, rfl⟩, ⟨y, rfl, hy⟩ | ⟨rfl, e⟩⟩
    · exact .inr ⟨x, y, ⟨fun h => hxy (h ▸ rfl), a, hx, hy⟩, rfl, rfl⟩
    · exact .inl (by rw [(hb x).1 (e ▸ hx)])
    · exact .inl (by rw [(hb y).1 hy]; exact Sym2.eq_swap)
    · exact absurd rfl hxy
  · rintro (h | ⟨x, y, ⟨hxy, a, hx, hy⟩, rfl, rfl⟩)
    · have h1 := shift_ne c j x₀
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h1, b, .inl ⟨x₀, rfl, (hb x₀).2 rfl⟩, .inr ⟨rfl, rfl⟩⟩
      · exact ⟨h1.symm, b, .inr ⟨rfl, rfl⟩, .inl ⟨x₀, rfl, (hb x₀).2 rfl⟩⟩
    · exact ⟨(shift_injective c j).ne hxy, a, .inl ⟨x, rfl, hx⟩, .inl ⟨y, rfl, hy⟩⟩

section FourTerm

variable {C : Type*} [Fintype C] [DecidableEq C]

omit [Fintype α] in
/-- The words on the lines after the missing end is put in. -/
theorem insert_word_comp_inl (T : FourTermData L C α) (c : L)
    (j : Fin ((T.word (.inl c)).length + 1)) : (T.insert (.inl c) j).word ∘ .inl =
      Function.update (T.word ∘ .inl) c (((T.word ∘ .inl) c).insertIdx j T.moving) :=
  Function.update_comp_eq_of_injective _ Sum.inl_injective _ _

variable [IsEmpty C]

/-- The diagram with the missing end put in, in terms of heights of the ends. -/
theorem strand_insert (T : FourTermData L C α) (c : L) (j : Fin ((T.word (.inl c)).length + 1))
    {x₀ : L × ℕ} (hx₀ : ∀ x, letter (T.word ∘ .inl) x = some T.moving ↔ x = x₀) {f : L × ℕ → ℕ}
    (hf : ∀ x y, y.2 < (T.word (.inl y.1)).length → x.1 = y.1 → x.2 < y.2 → f x < f y) {y : ℕ}
    (h1 : ∀ i < j.1, f (c, i) < y)
    (h2 : ∀ i, j.1 ≤ i → i < (T.word (.inl c)).length → y < f (c, i)) :
    (T.insert (.inl c) j).strand = .ofRaw (insert s((x₀.1, f x₀), (c, y))
      ((chordSet (T.word ∘ .inl)).image (Sym2.map fun x => (x.1, f x)))) := by
  have hj : j.1 ≤ ((T.word ∘ Sum.inl) c).length := Nat.le_of_lt_succ j.2
  let ψ : L × ℕ → L × ℕ := Function.extend (shift c j) (fun x => (x.1, f x)) fun _ => (c, y)
  have hψ : ∀ x, ψ (shift c j x) = (x.1, f x) := (shift_injective c j).extend_apply _ _
  have hψ' : ψ (c, j.1) = (c, y) := Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => shift_ne c j x hx
  have hc : (T.insert (.inl c) j).strand.chords = insert s(shift c j x₀, (c, j.1))
      ((chordSet (T.word ∘ .inl)).image (Sym2.map (shift c j))) :=
    (congrArg chordSet (insert_word_comp_inl T c j)).trans (chordSet_update hj hx₀)
  have himage : (T.insert (.inl c) j).strand.chords.image (Sym2.map ψ) =
      insert s((x₀.1, f x₀), (c, y))
        ((chordSet (T.word ∘ .inl)).image (Sym2.map fun x => (x.1, f x))) := by
    rw [hc, Finset.image_insert, Raw.image_image_map, Sym2.map_mk, hψ, hψ']
    exact congrArg (fun φ => insert _ (Finset.image (Sym2.map φ) _)) (funext hψ)
  have hz : ∀ z ∈ Raw.points (T.insert (.inl c) j).strand.chords,
      (∃ x, shift c j x = z ∧ x.2 < (T.word (.inl x.1)).length) ∨ z = (c, j.1) := fun z hz => by
    obtain ⟨a, ha⟩ := (lt_length_iff (v := (T.insert (.inl c) j).word ∘ .inl)).1
      ((mem_points_chordSet _).1 hz)
    rw [insert_word_comp_inl, letter_update hj] at ha
    exact ha.imp (fun ⟨x, hx, h⟩ => ⟨x, hx, (lt_length_iff (v := T.word ∘ .inl)).2 ⟨a, h⟩⟩)
      And.left
  rw [← himage, Diagram.ofRaw_image (Diagram.isValid_chords _), Diagram.ofRaw_chords]
  · intro z h
    rcases hz z h with ⟨x, rfl, -⟩ | rfl
    exacts [(hψ x).symm ▸ rfl, hψ'.symm ▸ rfl]
  · intro z hz1 z' hz2 h3 h4
    rcases hz z hz1 with ⟨x, rfl, hx⟩ | rfl <;> rcases hz z' hz2 with ⟨x', rfl, hx'⟩ | rfl
    · rw [hψ, hψ]
      exact hf x x' hx' h3 (lt_of_shift_lt h3 h4)
    · obtain ⟨l, i⟩ := x
      obtain rfl : l = c := h3
      rw [hψ, hψ']
      refine h1 i (lt_of_not_ge fun h5 => ?_)
      rw [shift_snd, if_pos h5] at h4
      omega
    · obtain ⟨l, i⟩ := x'
      obtain rfl : c = l := h3
      rw [hψ, hψ']
      refine h2 i (le_of_not_gt fun h5 => ?_) hx'
      rw [shift_snd, if_neg h5.not_ge] at h4
      omega
    · exact absurd h4 (lt_irrefl _)

/-- The four diagrams with the missing end next to the ends `p` and `q` of the fixed chord, in terms
of even heights of the ends. -/
theorem strand_insert_eq_rawFourTerm (T : FourTermData L C α) {x₀ : L × ℕ}
    (hx₀ : ∀ x, letter (T.word ∘ .inl) x = some T.moving ↔ x = x₀) {f : L × ℕ → ℕ}
    (hf : ∀ x y, y.2 < (T.word (.inl y.1)).length → x.1 = y.1 → x.2 < y.2 → f x < f y)
    (he : ∀ x, x.2 < (T.word (.inl x.1)).length → f x % 2 = 0) {c₁ c₂ : L}
    (i₁ : Fin (T.word (.inl c₁)).length) (i₂ : Fin (T.word (.inl c₂)).length)
    (h₁ : 0 < f (c₁, i₁)) (h₂ : 0 < f (c₂, i₂)) :
    ![(T.insert (.inl c₁) i₁.castSucc).strand, (T.insert (.inl c₁) i₁.succ).strand,
        (T.insert (.inl c₂) i₂.castSucc).strand, (T.insert (.inl c₂) i₂.succ).strand] =
      Diagram.rawFourTerm ((chordSet (T.word ∘ .inl)).image (Sym2.map fun x => (x.1, f x)))
        (c₁, f (c₁, i₁)) (c₂, f (c₂, i₂)) (x₀.1, f x₀) := by
  have hb : ∀ {c : L} (i : Fin (T.word (.inl c)).length), 0 < f (c, i) →
      (T.insert (.inl c) i.castSucc).strand = .ofRaw (insert s((x₀.1, f x₀), (c, f (c, i) - 1))
        ((chordSet (T.word ∘ .inl)).image (Sym2.map fun x => (x.1, f x)))) := fun {c} i hi => by
    refine strand_insert T c _ hx₀ hf (fun k hk => ?_) fun k hk hk' => ?_
    · have h3 := hf (c, k) (c, i) i.2 rfl hk
      have h4 := he (c, k) (hk.trans i.2)
      have h5 := he (c, i) i.2
      omega
    · rcases (show i.1 ≤ k from hk).eq_or_lt with rfl | h3
      · omega
      · have h4 := hf (c, i) (c, k) hk' rfl h3
        omega
  have ha : ∀ {c : L} (i : Fin (T.word (.inl c)).length),
      (T.insert (.inl c) i.succ).strand = .ofRaw (insert s((x₀.1, f x₀), (c, f (c, i) + 1))
        ((chordSet (T.word ∘ .inl)).image (Sym2.map fun x => (x.1, f x)))) := fun {c} i => by
    refine strand_insert T c _ hx₀ hf (fun k hk => ?_) fun k hk hk' => ?_
    · rcases (Nat.lt_succ_iff.1 (show k < i.1 + 1 from hk)).eq_or_lt with rfl | h3
      · omega
      · have h4 := hf (c, k) (c, i) i.2 rfl h3
        omega
    · have h3 := hf (c, i) (c, k) hk' rfl hk
      have h4 := he (c, k) hk'
      have h5 := he (c, i) i.2
      omega
  rw [hb i₁ h₁, hb i₂ h₂, ha, ha]
  rfl

/-- The four diagrams of a configuration on lines form a quadruple of the four-term relation. -/
theorem isFourTermQuad_strand_insert (T : FourTermData L C α) {c₁ c₂ : L}
    {i₁ : Fin (T.word (.inl c₁)).length} {i₂ : Fin (T.word (.inl c₂)).length}
    (h₁ : (T.word (.inl c₁))[i₁] = T.fixed) (h₂ : (T.word (.inl c₂))[i₂] = T.fixed)
    (hne : (c₁, i₁.1) ≠ (c₂, i₂.1)) : Diagram.IsFourTermQuad
      ![(T.insert (.inl c₁) i₁.castSucc).strand, (T.insert (.inl c₁) i₁.succ).strand,
        (T.insert (.inl c₂) i₂.castSucc).strand, (T.insert (.inl c₂) i₂.succ).strand] := by
  have hcard : ∀ a, (places (T.word ∘ .inl) a).card = ∑ c, (T.word c).count a := fun a => by
    rw [card_places, Fintype.sum_sum_type, Fintype.sum_empty fun c : C => _, add_zero]
    rfl
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.1 ((hcard _).trans T.count_moving)
  replace hx₀ : ∀ x, letter (T.word ∘ .inl) x = some T.moving ↔ x = x₀ := fun x => by
    rw [← mem_places, hx₀, Finset.mem_singleton]
  let f : L × ℕ → ℕ := fun x => if x = x₀ then 4 * x.2 + 4 else 4 * x.2 + 2
  have hf : ∀ x, f x = 4 * x.2 + 2 ∨ f x = 4 * x.2 + 4 := fun x => by
    by_cases h : x = x₀ <;> simp [f, h]
  have hlt : ∀ x y : L × ℕ, x.2 < y.2 → f x < f y := fun x y h => by
    have := hf x
    have := hf y
    omega
  have hletter : ∀ {c : L} {i : Fin (T.word (.inl c)).length}, (T.word (.inl c))[i] = T.fixed →
      letter (T.word ∘ .inl) (c, i.1) = some T.fixed := fun {c i} h =>
    (List.getElem?_eq_getElem i.2).trans (congrArg some h)
  have hfix : ∀ x a, a ≠ T.moving → letter (T.word ∘ .inl) x = some a → f x = 4 * x.2 + 2 :=
    fun x a ha h => if_neg fun e => ha (Option.some_inj.1 (h.symm.trans ((hx₀ x).2 e)))
  have hv : Raw.IsValid (chordSet (T.word ∘ .inl)) := isValid_chordSet fun a => by
    rw [hcard]
    by_cases ha : a = T.moving
    · rw [ha, T.count_moving]
      exact one_le_two
    · exact (T.count_eq_two a ha).le
  have h1 := hfix _ _ T.fixed_ne_moving (hletter h₁)
  have h2 := hfix _ _ T.fixed_ne_moving (hletter h₂)
  rw [strand_insert_eq_rawFourTerm T hx₀ (fun x y _ _ h => hlt x y h) (fun x _ => by
    have := hf x
    omega) i₁ i₂ (by omega) (by omega)]
  refine ⟨_, _, _, _, hv.image ?_, ?_, ?_, ?_, rfl⟩
  · rintro x - y - hxy
    obtain ⟨h3, h4⟩ := Prod.mk.injEq _ _ _ _ ▸ hxy
    exact Prod.ext h3 (le_antisymm (le_of_not_gt fun h => (hlt y x h).ne' h4)
      (le_of_not_gt fun h => (hlt x y h).ne h4))
  · intro z hz
    rw [Raw.points_image] at hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨⟨u, v⟩, h3, h4⟩ := Raw.mem_points.1 hx
    obtain ⟨huv, a, hu, hv⟩ := mk_mem_chordSet.1 h3
    have ha : a ≠ T.moving := by
      rintro rfl
      exact huv (((hx₀ u).1 hu).trans ((hx₀ v).1 hv).symm)
    have := hfix x a ha (by rcases Sym2.mem_iff.1 h4 with rfl | rfl <;> assumption)
    simp only
    omega
  · exact mk_mem_image_map.2 ⟨_, _, mk_mem_chordSet.2 ⟨hne, _, hletter h₁, hletter h₂⟩, rfl, rfl⟩
  · have : f x₀ = 4 * x₀.2 + 4 := if_pos rfl
    simp only
    omega

/-- Every quadruple of the four-term relation on strands comes from a configuration. -/
theorem exists_strand_insert_eq_fourTerm {D : Diagram L} {p q : L × ℕ} (hpq : s(p, q) ∈ D.chords)
    (r : L × ℕ) (hα : Fintype.card α = D.degree + 1) : ∃ (T : FourTermData L C α)
      (i₁ : Fin (T.word (.inl p.1)).length) (i₂ : Fin (T.word (.inl q.1)).length),
      (T.word (.inl p.1))[i₁] = T.fixed ∧ (T.word (.inl q.1))[i₂] = T.fixed ∧
      (p.1, i₁.1) ≠ (q.1, i₂.1) ∧
      ![(T.insert (.inl p.1) i₁.castSucc).strand, (T.insert (.inl p.1) i₁.succ).strand,
        (T.insert (.inl q.1) i₂.castSucc).strand, (T.insert (.inl q.1) i₂.succ).strand] =
          D.fourTerm p q r := by
  obtain ⟨b⟩ : Nonempty α := Fintype.card_pos_iff.1 (hα ▸ Nat.succ_pos _)
  obtain ⟨w, rfl⟩ := exists_strand_eq C (α := {a // a ≠ b}) D (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hα, Nat.add_sub_cancel])
  obtain ⟨hne, a, hpa, hqa⟩ := mk_mem_chords_strand.1 hpq
  let v : L → List α := fun l => (w.word (.inl l)).map Subtype.val
  have hv : ∀ x a, letter v x = some a ↔ ∃ h : a ≠ b, letter (w.word ∘ .inl) x = some ⟨a, h⟩ :=
    fun x a => by
      rw [letter, List.getElem?_map, Option.map_eq_some_iff]
      exact ⟨fun ⟨c, h, e⟩ => e ▸ ⟨c.2, h⟩, fun ⟨h, e⟩ => ⟨_, e, rfl⟩⟩
  let j := min r.2 (v r.1).length
  have hj : j ≤ (v r.1).length := min_le_right _ _
  let u : L → List α := Function.update v r.1 ((v r.1).insertIdx j b)
  have hu : ∀ {z a}, letter u z = some a ↔
      (∃ x, shift r.1 j x = z ∧ letter v x = some a) ∨ z = (r.1, j) ∧ b = a := letter_update hj
  have hx₀ : ∀ x, letter u x = some b ↔ x = (r.1, j) := fun x => by simp [hu, hv]
  have hcount : ∀ a, ∑ c : L ⊕ C, (Sum.elim u isEmptyElim c).count a = (places u a).card :=
    fun a => by
      rw [card_places, Fintype.sum_sum_type, Fintype.sum_empty fun c : C => _, add_zero]
      rfl
  let T : FourTermData L C α :=
    { word := Sum.elim u isEmptyElim
      moving := b
      fixed := a
      fixed_ne_moving := a.2
      count_moving := by
        rw [hcount, Finset.card_eq_one]
        exact ⟨_, Finset.ext fun x => by rw [mem_places, hx₀, Finset.mem_singleton]⟩
      count_eq_two := fun a ha => by
        rw [hcount, ← w.card_places_inl ⟨a, ha⟩]
        refine Eq.trans (congrArg _ (Finset.ext fun x => ?_))
          (Finset.card_image_of_injective _ (shift_injective r.1 j))
        simp only [mem_places, Finset.mem_image, hu, hv]
        simp [ha, Ne.symm ha, and_comm] }
  let f : L × ℕ → ℕ := Function.extend (shift r.1 j) (fun x => 4 * x.2 + 2) fun _ => 4 * r.2
  have hf : ∀ x, f (shift r.1 j x) = 4 * x.2 + 2 := (shift_injective r.1 j).extend_apply _ _
  have hf' : f (r.1, j) = 4 * r.2 := Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => shift_ne r.1 j x hx
  have hmem : ∀ z : L × ℕ, z.2 < (u z.1).length →
      (∃ x, shift r.1 j x = z ∧ x.2 < (v x.1).length) ∨ z = (r.1, j) := fun z hz => by
    obtain ⟨a, ha⟩ := lt_length_iff.1 hz
    exact (hu.1 ha).imp (fun ⟨x, hx, h⟩ => ⟨x, hx, lt_length_iff.2 ⟨a, h⟩⟩) And.left
  have hend : ∀ {x : L × ℕ}, letter (w.word ∘ .inl) x = some a →
      letter u (shift r.1 j x) = some a.1 := fun {x} hx =>
    hu.2 (.inl ⟨x, rfl, (hv _ _).2 ⟨a.2, hx⟩⟩)
  have hlen : ∀ {x : L × ℕ}, letter (w.word ∘ .inl) x = some a →
      (shift r.1 j x).2 < (T.word (.inl x.1)).length := fun {x} hx =>
    lt_length_iff (v := u) (x := shift r.1 j x) |>.2 ⟨_, hend hx⟩
  refine ⟨T, ⟨_, hlen hpa⟩, ⟨_, hlen hqa⟩, ?_, ?_, (shift_injective r.1 j).ne hne, ?_⟩
  · exact Option.some_inj.1 ((List.getElem?_eq_getElem (hlen hpa)).symm.trans (hend hpa))
  · exact Option.some_inj.1 ((List.getElem?_eq_getElem (hlen hqa)).symm.trans (hend hqa))
  · refine (strand_insert_eq_rawFourTerm T hx₀ (f := f) ?_ ?_ _ _ ?_ ?_).trans ?_
    · intro x y hy hxy hlt
      rcases hmem x (hlt.trans (hxy ▸ hy)) with ⟨x, rfl, hx⟩ | rfl <;>
        rcases hmem y hy with ⟨y, rfl, hy'⟩ | rfl
      · have := lt_of_shift_lt (x := x) (y := y) hxy hlt
        rw [hf, hf]
        omega
      · have h3 : (shift r.1 j x).2 < j := hlt
        rw [show x = (r.1, x.2) from Prod.ext hxy rfl, shift_snd] at h3
        rw [hf, hf']
        split_ifs at h3 <;> omega
      · have h3 : j < (shift r.1 j y).2 := hlt
        have h4 : y.2 < (v r.1).length := hxy.symm ▸ hy'
        rw [show y = (r.1, y.2) from Prod.ext hxy.symm rfl, shift_snd] at h3
        rw [hf, hf']
        split_ifs at h3 <;> omega
      · exact absurd hlt (lt_irrefl _)
    · intro x hx
      rcases hmem x hx with ⟨x, rfl, -⟩ | rfl
      · rw [hf]
        omega
      · rw [hf']
        omega
    · exact (hf p).symm ▸ Nat.succ_pos _
    · exact (hf q).symm ▸ Nat.succ_pos _
    · have h1 : chordSet (T.word ∘ .inl) = w.strand.chords.image (Sym2.map (shift r.1 j)) := by
        refine (chordSet_update_of_forall_ne hj fun x hx => ((hv _ _).1 hx).1 rfl).trans
          (congrArg _ (Finset.ext ?_))
        rintro ⟨x, y⟩
        refine mk_mem_chordSet.trans (Iff.trans ?_ mk_mem_chords_strand.symm)
        simp only [hv, Subtype.exists]
        exact and_congr_right fun _ => exists_congr fun a => ⟨fun ⟨⟨h, hx⟩, _, hy⟩ => ⟨h, hx, hy⟩,
          fun ⟨h, hx, hy⟩ => ⟨⟨h, hx⟩, h, hy⟩⟩
      have h2 : ((fun x => (x.1, f x)) ∘ shift r.1 j : L × ℕ → L × ℕ) =
          fun x => (x.1, 4 * x.2 + 2) := funext fun x => congrArg (Prod.mk x.1) (hf x)
      rw [h1, Raw.image_image_map, h2, hf']
      change Diagram.rawFourTerm _ (p.1, f (shift r.1 j p)) (q.1, f (shift r.1 j q)) _ = _
      rw [hf, hf]
      rfl

end FourTerm

end Published2.ChordWord
