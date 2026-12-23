/-
The differential of the element of a set of chords through its splittings and shuffles.
-/
import Canon.Lemmas.BorderedFloer.ChordAlgebra.Resolutions

/-!
# Splittings and shuffles

Undoing a crossing of two strands lowers the number of crossings by exactly one if and only if no
third strand crosses both of them in between.  So the differential of the element `a(ρ)` of a set of
chords is the sum over its splittings and its shuffles, a lemma of Lipshitz, Ozsváth and Thurston.

## Main results

* `FurtherNotions.ChordDifferential.card_inversions_swap_add_one_iff`: when the number of inversions
  drops by one.
* `FurtherNotions.ChordDifferential.differential_chordElement_eq_sum`: the differential of `a(ρ)`.
-/

namespace FurtherNotions.ChordDifferential

open BorderedFloer Finset Strand

variable {n : ℕ}

/-- Undoing an inversion lowers their number by exactly one if and only if no value between its two
values stands between them. -/
theorem card_inversions_swap_add_one_iff {v : Fin n → ℕ} (hv : Set.InjOn v {m | 0 < v m})
    {i j : Fin n} (hp : (i, j) ∈ inversions v) :
    (inversions (swapValues v (i, j))).card + 1 = (inversions v).card ↔
      ∀ m, i < m → m < j → v j < v m → ¬ v m < v i := by
  obtain ⟨hlt, h0, hgt⟩ : i < j ∧ 0 < v j ∧ v j < v i := mem_inversions.1 hp
  have hle := card_inversions_swap_lt hp
  constructor
  · intro h m h1 h2 h3 h4
    have l₁ := card_inversions_swap_lt (mem_inversions.2 ⟨h1, h0.trans h3, h4⟩ : (i, m) ∈ _)
    have l₂ := card_inversions_swap_lt (v := swapValues v (i, m)) (p := (m, j)) <| by
      refine mem_inversions.2 ⟨h2, ?_, ?_⟩ <;>
        simp only [swapValues, Equiv.swap_apply_def] <;> grind
    have l₃ := card_inversions_swap_lt (v := swapValues (swapValues v (i, m)) (m, j))
      (p := (i, m)) <| by
      refine mem_inversions.2 ⟨h1, ?_, ?_⟩ <;>
        simp only [swapValues, Equiv.swap_apply_def] <;> grind
    have e : swapValues (swapValues (swapValues v (i, m)) (m, j)) (i, m) = swapValues v (i, j) := by
      funext a
      simp only [swapValues, Equiv.swap_apply_def]
      grind
    rw [e] at l₃
    omega
  · intro h
    let φ : Fin n × Fin n → Fin n × Fin n := fun q =>
      if q ∈ inversions (swapValues v (i, j)) then q else if q.1 = i then (j, q.2) else (q.1, i)
    have hmem : ∀ q ∈ (inversions v).erase (i, j), φ q ∈ inversions (swapValues v (i, j)) := by
      rintro ⟨a, b⟩ hq
      have ha := h a
      have hb := h b
      simp only [mem_erase, mem_inversions, ne_eq, Prod.mk.injEq] at hq
      have hbj : v b = v j → b = j := hv hq.2.2.1 h0
      have hai : v a = v i → a = i := hv (hq.2.2.1.trans hq.2.2.2) (h0.trans hgt)
      simp only [φ, mem_inversions, swapValues, Equiv.swap_apply_def]
      grind
    have hinj : Set.InjOn φ ↑((inversions v).erase (i, j)) := by
      rintro ⟨a, b⟩ hq ⟨c, d⟩ hr e
      have ha := h a
      have hb := h b
      have hc := h c
      have hd := h d
      simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff, mem_inversions,
        Prod.mk.injEq] at hq hr
      simp only [φ, mem_inversions, swapValues, Equiv.swap_apply_def] at e
      rw [Prod.mk.injEq]
      clear h hmem φ hv hp
      grind
    have := card_le_card_of_injOn φ hmem hinj
    rw [card_erase_of_mem hp] at this
    omega

/-- The set `ρ'` is a splitting of `ρ`: a chord `[a, c]` is cut at an inner point `b`, and no chord
nested in it passes over `b`. -/
def IsSplitting (ρ ρ' : Finset (Fin n × Fin n)) : Prop :=
  ∃ a b c, a < b ∧ b < c ∧ (a, c) ∈ ρ ∧ ρ' = ρ.erase (a, c) ∪ {(a, b), (b, c)} ∧
    ∀ x y, (x, y) ∈ ρ → a < x → x < b → b < y → ¬ y < c

/-- The set `ρ'` is a shuffle of `ρ`: two nested chords `[a, d]` and `[b, c]` become interleaved,
and no chord is nested between them. -/
def IsShuffle (ρ ρ' : Finset (Fin n × Fin n)) : Prop :=
  ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ (a, d) ∈ ρ ∧ (b, c) ∈ ρ ∧
    ρ' = (ρ \ {(a, d), (b, c)}) ∪ {(a, c), (b, d)} ∧
      ∀ x y, (x, y) ∈ ρ → a < x → x < b → c < y → ¬ y < d

/-- Splittings and shuffles are the resolutions of one crossing at which no third strand crosses
both. -/
theorem isSplitting_or_isShuffle_iff {ρ ρ' : Finset (Fin n × Fin n)} (hρ : ∀ c ∈ ρ, c.1 < c.2) :
    IsSplitting ρ ρ' ∨ IsShuffle ρ ρ' ↔
      ∃ i j m l, i < j ∧ j ≤ m ∧ m < l ∧ (i, l) ∈ ρ ∧ (j = m ∨ (j, m) ∈ ρ) ∧
        ρ' = (ρ \ {(i, l), (j, m)}) ∪ {(i, m), (j, l)} ∧
          ∀ x y, (x, y) ∈ ρ → i < x → x < j → m < y → ¬ y < l := by
  have hdiag : ∀ a l b, ρ \ {(a, l), (b, b)} = ρ.erase (a, l) := fun a l b => by
    ext c
    simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase, not_or]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, fun e => (hρ c h.2).ne (e ▸ rfl)⟩⟩
  constructor
  · rintro (⟨a, b, c, hab, hbc, hac, rfl, h⟩ | ⟨a, b, c, d, hab, hbc, hcd, had, hbc', rfl, h⟩)
    · exact ⟨a, b, b, c, hab, le_rfl, hbc, hac, .inl rfl, by rw [hdiag], h⟩
    · exact ⟨a, b, c, d, hab, hbc.le, hcd, had, .inr hbc', rfl, h⟩
  · rintro ⟨i, j, m, l, hij, hjm, hml, hil, hj | hj, rfl, h⟩
    · subst hj
      exact .inl ⟨i, j, l, hij, hml, hil, by rw [hdiag], h⟩
    · exact .inr ⟨i, j, m, l, hij, hρ _ hj, hml, hil, hj, rfl, h⟩

section MatchedAlgebra

open MatchedAlgebra

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- A section whose chords are those of `f₀` with a crossing of two strands resolved comes from a
section with the chords of `f₀`, where these two strands cross. -/
theorem exists_section_of_resolution {h f₀ : Strand (4 * k)} (hh : Z.IsSection h)
    {i j m l : Fin (4 * k)} (hij : i < j) (hjm : j ≤ m) (hml : m < l) (hil : (i, l) ∈ f₀.moving)
    (hjm' : j = m ∨ (j, m) ∈ f₀.moving)
    (he : h.moving = (f₀.moving \ {(i, l), (j, m)}) ∪ {(i, m), (j, l)}) :
    ∃ f, Z.IsSection f ∧ f.moving = f₀.moving ∧ f.source = h.source ∧ f.1 i = some l ∧
      f.1 j = some m ∧ (i, j) ∈ inversions f.value ∧ (fun a => f.1 (Equiv.swap i j a)) = h.1 ∧
      (h.inv + 1 = f.inv ↔ twiceIota h.moving = twiceIota f₀.moving - 2) := by
  have hi : h.1 i = some m := (mem_moving.1 (he ▸ by simp : (i, m) ∈ h.moving)).1
  have hj : h.1 j = some l := (mem_moving.1 (he ▸ by simp : (j, l) ∈ h.moving)).1
  obtain ⟨f, hf, hfs, hft⟩ := exists_swap hi hj ((hij.trans_le hjm).le.trans hml.le) hjm
  have hfi : f.1 i = some l := by simpa [hf] using hj
  have hfj : f.1 j = some m := by simpa [hf] using hi
  have hback : h.1 = fun a => f.1 (Equiv.swap i j a) := by simp [hf]
  have hfm : f.moving = f₀.moving := by
    have h₁ : f₀.1 i = some l := (mem_moving.1 hil).1
    have hne₁ : (i, m) ∉ f₀.moving := fun e =>
      hml.ne (Option.some.inj ((mem_moving.1 e).1.symm.trans h₁))
    have hne₂ : (j, l) ∉ f₀.moving := fun e => hij.ne (f₀.inj h₁ (mem_moving.1 e).1)
    have hd : ∀ c ∈ f₀.moving, c.1 ≠ c.2 := fun c hc => (mem_moving.1 hc).2
    rw [moving_swap hi hj hij.ne hf, he]
    ext ⟨a, b⟩
    simp only [mem_union, mem_sdiff, mem_insert, mem_singleton, mem_filter, Prod.mk.injEq]
    grind
  refine ⟨f, ⟨hfs ▸ hh.1, hft ▸ hh.2⟩, hfm, hfs, hfi, hfj, ?_, hback.symm, ?_⟩
  · exact mem_inversions.2 ⟨hij, by simp [value, hfj], by simpa [value, hfi, hfj] using hml⟩
  · rw [inv_succ_iff_twiceIota hfs.symm (mult_swap hfi hfj hij hjm hml hfs.symm hback), hfm]

/-- Over a section the splittings and shuffles of its chords are the resolved crossings that lower
the number of inversions by one. -/
theorem isSplitting_or_isShuffle_moving_iff {h : Strand (4 * k)} (hh : Z.IsSection h)
    {f₀ : Strand (4 * k)} :
    IsSplitting f₀.moving h.moving ∨ IsShuffle f₀.moving h.moving ↔
      HasSection Z (h.source.image Z.matching) f₀.moving ∧ IsResolution f₀.moving h.moving ∧
        twiceIota h.moving = twiceIota f₀.moving - 2 := by
  have hup : ∀ c ∈ f₀.moving, c.1 < c.2 := fun c hc => ChordIota.lt_of_mem_moving hc
  have key : ∀ {i j m l}, i < j → j ≤ m → m < l → (i, l) ∈ f₀.moving →
      (j = m ∨ (j, m) ∈ f₀.moving) →
      h.moving = (f₀.moving \ {(i, l), (j, m)}) ∪ {(i, m), (j, l)} →
      HasSection Z (h.source.image Z.matching) f₀.moving ∧
        (twiceIota h.moving = twiceIota f₀.moving - 2 ↔
          ∀ x y, (x, y) ∈ f₀.moving → i < x → x < j → m < y → ¬ y < l) := by
    intro i j m l hij hjm hml hil hj he
    obtain ⟨f, hf, hfm, hfs, hfi, hfj, hinv, hback, hdrop⟩ :=
      exists_section_of_resolution hh hij hjm hml hil hj he
    refine ⟨⟨f, hf, hfm, by rw [hfs]⟩, ?_⟩
    have hval : swapValues f.value (i, j) = h.value := by
      funext a
      simp only [swapValues, Strand.value, ← hback]
    rw [← hdrop, Strand.inv, Strand.inv, ← hval,
      card_inversions_swap_add_one_iff f.value_injOn hinv, ← hfm]
    simp only [Strand.value, hfi, hfj, Option.elim]
    refine ⟨fun H x y hxy hix hxj hmy hyl => ?_, fun H x hix hxj hmy hyl => ?_⟩
    · have e := (Strand.mem_moving.1 hxy).1
      have := H x hix hxj
      simp only [e, Fin.lt_def] at this hmy hyl
      omega
    · rcases e : f.1 x with _ | y
      · simp [e] at hmy
      · simp only [e] at hmy hyl
        exact H x y (Strand.mem_moving.2 ⟨e, fun e' : x = y => by subst e'; omega⟩) hix hxj
          (Fin.lt_def.2 (by omega)) (Fin.lt_def.2 (by omega))
  rw [isSplitting_or_isShuffle_iff hup]
  constructor
  · rintro ⟨i, j, m, l, hij, hjm, hml, hil, hj, he, H⟩
    obtain ⟨h1, h2⟩ := key hij hjm hml hil hj he
    exact ⟨h1, ⟨i, j, m, l, hij, hjm, hml, hil, hj, he⟩, h2.2 H⟩
  · rintro ⟨-, ⟨i, j, m, l, hij, hjm, hml, hil, hj, he⟩, hι⟩
    exact ⟨i, j, m, l, hij, hjm, hml, hil, hj, he, (key hij hjm hml hil hj he).2.1 hι⟩

open Classical in
/-- **The differential of the element of a completable set of chords**: the sum of the elements of
its splittings and of its shuffles. -/
theorem differential_chordElement_eq_sum {ρ : Finset (Fin (4 * k) × Fin (4 * k))}
    {f₀ : Strand (4 * k)} (hρ : f₀.moving = ρ) :
    differential (chordElement Z ρ) =
      ∑ ρ' ∈ univ.filter (fun ρ' => IsSplitting ρ ρ' ∨ IsShuffle ρ ρ'), chordElement Z ρ' := by
  subst hρ
  apply toStrands_injective
  ext h
  change _ = evalAt Z h _
  rw [map_sum]
  change _ = ∑ ρ' ∈ _, (if Z.IsSection h ∧ h.moving = ρ' then (1 : ZMod 2) else 0)
  by_cases hh : Z.IsSection h
  · rw [← coeffAt_eq _ hh]
    change diffConstant Z _ _ _ = _
    rw [diffConstant_eq]
    simp only [hh, true_and, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ,
      isSplitting_or_isShuffle_moving_iff hh]
    refine if_congr ⟨fun H => ⟨H.1, H.2.2⟩, fun H => ⟨H.1, ⟨h, hh, rfl, rfl⟩, H.2⟩⟩ rfl rfl
  · simp only [hh, false_and, if_false, Finset.sum_const_zero]
    exact of_not_not fun e => hh ((isMatched _).1 h e)

end MatchedAlgebra

end FurtherNotions.ChordDifferential
