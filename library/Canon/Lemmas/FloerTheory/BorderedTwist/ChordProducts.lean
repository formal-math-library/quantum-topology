/-
Elements of single chords between idempotents, computed through structure constants.
-/
import Canon.Lemmas.BorderedFloer.ChordAlgebra.Collisions
import Canon.Lemmas.BorderedFloer.ChordAlgebra.SingleChords

/-!
# Single chords between idempotents

The element of one rising chord has a section over a set of pairs exactly when the pair of its
initial point is occupied and that of its final point is then free.  From the structure constants
of the product it follows that two abutting chords multiply to their join over pairs missing the
middle point.

## Main results

* `FloerTheory.BorderedTwist.hasSection_singleton_iff`: the sections of one chord.
* `FloerTheory.BorderedTwist.idempotent_mul_abutting`: the product of two abutting chords.
* `FloerTheory.BorderedTwist.prod_chordElement_eq_zero`: long products of rising chords vanish.
-/

namespace FloerTheory.BorderedTwist

open BorderedFloer BorderedFloer.MatchedAlgebra Finset

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- Two elements with the same coefficient at all pairs and chords are equal. -/
theorem ext_coeffAt {a b : MatchedAlgebra Z} (h : ∀ s ρ, a.coeffAt s ρ = b.coeffAt s ρ) :
    a = b := by
  rw [eq_sum_coeffAt a, eq_sum_coeffAt b]
  simp only [h]

open Classical in
/-- The coefficients of the element of a set of chords. -/
theorem coeffAt_chordElement (s : Finset (Fin (2 * k)))
    (σ ρ : Finset (Fin (4 * k) × Fin (4 * k))) :
    (chordElement Z σ).coeffAt s ρ = if ρ = σ ∧ HasSection Z s σ then 1 else 0 := by
  unfold coeffAt
  by_cases h : ∃ f, Z.IsSection f ∧ f.moving = ρ ∧ f.source.image Z.matching = s
  · obtain ⟨hf, hm, -⟩ := h.choose_spec
    rw [dif_pos h, chordElement_coeff]
    by_cases e : ρ = σ
    · subst e
      rw [if_pos ⟨hf, hm⟩, if_pos ⟨rfl, h⟩]
    · rw [if_neg fun h' => e (hm ▸ h'.2), if_neg fun h' => e h'.1]
  · rw [dif_neg h, if_neg]
    rintro ⟨rfl, hs⟩
    exact h hs

/-- The element of a set of chords vanishes on pairs that miss one of its initial points. -/
theorem idempotent_mul_eq_zero {s : Finset (Fin (2 * k))}
    {ρ : Finset (Fin (4 * k) × Fin (4 * k))} {c : Fin (4 * k) × Fin (4 * k)} (hc : c ∈ ρ)
    (h : Z.matching c.1 ∉ s) : idempotent Z s * chordElement Z ρ = 0 := by
  classical
  refine ext_coeffAt fun t τ => ?_
  rw [coeffAt_idempotent_mul, coeffAt_chordElement, ← ite_and, if_neg]
  · exact (map_zero (coeffHom t τ)).symm
  rintro ⟨rfl, -, f, -, rfl, rfl⟩
  exact h (mem_image_of_mem _ (Strand.fst_mem_source hc))

/-- The sections of one rising chord. -/
theorem hasSection_singleton_iff {s : Finset (Fin (2 * k))} {c : Fin (4 * k) × Fin (4 * k)}
    (hc : c.1 < c.2) :
    HasSection Z s {c} ↔
      Z.matching c.1 ∈ s ∧ Z.matching c.2 ∉ s.erase (Z.matching c.1) := by
  classical
  constructor
  · rintro ⟨f, hf, hm, rfl⟩
    have hmov : c ∈ f.moving := hm ▸ mem_singleton_self c
    refine ⟨mem_image_of_mem _ (Strand.fst_mem_source hmov), fun h => ?_⟩
    obtain ⟨hne, hin⟩ := mem_erase.1 h
    obtain ⟨a, ha, hac⟩ := mem_image.1 hin
    have hat : a ∈ f.target := Strand.target_eq f ▸ mem_union_left _ (mem_sdiff.2 ⟨ha, fun he => by
      simp only [hm, image_singleton, mem_singleton] at he
      exact hne (by rw [← hac, he])⟩)
    obtain rfl : a = c.2 := hf.2 hat (Strand.snd_mem_target hmov) hac
    have := Strand.apply_eq_self ha fun j hj => by
      rw [hm, mem_singleton] at hj
      exact hc.ne' (congrArg Prod.fst hj)
    exact hc.ne (f.inj (Strand.mem_moving.1 hmov).1 this)
  · rintro ⟨h₁, h₂⟩
    obtain ⟨g, hg, -, hgs⟩ := exists_horizontal_section (Z := Z) s
    set S := insert c.1 (g.source.filter fun a => Z.matching a ≠ Z.matching c.1)
    have hrest : ∀ a ∈ S, a ≠ c.1 →
        a ∈ g.source ∧ Z.matching a ≠ Z.matching c.1 ∧ Z.matching a ≠ Z.matching c.2 := by
      intro a ha hne
      obtain ⟨ha, hac⟩ := mem_filter.1 ((mem_insert.1 ha).resolve_left hne)
      exact ⟨ha, hac, fun e => h₂ (e ▸ mem_erase.2 ⟨hac, hgs ▸ mem_image_of_mem _ ha⟩)⟩
    have hc₂ : c.2 ∉ S := fun h => (hrest _ h hc.ne').2.2 rfl
    obtain ⟨hsrc, hmov, htgt⟩ := Strand.moveOne_spec hc (mem_insert_self _ _) hc₂
    refine ⟨Strand.moveOne S c hc hc₂, ⟨?_, ?_⟩, hmov, ?_⟩
    · rw [hsrc]
      intro a ha b hb e
      rw [mem_coe] at ha hb
      by_cases hac : a = c.1 <;> by_cases hbc : b = c.1
      · exact hac.trans hbc.symm
      · exact absurd (hac ▸ e.symm) (hrest b hb hbc).2.1
      · exact absurd (hbc ▸ e) (hrest a ha hac).2.1
      · exact hg.1 (hrest a ha hac).1 (hrest b hb hbc).1 e
    · rw [htgt]
      intro a ha b hb e
      rw [mem_coe, mem_insert, mem_erase] at ha hb
      rcases ha with rfl | ⟨hac, ha⟩ <;> rcases hb with rfl | ⟨hbc, hb⟩
      · rfl
      · exact absurd e.symm (hrest b hb hbc).2.2
      · exact absurd e (hrest a ha hac).2.2
      · exact hg.1 (hrest a ha hac).1 (hrest b hb hbc).1 e
    · rw [hsrc, image_insert]
      ext i
      simp only [mem_insert, mem_image, mem_filter]
      constructor
      · rintro (rfl | ⟨a, ⟨ha, -⟩, rfl⟩)
        · exact h₁
        · exact hgs ▸ mem_image_of_mem _ ha
      · intro hi
        obtain ⟨a, ha, rfl⟩ := mem_image.1 (hgs.symm ▸ hi)
        tauto

/-- The pairs after one chord end its element. -/
theorem idempotent_mul_singleton_mul (s : Finset (Fin (2 * k)))
    (c : Fin (4 * k) × Fin (4 * k)) :
    idempotent Z s * chordElement Z {c} * idempotent Z (pairsAfter Z s {c}) =
      idempotent Z s * chordElement Z {c} := by
  rw [idempotent_mul_chordElement_mul_idempotent, if_pos rfl]

/-- Two abutting chords on pairs that miss the middle point multiply to their join. -/
theorem idempotent_mul_abutting {s : Finset (Fin (2 * k))} {i m j : Fin (4 * k)} (him : i < m)
    (hmj : m < j) (hs : Z.matching m ∉ s) :
    idempotent Z s * (chordElement Z {(i, m)} * chordElement Z {(m, j)}) =
      idempotent Z s * chordElement Z {(i, j)} := by
  classical
  refine ext_coeffAt fun t ρ => ?_
  rw [coeffAt_idempotent_mul, coeffAt_idempotent_mul]
  by_cases ht : t = s
  swap
  · rw [if_neg ht, if_neg ht]
  subst ht
  rw [if_pos rfl, if_pos rfl, ← mulConstant, mulConstant_eq, coeffAt_chordElement]
  have hcol : ∀ τ, IsCollision {(i, m)} {(m, j)} τ ↔ τ = {(i, j)} := fun τ => by
    simp [IsCollision, keptLeft, keptRight, joinedChords, filter_singleton]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · obtain rfl := (hcol ρ).1 h.2.2.2.1
    exact ⟨rfl, h.2.2.1⟩
  obtain ⟨rfl, hij⟩ := h
  obtain ⟨hi, hj⟩ := (hasSection_singleton_iff (him.trans hmj)).1 hij
  refine ⟨(hasSection_singleton_iff him).2 ⟨hi, fun h => hs (mem_of_mem_erase h)⟩,
    (hasSection_singleton_iff hmj).2 ⟨by simp [pairsAfter], ?_⟩, hij, (hcol _).2 rfl, ?_⟩
  · intro h
    simp only [pairsAfter, mem_erase, mem_union, mem_sdiff, image_singleton, mem_singleton] at h
    exact hj (mem_erase.2 ⟨by tauto, by tauto⟩)
  · simp [twiceIota, twiceLink, twiceMultiplicity, filter_singleton, him, hmj, him.trans hmj,
      him.ne, hmj.ne, (him.trans hmj).ne, him.not_gt]

/-- Every term of the element moves its ends up by at least the given amount in total. -/
def Rises (N : ℕ) (a : MatchedAlgebra Z) : Prop :=
  ∀ f, a.toStrands f ≠ 0 → N + ∑ i ∈ f.source, (i : ℕ) ≤ ∑ j ∈ f.target, (j : ℕ)

/-- The unit rises by nothing. -/
theorem rises_one : Rises 0 (1 : MatchedAlgebra Z) := by
  classical
  intro f hf
  rw [one_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hf
  simp [Strand.target_eq, hf.1.2]

/-- Multiplying by an idempotent on the left keeps the rise. -/
theorem Rises.idempotent_mul {N : ℕ} {a : MatchedAlgebra Z} (ha : Rises N a)
    (s : Finset (Fin (2 * k))) : Rises N (idempotent Z s * a) := fun f hf => by
  rw [idempotent_mul_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hf
  exact ha f hf.2

/-- A rising chord moves its end up. -/
theorem rises_chordElement {c : Fin (4 * k) × Fin (4 * k)} (hc : c.1 < c.2) :
    Rises 1 (chordElement Z {c}) := by
  classical
  intro f hf
  rw [chordElement_coeff, ne_eq, ite_eq_right_iff, Classical.not_imp] at hf
  obtain ⟨⟨-, hm⟩, -⟩ := hf
  obtain ⟨he, -⟩ := Strand.mem_moving.1 (hm ▸ mem_singleton_self c)
  have hc₂ : c.2 ∉ f.source := fun hs => by
    have := Strand.apply_eq_self hs fun j hj => by
      rw [hm, mem_singleton] at hj
      exact hc.ne' (congrArg Prod.fst hj)
    exact hc.ne' (f.inj this he)
  have ht : f.target = insert c.2 (f.source.erase c.1) := by
    rw [Strand.target_eq, hm]
    ext x
    simp only [image_singleton, mem_union, mem_sdiff, mem_singleton, mem_insert, mem_erase]
    tauto
  rw [ht, sum_insert (by simp [hc₂]), ← add_sum_erase _ _ (Strand.mem_source.2 ⟨_, he⟩)]
  have : (c.1 : ℕ) < c.2 := hc
  omega

/-- The rise is additive in products. -/
theorem Rises.mul {M N : ℕ} {a b : MatchedAlgebra Z} (ha : Rises M a) (hb : Rises N b) :
    Rises (M + N) (a * b) := by
  intro f hf
  change (a.toStrands * b.toStrands) f ≠ 0 at hf
  rw [StrandsAlgebra.mul_apply] at hf
  obtain ⟨g, -, hg⟩ := exists_ne_zero_of_sum_ne_zero hf
  obtain ⟨g', -, hg'⟩ := exists_ne_zero_of_sum_ne_zero hg
  rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at hg'
  obtain ⟨⟨hc, rfl⟩, hne⟩ := hg'
  obtain ⟨h₁, h₂⟩ := Strand.target_comp hc.1
  have h₃ := ha g (left_ne_zero_of_mul hne)
  have h₄ := hb g' (right_ne_zero_of_mul hne)
  rw [h₁, h₂]
  rw [hc.1] at h₃
  omega

/-- A product along a list of elements that rise by one rises by the length. -/
theorem rises_prod {ι : Type*} (l : List ι) (a : ι → MatchedAlgebra Z)
    (ha : ∀ c ∈ l, Rises 1 (a c)) : Rises l.length (l.map a).prod := by
  induction l with
  | nil => exact rises_one
  | cons c l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm]
    exact (ha c List.mem_cons_self).mul (ih fun d hd => ha d (List.mem_cons_of_mem _ hd))

/-- Nothing rises by more than the square of the number of points. -/
theorem eq_zero_of_rises {N : ℕ} (hN : 4 * k * (4 * k) < N) {a : MatchedAlgebra Z}
    (ha : Rises N a) : a = 0 := by
  apply toStrands_injective
  ext f
  by_contra hne
  have h : ∑ j ∈ f.target, (j : ℕ) ≤ 4 * k * (4 * k) :=
    (sum_le_card_nsmul _ _ (4 * k) fun j _ => j.2.le).trans <| by
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_le_univ _).trans (Fintype.card_fin _).le)
  have := ha f hne
  omega

/-- A product of too many rising chords vanishes. -/
theorem prod_chordElement_eq_zero {ι : Type*} (l : List ι)
    (c : ι → Fin (4 * k) × Fin (4 * k)) (hc : ∀ i ∈ l, (c i).1 < (c i).2)
    (hl : 4 * k * (4 * k) < l.length) : (l.map fun i => chordElement Z {c i}).prod = 0 :=
  eq_zero_of_rises hl (rises_prod l _ fun i hi => rises_chordElement (hc i hi))

end FloerTheory.BorderedTwist
