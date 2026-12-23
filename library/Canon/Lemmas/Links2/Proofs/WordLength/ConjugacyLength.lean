/-
The length of a conjugacy class, in two forms.
-/
import Canon.Lemmas.Surface.LoopGrowth
import Canon.Published2.WordLength

/-!
# The length of the conjugacy class of an element

`Group.conjLength T a` is the least length of a word in `T` that is conjugate to `a`, as a natural
number. `Published2.conjugacyLength T c` is the least word length of an element of the class `c`; it
is infinite when no word represents an element of the class. The two agree for all sets `T` and all
elements, if infinity counts as zero; for a set of generators they are equal as they stand.
-/

namespace Published2.Links.WordLength

variable {G : Type*} [Group G] (T : Set G) (a : G)

/-- The length of a conjugacy class is the infimum of the lengths of the words conjugate to a given
element of it. -/
theorem conjugacyLength_eq_sInf : conjugacyLength T (ConjClasses.mk a) =
    sInf ((↑) '' {k : ℕ | ∃ l : List G, l.length = k ∧ (∀ s ∈ l, s ∈ T ∨ s⁻¹ ∈ T) ∧
      IsConj l.prod a}) := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨_, ⟨l, rfl, hl, hc⟩, rfl⟩
    have hw : wordLength T l.prod ≤ l.length := sInf_le ⟨l, rfl, hl, rfl⟩
    exact (sInf_le (Set.mem_image_of_mem _ (ConjClasses.mem_carrier_iff_mk_eq.2
      (ConjClasses.mk_eq_mk_iff_isConj.2 hc)))).trans hw
  · refine le_sInf ?_
    rintro _ ⟨y, hy, rfl⟩
    refine le_sInf ?_
    rintro _ ⟨w, rfl, hw, rfl⟩
    exact sInf_le ⟨_, ⟨w, rfl, hw, ConjClasses.mk_eq_mk_iff_isConj.1
      (ConjClasses.mem_carrier_iff_mk_eq.1 hy)⟩, rfl⟩

/-- The natural number `Group.conjLength T a` is the length of the conjugacy class of `a` for `T`,
where an infinite length counts as zero. -/
theorem conjLength_eq_toNat :
    Group.conjLength T a = (conjugacyLength T (ConjClasses.mk a)).toNat := by
  rw [conjugacyLength_eq_sInf, Group.conjLength]
  set s := {k : ℕ | ∃ l : List G, l.length = k ∧ (∀ s ∈ l, s ∈ T ∨ s⁻¹ ∈ T) ∧ IsConj l.prod a}
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  · have : sInf ((↑) '' s : Set ℕ∞) = ((sInf s : ℕ) : ℕ∞) := by
      rw [ENat.natCast_sInf h, sInf_image]
    rw [this, ENat.toNat_natCast]

/-- For a set of generators the two lengths of the class of an element are equal. -/
theorem coe_conjLength (hT : Subgroup.closure T = ⊤) :
    (Group.conjLength T a : ℕ∞) = conjugacyLength T (ConjClasses.mk a) := by
  rw [conjLength_eq_toNat, ENat.natCast_toNat]
  intro h
  obtain ⟨l, hl, ha⟩ := Submonoid.exists_list_of_mem_closure (s := T ∪ T⁻¹) (x := a) <| by
    rw [← Subgroup.closure_toSubmonoid, hT]
    exact Subgroup.mem_top a
  have : conjugacyLength T (ConjClasses.mk a) ≤ l.length := by
    rw [conjugacyLength_eq_sInf]
    exact sInf_le ⟨_, ⟨l, rfl, hl, ha ▸ IsConj.refl _⟩, rfl⟩
  exact ENat.natCast_ne_top _ (top_le_iff.1 (h ▸ this))

end Published2.Links.WordLength
