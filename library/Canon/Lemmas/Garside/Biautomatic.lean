import Canon.GroupTheory.Biautomatic
import Canon.Lemmas.Braid.Summit
import Canon.Lemmas.Garside.FellowTraveller
import Canon.Lemmas.GroupTheory.WordLanguages
import Mathlib.Data.Fintype.Option

/-!
# Groups with a Garside structure are biautomatic

Let `S`, `Δ`, `ℓ` satisfy the hypotheses `Garside.Summit.Hyp S Δ ℓ` on a group `G`. The simple
elements and their inverses form a finite family of generators closed under taking inverses,
and the words of the left-canonical forms (`Garside.Summit.normalWord`) form a regular
language in these generators that represents every element of `G` and has the two-sided
fellow traveller property with constant three. Hence `G` is biautomatic
(`Garside.Summit.Hyp.isBiautomatic`). In particular the braid group on at least two strands,
with the Artin generators and the half twist, is biautomatic
(`Braid.isBiautomatic_braidGroup`).

The language is regular because it is local: membership of a word is decided by a condition
on its letters and a condition on its pairs of neighbouring letters
(`Garside.Summit.isChain_normalWord`, `Garside.Summit.Hyp.exists_eq_normalWord`), and over a
finite alphabet such a language is accepted by the automaton that remembers the last letter
read (`Language.chainDFA`, `Language.isRegular_setOf_isChain`). The fellow traveller property
is `Garside.Summit.Hyp.withinDist_take_of_mul_letter` and
`Garside.Summit.Hyp.withinDist_mul_take_of_letter_mul`.
-/

/-! ### The biautomatic structure of the left-canonical forms -/

namespace Garside

namespace Summit

variable {G : Type*} [Group G] {S : Set G} {Δ : G} {ℓ : G → ℤ}

namespace Hyp

/-- The simple elements and their inverses form a finite set. -/
theorem finite_isLetter (h : Hyp S Δ ℓ) : {a : G | IsLetter S Δ a}.Finite := by
  have hfin : (Garside.simples S Δ).Finite := by
    refine (h.finite_between 0 1).subset fun A hA => ?_
    have hA' : A ∈ Submonoid.closure S ∧ A⁻¹ * Δ ∈ Submonoid.closure S := hA
    simpa using hA'
  exact hfin.union (hfin.preimage inv_injective.injOn)

/-- The unit is a letter. -/
theorem isLetter_one (h : Hyp S Δ ℓ) : IsLetter S Δ 1 :=
  Or.inl ⟨Submonoid.one_mem _, by simpa using h.delta_mem⟩

/-- **A group with a Garside structure is biautomatic**: the words of the left-canonical
forms, in the simple elements and their inverses, are a biautomatic structure. -/
theorem isBiautomatic (h : Hyp S Δ ℓ) : Group.IsBiautomatic G := by
  have := h.finite_isLetter.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {a : G | IsLetter S Δ a}
  -- the generators, their two properties, and the lift of words
  set π : Fin m → G := fun i => (e.symm i : G) with hπ
  have hletter : ∀ i, IsLetter S Δ (π i) := fun i => (e.symm i).2
  have hsurj : ∀ a, IsLetter S Δ a → ∃ i, π i = a := fun a ha =>
    ⟨e ⟨a, ha⟩, by simp [hπ]⟩
  have hlift : ∀ W : List G, (∀ a ∈ W, IsLetter S Δ a) → ∃ w : List (Fin m), w.map π = W := by
    intro W
    induction W with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons a W ih =>
      intro hW
      obtain ⟨i, hi⟩ := hsurj a (hW a List.mem_cons_self)
      obtain ⟨w, hw⟩ := ih fun b hb => hW b (List.mem_cons_of_mem _ hb)
      exact ⟨i :: w, by rw [List.map_cons, hi, hw]⟩
  -- the language and the left-canonical form behind each of its words
  refine ⟨m, π, ({w : List (Fin m) | w.IsChain (fun a b => IsNormalPair S Δ (π a) (π b)) ∧
    ∀ a ∈ w, IsNormalLetter S Δ (π a)} : Set (List (Fin m))), ?_, ?_, ?_, 3, ?_⟩
  · intro a
    exact hsurj _ (hletter a).inv
  · exact Language.isRegular_setOf_isChain _ _
  · intro x
    obtain ⟨⟨u, l⟩, hW, -⟩ := h.existsUnique_isLeftCanonicalForm x
    obtain ⟨hc, hl⟩ := isChain_normalWord (u := u) hW.1 hW.2.1
    obtain ⟨w, hw⟩ := hlift (normalWord Δ u l) fun a ha => (hl a ha).isLetter h
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · rw [← hw, List.isChain_map] at hc
      exact hc
    · intro a ha
      exact hl _ (hw ▸ List.mem_map_of_mem ha)
    · rw [hw, prod_normalWord]
      exact hW.2.2.symm
  · have hform : ∀ w : List (Fin m), (w.IsChain (fun a b => IsNormalPair S Δ (π a) (π b)) ∧
        ∀ a ∈ w, IsNormalLetter S Δ (π a)) → ∃ (u : ℤ) (l : List G),
        IsLeftCanonicalForm S Δ (w.map π).prod u l ∧ w.map π = normalWord Δ u l := by
      rintro w ⟨hc, hl⟩
      obtain ⟨u, l, hl', hc', hw⟩ := h.exists_eq_normalWord ((List.isChain_map π).2 hc)
        (List.forall_mem_map.2 hl)
      exact ⟨u, l, ⟨hl', hc', by rw [hw, prod_normalWord]⟩, hw⟩
    intro w hw v hv g hg
    obtain ⟨u, l, hW, hwe⟩ := hform w hw
    obtain ⟨u', l', hV, hve⟩ := hform v hv
    have hgl : IsLetter S Δ g := by
      rcases hg with rfl | ⟨i, rfl⟩
      · exact h.isLetter_one
      · exact hletter i
    constructor
    · intro hxy t
      obtain ⟨r', hr', hl', hprod⟩ := h.withinDist_take_of_mul_letter hW hV hgl hxy t
      obtain ⟨r, rfl⟩ := hlift r' hl'
      refine ⟨r, by simpa using hr', ?_⟩
      rw [List.map_take, List.map_take, hwe, hve]
      exact hprod
    · intro hxy t
      obtain ⟨r', hr', hl', hprod⟩ := h.withinDist_mul_take_of_letter_mul hW hV hgl hxy t
      obtain ⟨r, rfl⟩ := hlift r' hl'
      refine ⟨r, by simpa using hr', ?_⟩
      rw [List.map_take, List.map_take, hwe, hve]
      exact hprod

end Hyp

end Summit

end Garside

/-! ### The braid groups -/

namespace Braid

/-- **The braid group on at least two strands is biautomatic.** -/
theorem isBiautomatic_braidGroup (n : ℕ) (hn : 2 ≤ n) : Group.IsBiautomatic (BraidGroup n) :=
  (summitHyp n hn).isBiautomatic

end Braid
