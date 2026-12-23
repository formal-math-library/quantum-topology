import Canon.Lemmas.KLR.DotsLeft
import Canon.Lemmas.KLR.ShuffleWord
import Canon.Lemmas.KLR.BlockWord
import Canon.Lemmas.KLR.ParabolicWords

/-!
# Independence in the restriction of a sequence module

For a sequence `u` of content `ν' + ν''`, the restriction of `R(ν' + ν'') 1_u` to
`R(ν') ⊗ R(ν'')` is the sum, over the markings `s` of the positions of `u`, of the images of
`t ↦ ι_{ν',ν''}(t) τ_s 1_u`, where `τ_s` is the product of crossings along the word of the
shuffle of `s` (Khovanov–Lauda I, Proposition 2.18). This file proves that the sum is direct,
for a symmetric matrix `Q` with nonzero entries off the diagonal: a product
`ι(x^e τ_v 1_{u'} ⊗ x^f τ_w 1_{u''}) τ_s 1_u` is the product
`x^{e ⊕ f} τ_g 1_u` along the word of the two blocks followed by the word of the shuffle,
different triples `(v, w, s)` give different permutations `g`, and the products `x^e τ_g 1_u`
along reduced words with different permutations are linearly independent.

## Main results

* `KLRAlgebra.juxt_tmul_mul_tauWord_shuffleWord_mul_idem`: the product formula.
* `KLRAlgebra.linearIndependent_juxt_mul_tauWord_shuffleWord`: the independence, for any
  reduced words of the two blocks.
-/

universe u v

open scoped TensorProduct

open Garside.Perm (invCount)

namespace KLRAlgebra

variable {I : Type u} {k : Type v}

section Product

variable [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {ν' ν'' : Multiset I}

/-- The juxtaposition of two products `x^e τ_w 1_i` with the dots on the left, followed by the
crossings of a shuffle that takes the sequence `u` to the concatenation of their two sequences,
is the product `x^e τ_w 1_u` of the monomial in all the dots and the crossings along the word
of the two blocks followed by the word of the shuffle. -/
theorem juxt_tmul_mul_tauWord_shuffleWord_mul_idem {u : Seq (ν' + ν'')}
    {s : Fin (Multiset.card (ν' + ν'')) → Bool} {u' : Seq ν'} {u'' : Seq ν''}
    (hu : u'.append u'' = u.comp (shufflePerm s)⁻¹) {l₁ : List ℕ}
    (h₁ : ∀ a ∈ l₁, a + 1 < Multiset.card ν') (l₂ : List ℕ)
    (e₁ : Fin (Multiset.card ν') →₀ ℕ) (e₂ : Fin (Multiset.card ν'') →₀ ℕ) :
    juxt Q ν' ν'' ((dotMonomial Q e₁ * tauWord Q l₁ * idem Q u') ⊗ₜ[k]
        (dotMonomial Q e₂ * tauWord Q l₂ * idem Q u'')) *
        (tauWord Q (shuffleWord s) * idem Q u) =
      dotMonomial Q (expAppend e₁ e₂) *
        tauWord Q (l₁ ++ l₂.map (Multiset.card ν' + ·) ++ shuffleWord s) * idem Q u := by
  have hsh : idem Q (u'.append u'') * (tauWord Q (shuffleWord s) * idem Q u) =
      tauWord Q (shuffleWord s) * idem Q u := by
    rw [hu, ← wordPerm_shuffleWord s]
    exact idem_mul_tauWord_mul_idem Q _ u
  rw [juxt_dotMonomial_mul_tauWord_mul_idem Q h₁, mul_assoc, hsh,
    tauWord_append Q (l₁ ++ l₂.map (Multiset.card ν' + ·)) (shuffleWord s), mul_assoc,
    mul_assoc, mul_assoc]

end Product

section Symmetric

variable [CommRing k] [IsDomain k] (Q : I → I → MvPolynomial (Fin 2) k)
  (hQ : ∀ c d, c ≠ d → Q c d ≠ 0 ∧ Q d c = MvPolynomial.rename (Equiv.swap 0 1) (Q c d))
  {ν' ν'' : Multiset I}
include hQ

/-- **Independence in the restriction of a sequence module.** In the ring `R(ν' + ν'')` of a
symmetric matrix `Q` with nonzero entries off the diagonal over a domain, let `u` be a sequence,
`s a` pairwise different markings of its positions
with `|ν'|` positions marked, whose shuffles take `u` to the concatenations of sequences `u' a`
of content `ν'` and `u'' a` of content `ν''`, and let `l₁`, `l₂` be families of reduced words
with pairwise different permutations of the strands of `ν'` and of `ν''`. Then the products
`ι(x^e τ_v 1_{u' a} ⊗ x^f τ_w 1_{u'' a}) τ_{s a} 1_u` are linearly independent. -/
theorem linearIndependent_juxt_mul_tauWord_shuffleWord (u : Seq (ν' + ν'')) {α : Type*}
    (s : α → Fin (Multiset.card (ν' + ν'')) → Bool) (hs : Function.Injective s)
    (hcount : ∀ a, markCount (s a) = Multiset.card ν') (u' : α → Seq ν') (u'' : α → Seq ν'')
    (hu : ∀ a, (u' a).append (u'' a) = u.comp (shufflePerm (s a))⁻¹)
    {ι₁ ι₂ : Type*} (l₁ : ι₁ → List ℕ) (l₂ : ι₂ → List ℕ)
    (h₁ : ∀ x, ∀ a ∈ l₁ x, a + 1 < Multiset.card ν')
    (h₂ : ∀ y, ∀ b ∈ l₂ y, b + 1 < Multiset.card ν'')
    (hred₁ : ∀ x, invCount (wordPerm (Multiset.card ν') (l₁ x)) = (l₁ x).length)
    (hred₂ : ∀ y, invCount (wordPerm (Multiset.card ν'') (l₂ y)) = (l₂ y).length)
    (hinj₁ : Function.Injective fun x => wordPerm (Multiset.card ν') (l₁ x))
    (hinj₂ : Function.Injective fun y => wordPerm (Multiset.card ν'') (l₂ y)) :
    LinearIndependent k fun p : (_ : α) × (ι₁ × (Fin (Multiset.card ν') →₀ ℕ)) ×
        (ι₂ × (Fin (Multiset.card ν'') →₀ ℕ)) =>
      juxt Q ν' ν''
          ((dotMonomial Q p.2.1.2 * tauWord Q (l₁ p.2.1.1) *
              idem Q (u' p.1)) ⊗ₜ[k]
            (dotMonomial Q p.2.2.2 * tauWord Q (l₂ p.2.2.1) *
              idem Q (u'' p.1))) *
        (tauWord Q (shuffleWord (s p.1)) * idem Q u) := by
  have hm : Multiset.card ν' + Multiset.card ν'' = Multiset.card (ν' + ν'') :=
    (Multiset.card_add ν' ν'').symm
  have hB : ∀ q : α × ι₁ × ι₂, ∀ a ∈ l₁ q.2.1 ++ (l₂ q.2.2).map (Multiset.card ν' + ·),
      a + 1 ≠ markCount (s q.1) ∧ a + 1 < Multiset.card (ν' + ν'') := by
    intro q a ha
    rw [hcount]
    rcases List.mem_append.1 ha with ha | ha
    · have := h₁ _ a ha
      omega
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      have := h₂ _ b hb
      omega
  have hblock : ∀ q : α × ι₁ × ι₂, IsBlockPerm (Multiset.card ν')
      (wordPerm (Multiset.card (ν' + ν'')) (l₁ q.2.1 ++ (l₂ q.2.2).map (Multiset.card ν' + ·))) :=
    fun q => wordPerm_append_map_add_lt_iff (h₁ _) (h₂ _) hm
  have hD := linearIndependent_dotMonomial_mul_tauWord_mul_idem (k := k) Q hQ
    (fun q : α × ι₁ × ι₂ =>
      l₁ q.2.1 ++ (l₂ q.2.2).map (Multiset.card ν' + ·) ++ shuffleWord (s q.1))
    (fun q a ha => by
      rcases List.mem_append.1 ha with ha | ha
      · exact (hB q a ha).2
      · exact lt_of_mem_shuffleWord _ a ha)
    (fun q => invCount_wordPerm_append_shuffleWord (fun a ha => (hB q a ha).1) (by
      rw [invCount_wordPerm_append_map_add (h₁ _) (h₂ _) hm, hred₁, hred₂, List.length_append,
        List.length_map]))
    (fun q q' h => by
      have h' : wordPerm (Multiset.card (ν' + ν''))
            (l₁ q.2.1 ++ (l₂ q.2.2).map (Multiset.card ν' + ·)) * shufflePerm (s q.1) =
          wordPerm (Multiset.card (ν' + ν''))
            (l₁ q'.2.1 ++ (l₂ q'.2.2).map (Multiset.card ν' + ·)) * shufflePerm (s q'.1) := by
        rw [← wordPerm_shuffleWord, ← wordPerm_shuffleWord (s q'.1), ← wordPerm_append,
          ← wordPerm_append]
        exact h
      obtain ⟨h3, h4⟩ :=
        mul_shufflePerm_injective (hcount _) (hcount _) (hblock q) (hblock q') h'
      have h5 := congrArg (blockLeft (Multiset.card ν')) h3
      have h6 := congrArg (blockRight (Multiset.card ν') (Multiset.card ν'')) h3
      rw [blockLeft_wordPerm_append_map_add (h₁ _) (h₂ _) hm,
        blockLeft_wordPerm_append_map_add (h₁ _) (h₂ _) hm] at h5
      rw [blockRight_wordPerm_append_map_add (h₁ _) (h₂ _) hm,
        blockRight_wordPerm_append_map_add (h₁ _) (h₂ _) hm] at h6
      exact Prod.ext (hs h4) (Prod.ext (hinj₁ h5) (hinj₂ h6)))
  have h2 := hD.comp (fun p : (_ : α) × (ι₁ × (Fin (Multiset.card ν') →₀ ℕ)) ×
      (ι₂ × (Fin (Multiset.card ν'') →₀ ℕ)) =>
      ((p.1, p.2.1.1, p.2.2.1), expAppend p.2.1.2 p.2.2.2, u)) (by
    rintro ⟨a, ⟨x, e⟩, ⟨y, f⟩⟩ ⟨a', ⟨x', e'⟩, ⟨y', f'⟩⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, h3, -⟩ := h
    obtain ⟨rfl, rfl⟩ := expAppend_inj h3
    rfl)
  have hfun : (fun p : (_ : α) × (ι₁ × (Fin (Multiset.card ν') →₀ ℕ)) ×
        (ι₂ × (Fin (Multiset.card ν'') →₀ ℕ)) =>
      juxt Q ν' ν''
          ((dotMonomial Q p.2.1.2 * tauWord Q (l₁ p.2.1.1) *
              idem Q (u' p.1)) ⊗ₜ[k]
            (dotMonomial Q p.2.2.2 * tauWord Q (l₂ p.2.2.1) *
              idem Q (u'' p.1))) *
        (tauWord Q (shuffleWord (s p.1)) * idem Q u)) = _ :=
    funext fun p => juxt_tmul_mul_tauWord_shuffleWord_mul_idem Q (hu p.1)
      (h₁ p.2.1.1) (l₂ p.2.2.1) p.2.1.2 p.2.2.2
  rw [hfun]
  exact h2

end Symmetric

end KLRAlgebra
