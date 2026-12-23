import Canon.Lemmas.KLR.ParabolicWords
import Canon.Lemmas.KLR.ShuffleWord
import Canon.Lemmas.KLR.BlockWord
import Canon.Lemmas.KLR.DotsLeft

/-!
# The restriction of a sequence module is spanned by the shuffles

For a sequence `u` of content `ν' + ν''` and the ring `R = R(ν' + ν'')` of a symmetric matrix `Q`
with nonzero entries off the diagonal over a field, the dots having positive degree,
the space `1_{ν',ν''} R 1_u` is spanned by the products

`ι_{ν',ν''}(x^{e'} τ_{v'} 1_{u|s} ⊗ x^{e''} τ_{v''} 1_{u|sᶜ}) τ_s 1_u`

over the markings `s` of `u` for `(ν', ν'')`, where `u|s` and `u|sᶜ` are the subsequences of the
marked and of the unmarked letters and `τ_s` is the product of crossings along the shuffle of `s`
(`KLRAlgebra.mem_span_juxt_mul_tauWord_shuffleWord`): the spanning half of the decomposition of
the restriction of `R 1_u` (Khovanov–Lauda I, Proposition 2.18).

The proof takes the basis `x^e τ_{W g} 1_j` of `R` with the dots on the left, for the reduced
words `W g` that are the word of a permutation of the two blocks followed by the word of a
shuffle, and multiplies by `1_{ν',ν''}` on the left and by `1_u` on the right: a basis element is
kept, as a product of the displayed form, or killed.
-/

universe u v

open scoped TensorProduct

open Garside.Perm (invCount)

namespace KLRAlgebra

/-- A diagram `x` that commutes with `1_{ν',ν''}`, followed by the crossings along a word `l`
on the strands coloured by `j`: the idempotent `1_{ν',ν''}` moves to the sequence that the word
makes of `j`. -/
theorem splitIdem_mul_mul_tauWord_mul_idem {I : Type u} {k : Type v} [CommRing k]
    (Q : I → I → MvPolynomial (Fin 2) k) {ν' ν'' : Multiset I} {x : KLRAlgebra Q (ν' + ν'')}
    (hx : Commute (splitIdem Q ν' ν'') x) (l : List ℕ) (j : Seq (ν' + ν'')) :
    splitIdem Q ν' ν'' * (x * tauWord Q l * idem Q j) =
      x * (splitIdem Q ν' ν'' * idem Q (j.comp (wordPerm (Multiset.card (ν' + ν'')) l)⁻¹)) *
        (tauWord Q l * idem Q j) := by
  calc splitIdem Q ν' ν'' * (x * tauWord Q l * idem Q j)
      = splitIdem Q ν' ν'' * x * (tauWord Q l * idem Q j) := by simp only [mul_assoc]
    _ = x * splitIdem Q ν' ν'' * (idem Q (j.comp (wordPerm (Multiset.card (ν' + ν'')) l)⁻¹) *
          (tauWord Q l * idem Q j)) := by rw [hx.eq, idem_mul_tauWord_mul_idem]
    _ = _ := by simp only [mul_assoc]

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] (hpos : ∀ i, 0 < c i i)
  (hQ : ∀ c d, c ≠ d → Q c d ≠ 0 ∧ Q d c = MvPolynomial.rename (Equiv.swap 0 1) (Q c d))
  {ν' ν'' : Multiset I}
include c hpos hQ

/-- **Spanning half of the restriction decomposition of a sequence module.** For a sequence `u`
of content `ν' + ν''`, every element of `1_{ν',ν''} R(ν' + ν'') 1_u` is a combination of the
products `ι(x^{e'} τ_{v'} 1_{u|s} ⊗ x^{e''} τ_{v''} 1_{u|sᶜ}) τ_s 1_u` over the markings `s` of
`u` for `(ν', ν'')`. -/
theorem mem_span_juxt_mul_tauWord_shuffleWord (u : Seq (ν' + ν''))
    {y : KLRAlgebra Q (ν' + ν'')}
    (hy : y * idem Q u = y) (hy' : splitIdem Q ν' ν'' * y = y) :
    y ∈ Submodule.span k {z | ∃ (s : Fin (Multiset.card (ν' + ν'')) → Bool) (h : u.IsMarking s)
      (v' : Equiv.Perm (Fin (Multiset.card ν'))) (e' : Fin (Multiset.card ν') →₀ ℕ)
      (v'' : Equiv.Perm (Fin (Multiset.card ν''))) (e'' : Fin (Multiset.card ν'') →₀ ℕ),
      z = juxt Q ν' ν''
          ((dotMonomial Q e' * tauWord Q (permWord v') *
              idem Q (u.markedLeft s h)) ⊗ₜ[k]
            (dotMonomial Q e'' * tauWord Q (permWord v'') *
              idem Q (u.markedRight s h))) *
        (tauWord Q (shuffleWord s) * idem Q u)} := by
  classical
  have hm : Multiset.card ν' + Multiset.card ν'' = Multiset.card (ν' + ν'') :=
    (Multiset.card_add ν' ν'').symm
  have hp : Multiset.card ν' ≤ Multiset.card (ν' + ν'') := by omega
  -- the reduced words: a word of the two blocks followed by the word of a shuffle
  have hW : ∀ g : Equiv.Perm (Fin (Multiset.card (ν' + ν''))),
      wordPerm (Multiset.card (ν' + ν''))
        (blockWord (Multiset.card ν') (Multiset.card ν'') (blockPart (Multiset.card ν') g) ++
          shuffleWord (markOf (Multiset.card ν') g)) = g := fun g => by
    rw [wordPerm_append, wordPerm_blockWord hm (isBlockPerm_blockPart hp g), wordPerm_shuffleWord]
    exact (eq_blockPart_mul_shufflePerm (Multiset.card ν') g).symm
  have hWred : ∀ g : Equiv.Perm (Fin (Multiset.card (ν' + ν''))),
      (blockWord (Multiset.card ν') (Multiset.card ν'') (blockPart (Multiset.card ν') g) ++
        shuffleWord (markOf (Multiset.card ν') g)).length = invCount g := fun g => by
    have h1 := invCount_wordPerm_append_shuffleWord (s := markOf (Multiset.card ν') g)
      (l := blockWord (Multiset.card ν') (Multiset.card ν'') (blockPart (Multiset.card ν') g))
      (fun a ha => by
        rw [markCount_markOf hp]
        exact (lt_of_mem_blockWord hm _ a ha).1)
      (by rw [wordPerm_blockWord hm (isBlockPerm_blockPart hp g),
        length_blockWord hm (isBlockPerm_blockPart hp g)])
    rw [← h1, hW g]
  have hyspan := (span_dotMonomial_mul_tauWord_mul_idem (k := k) c Q hpos hQ hW hWred).ge
    (Submodule.mem_top (x := y))
  -- multiply by `1_{ν',ν''}` on the left and by `1_u` on the right
  have hLy : (LinearMap.mulLeft k (splitIdem Q ν' ν'')).comp
      (LinearMap.mulRight k (idem Q u)) y = y := by
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, hy, hy']
  rw [← hLy]
  have hmap := Submodule.mem_map_of_mem
    (f := (LinearMap.mulLeft k (splitIdem Q ν' ν'')).comp
      (LinearMap.mulRight k (idem Q u))) hyspan
  rw [Submodule.map_span] at hmap
  refine Submodule.span_le.2 ?_ hmap
  rintro _ ⟨_, ⟨⟨g, e, j⟩, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
  simp only
  by_cases hj : j = u
  swap
  · rw [mul_assoc _ (idem Q j), idem_mul_idem_of_ne _ hj, mul_zero, mul_zero]
    exact zero_mem _
  subst hj
  have key : ∀ B S : List ℕ, splitIdem Q ν' ν'' *
      (dotMonomial Q e * tauWord Q (B ++ S) * idem Q j *
        idem Q j) =
      splitIdem Q ν' ν'' * (dotMonomial Q e * tauWord Q B *
        tauWord Q S * idem Q j) := fun B S => by
    simp only [tauWord_append, mul_assoc, idem_mul_idem]
  rw [key, splitIdem_mul_mul_tauWord_mul_idem Q
      (commute_splitIdem_of_mem_blockSub Q
        (mul_mem (dotMonomial_mem_blockSub Q e)
          (tauWord_mem_blockSub Q
            fun a ha => (lt_of_mem_blockWord hm _ a ha).1))),
    wordPerm_shuffleWord]
  by_cases h : j.IsMarking (markOf (Multiset.card ν') g)
  · rw [← Seq.markedLeft_append_markedRight h, splitIdem_mul_idem_append]
    obtain ⟨e₁, e₂, rfl⟩ := exists_expAppend_eq e
    refine Submodule.subset_span ⟨markOf (Multiset.card ν') g, h,
      blockLeft (Multiset.card ν') (blockPart (Multiset.card ν') g), e₁,
      blockRight (Multiset.card ν') (Multiset.card ν'') (blockPart (Multiset.card ν') g), e₂, ?_⟩
    rw [juxt_dotMonomial_mul_tauWord_mul_idem Q (lt_of_mem_permWord _)]
    rfl
  · rw [splitIdem_mul_idem_of_forall_ne, mul_zero, zero_mul]
    · exact zero_mem _
    · intro i' i'' hi
      have h1 := Seq.isMarking_markOf hi.symm
      have h2 := markOf_mul_shufflePerm (s := markOf (Multiset.card ν') g)
        (IsBlockPerm.one (markCount (markOf (Multiset.card ν') g)))
      rw [one_mul, markCount_markOf hp] at h2
      rw [h2] at h1
      exact h h1

end KLRAlgebra
