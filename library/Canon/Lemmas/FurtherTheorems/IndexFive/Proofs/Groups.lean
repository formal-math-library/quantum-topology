import Canon.Subfactor.SmallIndex.Proofs.IndexFive.Models
import Canon.Subfactor.SmallIndex.Proofs.IndexFive.Theorem

/-!
# Index five: which groups give the seven standard invariants

The five transitive groups of degree five, acting outerly in any way on factors of type II₁, give
five inclusions `R ^ G ⊆ R ^ S` of index five, `S` the stabiliser of a point. The first three have
self-dual standard invariants, the last two do not, and every irreducible inclusion of index five
that is not Temperley–Lieb–Jones has the standard invariant of one of the five or is dual to one
of the last two.

## Main results

* `FurtherTheorems.IndexFive.base`: the five inclusions.
* `FurtherTheorems.IndexFive.eq_of_haveIsomorphic`: no two of them have isomorphic invariants.
* `FurtherTheorems.IndexFive.haveDual_self_iff`: which of them are self-dual.
* `FurtherTheorems.IndexFive.exists_of_index_five`: there are no others.
-/

open Module MulAction
open VonNeumannAlgebra (jonesIndex)
open Subfactor SmallIndexSubfactors

universe u

namespace FurtherTheorems.IndexFive

variable {H : Fin 5 → Type u} [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℂ (H k)]
  [∀ k, CompleteSpace (H k)] {R N M : ∀ k, VonNeumannAlgebra (H k)}
  {α : ∀ k, fivePointGroup k →* ((R k).toStarSubalgebra ≃⋆ₐ[ℂ] (R k).toStarSubalgebra)}
  (hR : ∀ k, (R k).IsIIOneFactor) (hα : ∀ k, IsOuterAction (R k) (α k))
  (hN : ∀ k, IsFixedPointAlgebra (R k) (α k) Set.univ (N k))
  (hM : ∀ k, IsFixedPointAlgebra (R k) (α k)
    (stabilizer (fivePointGroup k) (0 : Fin 5) : Set (fivePointGroup k)) (M k))

include hR hα hN hM

/-- The five inclusions are irreducible inclusions of factors of type II₁ of index five. -/
theorem base (k : Fin 5) : (N k).IsIIOneFactor ∧ (M k).IsIIOneFactor ∧
    IsIrreducible (N k) (M k) ∧ jonesIndex (N k) (M k) = 5 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ :=
    isIrreducible_and_jonesIndex_of_isFixedPointAlgebra (hα k) (hR k) (hN k) (hM k)
  refine ⟨h₁, h₂, h₃, ?_⟩
  rw [h₄, index_stabilizer_fivePointGroup]
  norm_num

/-- The five inclusions have finite index. -/
theorem jonesIndex_ne_top (k : Fin 5) : jonesIndex (N k) (M k) ≠ ⊤ := by
  rw [(base hR hα hN hM k).2.2.2]
  exact ENNReal.ofNat_ne_top

/-- In a standard invariant the box `A 0 4` has the number of orbits of the group on quadruples
of points as dimension. -/
theorem exists_finrank_box (k : Fin 5) : ∃ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄)
    (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄) (G : CommutingSquareLattice 𝔄),
    IsStandardInvariant (N k) (M k) G ∧ finrank ℂ (G.alg 0 4) =
      Nat.card (orbitRel.Quotient (fivePointGroup k) (Fin 4 → Fin 5)) := by
  have hb := base hR hα hN hM k
  have := isPretransitive_fivePointGroup k
  obtain ⟨𝔄, j₁, j₂, j₃, j₄, G, hG⟩ := exists_standardInvariant hb.1 hb.2.1 hb.2.2.1.1
    (jonesIndex_ne_top hR hα hN hM k)
  obtain ⟨e⟩ := nonempty_algEquiv_box_even (n := 5) (hα k) (hR k) (hN k) (hM k)
    (exists_smul_eq _ 0) hG 2
  exact ⟨𝔄, j₁, j₂, j₃, j₄, G, hG, e.toLinearEquiv.finrank_eq.trans
    (finrank_invariantBlocks_tuples (G := fivePointGroup k) (X := Fin 5) 2)⟩

/-- None of the five inclusions is Temperley–Lieb–Jones. -/
theorem not_isTemperleyLiebJones (k : Fin 5) : ¬ IsTemperleyLiebJones (N k) (M k) := by
  have hb := base hR hα hN hM k
  obtain ⟨𝔄, j₁, j₂, j₃, j₄, G, hG, hdim⟩ := exists_finrank_box hR hα hN hM k
  refine not_isTemperleyLiebJones_of_finrank_ne (isExtremal_of_isIrreducible hb.2.2.1 hb.1 hb.2.1
    (jonesIndex_ne_top hR hα hN hM k)) ?_ hG (k := 4) ?_
  · rw [hb.2.2.2]; norm_num
  · rw [hdim, natCard_orbits_four, show catalan 4 = 14 by
      rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]; rfl]
    fin_cases k <;> decide

/-- No two of the five inclusions have isomorphic standard invariants. -/
theorem eq_of_haveIsomorphic {k l : Fin 5}
    (h : HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l)) : k = l := by
  obtain ⟨_, _, _, _, _, G, hG, hdim⟩ := exists_finrank_box hR hα hN hM k
  obtain ⟨_, _, _, _, _, G', hG', hdim'⟩ := exists_finrank_box hR hα hN hM l
  exact natCard_orbits_four_injective
    (hdim.symm.trans ((finrank_box_congr h hG hG' 0 4).1.trans hdim'))

/-- None of the five inclusions has the dual invariant of another one. -/
theorem eq_of_haveDual {k l : Fin 5}
    (h : HaveDualStandardInvariants (N k) (M k) (N l) (M l)) : k = l := by
  obtain ⟨_, _, _, _, _, G, hG, hdim⟩ := exists_finrank_box hR hα hN hM k
  obtain ⟨_, _, _, _, _, G', hG', hdim'⟩ := exists_finrank_box hR hα hN hM l
  exact natCard_orbits_four_injective
    (hdim.symm.trans ((finrank_box_of_haveDual h hG hG' (Nat.zero_le 4)).symm.trans hdim'))

/-- The inclusions of the alternating and of the symmetric group are not self-dual. -/
theorem not_haveDual_self {i : Fin 5} (hi : i = 3 ∨ i = 4) :
    ¬ HaveDualStandardInvariants (N i) (M i) (N i) (M i) := fun h => by
  have hb := base hR hα hN hM i
  have := isPretransitive_fivePointGroup i
  obtain ⟨𝔄, j₁, j₂, j₃, j₄, G, hG⟩ := exists_standardInvariant hb.1 hb.2.1 hb.2.2.1.1
    (jonesIndex_ne_top hR hα hN hM i)
  obtain ⟨e₀⟩ := nonempty_algEquiv_box_even (n := 5) (hα i) (hR i) (hN i) (hM i)
    (exists_smul_eq _ 0) hG 4
  obtain ⟨e₁⟩ := nonempty_algEquiv_box_odd (n := 5) (hα i) (hR i) (hN i) (hM i)
    (exists_smul_eq _ 0) hG 4
  refine not_haveIsomorphic_dual_of_finrank_center_ne hG h (i := 0) (j := 8) ?_
    (haveIsomorphic_refl hb.1 hb.2.1 hb.2.2.1.1 (jonesIndex_ne_top hR hα hN hM i))
  rw [finrank_center_congr e₀, finrank_center_congr e₁]
  exact finrank_center_box_four_ne_five hi

/-- **There are no other invariants of index five.** An irreducible inclusion of index five that
is not Temperley–Lieb–Jones has the standard invariant of one of the five inclusions, or is dual
to that of the alternating or of the symmetric group. -/
theorem exists_of_index_five {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {P Q : VonNeumannAlgebra K} (hP : P.IsIIOneFactor) (hQ : Q.IsIIOneFactor)
    (hirr : IsIrreducible P Q) (h5 : jonesIndex P Q = 5) (hT : ¬ IsTemperleyLiebJones P Q) :
    (∃ k, HaveIsomorphicStandardInvariants P Q (N k) (M k)) ∨
      ∃ k, (k = 3 ∨ k = 4) ∧ HaveDualStandardInvariants (N k) (M k) P Q := by
  have hb := base hR hα hN hM
  have hfin := jonesIndex_ne_top hR hα hN hM
  have hnT := not_isTemperleyLiebJones hR hα hN hM
  have hext : ∀ k, IsExtremal (N k) (M k) := fun k =>
    isExtremal_of_isIrreducible (hb k).2.2.1 (hb k).1 (hb k).2.1 (hfin k)
  have hrefl : ∀ k, HaveIsomorphicStandardInvariants (N k) (M k) (N k) (M k) := fun k =>
    haveIsomorphic_refl (hb k).1 (hb k).2.1 (hb k).2.2.1.1 (hfin k)
  choose A B hA hB hAB hidx hd using fun k =>
    exists_haveDualStandardInvariants (hb k).1 (hb k).2.1 (hb k).2.2.1 (hfin k)
  obtain ⟨_, _, _, _, N', M', -, -, hcover, -⟩ := seven_standardInvariants_index_five_proved.{u}
  -- model `k` is the inclusion of group `s k`, or its dual if `b k` holds
  let s : Fin 7 → Fin 5 := ![0, 1, 2, 3, 4, 3, 4]
  let b : Fin 7 → Bool := ![false, false, false, false, false, true, true]
  have hsb : ∀ k l, s k = s l → b k = b l → k = l := by decide
  have hbs : ∀ k, b k = true → s k = 3 ∨ s k = 4 := by decide
  have hmodel : ∀ k, ∃ c, HaveIsomorphicStandardInvariants
      (bif b k then A (s k) else N (s k)) (bif b k then B (s k) else M (s k)) (N' c) (M' c) := by
    intro k
    cases hk : b k <;> simp only [cond_true, cond_false]
    · exact (hcover _ _ _ (hb _).1 (hb _).2.1 (hb _).2.2.1 (hb _).2.2.2).resolve_left (hnT _)
    · exact (hcover _ _ _ (hA _) (hB _) (hAB _) ((hidx _).trans (hb _).2.2.2)).resolve_left
        fun h => hnT _ (isTemperleyLiebJones_of_haveDual (haveDual_symm (hd _) (hext _)) h)
  choose c hc using hmodel
  have hinj : Function.Injective c := fun k l hkl => by
    have h := haveIsomorphic_trans (hc k) (hkl ▸ haveIsomorphic_symm (hc l))
    have hno : ∀ i j, (i = 3 ∨ i = 4) →
        ¬ HaveIsomorphicStandardInvariants (A i) (B i) (N j) (M j) := fun i j hi h => by
      have h' := haveDual_congr (hd i) (hrefl i) h
      obtain rfl := eq_of_haveDual hR hα hN hM h'
      exact not_haveDual_self hR hα hN hM hi h'
    cases hk : b k <;> cases hl : b l <;> simp only [hk, hl, cond_true, cond_false] at h
    · exact hsb k l (eq_of_haveIsomorphic hR hα hN hM h) (hk.trans hl.symm)
    · exact absurd (haveIsomorphic_symm h) (hno _ _ (hbs l hl))
    · exact absurd h (hno _ _ (hbs k hk))
    · exact hsb k l (eq_of_haveIsomorphic hR hα hN hM
        (haveDual_unique (haveDual_symm (hd _) (hext _))
          (haveDual_congr (haveDual_symm (hd _) (hext _)) (haveIsomorphic_symm h) (hrefl _))))
        (hk.trans hl.symm)
  obtain ⟨c₀, h₀⟩ := (hcover K P Q hP hQ hirr h5).resolve_left hT
  obtain ⟨k, rfl⟩ := Finite.injective_iff_surjective.1 hinj c₀
  have h := haveIsomorphic_trans h₀ (haveIsomorphic_symm (hc k))
  cases hk : b k <;> simp only [hk, cond_true, cond_false] at h
  · exact .inl ⟨_, h⟩
  · exact .inr ⟨s k, hbs k hk, haveDual_congr (hd _) (hrefl _) (haveIsomorphic_symm h)⟩

/-- Exactly the first three inclusions are self-dual. -/
theorem haveDual_self_iff (k : Fin 5) :
    HaveDualStandardInvariants (N k) (M k) (N k) (M k) ↔ ¬ (k = 3 ∨ k = 4) := by
  refine ⟨fun h hk => not_haveDual_self hR hα hN hM hk h, fun hk => ?_⟩
  have hb := base hR hα hN hM
  have hfin := jonesIndex_ne_top hR hα hN hM
  have hext : ∀ k, IsExtremal (N k) (M k) := fun k =>
    isExtremal_of_isIrreducible (hb k).2.2.1 (hb k).1 (hb k).2.1 (hfin k)
  have hrefl : ∀ k, HaveIsomorphicStandardInvariants (N k) (M k) (N k) (M k) := fun k =>
    haveIsomorphic_refl (hb k).1 (hb k).2.1 (hb k).2.2.1.1 (hfin k)
  obtain ⟨A, B, hA, hB, hAB, hidx, hd⟩ :=
    exists_haveDualStandardInvariants (hb k).1 (hb k).2.1 (hb k).2.2.1 (hfin k)
  rcases exists_of_index_five hR hα hN hM hA hB hAB (hidx.trans (hb k).2.2.2) fun h =>
      not_isTemperleyLiebJones hR hα hN hM k
        (isTemperleyLiebJones_of_haveDual (haveDual_symm hd (hext k)) h) with ⟨l, hl⟩ | ⟨l, hl, hl'⟩
  · have h := haveDual_congr hd (hrefl k) hl
    obtain rfl := eq_of_haveDual hR hα hN hM h
    exact h
  · -- then the inclusions `k` and `l` have a common dual
    obtain rfl := eq_of_haveIsomorphic hR hα hN hM
      (haveDual_unique (haveDual_symm hd (hext k)) (haveDual_symm hl' (hext l)))
    exact absurd hl hk

end FurtherTheorems.IndexFive
