import Canon.Lemmas.FurtherTheory.Webster.CupCoevaluation
import Canon.Lemmas.FurtherTheory.Webster.CupUnit
import Canon.Lemmas.FurtherTheory.Webster.VectorBox

/-!
# The cup of the vector representation

For the vector representation of `𝔰𝔩_(n + 1)` a cup over the empty row sends the ground field to a
line: the strands `0, …, n - 1` stand in order between the ends, and the line is in homological
degree `n` and internal degree `-n`, in units of `1 / D`. As the module of its ends is a line, the
cup is Webster's coevaluation.

## Main results

* `FurtherTheory.WebsterCups.finrank_cohomology_isCup_vector`
* `FurtherTheory.WebsterCups.nonempty_iso_coevaluationFunctor_vector`
-/

universe u v

open CategoryTheory

namespace FurtherTheory.WebsterCups

open FoamCat.Webster KLR KLR.CupCap QuantumGroup Webster
open FloerLinks.Webster (castBlock)

section Generator

variable {I : Type u} {C : CartanDatum I} {D : ℕ} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {n : ℕ}
  {ls : Fin n → I → ℕ} {ν : Multiset I}

/-- A module whose only piece is a line in degree `0` is spanned by a vector of that degree. -/
theorem exists_generator_of_finrank_piece (M : Mod C Q D ls ν) {s₀ : StendhalTriple ls ν}
    (h₀ : Module.finrank k ((piece C Q D ls s₀ 0).obj M) = 1)
    (h : ∀ s d, ¬ (d = 0 ∧ s = s₀) → Module.finrank k ((piece C Q D ls s d).obj M) = 0) :
    ∃ g : M.obj.carrier, g ≠ 0 ∧ g ∈ M.obj.deg 0 ∧
      ∀ x : M.obj.carrier, ∃ r : k, x = algebraMap k (TensorProductAlgebra Q ls ν) r • g := by
  have hM : Module.Finite k ((toVector C Q D ls).obj M) := M.property
  have hpiece : ∀ s d, ¬ (d = 0 ∧ s = s₀) → ∀ x ∈ M.obj.deg d,
      TensorProductAlgebra.idem Q ls s • x = 0 := fun s d hsd x hx => by
    have h1 : pieceSubspace C Q D ls s d M = ⊥ := Submodule.finrank_eq_zero.1 (h s d hsd)
    refine (Submodule.eq_bot_iff _).1 h1 _ ⟨?_, ?_⟩
    · have h2 := M.obj.smul_mem (Submodule.mem_map_of_mem (StendhalAlgebra.idem_mem_grading Q ls
        (form C D) (symmetrizer C D) s) : TensorProductAlgebra.idem Q ls s ∈ grading C Q D ls ν 0) hx
      rwa [zero_add] at h2
    · exact (mul_smul _ _ _).symm.trans
        (congrArg (· • x) (TensorProductAlgebra.idem_mul_idem Q ls s))
  have hsum : ∀ x : M.obj.carrier,
      ∑ s : StendhalTriple ls ν, TensorProductAlgebra.idem Q ls s • x = x := fun x => by
    rw [← Finset.sum_smul, TensorProductAlgebra.sum_idem, one_smul]
  have hdeg : ∀ x : M.obj.carrier, x ∈ M.obj.deg 0 := fun x => by
    obtain ⟨S, hS⟩ := @GradedModuleCatB.exists_degree_bound k _ _ _ _ _ _ M.obj M.property
    rw [← hS x]
    refine sum_mem fun d _ => ?_
    by_cases hd : d = 0
    · exact hd ▸ GradedModule.component_mem _ _ _
    · have h1 := GradedModule.component_mem M.obj.isInternal d x
      rw [← hsum (GradedModule.component M.obj.isInternal d x),
        Finset.sum_eq_zero fun s _ => hpiece s d (fun e => hd e.1) _ h1]
      exact zero_mem _
  have hmem : ∀ x : M.obj.carrier, TensorProductAlgebra.idem Q ls s₀ • x = x := fun x => by
    conv_rhs => rw [← hsum x]
    exact (Finset.sum_eq_single s₀ (fun s _ hs => hpiece s 0 (fun e => hs e.2) x (hdeg x))
      fun hs => absurd (Finset.mem_univ _) hs).symm
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 h₀
  exact ⟨v.1, fun e => hv0 (Subtype.ext e), v.2.1, fun x =>
    (hv ⟨x, hdeg x, hmem x⟩).imp fun r hr => (congrArg Subtype.val hr).symm⟩

end Generator

variable {n : ℕ} {w : List (Fin n)} {lam mu : Fin n → ℕ}

/-- The strands of the cup of the vector representation. -/
theorem exists_triple_vector (hw : (CartanDatum.typeA n).IsLongestWord w)
    (hlam : ∀ i, lam i = if (i : ℕ) = 0 then 1 else 0) :
    Multiset.card (content (CartanDatum.typeA n) w lam) = n ∧
      ∃ s₀ : StendhalTriple ![lam, mu] (content (CartanDatum.typeA n) w lam), ∀ s,
        s = s₀ ↔ (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = n ∧ ∀ a, (s.seq.1 a : ℕ) = a := by
  obtain ⟨h1, hL⟩ := strandLetters_vector hw hlam
  obtain ⟨s₀, hk0, hk1, hs, -⟩ :=
    exists_boxIdem_eq_idem (fun _ _ => (0 : MvPolynomial (Fin 2) ℚ)) mu h1
  rw [hL] at hs
  have hcard : Multiset.card (content (CartanDatum.typeA n) w lam) = n := by
    simpa using congrArg List.length hs
  have hseq : ∀ a, (s₀.seq.1 a : ℕ) = a := fun a => by
    have h := congrArg (fun L : List (Fin n) => L[(a : ℕ)]?) hs
    simp only [List.getElem?_ofFn, a.isLt, dif_pos] at h
    rw [List.getElem?_eq_getElem (by simpa using a.isLt.trans_eq hcard), List.getElem_finRange] at h
    exact congrArg Fin.val (Option.some_injective _ h)
  refine ⟨hcard, s₀, fun s => ⟨?_, fun ⟨e0, e1, e⟩ => ?_⟩⟩
  · rintro rfl
    exact ⟨hk0, hk1.trans hcard, hseq⟩
  · refine StendhalTriple.ext (Subtype.ext (funext fun a => Fin.ext ((e a).trans (hseq a).symm)))
      (OrderHom.ext _ _ (funext fun m => Fin.ext ?_))
    fin_cases m
    · exact e0.trans hk0.symm
    · exact e1.trans (hk1.trans hcard).symm

/-- Both shifts of a cup of the vector representation are `n`. -/
theorem twoRho_vector (hw : (CartanDatum.typeA n).IsLongestWord w)
    (hlam : ∀ i, lam i = if (i : ℕ) = 0 then 1 else 0) :
    KLR.CupCap.twoRho (CartanDatum.typeA n) w lam = n ∧
      twoRhoCheck (CartanDatum.typeA n) w lam = n := by
  have hcard := (exists_triple_vector (mu := lam) hw hlam).1
  refine ⟨?_, (twoRhoCheck_eq_card_content _ w lam).trans hcard⟩
  refine (twoRho_eq_sum_content _ w lam).trans (Eq.trans ?_ hcard)
  exact (congrArg Multiset.sum (Multiset.map_const (content (CartanDatum.typeA n) w lam) 1)).trans
    (by simp)

/-- The dual of the vector representation has the last fundamental weight. -/
theorem dualWeight_vector (hw : (CartanDatum.typeA n).IsLongestWord w)
    (hlam : ∀ i, lam i = if (i : ℕ) = 0 then 1 else 0) (i : Fin n) :
    dualWeight (CartanDatum.typeA n) w lam i = if (i : ℕ) + 1 = n then 1 else 0 := by
  have h0 : (fun i => (lam i : ℤ)) = vectorWeight n 0 := by
    funext i
    rw [vectorWeight, hlam]
    split_ifs <;> simp_all
  obtain ⟨-, m, -, h1, h2⟩ := range_append_strandLetters
    (CartanDatum.IsLongestWord.isFiniteType _ hw) lam [] w 0 (Nat.zero_le n) hw.1 h0
  rw [← h0, (strandLetters_vector hw hlam).2] at h1
  obtain rfl : n = m := by simpa using congrArg List.length h1
  have h3 := natCast_dualWeight _ hw lam i
  rw [List.nil_append] at h2
  rw [h2, vectorWeight] at h3
  have hi := i.isLt
  split_ifs at h3 ⊢ <;> omega

variable {k : Type v} [Field k] {D : ℕ} {Q : Fin n → Fin n → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials (CartanDatum.typeA n) Q)]

/-- **A cup of the vector representation sends the ground field to a line**, in homological degree
`n` and internal degree `-n D`, at the strands `0, …, n - 1` in order between the ends. -/
theorem finrank_cohomology_isCup_vector (hw : (CartanDatum.typeA n).IsLongestWord w)
    (hlam : ∀ i, lam i = if (i : ℕ) = 0 then 1 else 0)
    (hmu : ∀ i : Fin n, (i : ℕ) + 1 = n → 1 ≤ mu i)
    {Φ : Cat (CartanDatum.typeA n) Q D (![lam, mu] ∘ gapSkip (0 : Fin 1)) ⥤
      Cat (CartanDatum.typeA n) Q D ![lam, mu]}
    (h : IsCup (CartanDatum.typeA n) D Q w ![lam, mu] (0 : Fin 1) Φ)
    (s : StendhalTriple ![lam, mu] (content (CartanDatum.typeA n) w lam)) (p d : ℤ) :
    Module.finrank k ((cohomology (CartanDatum.typeA n) Q D ![lam, mu] s p d).obj
        (Φ.obj (unitObj (CartanDatum.typeA n) Q D _) (content (CartanDatum.typeA n) w lam))) =
      if p = n ∧ d = -(D * n) ∧ (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = n ∧
        ∀ a, (s.seq.1 a : ℕ) = a then 1 else 0 := by
  obtain ⟨h1, h2⟩ := twoRho_vector hw hlam
  rw [finrank_cohomology_isCup_unitObj _ D Q w h, finrank_piece_pairObj_vector D Q hw hlam hmu, h1,
    h2]
  by_cases hp : p = n
  · rw [if_pos hp]
    exact if_congr (by rw [and_iff_right hp, eq_neg_iff_add_eq_zero]) rfl rfl
  · rw [if_neg hp, if_neg fun h => hp h.1]

/-- **A cup of the vector representation is the coevaluation.** -/
theorem nonempty_iso_coevaluationFunctor_vector (hw : (CartanDatum.typeA n).IsLongestWord w)
    (hlam : ∀ i, lam i = if (i : ℕ) = 0 then 1 else 0)
    {Φ : Cat (CartanDatum.typeA n) Q D
        (![lam, dualWeight (CartanDatum.typeA n) w lam] ∘ gapSkip (0 : Fin 1)) ⥤
      Cat (CartanDatum.typeA n) Q D ![lam, dualWeight (CartanDatum.typeA n) w lam]}
    (h : IsCup (CartanDatum.typeA n) D Q w ![lam, dualWeight (CartanDatum.typeA n) w lam]
      (0 : Fin 1) Φ) :
    Nonempty (Φ ⋙ Pi.eval _ (content (CartanDatum.typeA n) w lam) ≅
      Pi.eval _ (0 : Multiset (Fin n)) ⋙ castBlock (CartanDatum.typeA n) Q D
          (Subsingleton.elim (![lam, dualWeight (CartanDatum.typeA n) w lam] ∘
            gapSkip (0 : Fin 1)) Fin.elim0)
          (rfl : (0 : Multiset (Fin n)) = 0) ⋙
        coevaluationFunctor (CartanDatum.typeA n) Q D w lam) := by
  obtain ⟨-, s₀, hs₀⟩ :=
    exists_triple_vector (mu := dualWeight (CartanDatum.typeA n) w lam) hw hlam
  have hfin := finrank_piece_pairObj_vector D Q hw hlam (mu := dualWeight (CartanDatum.typeA n) w lam)
    fun i hi => by rw [dualWeight_vector hw hlam, if_pos hi]
  obtain ⟨g, hg, hgd, hspan⟩ := exists_generator_of_finrank_piece
    (FloerLinks.Webster.pairObj (CartanDatum.typeA n) D Q w lam _) (s₀ := s₀)
    ((hfin _ _).trans (if_pos ⟨rfl, (hs₀ _).1 rfl⟩))
    fun s d hsd => (hfin _ _).trans (if_neg fun e => hsd ⟨e.1, (hs₀ _).2 e.2⟩)
  exact nonempty_iso_coevaluationFunctor_of_isCup hg hgd hspan h

end FurtherTheory.WebsterCups
