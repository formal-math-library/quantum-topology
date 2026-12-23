import Canon.Lemmas.FurtherTheory.Webster.PairProjection
import Canon.Lemmas.FurtherTheory.Webster.VectorBox

/-!
# The module of a cap for the vector representation is a line

For the vector representation of `𝔰𝔩_(n + 1)` and every reduced word of the longest element, the
module `L_λ` is one-dimensional and sits in degree `0`.
-/

universe v

open QuantumGroup KLR KLR.CupCap FoamCat.Webster
open FloerLinks.Webster (pairClass pairClass_surjective smul_pairClass mem_pairObj_deg)
open FurtherTheory.WebsterCups (strandLetters_vector exists_boxIdem_eq_idem
  finrank_piece_pairObj_vector boxShift_eq_zero)

namespace FurtherTheory.Webster

/-- **The module `L_λ` of the vector representation** is a line in degree `0`. -/
theorem exists_line_pairModule_vector {n : ℕ} {k : Type v} [Field k] (D : ℕ)
    (Q : Fin n → Fin n → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials (CartanDatum.typeA n) Q)]
    {w : List (Fin n)} (hw : (CartanDatum.typeA n).IsLongestWord w) {lam mu : Fin n → ℕ}
    (hlam : ∀ i, lam i = if (i : ℕ) = 0 then 1 else 0)
    (hmu : ∀ i : Fin n, (i : ℕ) + 1 = n → 1 ≤ mu i) :
    ∃ v ∈ (pairModule (CartanDatum.typeA n) Q D w lam mu).deg 0, v ≠ 0 ∧
      ∀ x : pairModule (CartanDatum.typeA n) Q D w lam mu, ∃ r : k,
        x = algebraMap k (Block (CartanDatum.typeA n) Q w lam mu) r • v := by
  classical
  let C := CartanDatum.typeA n
  let M := FloerLinks.Webster.pairObj C D Q w lam mu
  have : Module.Finite k ((toVector C Q D ![lam, mu]).obj M) := finite_pairModule C Q D w lam mu
  have hP := finrank_piece_pairObj_vector D Q hw hlam hmu
  obtain ⟨h1, hL⟩ := strandLetters_vector hw hlam
  obtain ⟨s₀, hk0, hk1, hs, -⟩ := exists_boxIdem_eq_idem Q mu h1
  rw [hL] at hs
  have hcard : Multiset.card (content C w lam) = n := by simpa using congrArg List.length hs
  have hseq : ∀ a, (s₀.seq a : ℕ) = a := fun a => by
    have h := congrArg (fun L : List (Fin n) => L[(a : ℕ)]?) hs
    simp only [List.getElem?_ofFn, a.isLt, dif_pos] at h
    rw [List.getElem?_eq_getElem (by simpa using a.isLt.trans_eq hcard), List.getElem_finRange] at h
    exact congrArg Fin.val (Option.some_injective _ h)
  obtain ⟨v, hv, hall⟩ : ∃ v : pieceSubspace C Q D ![lam, mu] s₀ 0 M,
      v ≠ 0 ∧ ∀ x, ∃ r : k, r • v = x :=
    finrank_eq_one_iff'.1 ((hP s₀ 0).trans (if_pos ⟨rfl, hk0, hk1.trans hcard, hseq⟩))
  have hpiece : ∀ s d, ∀ x ∈ pieceSubspace C Q D ![lam, mu] s d M, ∃ r : k, r • v.1 = x := by
    intro s d x hx
    by_cases h : d = 0 ∧ (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = n ∧ ∀ a, (s.seq.1 a : ℕ) = a
    · obtain ⟨rfl, e0, e1, e⟩ := h
      obtain rfl : s = s₀ := StendhalTriple.ext
        (Subtype.ext (funext fun a => Fin.ext ((e a).trans (hseq a).symm)))
        (OrderHom.ext _ _ (funext fun m => Fin.ext (by
          fin_cases m
          · exact e0.trans hk0.symm
          · exact e1.trans (hk1.trans hcard).symm)))
      obtain ⟨r, hr⟩ := hall ⟨x, hx⟩
      exact ⟨r, congrArg Subtype.val hr⟩
    · have h0 : pieceSubspace C Q D ![lam, mu] s d M = ⊥ :=
        Submodule.finrank_eq_zero.1 ((hP s d).trans (if_neg h))
      rw [h0, Submodule.mem_bot] at hx
      exact ⟨0, (zero_smul k _).trans hx.symm⟩
  refine ⟨v.1, v.2.1, fun h => hv (Subtype.ext h), fun x => ?_⟩
  obtain ⟨z, rfl⟩ := pairClass_surjective C D Q w lam mu x
  have hz : z ∈ ⨆ m, TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ![lam, mu]
      (content C w lam) m := by
    rw [TensorProductAlgebra.iSup_grading]
    exact Submodule.mem_top
  suffices h : pairClass C D Q w lam mu z ∈ Submodule.span k {v.1} by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨r, hr.symm⟩
  induction hz using Submodule.iSup_induction' with
  | mem m z hz =>
    have hsum : z = ∑ s, TensorProductAlgebra.idem Q ![lam, mu] s * z :=
      ((one_mul z).symm.trans (congrArg (· * z) (TensorProductAlgebra.sum_idem Q _).symm)).trans
        (Finset.sum_mul _ _ _)
    rw [hsum, map_sum]
    refine Submodule.sum_mem _ fun s _ => Submodule.mem_span_singleton.2
      (hpiece s (m - D * boxShift C w lam) _ ⟨(mem_pairObj_deg C D Q w lam mu).2 ⟨_, ?_, rfl⟩, ?_⟩)
    · rw [sub_add_cancel, ← zero_add m]
      exact TensorProductAlgebra.mul_mem_grading Q _ _ _
        (TensorProductAlgebra.mk_mem_grading Q _ _ _
          (StendhalAlgebra.idem_mem_grading Q _ _ _ s)) hz
    · rw [smul_pairClass, ← mul_assoc, TensorProductAlgebra.idem_mul_idem]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

end FurtherTheory.Webster
