/-
The Kauffman quotients at the parameters of Sp(N), labelled by the diagrams of an alcove.
-/
import Canon.Lemmas.FurtherTheory.AssociatedFusionRanks
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.QuotientExistence

/-!
# The quotients of the Kauffman category for the symplectic groups

* `TubaWenzl.alcoveLabels N l`: the diagrams whose weights for `𝔰𝔭_{2N}` lie in the Weyl alcove at a
  root of unity with square of order `l`.
* `TubaWenzl.exists_alcoveLabelling`: they label a Kauffman quotient at the parameters of `Sp(N)`.
-/

open CategoryTheory MonoidalCategory TensorCat FurtherTheory.AssociatedFusion

universe v u

namespace TubaWenzl

/-- The Young diagrams with at most `N` rows, and with at most `l / 2 - N - 1` columns for even `l`
or at most `l - 2 N` boxes in the first two rows for odd `l`. -/
def alcoveLabels (N l : ℕ) : Set YoungDiagram :=
  {μ | μ.colLen 0 ≤ N ∧
    if 2 ∣ l then μ.rowLen 0 + N + 1 ≤ l / 2 else μ.rowLen 0 + μ.rowLen 1 + 2 * N ≤ l}

/-- **The quotient for `Sp(N)`** exists at every root of unity with nonzero loop value and is
labelled by the diagrams of the alcove, the generator by the one box. -/
theorem exists_alcoveLabelling {q r : ℂ} {N l : ℕ} (hN : 1 ≤ N) (hl : IsPrimitiveRoot (q ^ 2) l)
    (hNl : 2 * N + 1 < l) (hr : r = -q ^ (2 * N + 1)) (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0) :
    ∃ (D : Type u) (_ : Category.{v} D) (_ : Abelian D) (_ : Linear ℂ D) (_ : MonoidalCategory D)
      (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D) (_ : BraidedCategory D)
      (_ : IsSemisimple D) (_ : IsTensor ℂ D) (V : D),
      IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)) ∧
        HasMarkedLabels (alcoveLabels N l) V := by
  obtain ⟨D, _, _, _, _, _, _, _, _, _, V, hV⟩ :=
    exists_isKauffmanQuotient_family.{v, u} (o := false) hl (by omega) hN (by
      simpa only [familyValue, ← hr] using hd)
  simp only [familyValue, ← hr] at hV
  refine ⟨D, _, _, _, _, _, _, _, ‹_›, ‹_›, V, hV, ?_⟩
  rcases Nat.even_or_odd l with ⟨m, rfl⟩ | hodd
  · have := order_ne_of_symplectic hl hd hr
    have hS : alcoveLabels N (m + m) = symplecticLabels N (m - N - 1) := by
      ext μ
      simp only [alcoveLabels, symplecticLabels, Set.mem_ofPred_eq]
      split_ifs <;> omega
    rw [hS]
    exact FurtherTheory.AssociatedFusion.exists_marked_symplectic hV hd
      (by rwa [show 2 * (N + (m - N - 1) + 1) = m + m by omega]) hr hN (by omega)
  · obtain ⟨M, rfl⟩ : ∃ M, l = M + 2 * N := ⟨l - 2 * N, by omega⟩
    have hM := (Nat.odd_add.1 hodd).2 (even_two_mul N)
    have hS : alcoveLabels N (M + 2 * N) =
        YoungDiagram.transpose ⁻¹' orthoSymplecticLabels M N := by
      ext μ
      have := hodd.not_two_dvd_nat
      simp only [alcoveLabels, orthoSymplecticLabels, Set.mem_preimage, Set.mem_ofPred_eq,
        YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose, if_neg this]
      omega
    rw [hS]
    exact (exists_marked_symplectic_odd hV hd hl hM hr hN).transpose

end TubaWenzl
