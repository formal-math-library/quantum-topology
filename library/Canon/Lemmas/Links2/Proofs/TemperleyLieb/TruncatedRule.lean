import Canon.CategoryTheory.Monoidal.Fusion.Examples
import Canon.CategoryTheory.Monoidal.Fusion.RankFive
import Canon.Lemmas.RingTheory.TruncatedClebschGordan
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.FusionRules
import Canon.RingTheory.Sl2VerlindeRing

/-!
# The truncated Clebsch–Gordan rule

The coefficients of the truncated Clebsch–Gordan rule that the proofs on the Temperley–Lieb
category use are the official fusion coefficients of affine `sl₂`, at every level and for all
labels. In particular they are the structure constants of the Verlinde ring of `sl₂`.

## Main results

* `Published2.Links.TemperleyLieb.truncatedCG_eq_fusionCoeff`
* `Published2.Links.TemperleyLieb.truncatedCG_eq_su2`
* `Published2.Links.TemperleyLieb.isSl2VerlindeRing_iff_truncatedCG`
-/

namespace Published2.Links.TemperleyLieb

open Module

/-- At every level `k` and for all labels `a`, `b`, `c`, also those above the level, the truncated
Clebsch–Gordan coefficient of the proofs is the official fusion coefficient of affine `sl₂`. -/
theorem truncatedCG_eq_fusionCoeff (k a b c : ℕ) :
    Canon.TL.truncatedCG k a b c = AffineSl2.fusionCoeff k a b c := by
  unfold Canon.TL.truncatedCG AffineSl2.fusionCoeff
  exact if_congr (by omega) rfl rfl

/-- The truncated Clebsch–Gordan coefficient of the proofs is the entry of the official fusion
table of `SU(2)` at level `k`. -/
theorem truncatedCG_eq_su2 (k a b c : ℕ) :
    Canon.TL.truncatedCG k a b c = FusionTable.su2 k a b c := by
  unfold Canon.TL.truncatedCG FusionTable.su2
  exact if_congr (by rw [Nat.even_iff]) rfl rfl

/-- A ring with a basis `V 0, …, V k` and the duality `dual` is the official Verlinde ring of `sl₂`
at level `k` exactly when `V 0` is the identity, the duality is trivial and the structure constants
are the truncated Clebsch–Gordan coefficients of the proofs. -/
theorem isSl2VerlindeRing_iff_truncatedCG {k : ℕ} {A : Type*} [Ring A]
    (V : Basis (Fin (k + 1)) ℤ A) (dual : Fin (k + 1) → Fin (k + 1)) :
    IsSl2VerlindeRing k V dual ↔
      V 0 = 1 ∧ (∀ i, dual i = i) ∧
        ∀ a b c, V.repr (V a * V b) c = Canon.TL.truncatedCG k a b c := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h a b c => ?_, fun h a b =>
    TruncatedClebschGordan.basis_mul_eq_sum_Icc V (fun i j m => ?_) a b⟩
  · rw [h a b, TruncatedClebschGordan.sum_Icc_eq_sum_filter, truncatedCG_eq_su2, map_sum,
      Finsupp.finsetSum_apply]
    simp only [Basis.repr_self, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_filter,
      Finset.mem_univ, true_and, FusionTable.su2]
    push_cast
    rfl
  · rw [h i j m, truncatedCG_eq_su2, FusionTable.su2]
    push_cast
    rfl

end Published2.Links.TemperleyLieb
