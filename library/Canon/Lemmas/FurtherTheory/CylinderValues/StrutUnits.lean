/-
Top-substantial series whose struts are those of a unit can be cancelled.
-/
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.ExponentialShift
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.StrutReduction

/-!
# Cancelling series with the struts of a unit

The exponentials of struts that join each top colour to the bottom colour of the same number, with
further struts between bottom colours, are units of the composition.  A series with these struts
differs from such a unit by diagrams with vertices, so it can be cancelled on the right.

## Main results

* `FurtherTheory.CylinderValues.expStruts_fromBlocks`.
* `FurtherTheory.CylinderValues.eq_id_of_comp_eq`.
-/

noncomputable section

namespace FurtherTheory.CylinderValues

open FiniteTypeFoundations Jacobi Matrix

variable {g : ℕ}

/-- **Struts of a block matrix:** those of the identity and those between bottom colours. -/
theorem expStruts_fromBlocks (A : Matrix (Fin g) (Fin g) ℚ) :
    JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • (fromBlocks 0 1 1 A : Matrix (ArcIndex g g) _ ℚ)) =
      TsA.expLink 1 *
        JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • A)) := by
  rw [TsA.expLink, JacobiSeries.shiftExp, JacobiSeries.expStruts, JacobiSeries.expStruts,
    JacobiSeries.recolour_exp_ofHomogeneous]
  refine JacobiSeries.exp_ofHomogeneous_add _ _ _ ?_
  have h : ∀ i j : Fin g, ((1 / 2 : ℚ) * (1 : Matrix (Fin g) (Fin g) ℚ) i j) •
      DiagramSpace.strut ℚ (Sum.inl i : ArcIndex g g) (Sum.inr j) +
      ((1 / 2 : ℚ) * (1 : Matrix (Fin g) (Fin g) ℚ) j i) •
      DiagramSpace.strut ℚ (Sum.inr j : ArcIndex g g) (Sum.inl i) =
      (1 : Matrix (Fin g) (Fin g) ℚ) j i • DiagramSpace.strut ℚ (Sum.inr j) (Sum.inl i) :=
    fun i j => by
      rw [DiagramSpace.strut_comm (Sum.inl i), ← add_smul, ← Matrix.transpose_apply 1 i j,
        Matrix.transpose_one, ← add_mul]
      norm_num
  simp only [DiagramSpace.strutsOfMatrix, DiagramSpace.shiftStruts, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_smul,
    Finset.sum_const_zero, zero_add, map_sum, map_smul, DiagramSpace.recolour_strut]
  rw [Finset.sum_comm, Finset.sum_add_distrib, ← add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h i j

/-- **A factor that changes nothing is the identity** when the other factor has a right inverse
up to diagrams with vertices. -/
theorem eq_id_of_comp_eq {z v s : TsA ℚ g g} (hz : TsA.comp z v = v)
    (hs : (TsA.comp v s).1 - (TsA.id ℚ g).1 ∈ JacobiSeries.iFilter ℚ _ 1) : z = TsA.id ℚ g := by
  obtain ⟨p, rfl⟩ : ∃ p, z = TsA.id ℚ g + p := ⟨z - TsA.id ℚ g, by abel⟩
  obtain ⟨q, hq⟩ : ∃ q, TsA.comp v s = TsA.id ℚ g + q := ⟨TsA.comp v s - TsA.id ℚ g, by abel⟩
  rw [hq, Submodule.coe_add, add_sub_cancel_left] at hs
  have hpv : TsA.comp p v = 0 := by
    rw [TsA.add_comp, TsA.id_comp] at hz
    exact add_eq_left.1 hz
  have hp : p = -TsA.comp p q := by
    refine (eq_neg_of_add_eq_zero_left (a := p) (b := TsA.comp p q) ?_ :)
    have h := TsA.comp_assoc p v s
    rw [hq, TsA.comp_add, TsA.comp_id, hpv] at h
    rw [← h]
    exact Subtype.ext (by simp [TsA.comp])
  have hn : ∀ n, p.1 ∈ JacobiSeries.iFilter ℚ _ n := by
    intro n
    induction n with
    | zero => simp [JacobiSeries.iFilter]
    | succ n ih =>
      rw [hp, Submodule.coe_neg]
      exact neg_mem (TsA.iFilter_comp ih hs)
  rw [show p = 0 from Subtype.ext (JacobiSeries.eq_zero_of_forall_mem_iFilter hn), add_zero]

/-- **A factor that changes nothing is the identity** when the struts of the other factor join
each top colour to the bottom colour of the same number, and bottom colours to one another. -/
theorem eq_id_of_sPart {z v : TsA ℚ g g} {A : Matrix (Fin g) (Fin g) ℚ} (hA : A.IsSymm)
    (hz : TsA.comp z v = v) (hv : JacobiSeries.sPart ℚ _ v.1 =
      JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • (fromBlocks 0 1 1 A : Matrix (ArcIndex g g) _ ℚ))) :
    z = TsA.id ℚ g := by
  have hmem : ∀ B : Matrix (Fin g) (Fin g) ℚ, TsA.expLink 1 *
      JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ B) ∈ topSubstantial ℚ g g :=
    fun B => TsA.mul_mem (TsA.expLink_mem 1) (JacobiSeries.recolour_mem_substantial (T := ∅) _
      (by rintro i ⟨j, hj⟩; exact (Sum.inl_ne_inr hj).elim)
      (JacobiSeries.mem_substantial.2 fun n => DiagramSpace.mem_substantialPart_empty _))
  set s : TsA ℚ g g := ⟨_, hmem ((1 / 2 : ℚ) • -A)⟩
  obtain ⟨r, hr⟩ : ∃ r, v = ⟨_, hmem ((1 / 2 : ℚ) • A)⟩ + r := ⟨v - ⟨_, hmem _⟩, by abel⟩
  have hone : TsA.comp ⟨_, hmem ((1 / 2 : ℚ) • A)⟩ s = TsA.id ℚ g := by
    refine Subtype.ext ((TsA.comp_shiftExp 1 _ 1 _ (hA.neg.smul _) (hmem _) (hmem _)).trans ?_)
    rw [Matrix.one_mul, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, smul_neg,
      add_neg_cancel, ← smul_zero (1 / 2 : ℚ), ← expStruts_fromBlocks, expStruts_swapMatrix]
  refine eq_id_of_comp_eq hz (s := s) ?_
  rw [hr, TsA.add_comp, hone, Submodule.coe_add, add_sub_cancel_left]
  refine TsA.iFilter_comp (b := 0) ?_ (by simp [JacobiSeries.iFilter])
  have h := sub_mem_iFilter_one (hv.trans (sPart_expStruts _).symm)
  rw [expStruts_fromBlocks] at h
  rw [hr] at h
  simpa using h

end FurtherTheory.CylinderValues

end
