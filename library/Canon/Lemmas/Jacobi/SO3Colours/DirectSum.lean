/-
The weight series of a sum of representations of `sl_2`.
-/
import Canon.ChordDiagram.LieWeightSystem
import Canon.Lemmas.ChordDiagram.Coproduct
import Canon.Lemmas.Jacobi.SO3Colours.Series
import Canon.Lemmas.LieSuper.SlTwoTrace.Representation

/-!
# The weight series of a sum of representations

For the representation of `sl_2` on a sum of irreducible ones the trace along a circle is the sum
of the traces in the summands. So the weight series of the Killing form is the sum over the
colourings of the circles by summands of the coloured weight series of the spin matrices at
`-1 / 2` for each chord.

## Main results

* `Jacobi.lieWeightSeries_spinRep`
-/

noncomputable section

namespace Jacobi

open Finset ChordDiagram SlTwoTrace

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The spin matrices of any dimensions form a family. -/
theorem isSpinFamily_spinMatrix {S : Type} (d : S → ℕ) :
    IsSpinFamily fun s => spinMatrix (d s) :=
  fun s a b => (spinMatrix_commutator (d s) a b).symm

variable {J : Type} [Fintype J] [DecidableEq J] (n : J → ℕ) {m : ℕ}

/-- The trace of a product of operators of the representation on a word. -/
theorem trace_prod_spinRep_killingBasis (l : List (Fin 3)) :
    LinearMap.trace ℂ _ (l.map fun a => spinRep n (killingBasis a)).prod =
      killingScale ^ l.length * ∑ j, Matrix.trace (l.map (spinMatrix (n j))).prod := by
  have hprod : (l.map fun a => spinRep n (killingBasis a)).prod =
      Matrix.toLinAlgEquiv' (Matrix.blockDiagonal' fun j =>
        killingScale ^ l.length • (l.map (spinMatrix (n j))).prod) := by
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, one_smul]
      exact ((congrArg _ Matrix.blockDiagonal'_one).trans (map_one _)).symm
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, ih, spinRep_killingBasis, ← map_mul,
        ← Matrix.blockDiagonal'_mul]
      simp only [List.map_cons, List.prod_cons, List.length_cons, smul_mul_smul_comm, pow_succ']
  rw [hprod, show ∀ M : Matrix (Σ j, Fin (n j)) (Σ j, Fin (n j)) ℂ,
      LinearMap.trace ℂ _ (Matrix.toLinAlgEquiv' M) = Matrix.trace M from Matrix.trace_toLin'_eq,
    mul_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sigma, Matrix.blockDiagonal'_apply_eq,
    Matrix.smul_apply, smul_eq_mul, mul_sum]

/-- The weight system of the Killing form on a diagram, by colourings of the circles. -/
theorem lieStateSum_spinRep {w : Fin m → List ℕ} (hw : IsCode w) :
    lieStateSum killingBasis (spinRep n) w =
      (-(1 / 2) : ℂ) ^ (OnCircles.mk w hw).order * ∑ κ : Fin m → J,
        colouredChordWeight (isSpinFamily_spinMatrix fun s => n (κ s))
          (ChordDiagram.Space.of ℂ (OnCircles.mk w hw)) := by
  classical
  have hlen : 2 * (OnCircles.mk w hw).order = ∑ c, (w c).length := by
    have h := length_flat_restrict hw (Finset.Subset.refl (flat w).toFinset)
    rw [restrict_toFinset_flat, length_flat] at h
    rw [OnCircles.order_mk_eq_card, h]
  rw [lieStateSum_eq _ _ w rfl, ← killingScale_sq, ← pow_mul, hlen, ← prod_pow_eq_pow_sum]
  simp only [colouredChordWeight_of _ hw rfl, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  have hop : ∀ c, ((stateOps killingBasis (spinRep n) w σ) c) =
      ((w c).pmap (fun a ha => σ ⟨a, ha⟩) fun a ha =>
        List.mem_toFinset.2 (mem_flat.2 ⟨c, ha⟩)).map fun a => spinRep n (killingBasis a) :=
    fun c => by
      rw [List.map_pmap, stateOps,
        ← List.pmap_eq_map (p := (· ∈ (flat w).toFinset)) (H := fun a ha =>
        List.mem_toFinset.2 (mem_flat.2 ⟨c, ha⟩))]
      exact List.pmap_congr_left _ fun a _ h _ => dif_pos h
  have hst : ∀ (κ : Fin m → J) c, stateMatrices (fun s => spinMatrix (n (κ s))) w σ c =
      ((w c).pmap (fun a ha => σ ⟨a, ha⟩) fun a ha =>
        List.mem_toFinset.2 (mem_flat.2 ⟨c, ha⟩)).map (spinMatrix (n (κ c))) :=
    fun κ c => by
      rw [List.map_pmap, stateMatrices, ← List.pmap_eq_map (p := (· ∈ (flat w).toFinset))
        (H := fun a ha => List.mem_toFinset.2 (mem_flat.2 ⟨c, ha⟩))]
      exact List.pmap_congr_left _ fun a _ h _ => dif_pos h
  simp only [traceProd, hop, trace_prod_spinRep_killingBasis, List.length_pmap, hst,
    prod_mul_distrib, Fintype.prod_sum, mul_sum]

/-- **The weight series of a sum of representations:** the sum over the colourings of the
circles by summands. -/
theorem lieWeightSeries_spinRep
    (hB : (killingForm ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)).lieInvariant
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ))
    (x : ChordDiagram.Space.Completed ℂ m) :
    lieWeightSeries (killingForm ℂ _) hB killingBasis killingForm_killingBasis (spinRep n) m x =
      ∑ κ : Fin m → J,
        colouredSeries (isSpinFamily_spinMatrix fun s => n (κ s)) (-(1 / 2)) x := by
  ext d
  rw [map_sum]
  simp only [coeff_colouredSeries, ← mul_sum]
  refine (PowerSeries.coeff_mk d fun d =>
    lieWeightSystem (killingForm ℂ _) hB killingBasis killingForm_killingBasis (spinRep n) m
      (x.term d)).trans ?_
  have hx : x.term d ∈ ChordDiagram.Space.degree ℂ m d := (x d).2
  generalize x.term d = y at hx ⊢
  induction hx using Submodule.span_induction with
  | zero => simp
  | add y z _ _ hy hz => simp only [map_add, hy, hz, sum_add_distrib, mul_add]
  | smul r y _ hy =>
    simp only [map_smul, hy, smul_eq_mul, ← mul_sum]
    ring
  | mem y hy =>
    obtain ⟨D, rfl, rfl⟩ := hy
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    rw [← lieStateSum_spinRep n hw]
    refine (Finsupp.linearCombination_single ℂ 1 (OnCircles.mk w hw)).trans ?_
    rw [one_smul]
    exact OnCircles.lift_mk _ (fun u r _ => lieStateSum_rotate _ _ u r)
      (fun u f _ hf => lieStateSum_map _ _ u f hf) hw

end Jacobi

end
