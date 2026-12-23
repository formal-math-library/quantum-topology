/-
The values of transfer matrices at the points of the torus are twisted traces.
-/
import Canon.Lemmas.FurtherTheory.TransferNaturality.Naturality
import Canon.Lemmas.GarsideBaxter.Transfer.BlockTrace
import Canon.Lemmas.QuantumAffine.Borel.TransferTrace

/-!
# Transfer matrices at a point of the torus

The twisted transfer matrix of a finite-dimensional module `V` over the Borel algebra is a finite
sum, so its variables `u_i` may be given nonzero complex values. The value is the trace over `V` of
the universal R-matrix, after the operator that multiplies the vectors of weight `λ` by `u^λ`.

## Main results

* `FurtherTheory.BorelSeries.eval_transferMatrix`
-/

open QuantumGroup QuantumGroup.QuantumAffine TensorProduct GarsideBaxter.Transfer
open scoped ModuleCat

namespace FurtherTheory

/-- The trace of an endomorphism followed by an operator that is a scalar on each member of a
decomposition is the sum of the traces of the diagonal blocks, times these scalars. -/
theorem trace_comp_eq_finsum {ι V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {p : ι → Submodule ℂ V} (hind : iSupIndep p) (htop : ⨆ i, p i = ⊤) {D : Module.End ℂ V}
    {c : ι → ℂ} (hD : ∀ i, ∀ v ∈ p i, D v = c i • v) (f : Module.End ℂ V) :
    LinearMap.trace ℂ V (D ∘ₗ f) = ∑ᶠ i, c i * blockTrace p i f := by
  classical
  have hfin := WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  have hS : D = ∑ i ∈ hfin.toFinset, c i • ((p i).subtype ∘ₗ componentProjection p i) := by
    refine ext_of_iSup_eq_top htop fun j w hw => ?_
    by_cases hj : p j = ⊥
    · obtain rfl : w = 0 := by simpa [hj] using hw
      simp
    rw [LinearMap.sum_apply, Finset.sum_eq_single j (fun i _ hi => by
      simp [componentProjection_apply_of_ne hind htop hi.symm hw]) (by simp [hj])]
    simp [componentProjection_apply_of_mem hind htop hw, hD j w hw]
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun i hi => ?_, hS]
  · rw [← Module.End.mul_eq_comp, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul, Module.End.mul_eq_comp, LinearMap.comp_assoc,
      LinearMap.trace_comp_comm']
    rfl
  · refine hfin.mem_toFinset.2 fun hbot => hi (mul_eq_zero_of_right _ ?_)
    have := Submodule.subsingleton_iff_eq_bot.2 hbot
    exact (congrArg (LinearMap.trace ℂ (p i)) (Subsingleton.elim _ 0)).trans (map_zero _)

/-- **The value of a twisted transfer matrix is a twisted trace.** Let `D` be the operator on the
finite-dimensional module `V` that multiplies the vectors of weight `λ` by `u^λ`. Then every matrix
entry of `t_V(z, u)` is the trace over `V` of that of `(D ⊗ 1) R`, in each degree in `z`, for the
universal R-matrix `R`. -/
theorem BorelSeries.eval_transferMatrix {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {q : ℂˣ} (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q) {h : ℂ}
    (hh : Complex.exp h = q)
    {R : ∀ V : ModuleCat.{0} (borel C q),
      (⨆ y : I → ℤ, Borel.weightSpace C q V (Borel.weightCharacter C q y)) = ⊤ →
        ∀ W : TypeOneModule C q, (Option I → ℕ) → Module.End ℂ (V ⊗[ℂ] W)}
    (hR : IsRMatrixFamily C q h R) (V : ModuleCat.{0} (borel C q)) [Module.Finite ℂ V]
    (hV : (⨆ y : I → ℤ, Borel.weightSpace C q V (Borel.weightCharacter C q y)) = ⊤)
    (W : TypeOneModule C q) (m : ℕ) {u : I → ℂˣ} {D : Module.End ℂ V}
    (hD : ∀ y, ∀ v ∈ Borel.weightSpace C q V (Borel.weightCharacter C q y),
      D v = ((∏ i, u i ^ y i : ℂˣ) : ℂ) • v) (φ : W →ₗ[ℂ] ℂ) (w : W) :
    φ ((BorelSeries.eval (transferMatrix C q hh V) u m).1 W w) =
      LinearMap.trace ℂ V (D ∘ₗ (TensorProduct.rid ℂ V).toLinearMap ∘ₗ φ.lTensor V ∘ₗ
        R V hV W (imaginaryDegree C m) ∘ₗ (TensorProduct.mk ℂ V W).flip w) := by
  classical
  have hi := GarsideBaxter.Borel.iSupIndep_weightSpace C q V
  have hinj := weightCharacter_injective (C := C) hq
  have hp := hi.comp hinj
  have htop := top_le_iff.1 (hV.ge.trans
    (iSup_le fun y => le_iSup (Borel.weightSpace C q V) (Borel.weightCharacter C q y)))
  rw [trace_comp_eq_finsum hp hV hD]
  have hsum : (Function.support fun y =>
      ((∏ i, u i ^ y i : ℂˣ) : ℂ) • (transferMatrix C q hh V).coeff m y).Finite :=
    (TransferNaturality.finite_support_coeff_transferMatrix hh V m).subset
      fun _ hy h0 => hy (by dsimp only; rw [h0, smul_zero])
  refine (map_finsum (φ ∘ₗ LinearMap.applyₗ w ∘ₗ (LinearMap.proj W).comp
    (completedBorel C q).val.toLinearMap) hsum).trans (finsum_congr fun y => ?_)
  rw [map_smul, smul_eq_mul]
  refine congrArg _ ?_
  have hproj : componentProjection (Borel.weightSpace C q V ∘ Borel.weightCharacter C q) y =
      componentProjection (Borel.weightSpace C q V) (Borel.weightCharacter C q y) :=
    ext_of_iSup_eq_top hV fun j v hv => by
      rcases eq_or_ne j y with rfl | hj
      · exact Subtype.ext ((componentProjection_apply_of_mem hp hV hv).trans
          (componentProjection_apply_of_mem hi htop hv).symm)
      · exact (componentProjection_apply_of_ne hp hV hj hv).trans
          (componentProjection_apply_of_ne hi htop (hinj.ne hj) hv).symm
  have key (g : V →ₗ[ℂ] ℂ) (t : V ⊗[ℂ] W) : φ (TensorProduct.lid ℂ W (g.rTensor W t)) =
      g (TensorProduct.rid ℂ V (φ.lTensor V t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul v x => simp [mul_comm]
  let b := Module.finBasis ℂ (Borel.weightSpace C q V (Borel.weightCharacter C q y))
  refine (congrArg φ (transferMatrix_eq_sum hC hind hq hh hR V hV W m y b w)).trans ?_
  rw [map_sum]
  refine Eq.trans ?_ (LinearMap.trace_eq_matrix_trace ℂ b _).symm
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, key]
  rw [hproj]
  rfl

end FurtherTheory
