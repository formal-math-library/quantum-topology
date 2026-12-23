/-
Excision for operators on half planes with marked points.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.CutOff
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.FredholmMatrix

/-!
# Cutting and gluing half planes

An orthogonal matrix of cut-off functions takes the operators on one family of half planes with
marked points to those on another one, up to compact operators.  So the ones are Fredholm when the
others are, and the sums of the indices agree.

## Main definitions

* `ScaledHalfPlane.IsRotation`: orthogonal matrices of cut-off functions.

## Main results

* `ScaledHalfPlane.IsRotation.isFredholm_index_eq`: the comparison of the indices.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open KnotContact (upperHalf)
open FloerAnalysis

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {F : ℝ → Submodule ℝ (Fin d → ℂ)}

instance completeSpace_sections (X : Finset ℂ) (w : ℂ → ℝ) (F : ℝ → Submodule ℝ (Fin d → ℂ)) :
    CompleteSpace (sections X w F) :=
  Submodule.topologicalClosure.completeSpace _

/-- The composites of the multiplications by functions add up to that by the sum of products. -/
theorem sum_productRule_scalarField {κ : Type*} [Fintype κ] {X X'' : Finset ℂ}
    {X' : κ → Finset ℂ} {χ χ' : κ → ℂ → ℝ}
    (hX' : ∀ j, IsMarking (X' j)) (hχ : ∀ j, ContDiff ℝ ∞ (χ j)) (hχ' : ∀ j, ContDiff ℝ ∞ (χ' j))
    {z : ℂ} (hz : z ∈ upperHalf) (hzX : ∀ j, z ∉ X' j)
    (v : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    ∑ j, productRule (X' j) X'' (scalarField (χ' j)) z
        (productRule X (X' j) (scalarField (χ j)) z v) =
      productRule X X'' (scalarField fun z => ∑ j, χ' j z * χ j z) z v := by
  have hd : ∀ {f : ℂ → ℝ}, ContDiff ℝ ∞ f → DifferentiableWithinAt ℝ
      (scalarField f : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) upperHalf z := fun hf =>
    (contDiff_scalarField hf).contDiffAt.differentiableAt (by simp) |>.differentiableWithinAt
  rw [Finset.sum_congr rfl fun j _ => productRule_productRule (hX' j).1 ⟨hz, hzX j⟩ (hd (hχ j))
    (hd (hχ' j)) v, ← productRule_sum _ hz fun j _ => ?_]
  · have h : (fun z => ∑ j, (scalarField (χ' j) z).comp (scalarField (χ j) z)) =
        (scalarField fun z => ∑ j, χ' j z * χ j z : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) := by
      ext y v : 2
      simp only [sum_apply, ContinuousLinearMap.comp_apply, scalarField_apply, smul_smul,
        Finset.sum_smul]
    rw [h]
  · exact (hd (hχ' j)).clm_comp (hd (hχ j))

/-- The multiplication by a constant function. -/
theorem productRule_one {X : Finset ℂ} {z : ℂ} (hX : X.Nonempty) (hz : z ∈ upperHalf \ X)
    (v : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    productRule X X (scalarField fun _ => 1) z v = v := by
  have h := (scale_pos hX hz.2).ne'
  refine Prod.ext (one_smul ℝ v.1) (Prod.ext ?_ ?_) <;>
  simp [productRule, fderivWithin_scalarField contDiff_const hz.1, scalarField_apply, smul_smul, h]

theorem productRule_zero {X X' : Finset ℂ} {z : ℂ} (hz : z ∈ upperHalf)
    (v : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    productRule X X' (scalarField fun _ => 0) z v = 0 := by
  refine Prod.ext (zero_smul ℝ v.1) (Prod.ext ?_ ?_) <;>
  simp [productRule, fderivWithin_scalarField contDiff_const hz, scalarField_apply]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- An orthogonal matrix of cut-off functions. -/
structure IsRotation (X : ι → Finset ℂ) (X' : κ → Finset ℂ) (g : ι → κ → ℂ → ℝ) : Prop where
  isCutoff : ∀ i j, IsCutoff (X i) (X' j) (g i j)
  sum_row : ∀ i k z, ∑ j, g i j z * g k j z = if i = k then 1 else 0
  sum_column : ∀ j l z, ∑ i, g i j z * g i l z = if j = l then 1 else 0

variable {X : ι → Finset ℂ} {X' : κ → Finset ℂ} {g : ι → κ → ℂ → ℝ}

omit [Fintype ι] [DecidableEq κ] in
theorem isLeftInverse_sections (hX : ∀ i, IsMarking (X i)) (hX' : ∀ j, IsMarking (X' j))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (h : ∀ i k z, ∑ j, g i j z * g k j z = if i = k then 1 else 0)
    {M : ∀ i j, sections (X i) (fun _ => 1) F →L[ℝ] sections (X' j) (fun _ => 1) F}
    {M' : ∀ j i, sections (X' j) (fun _ => 1) F →L[ℝ] sections (X i) (fun _ => 1) F}
    (hM : ∀ i j ξ, ((M i j ξ).1 : ℂ → _) =ᵐ[volume.restrict upperHalf]
      fun z => productRule (X i) (X' j) (scalarField (g i j)) z (ξ.1 z))
    (hM' : ∀ j i ξ, ((M' j i ξ).1 : ℂ → _) =ᵐ[volume.restrict upperHalf]
      fun z => productRule (X' j) (X i) (scalarField (g i j)) z (ξ.1 z)) :
    IsLeftInverse M M' := fun k ξ i => by
  refine Subtype.ext (Lp.ext ((ae_area_iff (hX i) isWeight_one).2 ?_))
  rw [Submodule.coe_sum]
  filter_upwards [(ae_area_iff (hX i) isWeight_one).1 (Lp.coeFn_finsetSum Finset.univ
      fun j => (M' j i (M k j ξ)).1), eventually_countable_forall.2 fun j => hM' j i (M k j ξ),
    eventually_countable_forall.2 fun j => hM k j ξ, ae_notMem (X k),
    eventually_countable_forall.2 fun j => ae_notMem (X' j),
    ae_restrict_mem isClosed_upperHalf.measurableSet,
    (ae_area_iff (hX i) isWeight_one).1 (Lp.coeFn_zero ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4
      _)] with z h1 h2 h3 h4 h5 h6 h7
  rw [h1, Finset.sum_apply]
  simp only [h2, h3]
  rw [sum_productRule_scalarField hX' (hg k) (hg i) h6 h5]
  obtain rfl | hk := eq_or_ne k i
  · simp only [h, if_true, productRule_one (hX k).1 ⟨h6, h4⟩, Pi.single_eq_same]
  · simp only [h, hk.symm, if_false, productRule_zero h6]
    rw [Pi.single_eq_of_ne hk.symm]
    exact h7.symm

omit [Fintype ι] [DecidableEq κ] in
theorem isLeftInverse_targets (hX : ∀ i, IsMarking (X i)) (hX' : ∀ j, IsMarking (X' j))
    (h : ∀ i k z, ∑ j, g i j z * g k j z = if i = k then 1 else 0)
    {N : ∀ i j, Lp (Fin d → ℂ) 4 (area (X i) fun _ => 1) →L[ℝ]
      Lp (Fin d → ℂ) 4 (area (X' j) fun _ => 1)}
    {N' : ∀ j i, Lp (Fin d → ℂ) 4 (area (X' j) fun _ => 1) →L[ℝ]
      Lp (Fin d → ℂ) 4 (area (X i) fun _ => 1)}
    (hN : ∀ i j f, (N i j f : ℂ → _) =ᵐ[volume.restrict upperHalf]
      fun z => (scale (X' j) z / scale (X i) z * g i j z) • f z)
    (hN' : ∀ j i f, (N' j i f : ℂ → _) =ᵐ[volume.restrict upperHalf]
      fun z => (scale (X i) z / scale (X' j) z * g i j z) • f z) :
    IsLeftInverse N N' := fun k f i => by
  refine Lp.ext ((ae_area_iff (hX i) isWeight_one).2 ?_)
  filter_upwards [(ae_area_iff (hX i) isWeight_one).1 (Lp.coeFn_finsetSum Finset.univ
      fun j => N' j i (N k j f)), eventually_countable_forall.2 fun j => hN' j i (N k j f),
    eventually_countable_forall.2 fun j => hN k j f, ae_notMem (X k),
    eventually_countable_forall.2 fun j => ae_notMem (X' j),
    (ae_area_iff (hX i) isWeight_one).1 (Lp.coeFn_zero (Fin d → ℂ) 4 _)] with z h1 h2 h3 h4 h5 h6
  have h7 : ∀ j, scale (X i) z / scale (X' j) z * g i j z *
      (scale (X' j) z / scale (X k) z * g k j z) =
      scale (X i) z / scale (X k) z * (g i j z * g k j z) := fun j => by
    have := (scale_pos (hX' j).1 (h5 j)).ne'
    field_simp
  rw [h1, Finset.sum_apply]
  simp only [h2, h3, smul_smul, h7, ← Finset.sum_smul, ← Finset.mul_sum, h]
  obtain rfl | hk := eq_or_ne k i
  · rw [if_pos rfl, mul_one, div_self (scale_pos (hX k).1 h4).ne', one_smul, Pi.single_eq_same]
  · rw [if_neg hk.symm, mul_zero, zero_smul, Pi.single_eq_of_ne hk.symm]
    exact h6.symm

/-- **Excision.**  Operators on half planes that an orthogonal matrix of cut-off functions cuts and
glues are Fredholm when the pieces are, and the sums of the indices agree. -/
theorem IsRotation.isFredholm_index_eq (h : IsRotation X X' g) (hX : ∀ i, IsMarking (X i))
    (hX' : ∀ j, IsMarking (X' j)) {B : ι → ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
    {B' : κ → ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} (hB : ∀ i, IsTerm (X i) (B i))
    (hB' : ∀ j, IsTerm (X' j) (B' j))
    (hs : ∀ i j, IsSmall (X i) fun z => g i j z • (B' j z - B i z))
    (hF : ∀ i, (operator (X i) (fun _ => 1) F (B i)).IsFredholm) :
    (∀ j, (operator (X' j) (fun _ => 1) F (B' j)).IsFredholm) ∧
      ∑ j, (operator (X' j) (fun _ => 1) F (B' j)).toLinearMap.index =
        ∑ i, (operator (X i) (fun _ => 1) F (B i)).toLinearMap.index := by
  have hg := fun i j => (h.isCutoff i j).contDiff
  choose M N hM hN hc using fun i j => (h.isCutoff i j).exists_maps (hX i) (hX' j) F
  choose M' N' hM' hN' _ using fun j i => (h.isCutoff i j).symm.exists_maps (hX' j) (hX i) F
  exact isFredholm_index_eq_of_matrix hF (isLeftInverse_sections hX hX' hg h.sum_row hM hM')
    (isLeftInverse_sections hX' hX (fun j i => hg i j) h.sum_column hM' hM)
    (isLeftInverse_targets hX hX' h.sum_row hN hN')
    (isLeftInverse_targets hX' hX h.sum_column hN' hN)
    fun i j => hc i j (hB i) (hB' j) (hs i j)

end ScaledHalfPlane

end
