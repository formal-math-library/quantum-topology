/-
Bounds for the changes between the charts of an atlas adapted to the Nahm pole.
-/
import Canon.Lemmas.Gauge.NahmPole.JetChange
import Canon.Lemmas.Gauge.NahmPole.OrientedChange

/-!
# Changes of charts are bounded on the weighted spaces

The closures of two cores meet in a compact set that lies in both charts, up to the boundary.
There the Jacobian, its derivative, the transition and its derivative are bounded, the normal
coordinates are comparable and the determinant is bounded below.  So the rule of change moves
weighted jets and square integrable functions boundedly.

## Main definitions

* `KapustinWitten.weightJet`: the inverse of `KapustinWitten.unweight`.
* `KapustinWitten.Atlas.transportJet`: the rule of change on weighted jets.

## Main results

* `KapustinWitten.Atlas.exists_norm_changeJet_le`, `KapustinWitten.Atlas.exists_norm_transportJet_le`.
* `KapustinWitten.Atlas.exists_setIntegral_comp_change_le`: change of variables in square mean.
* `KapustinWitten.Atlas.IsWeightedForm.transportJet_ae_eq`.
-/

open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The jet of `u = y^{-λ} a` along the edge vector fields from the jet of `a`: the inverse of
`KapustinWitten.unweight`. -/
def weightJet (lam y : ℝ) (j : OneJet 𝔸) : OneJet 𝔸 :=
  (y ^ (-lam) • j.1,
    fun μ ν => y ^ (1 - lam) • j.2 μ ν - (if μ = 3 then lam else 0) • y ^ (-lam) • j.1 ν)

/-- Weighting inverts the unweighting where `0 < y`. -/
theorem weightJet_unweight (lam : ℝ) {y : ℝ} (hy : 0 < y) (j : OneJet 𝔸) :
    weightJet lam y (unweight lam y j) = j := by
  have e1 : y ^ (-lam) * y ^ lam = 1 := by rw [← Real.rpow_add hy, neg_add_cancel, Real.rpow_zero]
  have e2 : y ^ (1 - lam) * y ^ (lam - 1) = 1 := by
    rw [← Real.rpow_add hy, show (1 - lam + (lam - 1)) = 0 by ring, Real.rpow_zero]
  refine Prod.ext ?_ (funext₂ fun μ ν => ?_)
  · simp [weightJet, unweight, smul_smul, e1]
  · by_cases hμ : μ = 3 <;> simp [weightJet, unweight, hμ, smul_smul, smul_add, ← mul_assoc, e1, e2]

/-- Unweighting inverts the weighting where `0 < y`. -/
theorem unweight_weightJet (lam : ℝ) {y : ℝ} (hy : 0 < y) (j : OneJet 𝔸) :
    unweight lam y (weightJet lam y j) = j := by
  have e1 : y ^ lam * y ^ (-lam) = 1 := by rw [← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero]
  have e2 : y ^ (lam - 1) * y ^ (1 - lam) = 1 := by
    rw [← Real.rpow_add hy, show (lam - 1 + (1 - lam)) = 0 by ring, Real.rpow_zero]
  refine Prod.ext ?_ (funext₂ fun μ ν => ?_)
  · simp [weightJet, unweight, smul_smul, e1]
  · simp [weightJet, unweight, smul_smul, e2]

/-- The norm of a jet moved by the chain rule. -/
theorem norm_pullJet_le {J : Matrix (Fin 4) (Fin 4) ℝ} {H : Fin 4 → Fin 4 → Fin 4 → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hJ : ∀ μ ν, |J μ ν| ≤ B) (hH : ∀ μ ν l, |H μ ν l| ≤ B) (j : OneJet 𝔸) :
    ‖pullJet J H j‖ ≤ (8 * B + 16 * B ^ 2) * ‖j‖ := by
  have h1 : ∀ l, ‖j.1 l‖ ≤ ‖j‖ := fun l => (norm_le_pi_norm j.1 l).trans (norm_fst_le j)
  have h2 : ∀ κ l, ‖j.2 κ l‖ ≤ ‖j‖ := fun κ l =>
    (norm_le_pi_norm (j.2 κ) l).trans ((norm_le_pi_norm j.2 κ).trans (norm_snd_le j))
  have hs : ∀ (a : Fin 4 → ℝ) (p : Fin 4 → 𝔸), (∀ l, |a l| ≤ B) → (∀ l, ‖p l‖ ≤ ‖j‖) →
      ‖∑ l, a l • p l‖ ≤ 4 * B * ‖j‖ := fun a p ha hp => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => B * ‖j‖) fun l _ => ?_).trans_eq
      (by simp; ring))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (ha l) (hp l) (norm_nonneg _) hB
  have hB0 : 0 ≤ (8 * B + 16 * B ^ 2) * ‖j‖ := by positivity
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg hB0).2 fun μ => ?_,
    (pi_norm_le_iff_of_nonneg hB0).2 fun μ => (pi_norm_le_iff_of_nonneg hB0).2 fun ν => ?_⟩
  · refine (hs (J μ) j.1 (hJ μ) h1).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    nlinarith
  · have h3 : ‖pullTwo J j.2 μ ν‖ ≤ 16 * B ^ 2 * ‖j‖ := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => 4 * (B * B * ‖j‖))
        fun κ _ => ?_).trans_eq (by simp; ring))
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => B * B * ‖j‖)
        fun l _ => ?_).trans_eq (by simp))
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (mul_le_mul (hJ μ κ) (hJ ν l) (abs_nonneg _) hB) (h2 κ l) (norm_nonneg _)
        (by positivity)
    refine (norm_add_le _ _).trans ((add_le_add (hs (H μ ν) j.1 (hH μ ν) h1) h3).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- The norm of a jet after a change of gauge. -/
theorem norm_conjJet_le {σ : 𝔸 →ₗ[ℝ] 𝔸} {θ : Fin 4 → 𝔸} {B : ℝ} (hB : 0 ≤ B)
    (hσ : ∀ X, ‖σ X‖ ≤ B * ‖X‖) (hθ : ∀ μ, ‖θ μ‖ ≤ B) (j : OneJet 𝔸) :
    ‖conjJet σ θ j‖ ≤ (B + 2 * B ^ 2) * ‖j‖ := by
  have h1 : ∀ l, ‖σ (j.1 l)‖ ≤ B * ‖j‖ := fun l =>
    (hσ _).trans (mul_le_mul_of_nonneg_left ((norm_le_pi_norm j.1 l).trans (norm_fst_le j)) hB)
  have hB0 : 0 ≤ (B + 2 * B ^ 2) * ‖j‖ := by positivity
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg hB0).2 fun μ => ?_,
    (pi_norm_le_iff_of_nonneg hB0).2 fun μ => (pi_norm_le_iff_of_nonneg hB0).2 fun ν => ?_⟩
  · exact (h1 μ).trans (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))
  · have h2 : ‖σ (j.2 μ ν)‖ ≤ B * ‖j‖ := (hσ _).trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm (j.2 μ) ν).trans ((norm_le_pi_norm j.2 μ).trans (norm_snd_le j))) hB)
    have h3 : ‖σ (j.1 ν) * θ μ‖ ≤ B * ‖j‖ * B :=
      (norm_mul_le _ _).trans (mul_le_mul (h1 ν) (hθ μ) (norm_nonneg _) (by positivity))
    have h4 : ‖θ μ * σ (j.1 ν)‖ ≤ B * (B * ‖j‖) :=
      (norm_mul_le _ _).trans (mul_le_mul (hθ μ) (h1 ν) (norm_nonneg _) hB)
    refine (norm_add_le _ _).trans ((add_le_add h2 ((norm_sub_le _ _).trans
      (add_le_add h3 h4))).trans_eq ?_)
    ring

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {o : Manifold.Orientation (𝓡∂ 4) W}

namespace Atlas

variable (𝒰 : Atlas P o)

/-- The coordinates in the chart `c` of the common part of the closures of two cores. -/
def commonCore (c d : Fin 𝒰.size) : Set Coord :=
  coords (𝒰.chart c) '' (closure (𝒰.core c) ∩ closure (𝒰.core d))

theorem isCompact_commonCore (c d : Fin 𝒰.size) : IsCompact (𝒰.commonCore c d) :=
  ((𝒰.isCompact_closure_core c).inter_right isClosed_closure).image_of_continuousOn
    ((contMDiffOn_coords (𝒰.isOrientedChart c).1).continuousOn.mono
      (inter_subset_left.trans (𝒰.closure_core_subset c)))

theorem commonCore_subset (c d : Fin 𝒰.size) :
    𝒰.commonCore c d ⊆ domain (𝒰.chart c) ∩ param (𝒰.chart c) ⁻¹' (𝒰.chart d).source := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨coords_mem_domain (𝒰.closure_core_subset c hx.1), ?_⟩
  rw [mem_preimage, param_coords (𝒰.closure_core_subset c hx.1)]
  exact 𝒰.closure_core_subset d hx.2

theorem overlap_subset_commonCore (c d : Fin 𝒰.size) : 𝒰.overlap c d ⊆ 𝒰.commonCore c d :=
  fun _ hz => ⟨_, ⟨subset_closure hz.1.1.2, subset_closure hz.2⟩, coords_param hz.1.1.1⟩

/-- The Jacobian, its derivatives, the transitions and their derivatives are bounded on an
overlap. -/
theorem exists_bound_change (c d : Fin 𝒰.size) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ 𝒰.overlap c d,
      (∀ μ ν, |jacobianOf (𝒰.change c d) z μ ν| ≤ B) ∧
      (∀ μ ν l, |hessianOf (𝒰.change c d) z μ ν l| ≤ B) ∧
      (∀ X, ‖𝒰.conjMap c d z X‖ ≤ B * ‖X‖) ∧ ∀ μ, ‖𝒰.gaugeForm c d z μ‖ ≤ B := by
  set φ := 𝒰.chart c
  set ψ := 𝒰.chart d
  have hφ := (𝒰.isOrientedChart c).1
  have hψ := (𝒰.isOrientedChart d).1
  set D := domain φ ∩ param φ ⁻¹' ψ.source
  have hQ := 𝒰.isCompact_commonCore c d
  have hsub : 𝒰.commonCore c d ⊆ D := 𝒰.commonCore_subset c d
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_overlap hφ ψ
  have hJ : ∀ μ ν, ContDiffOn ℝ ∞ (fun z => chartJacobian φ ψ z μ ν) D := fun μ ν =>
    contDiffOn_pi.1 (((contDiffOn_coords_param hφ hψ).fderivWithin hu le_rfl).clm_apply
      contDiffOn_const) ν
  have htrans : ∀ i j, P.baseSet i ∩ P.baseSet j ⊇ param φ '' D →
      ContDiffOn ℝ ∞ (fun z => P.transition i j (param φ z)) D := fun i j h =>
    contMDiffOn_iff_contDiffOn.1 ((P.contMDiffOn_transition i j).comp
      ((contMDiffOn_param hφ).mono inter_subset_left) fun z hz => h ⟨z, hz, rfl⟩)
  have hbase : param φ '' D ⊆ P.baseSet (𝒰.triv c) ∩ P.baseSet (𝒰.triv d) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨𝒰.source_subset c (param_mem_source hz.1), 𝒰.source_subset d hz.2⟩
  have hσ := htrans (𝒰.triv c) (𝒰.triv d) hbase
  have hτ := htrans (𝒰.triv d) (𝒰.triv c) (hbase.trans (inter_comm _ _).subset)
  obtain ⟨B₁, hB₁⟩ := hQ.exists_bound_of_continuousOn (f := fun z => fun μ ν => chartJacobian φ ψ z μ ν)
    ((continuousOn_pi.2 fun μ => continuousOn_pi.2 fun ν => (hJ μ ν).continuousOn).mono hsub)
  obtain ⟨B₂, hB₂⟩ := hQ.exists_bound_of_continuousOn
    (f := fun z => fun μ ν l => fderivWithin ℝ (fun w => chartJacobian φ ψ w ν l) D z (Pi.single μ 1))
    ((continuousOn_pi.2 fun μ => continuousOn_pi.2 fun ν => continuousOn_pi.2 fun l =>
      ((hJ ν l).continuousOn_fderivWithin hu (by simp)).clm_apply continuousOn_const).mono hsub)
  obtain ⟨B₃, hB₃⟩ := hQ.exists_bound_of_continuousOn (hσ.continuousOn.mono hsub)
  obtain ⟨B₄, hB₄⟩ := hQ.exists_bound_of_continuousOn (hτ.continuousOn.mono hsub)
  obtain ⟨B₅, hB₅⟩ := hQ.exists_bound_of_continuousOn
    (f := fun z => fun μ => fderivWithin ℝ (fun w => P.transition (𝒰.triv d) (𝒰.triv c) (param φ w))
      D z (Pi.single μ 1))
    ((continuousOn_pi.2 fun μ =>
      (hτ.continuousOn_fderivWithin hu (by simp)).clm_apply continuousOn_const).mono hsub)
  set B₀ := max (max B₁ B₂) (max (max (B₃ * B₄) (B₃ * B₅)) 0)
  refine ⟨B₀, le_max_of_le_right (le_max_right _ _), fun z hz => ?_⟩
  have hzQ := 𝒰.overlap_subset_commonCore c d hz
  have hn : D ∈ 𝓝 z := mem_of_superset ((𝒰.isOpen_overlap c d).mem_nhds hz)
    fun w hw => ⟨hw.1.1.1, 𝒰.mem_source_of_mem_core hw.2⟩
  have hje : ∀ w ∈ 𝒰.overlap c d, jacobianOf (𝒰.change c d) w = chartJacobian φ ψ w := fun w hw =>
    (chartJacobian_eq_jacobianOf hφ hw.1.1.1 hw.1.2 (𝒰.mem_source_of_mem_core hw.2)).symm
  refine ⟨fun μ ν => ?_, fun μ ν l => ?_, fun X => ?_, fun μ => ?_⟩
  · rw [hje z hz, ← Real.norm_eq_abs]
    exact ((norm_le_pi_norm (fun ν => chartJacobian φ ψ z μ ν) ν).trans
      ((norm_le_pi_norm (fun μ ν => chartJacobian φ ψ z μ ν) μ).trans (hB₁ z hzQ))).trans
      (le_max_of_le_left (le_max_left _ _))
  · have he : (fun w => jacobianOf (𝒰.change c d) w ν l) =ᶠ[𝓝 z]
        fun w => chartJacobian φ ψ w ν l :=
      eventually_of_mem ((𝒰.isOpen_overlap c d).mem_nhds hz) fun w hw => by simp only [hje w hw]
    rw [hessianOf, he.fderiv_eq, ← fderivWithin_of_mem_nhds hn, ← Real.norm_eq_abs]
    exact ((norm_le_pi_norm (fun l => fderivWithin ℝ (fun w => chartJacobian φ ψ w ν l) D z
        (Pi.single μ 1)) l).trans ((norm_le_pi_norm (fun ν l => fderivWithin ℝ
        (fun w => chartJacobian φ ψ w ν l) D z (Pi.single μ 1)) ν).trans
      ((norm_le_pi_norm (fun μ ν l => fderivWithin ℝ (fun w => chartJacobian φ ψ w ν l) D z
        (Pi.single μ 1)) μ).trans (hB₂ z hzQ)))).trans (le_max_of_le_left (le_max_right _ _))
  · rw [conjMap_apply]
    calc ‖𝒰.carry c d z X‖ ≤ B₃ * ‖X‖ * B₄ := (norm_mul_le _ _).trans (mul_le_mul
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hB₃ z hzQ) (norm_nonneg _)))
          (hB₄ z hzQ) (norm_nonneg _)
          (mul_nonneg ((norm_nonneg _).trans (hB₃ z hzQ)) (norm_nonneg _)))
      _ = B₃ * B₄ * ‖X‖ := by ring
      _ ≤ B₀ * ‖X‖ := mul_le_mul_of_nonneg_right
          (le_max_of_le_right (le_max_of_le_left (le_max_left _ _))) (norm_nonneg _)
  · refine (norm_mul_le _ _).trans ((mul_le_mul (hB₃ z hzQ) ?_ (norm_nonneg _)
      ((norm_nonneg _).trans (hB₃ z hzQ))).trans
      (le_max_of_le_right (le_max_of_le_left (le_max_right _ _))))
    rw [← fderivWithin_of_mem_nhds hn]
    exact (norm_le_pi_norm (fun μ => fderivWithin ℝ
      (fun w => P.transition (𝒰.triv d) (𝒰.triv c) (param φ w)) D z (Pi.single μ 1)) μ).trans
      (hB₅ z hzQ)

/-- **Moving jets is bounded on an overlap.** -/
theorem exists_norm_changeJet_le (c d : Fin 𝒰.size) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ 𝒰.overlap c d, ∀ j, ‖𝒰.changeJet c d z j‖ ≤ M * ‖j‖ := by
  obtain ⟨B, hB, h⟩ := 𝒰.exists_bound_change c d
  refine ⟨(B + 2 * B ^ 2) * (8 * B + 16 * B ^ 2), by positivity, fun z hz j => ?_⟩
  obtain ⟨hJ, hH, hσ, hθ⟩ := h z hz
  refine (norm_conjJet_le hB hσ hθ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_pullJet_le hB hJ hH j) (by positivity)

/-- The rule of change on weighted jets: a jet at the point with coordinates `change c d z` in the
chart `d` gives one in the chart `c`. -/
def transportJet (lam : ℝ) (c d : Fin 𝒰.size) (z : Coord) (j : OneJet 𝔸) : OneJet 𝔸 :=
  weightJet lam (z 3) (𝒰.changeJet c d z (unweight lam (𝒰.change c d z 3) j))

theorem changeJet_add (c d : Fin 𝒰.size) (z : Coord) (i j : OneJet 𝔸) :
    𝒰.changeJet c d z (i + j) = 𝒰.changeJet c d z i + 𝒰.changeJet c d z j := by
  refine Prod.ext (funext fun ν => ?_) (funext₂ fun μ ν => ?_)
  · simp [changeJet, conjJet, pullJet, pullOne, Finset.sum_add_distrib]
  · simp [changeJet, conjJet, pullJet, pullOne, pullTwo, Finset.sum_add_distrib, smul_add,
      add_mul, mul_add]
    abel

theorem changeJet_smul (c d : Fin 𝒰.size) (z : Coord) (r : ℝ) (j : OneJet 𝔸) :
    𝒰.changeJet c d z (r • j) = r • 𝒰.changeJet c d z j := by
  refine Prod.ext (funext fun ν => ?_) (funext₂ fun μ ν => ?_)
  · simp [changeJet, conjJet, pullJet, pullOne, smul_comm r, Finset.smul_sum]
  · simp [changeJet, conjJet, pullJet, pullOne, pullTwo, smul_comm r, Finset.smul_sum, smul_add,
      smul_sub, Finset.sum_mul, Finset.mul_sum]

theorem changeJet_zero_fst (c d : Fin 𝒰.size) (z : Coord) (q : Fin 4 → Fin 4 → 𝔸) :
    (𝒰.changeJet c d z (0, q)).1 = 0 := by
  funext ν
  simp [changeJet, conjJet, pullJet, pullOne]

/-- The rule of change on weighted jets through the ratio of the normal coordinates. -/
theorem transportJet_eq (lam : ℝ) {c d : Fin 𝒰.size} {z : Coord} (hz : z ∈ 𝒰.overlap c d)
    (j : OneJet 𝔸) :
    𝒰.transportJet lam c d z j =
      ((𝒰.change c d z 3 / z 3) ^ lam • (𝒰.changeJet c d z (j.1, 0)).1,
        fun μ ν => (z 3 * (𝒰.change c d z 3 / z 3) ^ lam) • (𝒰.changeJet c d z (j.1, 0)).2 μ ν +
          (𝒰.change c d z 3 / z 3) ^ (lam - 1) • (𝒰.changeJet c d z
            (0, fun μ ν => j.2 μ ν + (if μ = 3 then lam else 0) • j.1 ν)).2 μ ν -
          (if μ = 3 then lam else 0) • (𝒰.change c d z 3 / z 3) ^ lam •
            (𝒰.changeJet c d z (j.1, 0)).1 ν) := by
  set y := z 3
  set y' := 𝒰.change c d z 3
  have hy : 0 < y := hz.1.2
  have hy' : 0 < y' := (𝒰.change_mem_region hz).2
  have hsplit : unweight lam y' j = y' ^ lam • ((j.1, 0) : OneJet 𝔸) +
      y' ^ (lam - 1) • ((0, fun μ ν => j.2 μ ν + (if μ = 3 then lam else 0) • j.1 ν) : OneJet 𝔸) := by
    refine Prod.ext ?_ (funext₂ fun μ ν => ?_) <;> simp [unweight]
  have e1 : y ^ (-lam) * y' ^ lam = (y' / y) ^ lam := by
    rw [Real.div_rpow hy'.le hy.le, Real.rpow_neg hy.le]; ring
  have e2 : y ^ (1 - lam) * y' ^ lam = y * (y' / y) ^ lam := by
    rw [← e1, show (1 - lam) = 1 + -lam by ring, Real.rpow_add hy, Real.rpow_one]; ring
  have e3 : y ^ (1 - lam) * y' ^ (lam - 1) = (y' / y) ^ (lam - 1) := by
    rw [Real.div_rpow hy'.le hy.le, show (1 - lam) = -(lam - 1) by ring, Real.rpow_neg hy.le]
    ring
  rw [show 𝒰.transportJet lam c d z j =
    weightJet lam y (𝒰.changeJet c d z (unweight lam y' j)) from rfl, hsplit]
  refine Prod.ext ?_ (funext₂ fun μ ν => ?_)
  · simp only [changeJet_add, changeJet_smul, weightJet, Prod.fst_add,
      Prod.smul_fst, 𝒰.changeJet_zero_fst, smul_zero, add_zero, smul_smul]
    rw [e1]
  · simp only [changeJet_add, changeJet_smul, weightJet, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      𝒰.changeJet_zero_fst, smul_zero, add_zero, smul_add, smul_smul]
    rw [e2, e3, e1, Pi.zero_apply, smul_zero, add_zero]

/-- The normal coordinates are comparable and the determinant is bounded below on an overlap. -/
theorem exists_bound_ratio (c d : Fin 𝒰.size) :
    ∃ a b ε : ℝ, 0 < a ∧ a ≤ b ∧ 0 < ε ∧ ∀ z ∈ 𝒰.overlap c d,
      𝒰.change c d z 3 / z 3 ∈ Icc a b ∧ z 3 ≤ b ∧ ε ≤ (jacobianOf (𝒰.change c d) z).det := by
  have hQ := 𝒰.isCompact_commonCore c d
  have hφ := (𝒰.isOrientedChart c).1
  have hψ := (𝒰.isOrientedChart d).1
  obtain ⟨a, C, ha, -, h⟩ := exists_mul_le_coords_le_mul hφ hψ hQ (𝒰.commonCore_subset c d)
  obtain ⟨Y, hY⟩ := hQ.exists_bound_of_continuousOn (continuous_apply (3 : Fin 4)).continuousOn
  obtain ⟨ε, hε, hεd⟩ : ∃ ε > (0 : ℝ), ∀ z ∈ 𝒰.commonCore c d,
      ε ≤ (chartJacobian (𝒰.chart c) (𝒰.chart d) z).det := by
    rcases (𝒰.commonCore c d).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    have hc : ContinuousOn (fun z => (chartJacobian (𝒰.chart c) (𝒰.chart d) z).det)
        (𝒰.commonCore c d) :=
      (continuous_id.matrix_det.comp_continuousOn (continuousOn_pi.2 fun μ => continuousOn_pi.2
        fun ν => (continuousOn_chartJacobian hφ hψ μ ν).mono (𝒰.commonCore_subset c d)))
    obtain ⟨z, hz, hmin⟩ := hQ.exists_isMinOn hne hc
    exact ⟨_, det_chartJacobian_pos (𝒰.isOrientedChart c) (𝒰.isOrientedChart d)
      (𝒰.commonCore_subset c d hz).1 (𝒰.commonCore_subset c d hz).2, fun w hw => hmin hw⟩
  refine ⟨a, max (max a C) Y, ε, ha, le_max_of_le_left (le_max_left _ _), hε, fun z hz => ?_⟩
  have hzQ := 𝒰.overlap_subset_commonCore c d hz
  have hy : 0 < z 3 := hz.1.2
  refine ⟨⟨(le_div_iff₀ hy).2 (h z hzQ).1, ((div_le_iff₀ hy).2 (h z hzQ).2).trans
    (le_max_of_le_left (le_max_right _ _))⟩, ((le_abs_self _).trans (hY z hzQ)).trans
    (le_max_right _ _), ?_⟩
  rw [show jacobianOf (𝒰.change c d) z = chartJacobian (𝒰.chart c) (𝒰.chart d) z from
    (chartJacobian_eq_jacobianOf hφ hz.1.1.1 hy (𝒰.mem_source_of_mem_core hz.2)).symm]
  exact hεd z hzQ

/-- **Moving weighted jets is bounded on an overlap.** -/
theorem exists_norm_transportJet_le (lam : ℝ) (c d : Fin 𝒰.size) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ 𝒰.overlap c d, ∀ j, ‖𝒰.transportJet lam c d z j‖ ≤ M * ‖j‖ := by
  obtain ⟨M, hM, hc⟩ := 𝒰.exists_norm_changeJet_le c d
  obtain ⟨a, b, ε, ha, hab, -, hb⟩ := 𝒰.exists_bound_ratio c d
  have hrpow : ∀ p : ℝ, ∃ R : ℝ, 0 ≤ R ∧ ∀ r ∈ Icc a b, |r ^ p| ≤ R := fun p => by
    obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun r : ℝ => r ^ p)
      (s := Icc a b) (continuousOn_id.rpow_const fun r hr => Or.inl (lt_of_lt_of_le ha hr.1).ne')
    exact ⟨max R 0, le_max_right _ _, fun r hr => (hR r hr).trans (le_max_left _ _)⟩
  obtain ⟨R₁, hR₁, h₁⟩ := hrpow lam
  obtain ⟨R₂, hR₂, h₂⟩ := hrpow (lam - 1)
  have hb0 : 0 ≤ b := ha.le.trans hab
  refine ⟨(1 + b + |lam|) * R₁ * M + R₂ * M * (1 + |lam|), by positivity, fun z hz j => ?_⟩
  obtain ⟨hr, hyb, -⟩ := hb z hz
  rw [𝒰.transportJet_eq lam hz]
  set r := 𝒰.change c d z 3 / z 3
  set K := ((1 + b + |lam|) * R₁ * M + R₂ * M * (1 + |lam|)) * ‖j‖ with hKdef
  have hy : 0 ≤ z 3 := le_of_lt (show 0 < z 3 from hz.1.2)
  set δ : Fin 4 → ℝ := fun μ => if μ = 3 then lam else 0 with hδ
  have hδl : ∀ μ, |δ μ| ≤ |lam| := fun μ => by
    by_cases h : μ = 3 <;> simp [hδ, h]
  have hX : ‖𝒰.changeJet c d z (j.1, 0)‖ ≤ M * ‖j‖ :=
    (hc z hz _).trans (mul_le_mul_of_nonneg_left (by simp [norm_fst_le]) hM)
  have hY : ‖𝒰.changeJet c d z (0, fun μ ν => j.2 μ ν + δ μ • j.1 ν)‖ ≤
      M * ((1 + |lam|) * ‖j‖) := by
    refine (hc z hz _).trans (mul_le_mul_of_nonneg_left ?_ hM)
    have h0 : 0 ≤ (1 + |lam|) * ‖j‖ := by positivity
    refine norm_prod_le_iff.2 ⟨by simpa using h0, (pi_norm_le_iff_of_nonneg h0).2 fun μ =>
      (pi_norm_le_iff_of_nonneg h0).2 fun ν => (norm_add_le _ _).trans ?_⟩
    rw [add_mul, one_mul, norm_smul, Real.norm_eq_abs]
    exact add_le_add ((norm_le_pi_norm (j.2 μ) ν).trans ((norm_le_pi_norm j.2 μ).trans
      (norm_snd_le j))) (mul_le_mul (hδl μ) ((norm_le_pi_norm j.1 ν).trans (norm_fst_le j))
      (norm_nonneg _) (abs_nonneg _))
  have hX1 : ∀ ν, ‖(𝒰.changeJet c d z (j.1, 0)).1 ν‖ ≤ M * ‖j‖ := fun ν =>
    (norm_le_pi_norm _ ν).trans ((norm_fst_le _).trans hX)
  have hMj : 0 ≤ M * ‖j‖ := by positivity
  have hK : 0 ≤ K := by rw [hKdef]; positivity
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg hK).2 fun ν => ?_,
    (pi_norm_le_iff_of_nonneg hK).2 fun μ => (pi_norm_le_iff_of_nonneg hK).2 fun ν => ?_⟩
  · show ‖r ^ lam • (𝒰.changeJet c d z (j.1, 0)).1 ν‖ ≤ K
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul (h₁ r hr) (hX1 ν) (norm_nonneg _) hR₁).trans ?_
    rw [hKdef]
    nlinarith [mul_nonneg hR₁ hMj, mul_nonneg (mul_nonneg hb0 hR₁) hMj,
      mul_nonneg (mul_nonneg (abs_nonneg lam) hR₁) hMj, mul_nonneg hR₂ hMj,
      mul_nonneg (mul_nonneg (abs_nonneg lam) hR₂) hMj]
  · have a1 : ‖(z 3 * r ^ lam) • (𝒰.changeJet c d z (j.1, 0)).2 μ ν‖ ≤ b * R₁ * (M * ‖j‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hy]
      exact mul_le_mul (mul_le_mul hyb (h₁ r hr) (abs_nonneg _) hb0)
        ((norm_le_pi_norm _ ν).trans ((norm_le_pi_norm _ μ).trans ((norm_snd_le _).trans hX)))
        (norm_nonneg _) (mul_nonneg hb0 hR₁)
    have a2 : ‖r ^ (lam - 1) • (𝒰.changeJet c d z (0, fun μ ν => j.2 μ ν + δ μ • j.1 ν)).2 μ ν‖ ≤
        R₂ * (M * ((1 + |lam|) * ‖j‖)) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (h₂ r hr)
        ((norm_le_pi_norm _ ν).trans ((norm_le_pi_norm _ μ).trans ((norm_snd_le _).trans hY)))
        (norm_nonneg _) hR₂
    have a3 : ‖δ μ • r ^ lam • (𝒰.changeJet c d z (j.1, 0)).1 ν‖ ≤
        |lam| * (R₁ * (M * ‖j‖)) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hδl μ) (mul_le_mul (h₁ r hr) (hX1 ν) (norm_nonneg _) hR₁)
        (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
    refine ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add a1 a2))
      a3)).trans ?_
    rw [hKdef]
    nlinarith [mul_nonneg hR₁ hMj]

/-- **Change of variables in square mean on an overlap.** -/
theorem exists_setIntegral_comp_change_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c d : Fin 𝒰.size) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : Coord → V, MemLp u 2 (volume.restrict (𝒰.region d)) →
      MemLp (fun z => u (𝒰.change c d z)) 2 (volume.restrict (𝒰.overlap c d)) ∧
      ∫ z in 𝒰.overlap c d, ‖u (𝒰.change c d z)‖ ^ 2 ≤ M * ∫ w in 𝒰.region d, ‖u w‖ ^ 2 := by
  obtain ⟨a, b, ε, -, -, hε, hb⟩ := 𝒰.exists_bound_ratio c d
  have h := 𝒰.isDiffeoOn_change c d
  refine ⟨ε⁻¹, by positivity, fun u hu => ?_⟩
  have hsub : 𝒰.overlap d c ⊆ 𝒰.region d := inter_subset_left
  have hu' : MemLp u 2 (volume.restrict (𝒰.overlap d c)) :=
    hu.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hloc : LocallyIntegrableOn u (𝒰.overlap d c) := by
    rw [locallyIntegrableOn_iff (𝒰.isOpen_overlap d c).isLocallyClosed]
    intro K hK hKc
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
    exact (hu'.mono_measure (Measure.restrict_mono hK le_rfl)).integrable one_le_two
  have hm : AEStronglyMeasurable (fun z => u (𝒰.change c d z))
      (volume.restrict (𝒰.overlap c d)) := (h.locallyIntegrableOn_comp hloc).aestronglyMeasurable
  have hsq : IntegrableOn (fun w => ‖u w‖ ^ 2) (𝒰.overlap d c) := hu'.norm.integrable_sq
  set O := 𝒰.overlap c d
  have hOm : MeasurableSet O := (𝒰.isOpen_overlap c d).measurableSet
  have hi : IntegrableOn
      (fun z => (jacobianOf (𝒰.change c d) z).det • ‖u (𝒰.change c d z)‖ ^ 2) O := by
    have hi' := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hOm
      (fun z hz => h.hasFDerivWithinAt hz O) h.left_inv.injOn fun w => ‖u w‖ ^ 2).1
      (by rw [h.image_eq]; exact hsq)
    refine hi'.congr_fun (fun z hz => ?_) hOm
    simp only [det_fderiv_eq, abs_of_pos (h.det_pos z hz)]
  have hle : ∀ᵐ z ∂volume.restrict O, ‖u (𝒰.change c d z)‖ ^ 2 ≤
      ε⁻¹ * ((jacobianOf (𝒰.change c d) z).det • ‖u (𝒰.change c d z)‖ ^ 2) := by
    refine (ae_restrict_iff' hOm).2 (Eventually.of_forall fun z hz => ?_)
    rw [smul_eq_mul, ← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _)
      ((one_le_inv_mul₀ hε).2 (hb z hz).2.2)
  have hint : IntegrableOn (fun z => ‖u (𝒰.change c d z)‖ ^ 2) O :=
    (hi.const_mul ε⁻¹).mono' (hm.norm.pow 2)
      (hle.mono fun z hz => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).2 hint, ?_⟩
  calc ∫ z in O, ‖u (𝒰.change c d z)‖ ^ 2
      ≤ ∫ z in O, ε⁻¹ * ((jacobianOf (𝒰.change c d) z).det • ‖u (𝒰.change c d z)‖ ^ 2) :=
        integral_mono_ae hint (hi.const_mul _) hle
    _ = ε⁻¹ * ∫ w in 𝒰.overlap d c, ‖u w‖ ^ 2 := by
        rw [integral_const_mul, h.setIntegral_comp]
    _ ≤ ε⁻¹ * ∫ w in 𝒰.region d, ‖u w‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hu.norm.integrable_sq
          (Eventually.of_forall fun w => sq_nonneg _) (Eventually.of_forall hsub)) (by positivity)

variable {𝒰} {lam : ℝ} [FiniteDimensional ℝ 𝔸]

/-- On an overlap the weighted jet in one chart is the transported jet of the other. -/
theorem IsWeightedForm.transportJet_ae_eq {j : Fin 𝒰.size → Coord → OneJet 𝔸}
    (hj : ∀ c, MemLp (j c) 2 (volume.restrict (𝒰.region c))) (h : 𝒰.IsWeightedForm lam j)
    (c d : Fin 𝒰.size) :
    ∀ᵐ z ∂volume.restrict (𝒰.region c), param (𝒰.chart c) z ∈ 𝒰.core d →
      j c z = 𝒰.transportJet lam c d z (j d (𝒰.change c d z)) := by
  filter_upwards [h.unweight_ae_eq hj c d,
    ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hzc hd
  rw [transportJet, ← hz hd, weightJet_unweight lam hzc.2]

end Atlas

end KapustinWitten

end
