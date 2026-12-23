/-
The index of the linearised equation for the frames of a path.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Finite
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Index
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TorusIndex

/-!
# The charge and the index for the frames of a path

The charge does not depend on the frame.  Up to one constant for all frames of a path, the index of
the linearised equation is twice the charge.

## Main results

* `FurtherProofs.PropertyP.charge_formIn`: the charge.
* `FurtherProofs.PropertyP.IsFramePath.exists_index_eq`: the index.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open MeasureTheory Set Manifold
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The pairing of a two-form with itself under a change of the frame. -/
private theorem sum_rotated_mul (R : Matrix (Fin 4) (Fin 4) ℝ) {F : Fin 4 → Fin 4 → ℝ}
    (hF : ∀ i j, F i j = -F j i) :
    ∑ i : Fin 3, rotated R F 0 i.succ * rotated R F (i + 1).succ (i + 2).succ =
      R.det * ∑ i : Fin 3, F 0 i.succ * F (i + 1).succ (i + 2).succ := by
  have e1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have e2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have e3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have e4 : (1 : Fin 3) + 1 = 2 := rfl
  have e5 : (2 : Fin 3) + 1 = 0 := rfl
  have e6 : (1 : Fin 3) + 2 = 0 := rfl
  have e7 : (2 : Fin 3) + 2 = 1 := rfl
  set m := minor (R 0) (R 1) with hm
  set n := minor (R 2) (R 3) with hn
  have hdet : R.det = m 0 1 * n 2 3 - m 0 2 * n 1 3 + m 0 3 * n 1 2 + m 1 2 * n 0 3 -
      m 1 3 * n 0 2 + m 2 3 * n 0 1 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, hm, hn, minor]
    ring
  simp only [rotated_eq_sum_minor R hF, Fin.sum_univ_three, zero_add, e1, e2, e3, e4, e5, e6, e7,
    hdet, smul_eq_mul, hm, hn, minor]
  ring

section Charge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e f : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {hf : IsLocalFrameOn I E ∞ f univ} {A : Fin 4 → M → ℍ[ℝ]} {x : M}

/-- **The density of the charge in another frame.** -/
theorem chargeDensity_formIn_eq_det_mul [CompleteSpace E]
    (hA : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A i) x) :
    chargeDensity hf (formIn he f A) x = (frameMatrix he f x).det * chargeDensity he A x := by
  set b := stdOrthonormalBasis ℝ ℍ[ℝ]
  have h1 : ∀ v w : ℍ[ℝ], inner ℝ v w = ∑ k, innerSL ℝ (b k) v * innerSL ℝ (b k) w := fun v w => by
    rw [← b.sum_inner_mul_inner v w]
    exact Finset.sum_congr rfl fun k _ => by
      rw [real_inner_comm, innerSL_apply_apply, innerSL_apply_apply]
  simp only [chargeDensity, h1, mul_neg]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin 3)), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Eq.trans ?_ (sum_rotated_mul _ (F := fun i j => innerSL ℝ (b k) (curvature he A i j x))
    fun i j => by rw [curvature_swap he A i j x, map_neg])
  simp only [curvature_formIn (he := he) (hf := hf) hA, rotated, map_sum, map_smul]

/-- The frames of a path have one orientation. -/
theorem IsFramePath.det_frameMatrix_pos {p : ℝ → Fin 4 → (x : M) → TangentSpace I x} {K : Set M}
    (h : IsFramePath he p K) (t₀ t : ℝ) (x : M) :
    0 < (frameMatrix (h.isLocalFrameOn t₀) (p t) x).det := by
  set R : ℝ × M → Matrix (Fin 4) (Fin 4) ℝ := fun z => frameMatrix (h.isLocalFrameOn t₀) (p z.1) z.2
  have h1 : Continuous fun t : ℝ => (R (t, x)).det := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    have h1 : Continuous fun z : ℝ × M => R z i j := (h.contMDiff_frameMatrix t₀ i j).continuous
    exact h1.comp (continuous_id.prodMk continuous_const : Continuous fun t : ℝ => (t, x))
  have h3 : (R (t₀, x)).det = 1 := by
    have h2 : R (t₀, x) = 1 := frameMatrix_eq (h.isLocalFrameOn t₀) fun i => by
      simp [Matrix.one_apply]
    rw [h2, Matrix.det_one]
  by_contra! h2
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge h1 ⟨t, h2⟩ ⟨t₀, h3 ▸ zero_le_one⟩
  exact (isUnit_det_frameMatrix (h.isLocalFrameOn t₀) (h.isLocalFrameOn s) x).ne_zero hs

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- **The charge does not depend on the frame**, as long as the orientation is the same. -/
theorem charge_formIn (hdet : ∀ x, 0 < (frameMatrix he f x).det)
    (hA : ∀ i, MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) (A i)) :
    charge hf (formIn he f A) = charge he A := by
  rw [charge, charge, frameVolume_eq_withDensity_frameRatio he hf]
  congr 1
  have hc : Continuous fun x => frameRatio he f x := by
    refine Continuous.inv₀ (Continuous.abs ?_) fun x => (abs_pos.2 (hdet x).ne').ne'
    exact Continuous.matrix_det (continuous_matrix fun i j =>
      (contMDiff_frameMatrix he hf i j).continuous)
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h1 := hdet x
  simp only [chargeDensity_formIn_eq_det_mul fun i => hA i x]
  rw [ENNReal.toReal_ofReal (frameRatio_pos he hf x).le, frameRatio, abs_of_pos h1, smul_eq_mul,
    inv_mul_cancel_left₀ h1.ne']

end Charge

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E₄ ∞ e univ} {p : ℝ → Fin 4 → (x : M) → TangentSpace I x} {K : Set M}
  {G : Type*} [Group G] [Fintype G] [IsKleinFour G] [MulAction G M] {q : G → ℍ[ℝ]}
  {ν : Type} [Finite ν] [Nonempty ν] {τ : M → ℝ} {Φ : ν → TorusEnd e G}

/-- **The index formula for the frames of a path**: up to one constant, the index is twice the
charge. -/
theorem IsFramePath.exists_index_eq (h : IsFramePath he p K) (hK : IsCompact K)
    (hτ : IsEndSystem τ Φ) (ht : IsTwist e q)
    (hq : HasNoInvariants q) (hpt : ∀ t, IsTwist (p t) q) {t₀ : ℝ} (h0 : p t₀ = e) : ∃ c : ℝ,
      ∀ (t : ℝ) {P : Perturbation (I := I) (p t) q} {A : Fin 4 → M → ℍ[ℝ]}
        {D : TwistedJets (twistForm q) imaginaryForms (h.isLocalFrameOn t) →L[ℝ]
          TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (p t))},
        P.HasCompactDomain → IsConnection I q A → (∃ K, ∀ i x, ‖formIn he (p t) A i x‖ ≤ K) →
        Integrable (energyDensity (h.isLocalFrameOn t) (formIn he (p t) A)) (frameVolume (p t)) →
        (∃ R, ∀ x, R ≤ τ x → ∀ i,
          selfDualCurvature (h.isLocalFrameOn t) (formIn he (p t) A) i x = 0) →
        IsLinearization (h.isLocalFrameOn t) P (formIn he (p t) A) D →
          IsFredholm D ∧ (D.toLinearMap.index : ℝ) = c + 2 * charge he A := by
  have : Nonempty M := ⟨(Φ (Classical.arbitrary ν)).toFun (1, 0)⟩
  obtain ⟨g, g', hgg⟩ := (Φ (Classical.arbitrary ν)).exists_anticommute ht hq
  have hc0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ]) := isConnection_zero _
  have h1 : ∀ t, ∃ (c : ℝ) (Ψ : ν → TorusEnd (p t) G), IsEndSystem (fun x => τ x - c) Ψ := fun t =>
    hτ.exists_inFrame hK fun x hx i => h.eq_of_notMem t i hx
  have hm : ∀ t, MemLp (deformationPotential (h.isLocalFrameOn t) 0) ∞ (frameVolume (p t)) :=
    fun t => by
      obtain ⟨c, Ψ, hΨ⟩ := h1 t
      obtain ⟨N, hN⟩ := (hΨ.hasTranslations (h.isLocalFrameOn t)).exists_structureFunction_le
        (h.isLocalFrameOn t) (hΨ.isCompact_le 1)
      exact memLp_top_deformationPotential (fun _ => continuous_const) hN (K := 0) (by simp)
  refine ⟨(deformationOperator (hpt t₀) hc0 (hm t₀)).toLinearMap.index,
    fun t P A D hP hA hAb hE hA0 hD => ?_⟩
  obtain ⟨c, Ψ, hΨ⟩ := h1 t
  obtain ⟨R, hR⟩ := hA0
  obtain ⟨h2, h3⟩ := hΨ.index_eq (hpt t) hq (h0 := hc0) (hm0 := hm t) hP
    (hA.formIn ht (hpt t) he (h.isLocalFrameOn t)) hAb hE ⟨R - c, fun x hx => hR x (by linarith)⟩ hD
  refine ⟨h2, h3.trans ?_⟩
  have h4 : ∀ s, formIn he (p s) (0 : Fin 4 → M → ℍ[ℝ]) = 0 := fun s => by
    funext i x
    simp [formIn]
  have h5 : (deformationOperator (hpt t) hc0 (hm t)).toLinearMap.index =
      (deformationOperator (hpt t₀) hc0 (hm t₀)).toLinearMap.index :=
    h.index_eq hτ ht hgg hc0 ⟨0, by simp⟩ (fun ε hε => ⟨0, fun x _ i j => by
      rw [curvature_zero, norm_zero]
      exact hε.le⟩) hK hpt t₀ t (by
        rw [h4]
        exact isLinearization_deformationOperator (hpt t₀) hc0 (hm t₀)) (by
        rw [h4]
        exact isLinearization_deformationOperator (hpt t) hc0 (hm t))
  rw [h5]
  subst h0
  rw [charge_formIn (h.det_frameMatrix_pos t₀ t) fun i => (hA i).1.mdifferentiable (by simp)]

end FurtherProofs.PropertyP
