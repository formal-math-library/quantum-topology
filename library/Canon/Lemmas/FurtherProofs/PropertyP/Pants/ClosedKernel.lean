/-
The elements of the kernel of the deformation operator at the trivial connection are closed.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Solution
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.SliceFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TurnedAdjoint
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Harmonic
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Pairing
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.SliceEquation

/-!
# The kernel of the deformation operator at the trivial connection

A square integrable one-form whose exterior derivative is square integrable and anti-self-dual is
closed, since the product of the exterior derivative with itself is a divergence.  So the elements
of the kernel of the deformation operator at the trivial connection are closed and coclosed forms.

## Main results

* `FurtherProofs.PropertyP.extDeriv_eq_zero_of_selfDual`: forms with an anti-self-dual derivative.
* `FurtherProofs.PropertyP.exists_isSmoothJet_of_deformationOperator_eq_zero`: the kernel.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {he : IsLocalFrameOn I E ∞ e univ}

/-- **Forms with an anti-self-dual exterior derivative are closed**, if both are square
integrable. -/
theorem extDeriv_eq_zero_of_selfDual (hτ : IsExhaustion e τ) {a : Fin 4 → M → ℍ[ℝ]}
    (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) (ha2 : ∀ i, MemLp (a i) 2 (frameVolume e))
    (hd : ∀ i k, MemLp (extDeriv he a i k) 2 (frameVolume e))
    (h : ∀ i x, selfDual (fun k l => extDeriv he a k l x) i = 0) (i k : Fin 4) (x : M) :
    extDeriv he a i k x = 0 := by
  have := isOpenPosMeasure_frameVolume he
  have hF := isClosedTwoForm_extDeriv he ha
  have h' : ∀ (i : Fin 3) x, extDeriv he a (i + 1).succ (i + 2).succ x =
      -extDeriv he a 0 i.succ x := fun i x => eq_neg_of_add_eq_zero_right (h i x)
  -- the square of the mixed part is a divergence
  have key : ∀ x, ∑ l, (frameDeriv e l (fun x => wedgeField (fun i => a i x)
      (fun i j => extDeriv he a i j x) l) x + frameDivergence he l x *
        wedgeField (fun i => a i x) (fun i j => extDeriv he a i j x) l) =
      ∑ i : Fin 3, 2 * ‖extDeriv he a 0 i.succ x‖ ^ 2 :=
    fun x => (hF.sum_frameDeriv_wedgeField he ha x).trans (by
      simp only [h', inner_neg_right, real_inner_self_eq_norm_sq, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
  have hi : Integrable (fun x => ∑ i : Fin 3, 2 * ‖extDeriv he a 0 i.succ x‖ ^ 2) (frameVolume e) :=
    integrable_finsetSum _ fun i _ => ((hd 0 i.succ).integrable_norm_pow two_ne_zero).const_mul 2
  have h0 := integral_divergence_eq_zero he hτ (fun l => contMDiff_wedgeField ha hF.contMDiff l)
    (integrable_wedgeField ha2 hd) (hi.congr (ae_of_all _ fun x => (key x).symm))
  simp only [key] at h0
  have hc : Continuous fun x => ∑ i : Fin 3, 2 * ‖extDeriv he a 0 i.succ x‖ ^ 2 :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((hF.contMDiff _ _).continuous.norm.pow 2)
  have hz := congrFun ((hc.ae_eq_iff_eq (frameVolume e) continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (fun x => by positivity) hi).1 h0)) x
  have h1 : ∀ i : Fin 3, extDeriv he a 0 i.succ x = 0 := fun i => by
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 hz i
      (Finset.mem_univ i)
  have h2 := sum_norm_sq_eq_of_neg (F := fun i k => extDeriv he a i k x) fun i k =>
    extDeriv_swap he a i k x
  simp only [h', norm_neg, h1, norm_zero, zero_pow two_ne_zero, add_zero, Finset.sum_const_zero,
    mul_zero] at h2
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 h2 i (Finset.mem_univ i)
  simpa using (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by positivity).1 h3 k (Finset.mem_univ k)

variable {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

omit [SigmaCompactSpace M] [T2Space M] in
/-- The components of a smooth form of class `L²_1` are square integrable. -/
theorem IsSmoothJet.memLp_components {K : TwistedJets (twistForm q) imaginaryForms he}
    {w : M → FormSpace} (hw : IsSmoothJet K w) (i : Fin 4) :
    MemLp (components w i) 2 (frameVolume e) ∧
      ∀ k, MemLp (frameDeriv e k (components w i)) 2 (frameVolume e) := by
  refine ⟨(Lp.memLp K.1.1).of_le (hw.isConnection i).1.continuous.aestronglyMeasurable ?_,
    fun k => (Lp.memLp K.1.1).of_le (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k))
      (hw.isConnection i).1).continuous.aestronglyMeasurable ?_⟩
  · filter_upwards [hw.ae_eq] with x hx
    rw [hx]
    exact (PiLp.norm_apply_le (w x) i).trans (norm_fst_le (w x, fun i => frameDeriv e i w x))
  · filter_upwards [hw.ae_eq] with x hx
    have h1 : frameDeriv e k (components w i) x = frameDeriv e k w x i :=
      frameDeriv_clm_apply e k (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i)
        (hw.contMDiff.mdifferentiableAt (by simp))
    rw [hx, h1]
    exact (PiLp.norm_apply_le _ i).trans ((norm_le_pi_norm (fun i => frameDeriv e i w x) k).trans
      (norm_snd_le (w x, fun i => frameDeriv e i w x)))

omit [SigmaCompactSpace M] [T2Space M] in
/-- The exterior derivative of a smooth form of class `L²_1` is square integrable. -/
theorem IsSmoothJet.memLp_extDeriv {K : TwistedJets (twistForm q) imaginaryForms he}
    {w : M → FormSpace} (hw : IsSmoothJet K w) {B : ℝ}
    (hB : ∀ x i j k, |structureFunction he i j k x| ≤ B) (i k : Fin 4) :
    MemLp (extDeriv he (components w) i k) 2 (frameVolume e) :=
  (((hw.memLp_components k).2 i).sub ((hw.memLp_components i).2 k)).sub (memLp_sum_smul
    (fun l => (contMDiff_structureFunction he i k l).continuous) (fun l x => hB x i k l)
      fun l => (hw.memLp_components l).1)

variable [Fintype G]

/-- **The kernel of the deformation operator** at the trivial connection consists of closed and
coclosed forms. -/
theorem exists_isSmoothJet_of_deformationOperator_eq_zero (hτ : IsExhaustion e τ) {B : ℝ}
    (hB : ∀ x i j k, |structureFunction he i j k x| ≤ B) (ht : IsTwist e q)
    (hm : MemLp (deformationPotential he 0) ∞ (frameVolume e))
    {K : TwistedJets (twistForm q) imaginaryForms he}
    (hK : deformationOperator ht (isConnection_zero _) hm K = 0) :
    ∃ w, IsSmoothJet K w ∧ (∀ i k x, extDeriv he (components w) i k x = 0) ∧
      ∀ x, covDivergence he 0 (components w) x = 0 := by
  have hK' : ∀ᵐ x ∂frameVolume e, x ∈ univ →
      (deformationOperator ht (isConnection_zero _) hm K).1 x = 0 := by
    filter_upwards [Lp.coeFn_zero FormSpace 2 (frameVolume e)] with x hx _
    rw [hK]
    exact hx
  obtain ⟨w, hw, hwK, hw0⟩ := exists_isKernelValue (isConnection_zero _) ht hm isOpen_univ hK'
  have hws : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w := contMDiffOn_univ.1 hw
  have hj := isSmoothJet_of_ae_eq ht (J := K) hws (hwK.mono fun x hx => congrArg Prod.fst
    (hx (mem_univ x)))
  have h1 : ∀ x i, deformation he 0 (components w) i x = 0 := fun x i => by
    have h2 := deformationAt_eq (he := he) (A := 0) (hws.mdifferentiableAt (x := x) (by simp))
    exact (congrArg (fun v : FormSpace => v i) (h2.symm.trans (hw0 x (mem_univ x))))
  refine ⟨w, hj, extDeriv_eq_zero_of_selfDual hτ (fun i => (hj.isConnection i).1)
    (fun i => (hj.memLp_components i).1) (hj.memLp_extDeriv hB) fun i x => ?_, fun x => h1 x 0⟩
  have h2 := h1 x i.succ
  simpa [deformation, covExtDeriv, Ring.lie_def] using h2

end FurtherProofs.PropertyP
