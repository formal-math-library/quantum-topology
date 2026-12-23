/-
The curvature of connections in the coordinates of a sheet.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.CoreSheet
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Coordinates
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Extension

/-!
# Curvature in the coordinates of a sheet

The derivative of a sheet is periodic, so off larger holes it is bounded.  So the curvature of a
connection in the coordinates of the sheet is at most a constant times the curvature on the
manifold.

## Main results

* `FurtherProofs.PropertyP.IsSheet.exists_norm_formCurvature_le`
-/

open scoped ContDiff Quaternion Manifold
open Set Manifold FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- A periodic function on the sheet is bounded off larger holes. -/
theorem exists_norm_le_of_mem_coreSheet {V : Type*} [NormedAddCommGroup V] {f : ℝ × ℂ → V}
    (hf : ContinuousOn f sheet) (h0 : ∀ x ∈ sheet, f (x + (1, 0)) = f x)
    (h1 : ∀ x ∈ sheet, f (x + (0, 1)) = f x) (h2 : ∀ x ∈ sheet, f (x + (0, Complex.I)) = f x) :
    ∃ C, ∀ x ∈ coreSheet, ‖f x‖ ≤ C := by
  let K : Set (ℝ × ℂ) := {x | x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1} ∩
    {x | ∀ m n : ℤ, 7 / 50 ≤ |x.2.re - m| ∨ 7 / 50 ≤ |x.2.im - n|}
  have hre : Continuous fun x : ℝ × ℂ => x.2.re := Complex.continuous_re.comp continuous_snd
  have him : Continuous fun x : ℝ × ℂ => x.2.im := Complex.continuous_im.comp continuous_snd
  have hK : IsCompact K := by
    refine (isCompact_Icc.prod (isCompact_Icc.reProdIm isCompact_Icc)).inter_right ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun m => isClosed_iInter fun n =>
      (isClosed_le continuous_const (hre.sub continuous_const).abs).union
        (isClosed_le continuous_const (him.sub continuous_const).abs)
  have hKs : K ⊆ sheet := fun x hx m n =>
    (hx.2 m n).imp (fun h => lt_of_lt_of_le (by norm_num) h) fun h => lt_of_lt_of_le (by norm_num) h
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.mono hKs)
  refine ⟨C, fun x hx => ?_⟩
  have hy : x - latticeVector ⌊x.1⌋ ⌊x.2.re⌋ ⌊x.2.im⌋ ∈ K := by
    refine ⟨⟨?_, ?_, ?_⟩, fun m n => ?_⟩
    · simpa [latticeVector] using (Int.fract_lt_one x.1).le
    · simpa [latticeVector] using (Int.fract_lt_one x.2.re).le
    · simpa [latticeVector] using (Int.fract_lt_one x.2.im).le
    · have h3 := hx (⌊x.2.re⌋ + m) (⌊x.2.im⌋ + n)
      push_cast at h3
      rw [← sub_sub, ← sub_sub] at h3
      exact h3.imp le_of_lt le_of_lt
  have h3 := apply_add_latticeVector (σ := fun _ => 1) h0 h1 h2 (hKs hy) ⌊x.1⌋ ⌊x.2.re⌋ ⌊x.2.im⌋
  rw [sub_add_cancel, one_zpow, one_zpow, one_zpow, one_mul, one_mul, Equiv.Perm.one_apply] at h3
  exact h3 ▸ hC _ hy

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- **The curvature in the coordinates of a sheet.** -/
theorem IsSheet.exists_norm_formCurvature_le {d : Fin 3 → G} {p : ℝ × ℂ → M} (hp : IsSheet I d p)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) : ∃ C, 0 ≤ C ∧ ∀ A δ, IsConnection I q A →
      0 ≤ δ → (∀ i j y, ‖curvature he A i j y‖ ≤ δ) → ∀ x ∈ coreSheet, ∀ v w,
        ‖formCurvature (formPullback he p A) x v w‖ ≤ C * δ * ‖v‖ * ‖w‖ := by
  classical
  let L : ι → ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ] := fun i =>
    formPullback he p fun j _ => if j = i then 1 else 0
  have hL : ∀ i x v, ‖L i x v‖ = |he.coeff i (p x) (mfderiv 𝓘(ℝ, ℝ × ℂ) I p x v)| := fun i x v => by
    simp only [L, formPullback_apply, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, norm_smul, norm_one, mul_one, Real.norm_eq_abs]
  have hadd : ∀ i {τ : ℝ × ℂ} {g : G}, (∀ x ∈ sheet, x + τ ∈ sheet) →
      (∀ x ∈ sheet, p (x + τ) = g • p x) → ∀ x ∈ sheet, L i (x + τ) = L i x :=
    fun i τ g hτ hpτ x hx => ContinuousLinearMap.ext
      (hp.formPullback_add ht hτ hpτ (T := LinearMap.id) (fun _ _ => rfl) hx)
  have hb : ∀ i, ∃ C, ∀ x ∈ coreSheet, ‖L i x‖ ≤ C := fun i =>
    exists_norm_le_of_mem_coreSheet (contDiffOn_formPullback isOpen_sheet hp.contMDiffOn
      fun _ => contMDiff_const).continuousOn (hadd i (fun _ => add_time_mem_sheet.2) hp.add_time)
      (hadd i (fun _ => add_one_mem_sheet.2) hp.add_one)
      (hadd i (fun _ => add_I_mem_sheet.2) hp.add_I)
  choose C hC using hb
  refine ⟨(∑ i, |C i|) ^ 2, by positivity, fun A δ hA _ hδ x hx v w => ?_⟩
  have hv : ∀ i (v : ℝ × ℂ),
      |he.coeff i (p x) (mfderiv 𝓘(ℝ, ℝ × ℂ) I p x v)| ≤ |C i| * ‖v‖ := fun i v =>
    (hL i x v).symm.trans_le ((L i x).le_of_opNorm_le ((hC i x hx).trans (le_abs_self _)) v)
  rw [curvature_formPullback isOpen_sheet hp.contMDiffOn (fun i => (hA i).1) (coreSheet_subset hx)]
  calc _ ≤ ∑ i, ∑ j, (|C i| * ‖v‖) * (|C j| * ‖w‖) * δ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => ?_))
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (mul_le_mul (hv i v) (hv j w) (abs_nonneg _) (by positivity)) (hδ i j _)
          (norm_nonneg _) (by positivity)
    _ = _ := by
        rw [sq, Finset.sum_mul_sum]
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end FurtherProofs.PropertyP
