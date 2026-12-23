/-
Generic members of a linear family of smooth maps have regular zeros.
-/
import Canon.Lemmas.FloerAnalysis.SS.MorseSard
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LinearFamily
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Regular zeros in linear families

Let `a + T · K` be maps between spaces of finite dimension which depend linearly on `K` in a Banach
space.  For generic `K` the zeros at which the parameters give all values are regular: the values of
`K` in finitely many directions solve the equation near such a point, and the theorem of Sard
applies to the solution.  The Banach space need not be separable.

## Main result

* `FurtherProofs.MonopoleKnot.exists_isGδ_surjective_fderiv`: the theorem.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {X P F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {a : X → F} (ha : ContDiff ℝ ∞ a) {T : X → P →L[ℝ] F} (hT : ∀ K, ContDiff ℝ ∞ fun x => T x K)

include ha hT

omit [FiniteDimensional ℝ X] in
/-- The values and the derivatives of the members of the family are continuous in the point and
the parameter together. -/
theorem continuous_linearFamily : Continuous (fun z : P × X => a z.2 + T z.2 z.1) ∧
    Continuous fun z : P × X => fderiv ℝ (fun x => a x + T x z.1) z.2 := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have h1 : Continuous T := continuousOn_univ.1
    (continuousOn_of_forall_apply isOpen_univ fun K => ((hT K).of_le (by simp)).contDiffOn)
  choose G hG using fun x => exists_fderiv_operator fun K => (hT K).differentiable (by simp) x
  have h2 : Continuous G := continuousOn_univ.1
    (continuousOn_of_forall_apply isOpen_univ fun K => by
      simp only [hG]
      exact (((hT K).fderiv_right (m := ∞) (by simp)).of_le (by simp)).contDiffOn)
  refine ⟨(ha.continuous.comp continuous_snd).add ((h1.comp continuous_snd).clm_apply
    continuous_fst), ?_⟩
  have h3 (z : P × X) : fderiv ℝ (fun x => a x + T x z.1) z.2 = fderiv ℝ a z.2 + G z.2 z.1 := by
    rw [hG, fderiv_fun_add (ha.differentiable (by simp) _) ((hT _).differentiable (by simp) _)]
  simp only [h3]
  exact ((ha.continuous_fderiv (by simp)).comp continuous_snd).add
    ((h2.comp continuous_snd).clm_apply continuous_fst)

/-- Near a point where the parameters give all values, the members of an open dense set of
parameters have regular zeros. -/
theorem exists_isOpen_dense_surjective_fderiv {x₀ : X} (h₀ : Surjective (T x₀)) :
    ∃ N ∈ 𝓝 x₀, ∃ O : Set P, IsOpen O ∧ Dense O ∧ ∀ K ∈ O, ∀ x ∈ N, a x + T x K = 0 →
      Surjective (fderiv ℝ (fun x => a x + T x K) x) := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨hc, hd⟩ := continuous_linearFamily ha hT
  -- parameters that give all values near the point
  obtain ⟨R', hR'⟩ := (T x₀ : P →ₗ[ℝ] F).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 h₀)
  set R : F →L[ℝ] P := LinearMap.toContinuousLinearMap R' with hR
  set A : X → F →L[ℝ] F := fun x => T x ∘L R with hA
  have hAs : ContDiff ℝ ∞ A := contDiff_clm_apply_iff.2 fun v => hT (R v)
  have hA0 : A x₀ = 1 := ContinuousLinearMap.ext fun v => congrArg (fun L => L v) hR'
  have hU : IsOpen {x | IsUnit (A x)} := Units.isOpen.preimage hAs.continuous
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x₀ (by
    show IsUnit (A x₀)
    rw [hA0]
    exact isUnit_one)
  have hN : IsCompact (Metric.closedBall x₀ (r / 2)) := isCompact_closedBall _ _
  refine ⟨Metric.closedBall x₀ (r / 2), Metric.closedBall_mem_nhds _ (half_pos hr),
    {K | ∀ x ∈ Metric.closedBall x₀ (r / 2), a x + T x K ≠ 0 ∨
      Surjective (fderiv ℝ (fun x => a x + T x K) x)}, ?_, ?_, fun K hK x hx h0 =>
        (hK x hx).resolve_left (not_not.2 h0)⟩
  · refine isOpen_iff_mem_nhds.2 fun K hK => hN.eventually_forall_of_forall_eventually
      fun x hx => ?_
    rcases hK x hx with h | h
    · exact (hc.continuousAt.eventually_ne h).mono fun z hz => Or.inl hz
    · exact ((hd.continuousAt (x := (K, x))).eventually
        (FloerAnalysis.MorseSard.isOpen_setOf_surjective.mem_nhds h)).mono fun z hz => Or.inr hz
  · refine fun K₀ => mem_closure_iff.2 fun V hV hKV => ?_
    set τ : X → F := fun x => -(Ring.inverse (A x) (a x + T x K₀)) with hτ
    have hτs : ContDiffOn ℝ ∞ τ {x | IsUnit (A x)} := fun x hx => by
      have h1 : ContDiffAt ℝ ∞ (fun x => Ring.inverse (A x)) x := by
        obtain ⟨v, hv⟩ := hx
        exact (hv ▸ contDiffAt_ringInverse ℝ v).comp x hAs.contDiffAt
      exact (h1.clm_apply (ha.add (hT K₀)).contDiffAt).neg.contDiffWithinAt
    have hAτ {x : X} (hx : IsUnit (A x)) : A x (τ x) = -(a x + T x K₀) := by
      have h1 : A x (Ring.inverse (A x) (a x + T x K₀)) = a x + T x K₀ :=
        congrArg (fun L => L (a x + T x K₀)) (Ring.mul_inverse_cancel _ hx)
      rw [hτ, map_neg, h1]
    obtain ⟨t, ht, htV⟩ := (FloerAnalysis.MorseSard.dense_compl_image_not_surjective_fderiv
      (r := Module.finrank ℝ X + 1) (by omega) (by omega) hU
        (hτs.of_le (by exact_mod_cast le_top))).inter_open_nonempty {t | K₀ + R t ∈ V}
          (hV.preimage (continuous_const.add R.continuous)) ⟨0, by simpa using hKV⟩
    refine ⟨K₀ + R t, ht, fun x hx => or_iff_not_imp_left.2 fun h0 => ?_⟩
    have hxU : IsUnit (A x) := hrU (Metric.closedBall_subset_ball (half_lt_self hr) hx)
    have h1 : A x t = A x (τ x) := by
      rw [hAτ hxU]
      rw [not_not, map_add, ← add_assoc] at h0
      exact eq_neg_of_add_eq_zero_right h0
    have h2 : t = τ x := by
      have h3 := Ring.inverse_mul_cancel _ hxU
      have h4 (v : F) : Ring.inverse (A x) (A x v) = v := congrArg (fun L => L v) h3
      rw [← h4 t, h1, h4]
    have h3 : HasFDerivAt τ (fderiv ℝ τ x) x :=
      ((hτs.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
    have h4 := ((hAs.differentiable (by simp) x).hasFDerivAt.clm_apply (h3.const_sub t))
    have h5 : HasFDerivAt (fun x => a x + T x (K₀ + R t)) (-(A x ∘L fderiv ℝ τ x)) x := by
      refine (h4.congr_of_eventuallyEq ?_).congr_fderiv ?_
      · filter_upwards [hU.mem_nhds hxU] with y hy
        rw [map_sub, hAτ hy, map_add]
        simp only [hA, ContinuousLinearMap.comp_apply]
        abel
      · ext v
        simp [h2]
    rw [h5.fderiv]
    intro v
    have h6 : Surjective (fderiv ℝ τ x) := by_contra fun h6 => htV ⟨x, ⟨hxU, h6⟩, h2.symm⟩
    obtain ⟨w, hw⟩ := h6 (-(Ring.inverse (A x) v))
    refine ⟨w, ?_⟩
    have h7 : A x (Ring.inverse (A x) v) = v :=
      congrArg (fun L => L v) (Ring.mul_inverse_cancel _ hxU)
    simp [hw, h7]

/-- **Generic members of a linear family have regular zeros** where the parameters give all
values. -/
theorem exists_isGδ_surjective_fderiv : ∃ G : Set P, IsGδ G ∧ Dense G ∧ ∀ K ∈ G, ∀ x,
    Surjective (T x) → a x + T x K = 0 → Surjective (fderiv ℝ (fun x => a x + T x K) x) := by
  choose! N hN O hO hOd h using fun (x : X) (hx : Surjective (T x)) =>
    exists_isOpen_dense_surjective_fderiv ha hT hx
  obtain ⟨t, ht, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := {x | Surjective (T x)}) (f := N) fun x hx => mem_nhdsWithin_of_mem_nhds (hN x hx)
  refine ⟨⋂ x ∈ t, O x, .biInter_of_isOpen htc fun x hx => hO x (ht hx),
    dense_biInter_of_isOpen (fun x hx => hO x (ht hx)) htc fun x hx => hOd x (ht hx),
    fun K hK x hx h0 => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
  exact h y (ht hy) K (mem_iInter₂.1 hK y hy) x hxy h0

end FurtherProofs.MonopoleKnot
