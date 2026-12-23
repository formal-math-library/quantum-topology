/-
The derivative of a tame perturbation depends smoothly on the pair in every order.
-/
import Canon.Lemmas.Analysis.EllipticFredholm.DenseEstimate
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Solvable
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Slicewise
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Families
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Sections

/-!
# The derivative of a tame perturbation in every order

A tame perturbation is a smooth map on the completions of the paths of pairs on `[0, 1] × Y`.  On
paths that do not depend on the time this says that it is a smooth map of the pair, and that its
derivative at a pair is an operator on the sections over the closed three-manifold `Y` which depends
smoothly on the pair, in every order from the second on.

## Main results

* `FurtherProofs.MonopoleKnot.exists_contDiff_pairMap`: the perturbation as a smooth map.
* `FurtherProofs.MonopoleKnot.exists_contDiff_perturbationOperator`: the smooth dependence.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory MonopoleFloer UniformSpace
open FarTopology.InstantonClosed (FrameFields jetNorm_nonneg)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open EllipticFredholm (toCompletion norm_toCompletion denseRange_toCompletion)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {T : Module.End ℝ (FrameFields e.isFrame SpinorPair)} {hT : SolvableOperator T}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- The means over `[0, 1]` of the sections of paths of pairs are bounded for the norm of paths. -/
theorem exists_norm_integral_pathSection_le (h : IsJetScale hT) (n : ℕ) :
    ∃ κ : smoothPaths Y →ₗ[ℝ] Completion (FrameFields e.isFrame SpinorPair),
      (∀ z, κ z = ∫ t in Icc (0 : ℝ) 1, hT.embed n (pathSection e.isFrame t z)) ∧
        ∃ C : ℝ, ∀ z, ‖κ z‖ ≤ C * pathNormNat e.toFun n z.1 := by
  have hc : ∀ z : smoothPaths Y, Continuous fun t => hT.embed n (pathSection e.isFrame t z) :=
    fun z => h.continuous_embed (isSmoothFamily_pathSection z) n
  have hi : ∀ z : smoothPaths Y, IntegrableOn (fun t => hT.embed n (pathSection e.isFrame t z))
      (Icc 0 1) := fun z => (hc z).continuousOn.integrableOn_Icc
  refine ⟨
    { toFun := fun z => ∫ t in Icc (0 : ℝ) 1, hT.embed n (pathSection e.isFrame t z)
      map_add' := fun z w => by simp only [map_add, integral_add (hi z) (hi w)]
      map_smul' := fun c z => by simp only [map_smul, integral_smul, RingHom.id_apply] },
    fun z => rfl, ?_⟩
  obtain ⟨A, hA⟩ := h.exists_norm_embed_le n
  obtain ⟨B, hB⟩ := exists_jetNorm_extendedSection_le e.isFrame n
  have hP : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have h0 : ∀ x, 0 ≤ fieldNorm e.toFun n x := fun x => Real.sqrt_nonneg _
  refine ⟨|A| * |B|, fun z => ?_⟩
  have hf := (continuous_fieldNorm_sq_family e.isFrame z.2 n).sqrt
  simp only [Real.sqrt_sq (h0 _)] at hf
  have h1 : ∀ t, ‖hT.embed n (pathSection e.isFrame t z)‖ ≤
      |A| * |B| * fieldNorm e.toFun n (z.1 t) := fun t => by
    refine (hA _).trans ((mul_le_mul_of_nonneg_right (le_abs_self A)
      (jetNorm_nonneg _ _)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hB _ (isSmoothField_slice z.2 t)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self B) (h0 _))) (abs_nonneg A)
  have h2 : (∫ t in Icc (0 : ℝ) 1, fieldNorm e.toFun n (z.1 t)) ^ 2 ≤
      ∫ t in Icc (0 : ℝ) 1, fieldNorm e.toFun n (z.1 t) ^ 2 :=
    even_two.convexOn_pow.map_integral_le (continuous_pow 2).continuousOn isClosed_univ (by simp)
      hf.continuousOn.integrableOn_Icc (hf.pow 2).continuousOn.integrableOn_Icc
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hi z).norm
    (hf.continuousOn.integrableOn_Icc.const_mul _) h1).trans ?_)
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (h2.trans ?_)) (by positivity)
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun j => ∫ t in Icc (0 : ℝ) 1,
    fieldNorm e.toFun (n - j) (timeDeriv j z.1 t) ^ 2) (fun j _ => integral_nonneg fun t =>
      sq_nonneg _) (Finset.mem_range.2 n.succ_pos))
  simp [timeDeriv]

variable [T2Space Y]

/-- **A tame perturbation is a smooth map** of the pair in every order from the second on, with the
derivative on smooth pairs. -/
theorem exists_contDiff_pairMap (h : IsJetScale hT) (hq : IsTame e.isFrame u q) {n : ℕ}
    (hn : 2 ≤ n) : ∃ P : Completion (FrameFields e.isFrame SpinorPair) →
      Completion (FrameFields e.isFrame SpinorPair), ContDiff ℝ ∞ P ∧
      (∀ v w : FrameFields e.isFrame SpinorPair,
        ⇑w = extendedSection (0, q (extendedSection.symm ⇑v).2) →
          P (hT.embed n v) = hT.embed n w) ∧
      ∀ w v, fderiv ℝ P (hT.embed n w) (hT.embed n v) = hT.embed n (perturbationOperator
        hq.isSmoothMap (isSmoothExtended_symm w.contMDiff).2 v) := by
  obtain ⟨κ, hκ, C, hC⟩ := exists_norm_integral_pathSection_le h n
  set ι := toCompletion (pathSeminorm e.isFrame n)
  have hι : ∀ z, ‖ι z‖ = pathNormNat e.toFun n z.1 := norm_toCompletion (pathSeminorm e.isFrame n)
  obtain ⟨G, hG, hd⟩ := exists_contDiff_slicewise hq hn (denseRange_toCompletion _) hι hC
  -- the paths that do not depend on the time
  let c : FrameFields e.isFrame SpinorPair →ₗ[ℝ] smoothPaths Y :=
    { toFun := fun v => ⟨fun _ => (extendedSection.symm ⇑v).2,
        isSmoothFamily_const (isSmoothExtended_symm v.contMDiff).2⟩
      map_add' := fun v w => Subtype.ext (funext fun _ => congrArg Prod.snd
        (extendedSection.symm.map_add ⇑v ⇑w))
      map_smul' := fun r v => Subtype.ext (funext fun _ => congrArg Prod.snd
        (extendedSection.symm.map_smul r ⇑v)) }
  obtain ⟨A, hA⟩ := exists_fieldNorm_symm_le e.isFrame n
  obtain ⟨B, hB⟩ := h.exists_jetNorm_le n
  have hJ : ∀ v, ‖(ι ∘ₗ c) v‖ ≤ |A| * |B| * ‖hT.embed n v‖ := fun v => by
    rw [LinearMap.comp_apply, hι, mul_assoc]
    refine (pathNormNat_const n _).trans_le ((hA _ v.contMDiff).trans ?_)
    exact (mul_le_mul_of_nonneg_right (le_abs_self A) (jetNorm_nonneg _ _)).trans
      (mul_le_mul_of_nonneg_left ((hB v).trans
        (mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg _))) (abs_nonneg A))
  set J := (ι ∘ₗ c).extendOfNorm (hT.embed n)
  have hJc : ∀ v, J (hT.embed n v) = ι (c v) :=
    LinearMap.extendOfNorm_eq (hT.denseRange_embed n) ⟨_, hJ⟩
  have hP : ∀ w, fderiv ℝ (fun w => G (J w)) w = (fderiv ℝ G (J w)).comp J := fun w =>
    ((hG.differentiable (by simp) (J w)).hasFDerivAt.comp w J.hasFDerivAt).fderiv
  refine ⟨fun w => G (J w), hG.comp J.contDiff, fun v w hw => ?_, fun w v => ?_⟩
  · have h1 := hd 0 (c v) Fin.elim0
    rw [iteratedFDeriv_zero_apply, hκ] at h1
    have h2 : ∀ t, pathSection e.isFrame t (hq.isSmoothMap.onPaths Fin.elim0 (c v)) = w := fun t =>
      FrameFields.ext' hw.symm
    exact (congrArg G (hJc v)).trans (h1.trans (by simp [h2]))
  · have h1 := hd 1 (c w) fun _ => c v
    rw [iteratedFDeriv_one_apply, hκ] at h1
    rw [hP, ContinuousLinearMap.comp_apply, hJc, hJc, h1]
    have h2 : ∀ t, pathSection e.isFrame t (hq.isSmoothMap.onPaths (fun _ : Fin 1 => c v) (c w)) =
        perturbationOperator hq.isSmoothMap (isSmoothExtended_symm w.contMDiff).2 v := fun t => by
      refine FrameFields.ext' ?_
      rw [coe_pathSection]
      refine congrArg (fun h => extendedSection
        (0, fieldDerivative q h (extendedSection.symm ⇑w).2)) (funext fun i => ?_)
      rw [Subsingleton.elim i 0]
      rfl
    simp [h2]

/-- **The derivative of a tame perturbation** depends smoothly on the pair, in every order from the
second on. -/
theorem exists_contDiff_perturbationOperator (h : IsJetScale hT) (hq : IsTame e.isFrame u q) {n : ℕ}
    (hn : 2 ≤ n) : ∃ Λ : Completion (FrameFields e.isFrame SpinorPair) →
      Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
        Completion (FrameFields e.isFrame SpinorPair), ContDiff ℝ ∞ Λ ∧
      ∀ w v, Λ (hT.embed n w) (hT.embed n v) = hT.embed n (perturbationOperator hq.isSmoothMap
        (isSmoothExtended_symm w.contMDiff).2 v) := by
  obtain ⟨P, hP, -, hd⟩ := exists_contDiff_pairMap h hq hn
  exact ⟨fderiv ℝ P, hP.fderiv_right (by simp), hd⟩

end FurtherProofs.MonopoleKnot
