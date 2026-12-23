/-
The linearised equation along irreducible paths of constant data on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.RadialCube.Constants
import Canon.Lemmas.FurtherTheory.MonopoleFloer.RadialCube.Operators

/-!
# The linearised equation along irreducible paths

Along a path of constant data with a small radius the linearised equation with gauge fixing does not
mix the constants with the paths of mean zero, and on the latter it has unique solutions.  So a
border that is made from constants frames it if it frames the equation of the constants.

## Main definition

* `RadialCube.radialOperator`: the linearised equation.

## Main results

* `RadialCube.means_radialOperator`: the equation of the constants.
* `RadialCube.existsUnique_radialOperator_eq`: the equation on paths of mean zero.
* `RadialCube.isFraming_radialOperator`: **the borders**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Module Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open UniformSpace
open FurtherProofs.MonopoleKnot
open FurtherProofs.InstantonKnot (IsBoundedTerm SolvesPath)
open FarTopology.InstantonClosed (FrameFields)
open SpectralFlow (SolvableOperator)
open SingularInstanton (Border)
open FurtherTheory.TorusCube

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory.RadialCube

section Terms

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction isLocalFrameOn_torus (torusFrame 0))}

/-- A bound for a linear map of the values is one for its operator on sections. -/
theorem norm_valueTerm_le {A : SpinorPair →L[ℝ] SpinorPair} {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ x, ‖A x‖ ≤ c * ‖x‖) (v : FrameFields isLocalFrameOn_torus SpinorPair) :
    ‖valueTerm isLocalFrameOn_torus A v‖ ≤ c * ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have hv := v.contMDiff.continuous
  have hAv : Continuous fun y => A (v y) := A.continuous.comp hv
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, FrameFields.inner_def,
    FrameFields.inner_def, frameVolume_torusFrame_eq_haar, ← integral_const_mul]
  refine integral_mono (integrable_of_continuous_torus (hAv.inner hAv))
    (integrable_of_continuous_torus (by fun_prop)) fun y => ?_
  show ⟪A (v y), A (v y)⟫ ≤ c ^ 2 * ⟪v y, v y⟫
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hA _) 2

/-- A linear map of the values on sections of mean zero, which multiplies constants by `2 π`. -/
private def smallTerm (A : SpinorPair →L[ℝ] SpinorPair) :
    End ℝ (FrameFields isLocalFrameOn_torus SpinorPair) :=
  valueTerm isLocalFrameOn_torus A + valueTerm isLocalFrameOn_torus
    ((2 * Real.pi) • .id ℝ SpinorPair - A) * meanTerm isLocalFrameOn_torus

private theorem smallTerm_apply (A : SpinorPair →L[ℝ] SpinorPair)
    (v : FrameFields isLocalFrameOn_torus SpinorPair) : smallTerm A v =
      valueTerm isLocalFrameOn_torus A (v - meanTerm isLocalFrameOn_torus v) +
        (2 * Real.pi) • meanTerm isLocalFrameOn_torus v := by
  have h : valueTerm isLocalFrameOn_torus (.id ℝ SpinorPair) = 1 :=
    LinearMap.ext fun v => FrameFields.ext' rfl
  rw [smallTerm, LinearMap.add_apply, Module.End.mul_apply, map_sub, map_smul, h, map_sub,
    LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
  abel

private theorem norm_smallTerm_sub_le {A : SpinorPair →L[ℝ] SpinorPair} {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ x, ‖A x‖ ≤ c * ‖x‖) (v : FrameFields isLocalFrameOn_torus SpinorPair) :
    ‖smallTerm A v - ((2 * Real.pi) • meanTerm isLocalFrameOn_torus) v‖ ≤ c * ‖v‖ := by
  rw [smallTerm_apply, LinearMap.smul_apply, add_sub_cancel_right]
  refine (norm_valueTerm_le hc hA _).trans (mul_le_mul_of_nonneg_left ?_ hc)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq_add v]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem smallTerm_mem_convergingTerms {hT : SolvableOperator (freeOperator hn)}
    {A : EReal → SpinorPair →L[ℝ] SpinorPair} (hA : IsConverging A) :
    (fun a => smallTerm (A a)) ∈ convergingTerms hT := by
  have h := valueTerm_add_mem_convergingTerms (hT := hT) (contMDiff_torusFrame (d := 3) 0)
    (torusFrame_ne_zero (d := 3) 0) hA
    (isConverging_comp hA (g := fun A => (2 * Real.pi) • .id ℝ SpinorPair - A)
      (contDiff_const.sub contDiff_id))
  exact h

private theorem solvesPath_smallTerm_iff {A : EReal → SpinorPair →L[ℝ] SpinorPair}
    {f u : slowPaths (FlatTorus 3) 0} (hu : means u = 0) :
    SolvesPath (freeOperator hn) (fun t => smallTerm (A t))
        (slowSections isLocalFrameOn_torus 0 f) (slowSections isLocalFrameOn_torus 0 u) ↔
      SolvesPath (freeOperator hn) (fun t => valueTerm isLocalFrameOn_torus (A t))
        (slowSections isLocalFrameOn_torus 0 f) (slowSections isLocalFrameOn_torus 0 u) :=
  forall_congr' fun t => by
    rw [smallTerm_apply, means_eq_zero_iff.1 hu t, sub_zero, smul_zero, add_zero]

/-- If the right side has mean zero, a solution stays one when its mean is taken away. -/
private theorem solvesPath_smallTerm_sub {A : EReal → SpinorPair →L[ℝ] SpinorPair}
    {f v w : slowPaths (FlatTorus 3) 0} (hf : means f = 0)
    (hw : ∀ t : ℝ, slowSections isLocalFrameOn_torus 0 w t =
      meanTerm isLocalFrameOn_torus (slowSections isLocalFrameOn_torus 0 v t))
    (hv : SolvesPath (freeOperator hn) (fun t => smallTerm (A t))
      (slowSections isLocalFrameOn_torus 0 f) (slowSections isLocalFrameOn_torus 0 v)) :
    SolvesPath (freeOperator hn) (fun t => smallTerm (A t))
      (slowSections isLocalFrameOn_torus 0 f) (slowSections isLocalFrameOn_torus 0 (v - w)) := by
  have hMb := isBoundedTerm_meanTerm
    (solvableOperator_of_frame (contMDiff_torusFrame (d := 3) 0) (torusFrame_ne_zero 0) (hn := hn))
  have hvw (t : ℝ) : slowSections isLocalFrameOn_torus 0 (v - w) t =
      slowSections isLocalFrameOn_torus 0 v t -
        meanTerm isLocalFrameOn_torus (slowSections isLocalFrameOn_torus 0 v t) := by
    rw [map_sub, Pi.sub_apply, hw]
  intro t
  have h := (hv t).sub (hMb.extension.hasFDerivAt.comp_hasDerivAt t (hv t))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · rw [IsBoundedTerm.extension_coe, ← Completion.coe_sub]
    refine congrArg _ ?_
    have hf' := means_eq_zero_iff.1 hf t
    have hx : freeOperator hn (meanTerm isLocalFrameOn_torus
        (slowSections isLocalFrameOn_torus 0 v t)) = 0 := by
      rw [meanTerm_apply, freeOperator_constantSection]
    simp only [hvw, map_sub, map_add, map_smul, smallTerm_apply, hf', hx,
      meanTerm_freeOperator, meanTerm_valueTerm, meanTerm_meanTerm, sub_self, map_zero]
    abel
  · show ((slowSections isLocalFrameOn_torus 0 (v - w) s : FrameFields _ _) : Completion _) =
      _ - hMb.extension _
    rw [hvw, Completion.coe_sub, IsBoundedTerm.extension_coe]

/-- **The equation with a small linear map of the values** has one solution of mean zero for each
right side of mean zero. -/
theorem existsUnique_solvesPath_valueTerm {A : EReal → SpinorPair →L[ℝ] SpinorPair}
    (hA : IsConverging A) {c : ℝ} (hc : 0 ≤ c) (hcπ : c < Real.pi)
    (hAc : ∀ (t : ℝ) x, ‖A t x‖ ≤ c * ‖x‖) {f : slowPaths (FlatTorus 3) 0} (hf : means f = 0) :
    ∃! u : slowPaths (FlatTorus 3) 0, means u = 0 ∧ SolvesPath (freeOperator hn)
      (fun t => valueTerm isLocalFrameOn_torus (A t)) (slowSections isLocalFrameOn_torus 0 f)
        (slowSections isLocalFrameOn_torus 0 u) := by
  have h0 := contMDiff_torusFrame (d := 3) 0
  have h1 := torusFrame_ne_zero (d := 3) 0
  have hMb := isBoundedTerm_meanTerm (solvableOperator_of_frame h0 h1 (hn := hn))
  have : ConnectedSpace (FlatTorus 3) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  obtain ⟨v, hv, hv'⟩ := existsUnique_solvesPath h0 h1 (hMb.smul (2 * Real.pi))
    (isSymmetric_meanTerm.smul rfl) (μ := 2 * Real.pi) hc (by linarith) two_pi_mul_norm_le_sub
    (smallTerm_mem_convergingTerms hA) (fun t v => norm_smallTerm_sub_le hc (hAc t) v) f
  set w : slowPaths (FlatTorus 3) 0 := ⟨constantPath (means v), constantPath_mem (isSlow_means v.2)⟩
  have hw (t : ℝ) : slowSections isLocalFrameOn_torus 0 w t =
      meanTerm isLocalFrameOn_torus (slowSections isLocalFrameOn_torus 0 v t) := by
    rw [meanTerm_slowSections]
    rfl
  have hv0 : means v = 0 := means_eq_zero_iff.2 fun t => by
    rw [← hw, sub_eq_self.1 (hv' _ (solvesPath_smallTerm_sub hf hw hv)), map_zero, Pi.zero_apply]
  exact ⟨v, ⟨hv0, (solvesPath_smallTerm_iff hv0).1 hv⟩,
    fun u hu => hv' u ((solvesPath_smallTerm_iff hu.1).2 hu.2)⟩

end Terms

/-- The linearised equation with gauge fixing along a path of constant data whose radius moves. -/
def radialOperator (β κ : ℝ) (m : Fin 3 → ℝ) (r : ℝ → ℝ) (p : ℍ[ℝ]) :
    ExtendedPath (FlatTorus 3) → ExtendedPath (FlatTorus 3) :=
  pathOperator isLocalFrameOn_torus (torusFrame 0) (radialCube β κ) (fun t => cubePoint m (r t) p)
    fun _ => 0

variable {β κ s : ℝ} {m : Fin 3 → ℝ} {p : ℍ[ℝ]}

section Radius

variable {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t) (hp : ‖p‖ = 1) (hs : unitI * p * unitI = s • p)
include hr hp hs

/-- The equation in terms of that on the boundary of the blow-up. -/
theorem radialOperator_apply {u : ExtendedPath (FlatTorus 3)} (hu : u ∈ slowPaths (FlatTorus 3) 0)
    (t : ℝ) : radialOperator β κ m r p u t =
      cubeOperator 0 (β + 3 * κ * r t ^ 2) (fun _ => m) (fun _ => p) u t +
        (fun y => -(r t ^ 2 * ⟪p * unitI, (u t).2.2 y⟫), 0) := by
  have f2 : IsSmoothFunctionFamily fun t => (u t).2.1 := hu.2.1.1
  have f3 : IsSmoothFunctionFamily fun t => (u t).2.2 := hu.2.1.2
  have h := extendedHessian_radialCube (β := β) (κ := κ) (m := m) (hr t) hp hs (x := u t)
    ⟨f2.contMDiff t, f3.contMDiff t⟩
  rw [cubeOperator_apply, add_assoc, ← h]
  simp [radialOperator, pathOperator, deformedHessian]

/-- **The equation of the means.** -/
theorem means_radialOperator {u : ExtendedPath (FlatTorus 3)}
    (hu : u ∈ slowPaths (FlatTorus 3) 0) (t : ℝ) : means (radialOperator β κ m r p u) t =
      deriv (means u) t + radialHessian (β + 3 * κ * r t ^ 2) (r t) m p (means u t) := by
  have f1 : IsSmoothFunctionFamily fun t => (u t).1 := hu.1
  have f2 : IsSmoothFunctionFamily fun t => (u t).2.1 := hu.2.1.1
  have f3 : IsSmoothFunctionFamily fun t => (u t).2.2 := hu.2.1.2
  have h1 := means_cubeOperator (ν := 0) (β := β + 3 * κ * r t ^ 2) (m := fun _ => m)
    (p := fun _ => p) (fun _ => hp) hu t
  have h2 := radialOperator_apply (β := β) (κ := κ) (m := m) hr hp hs hu t
  have c1 : Continuous (cubeOperator 0 (β + 3 * κ * r t ^ 2) (fun _ => m) (fun _ => p) u t).1 := by
    rw [cubeOperator_apply]
    exact (f1.deriv.contMDiff t).continuous.add (continuous_extendedHessian hp (f1.contMDiff t)
      ⟨f2.contMDiff t, f3.contMDiff t⟩).1
  have i3 := integrable_of_continuous_torus (f3.contMDiff t).continuous
  rw [radialHessian, ← add_assoc, ← h1]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show ∫ y, (radialOperator β κ m r p u t).1 y ∂haar 3 = _
    rw [h2]
    refine (integral_add (integrable_of_continuous_torus c1)
      ((i3.const_inner (p * unitI)).const_mul _).neg).trans (congrArg (_ + ·) ?_)
    simp only [Pi.neg_apply, integral_neg, integral_const_mul]
    rw [integral_inner i3]
    rfl
  · show ∫ y, (radialOperator β κ m r p u t).2.1 y ∂haar 3 = _
    rw [h2]
    simp [means]
  · show ∫ y, (radialOperator β κ m r p u t).2.2 y ∂haar 3 = _
    rw [h2]
    simp [means]

/-- **The equation of a constant path.** -/
theorem radialOperator_constantPath {x : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ]} (hx : IsSlow x) :
    radialOperator β κ m r p (constantPath x) = constantPath fun t =>
      deriv x t + radialHessian (β + 3 * κ * r t ^ 2) (r t) m p (x t) := by
  funext t
  rw [radialOperator_apply hr hp hs (constantPath_mem hx), cubeOperator_constantPath (fun _ => hp)
    hx.contDiff]
  simp only [constantPath_apply, radialHessian]
  refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => ?_) (funext fun y => ?_))
  · simp [add_assoc]
  · simp
  · simp

/-- The equation is linear on slow paths. -/
theorem isLinearMap_radialOperator :
    IsLinearMap ℝ fun u : slowPaths (FlatTorus 3) 0 => radialOperator β κ m r p u :=
  isLinearMap_pathOperator (contMDiff_torusFrame 0) (torusFrame_ne_zero 0) fun t v =>
    haveOperators_radialCube (β := β) (κ := κ) (m := m)
      (hn := contMDiff_direction _ _ (contMDiff_torusFrame 0) (torusFrame_ne_zero 0))
        (r := fun a => r a.toReal) (fun _ => hr _) hp hs t v

end Radius

variable {r : EReal → ℝ} (hrc : IsConverging r) (hr : ∀ a, 0 ≤ r a) (hp : ‖p‖ = 1)
  (hs : unitI * p * unitI = s • p) {R : ℝ} (hR : ∀ t : ℝ, r t ^ 2 ≤ R) (hRπ : 3 + R < Real.pi)
include hrc hr hp hs hR hRπ

/-- **The equation has one solution of mean zero** for each right side of mean zero, if the radius
is small. -/
theorem existsUnique_radialOperator_eq {f : slowPaths (FlatTorus 3) 0} (hf : means f = 0) :
    ∃! u : slowPaths (FlatTorus 3) 0,
      means u = 0 ∧ radialOperator β κ m (fun t => r t) p u = f := by
  have h0 := contMDiff_torusFrame (d := 3) 0
  have h1 := torusFrame_ne_zero (d := 3) 0
  have hn := contMDiff_direction isLocalFrameOn_torus (torusFrame 0) h0 h1
  refine (existsUnique_congr fun u => and_congr_right fun hu => ?_).1
    (existsUnique_solvesPath_valueTerm (hn := hn) (isConverging_comp hrc
      (g := fun x => valueCoeff p + x ^ 2 • fixingCoeff p) (by fun_prop)) (c := 3 + R)
      (by linarith [sq_nonneg (r (0 : ℝ)), hR 0]) hRπ (fun t => norm_coeff_apply_le hp (hR t)) hf)
  refine Iff.symm ((pathOperator_eq_iff h0 h1 (hn := hn) (fun t v =>
    haveOperators_radialCube (β := β) (κ := κ) (m := m) hr hp hs t v) u f).trans
      (forall_congr' fun t => ?_))
  simp only [LinearMap.add_apply, Module.End.mul_apply, means_eq_zero_iff.1 hu t, map_zero,
    add_zero]

/-- **A border without unknowns frames the linearised equation** if it frames that of the
constants. -/
theorem isFraming_radialOperator {K : ℕ} {w : Fin K → (Fin 3 → ℝ) × ℍ[ℝ]}
    (h : ∀ f, IsSlow f → ∀ y : Fin K → ℝ, ∃! x : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ], IsSlow x ∧
      (∀ t, deriv x t + radialHessian (β + 3 * κ * r t ^ 2) (r t) m p (x t) = f t) ∧
        ∀ i, (w i).1 ⬝ᵥ (x 0).2.1 + ⟪(w i).2, (x 0).2.2⟫ = y i) :
    (cubeBorder (![] : Fin 0 → ℝ → ℝ) (fun _ => p) w).IsFraming
      (radialOperator β κ m (fun t => r t) p) (weightedPaths (FlatTorus 3))
        (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)) := by
  have hlin := isLinearMap_radialOperator (β := β) (κ := κ) (m := m) (r := fun t : ℝ => r t)
    (fun _ => hr _) hp hs
  have hQ (u v : ExtendedPath (FlatTorus 3)) (i : Fin K) :
      (w i).1 ⬝ᵥ ((u 0).2.1 0 + (v 0).2.1 0) + ⟪(w i).2, (u 0).2.2 0 + (v 0).2.2 0⟫ =
        (w i).1 ⬝ᵥ (u 0).2.1 0 + ⟪(w i).2, (u 0).2.2 0⟫ +
          ((w i).1 ⬝ᵥ (v 0).2.1 0 + ⟪(w i).2, (v 0).2.2 0⟫) := by
    rw [dotProduct_add, inner_add_right]
    ring
  refine ⟨fun j => j.elim0, fun i => ?_, fun u _ v _ => funext (hQ u v),
    fun c u _ => funext fun i => ?_, fun f hf y => ?_⟩
  · exact ⟨(0, 0), 0, (w i).1, (w i).2, funext fun u => by simp [cubeBorder, Border.Q, dotProduct]⟩
  · show (w i).1 ⬝ᵥ (c • (u 0).2.1 0) + ⟪(w i).2, c • (u 0).2.2 0⟫ =
      c * ((w i).1 ⬝ᵥ (u 0).2.1 0 + ⟪(w i).2, (u 0).2.2 0⟫)
    rw [dotProduct_smul, real_inner_smul_right, smul_eq_mul]
    ring
  have hf' := constantPath_mem (isSlow_means hf)
  have hm := means_add (Submodule.sub_mem _ hf hf') hf'
  rw [sub_add_cancel, means_constantPath, right_eq_add] at hm
  obtain ⟨⟨u₀, hu₀⟩, ⟨m₀, e₀⟩, h₀⟩ := existsUnique_radialOperator_eq (β := β) (κ := κ) (m := m)
    (f := ⟨_, Submodule.sub_mem _ hf hf'⟩) hrc hr hp hs hR hRπ hm
  change radialOperator β κ m (fun t => r t) p u₀ = f - constantPath (means f) at e₀
  obtain ⟨x, ⟨hx, ex, ix⟩, hx'⟩ := h _ (isSlow_means hf) fun i =>
    y i - ((w i).1 ⬝ᵥ (u₀ 0).2.1 0 + ⟪(w i).2, (u₀ 0).2.2 0⟫)
  have hE (u : ExtendedPath (FlatTorus 3)) (l : Fin 0 → ℝ) :
      Border.extend (radialOperator β κ m (fun t => r t) p)
        (cubeBorder (![] : Fin 0 → ℝ → ℝ) (fun _ => p) w).ψ
          (cubeBorder (![] : Fin 0 → ℝ → ℝ) (fun _ => p) w).Q
            (cubeBorder (![] : Fin 0 → ℝ → ℝ) (fun _ => p) w).M (u, l) =
        (radialOperator β κ m (fun t => r t) p u,
          fun i => (w i).1 ⬝ᵥ (u 0).2.1 0 + ⟪(w i).2, (u 0).2.2 0⟫) := by
    refine Prod.ext ((congrArg (_ + ·) (Finset.sum_of_isEmpty (ι := Fin 0) _)).trans (add_zero _))
      (funext fun i => ?_)
    show _ + Matrix.mulVec 0 l i = _
    rw [Matrix.zero_mulVec, Pi.zero_apply, add_zero]
    rfl
  refine ⟨(u₀ + constantPath x, ![]), ⟨Submodule.add_mem _ hu₀ (constantPath_mem hx),
    (hE _ _).trans (Prod.ext ?_ (funext fun i => ?_))⟩, ?_⟩
  · refine (hlin.map_add ⟨u₀, hu₀⟩ ⟨_, constantPath_mem hx⟩).trans ?_
    show radialOperator β κ m (fun t => r t) p u₀ + radialOperator β κ m (fun t => r t) p
      (constantPath x) = f
    rw [e₀, radialOperator_constantPath (fun _ => hr _) hp hs hx, funext ex, sub_add_cancel]
  · refine (hQ u₀ (constantPath x) i).trans ?_
    have h1 := ix i
    simp only [constantPath_apply]
    linarith
  rintro ⟨u, (l : Fin 0 → ℝ)⟩ ⟨(hu : u ∈ slowPaths (FlatTorus 3) 0), hul⟩
  rw [hE] at hul
  obtain ⟨hD, hy⟩ := Prod.mk.inj hul
  have hc := isSlow_means hu
  have hu' := Submodule.sub_mem _ hu (constantPath_mem hc)
  have e1 (t : ℝ) : deriv (means u) t +
      radialHessian (β + 3 * κ * r t ^ 2) (r t) m p (means u t) = means f t := by
    rw [← means_radialOperator (fun _ => hr _) hp hs hu, hD]
  have h1 : u - constantPath (means u) = u₀ := by
    refine congrArg Subtype.val (h₀ ⟨_, hu'⟩ ⟨?_, ?_⟩)
    · have h2 := means_add hu' (constantPath_mem hc)
      rwa [sub_add_cancel, means_constantPath, right_eq_add] at h2
    · refine (hlin.map_sub ⟨u, hu⟩ ⟨_, constantPath_mem hc⟩).trans ?_
      show radialOperator β κ m (fun t => r t) p u - radialOperator β κ m (fun t => r t) p
        (constantPath (means u)) = f - constantPath (means f)
      rw [hD, radialOperator_constantPath (fun _ => hr _) hp hs hc, funext e1]
  have h2 := hx' (means u) ⟨hc, e1, fun i => ?_⟩
  · exact Prod.ext (by rw [← h1, ← h2, sub_add_cancel]) (Subsingleton.elim (α := Fin 0 → ℝ) _ _)
  · have h3 := hQ (u - constantPath (means u)) (constantPath (means u)) i
    rw [← h1, ← congrFun hy i]
    rw [show ((u - constantPath (means u)) 0).2.1 0 + (constantPath (means u) 0).2.1 0 =
      (u 0).2.1 0 from sub_add_cancel _ _, show ((u - constantPath (means u)) 0).2.2 0 +
        (constantPath (means u) 0).2.2 0 = (u 0).2.2 0 from sub_add_cancel _ _] at h3
    rw [h3, add_sub_cancel_left]
    rfl

end FurtherTheory.RadialCube
