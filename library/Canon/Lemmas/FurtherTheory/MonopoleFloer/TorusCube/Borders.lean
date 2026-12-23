/-
Borders of the linearised equation along paths of constant data on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Frames
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.MeanZero

/-!
# Borders for the reducible trajectories

Along a path of constant data in the boundary of the blow-up, a border that is made from constants
frames the linearised equation if it frames that of the constants.

## Main definition

* `TorusCube.cubeBorder`: the borders.

## Main result

* `TorusCube.IsMovingFrame.isFraming`: when they frame the linearised equation.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open SingularInstanton (Border)
open FurtherProofs.MonopoleKnot (slowPaths IsSmoothFunctionFamily IsConverging)

noncomputable section

namespace FurtherTheory.TorusCube

/-- The border with an unknown multiple of `-χ j p` for each `j` and, for each `i`, the equation
that the variation has a given product with `w i` at the origin at time zero. -/
def cubeBorder {N K : ℕ} (χ : Fin N → ℝ → ℝ) (p : ℝ → ℍ[ℝ]) (w : Fin K → (Fin 3 → ℝ) × ℍ[ℝ]) :
    Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3)) :=
  ⟨N, K, fun j t => (0, (0, fun _ => -χ j t • p t)),
    fun u i => (w i).1 ⬝ᵥ (u 0).2.1 0 + ⟪(w i).2, (u 0).2.2 0⟫, 0⟩

/-- The border with one unknown is completed by the outward normal. -/
theorem isCompleted_cubeBorder {K : ℕ} {χ : ℝ → ℝ} (h : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (h0 : ∀ t, 0 ≤ χ t) (h1 : χ ≠ 0) (m : ℝ → Fin 3 → ℝ) (p : ℝ → ℍ[ℝ])
    (w : Fin K → (Fin 3 → ℝ) × ℍ[ℝ]) : (cubeBorder ![χ] p w).m = 1 ∧ ∀ j,
      IsObstructingVector (fun t => cubePoint (m t) 0 (p t)) ((cubeBorder ![χ] p w).ψ j) :=
  ⟨rfl, fun (j : Fin 1) => by
    rw [Subsingleton.elim j 0]
    exact ⟨χ, h, hc, h0, h1, rfl⟩⟩

/-- The means of a sum. -/
theorem means_add {u v : ExtendedPath (FlatTorus 3)} (hu : u ∈ slowPaths (FlatTorus 3) 0)
    (hv : v ∈ slowPaths (FlatTorus 3) 0) : means (u + v) = means u + means v := by
  have i1 {w : ExtendedPath (FlatTorus 3)} (hw : w ∈ slowPaths (FlatTorus 3) 0) (t : ℝ) :
      Integrable (w t).1 (haar 3) ∧ Integrable (w t).2.1 (haar 3) ∧ Integrable (w t).2.2 (haar 3) :=
    have f1 : IsSmoothFunctionFamily fun t => (w t).1 := hw.1
    have f2 : IsSmoothFunctionFamily fun t => (w t).2.1 := hw.2.1.1
    have f3 : IsSmoothFunctionFamily fun t => (w t).2.2 := hw.2.1.2
    ⟨integrable_of_continuous_torus (f1.contMDiff t).continuous,
      integrable_of_continuous_torus (f2.contMDiff t).continuous,
      integrable_of_continuous_torus (f3.contMDiff t).continuous⟩
  exact funext fun t => Prod.ext (integral_add (i1 hu t).1 (i1 hv t).1)
    (Prod.ext (integral_add (i1 hu t).2.1 (i1 hv t).2.1)
      (integral_add (i1 hu t).2.2 (i1 hv t).2.2))

variable {ν : Fin 3 → ℝ} {β : ℝ} {m : ℝ → Fin 3 → ℝ} {p : EReal → ℍ[ℝ]} (hc : IsConverging p)
include hc

/-- **A border frames the linearised equation** if it frames that of the constants. -/
theorem isFraming_cubeBorder (hp : ∀ t : ℝ, ‖p t‖ = 1) {N K : ℕ} {χ : Fin N → ℝ → ℝ}
    (sp : ContDiff ℝ ∞ fun t : ℝ => p t) (hχ : ∀ j, IsSlow (χ j)) {w : Fin K → (Fin 3 → ℝ) × ℍ[ℝ]}
    (h : ∀ f, IsSlow f → ∀ y : Fin K → ℝ, ∃! x : (ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) × (Fin N → ℝ),
      IsSlow x.1 ∧ (∀ t, deriv x.1 t + constantHessian ν β (m t) (p t) (x.1 t) =
        f t + (∑ j, x.2 j * χ j t) • (0, 0, p t)) ∧
        ∀ i, (w i).1 ⬝ᵥ (x.1 0).2.1 + ⟪(w i).2, (x.1 0).2.2⟫ = y i) :
    (cubeBorder χ (fun t => p t) w).IsFraming (cubeOperator ν β m fun t => p t)
      (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)) := by
  have hψ (j : Fin N) : (cubeBorder χ (fun t => p t) w).ψ j =
      constantPath fun t => -χ j t • (0, 0, p t) := by
    refine funext fun t => Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => ?_) rfl)
    · exact (smul_zero _).symm
    · exact (smul_zero _).symm
  have sψ (j : Fin N) : (cubeBorder χ (fun t => p t) w).ψ j ∈ slowPaths (FlatTorus 3) 0 := by
    rw [hψ]
    refine constantPath_mem ((hχ j).of_le ((hχ j).contDiff.neg.smul
      (contDiff_const.prodMk (contDiff_const.prodMk sp))) 1 fun t => ?_)
    simp [norm_smul, Prod.norm_def, hp]
  refine ⟨sψ, fun i => ?_, fun u _ v _ => funext fun i => ?_, fun c u _ => funext fun i => ?_,
    fun f hf y => ?_⟩
  · exact ⟨(0, 0), 0, (w i).1, (w i).2, funext fun u => by simp [cubeBorder, Border.Q, dotProduct]⟩
  · show (w i).1 ⬝ᵥ ((u 0).2.1 0 + (v 0).2.1 0) + ⟪(w i).2, (u 0).2.2 0 + (v 0).2.2 0⟫ =
      (w i).1 ⬝ᵥ (u 0).2.1 0 + ⟪(w i).2, (u 0).2.2 0⟫ +
        ((w i).1 ⬝ᵥ (v 0).2.1 0 + ⟪(w i).2, (v 0).2.2 0⟫)
    rw [dotProduct_add, inner_add_right]
    ring
  · show (w i).1 ⬝ᵥ (c • (u 0).2.1 0) + ⟪(w i).2, c • (u 0).2.2 0⟫ =
      c * ((w i).1 ⬝ᵥ (u 0).2.1 0 + ⟪(w i).2, (u 0).2.2 0⟫)
    rw [dotProduct_smul, real_inner_smul_right, smul_eq_mul]
    ring
  have hS (k : Fin N → ℝ) : ∑ j, k j • (cubeBorder χ (fun t => p t) w).ψ j =
      -constantPath fun t => (∑ j, k j * χ j t) • (0, 0, p t) := by
    simp only [hψ, ← map_smul, ← map_sum, ← map_neg]
    refine congrArg constantPath (funext fun t => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, neg_smul, smul_neg,
      Finset.sum_neg_distrib, Finset.sum_smul, mul_smul]
  have hf' := constantPath_mem (isSlow_means hf)
  have hm := means_add (Submodule.sub_mem _ hf hf') hf'
  rw [sub_add_cancel, means_constantPath, right_eq_add] at hm
  obtain ⟨⟨u₀, hu₀⟩, ⟨m₀, e₀⟩, h₀⟩ := existsUnique_cubeOperator_eq (ν := ν) (β := β) (m := m)
    (f := ⟨_, Submodule.sub_mem _ hf hf'⟩) hc hp hm
  change cubeOperator ν β m (fun t => p t) u₀ = f - constantPath (means f) at e₀
  obtain ⟨⟨x, k⟩, ⟨hx, ex, ix⟩, hxk⟩ :=
    h _ (isSlow_means hf) (y - (cubeBorder χ (fun t => p t) w).Q u₀)
  refine ⟨(u₀ + constantPath x, k), ⟨Submodule.add_mem _ hu₀ (constantPath_mem hx),
    Prod.ext ?_ (funext fun i => ?_)⟩, ?_⟩
  · show cubeOperator ν β m (fun t => p t) (u₀ + constantPath x) +
      ∑ j, k j • (cubeBorder χ (fun t => p t) w).ψ j = f
    rw [cubeOperator_add_constantPath hp hu₀ hx.contDiff, e₀, hS, funext ex]
    exact (congrArg (_ + · + _) (map_add constantPath (means f) _)).trans (by abel)
  · show (w i).1 ⬝ᵥ ((u₀ 0).2.1 0 + (x 0).2.1) + ⟪(w i).2, (u₀ 0).2.2 0 + (x 0).2.2⟫ +
      Matrix.mulVec 0 k i = y i
    have h1 := ix i
    change _ = y i - ((w i).1 ⬝ᵥ (u₀ 0).2.1 0 + ⟪(w i).2, (u₀ 0).2.2 0⟫) at h1
    rw [dotProduct_add, inner_add_right, Matrix.zero_mulVec, Pi.zero_apply]
    linarith
  rintro ⟨u, (l : Fin N → ℝ)⟩ ⟨(hu : u ∈ slowPaths (FlatTorus 3) 0), hul⟩
  have hc := constantPath_mem (isSlow_means hu)
  have hu' := Submodule.sub_mem _ hu hc
  have hl : (constantPath fun t => (∑ j, l j * χ j t) • (0, 0, p t)) ∈
      slowPaths (FlatTorus 3) 0 := by
    rw [← Submodule.neg_mem_iff, ← hS]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (sψ j)
  have hD : cubeOperator ν β m (fun t => p t) u =
      f + constantPath fun t => (∑ j, l j * χ j t) • (0, 0, p t) := by
    have h1 : cubeOperator ν β m (fun t => p t) u +
        ∑ j, l j • (cubeBorder χ (fun t => p t) w).ψ j = f :=
      congrArg Prod.fst hul
    rw [← h1, hS, neg_add_cancel_right]
  have e1 (t : ℝ) : deriv (means u) t + constantHessian ν β (m t) (p t) (means u t) =
      means f t + (∑ j, l j * χ j t) • (0, 0, p t) := by
    rw [← means_cubeOperator hp hu, hD, means_add hf hl, means_constantPath, Pi.add_apply]
  have h1 : u - constantPath (means u) = u₀ := by
    refine congrArg Subtype.val (h₀ ⟨_, hu'⟩ ⟨?_, ?_⟩)
    · have h2 := means_add hu' hc
      rwa [sub_add_cancel, means_constantPath, right_eq_add] at h2
    · have h2 := cubeOperator_add_constantPath (ν := ν) (β := β) (m := m) hp hu'
        (isSlow_means hu).contDiff
      rw [sub_add_cancel, hD, funext e1] at h2
      have h3 := h2.trans (congrArg (_ + ·) (map_add constantPath (means f) _))
      rw [← add_assoc, add_left_inj] at h3
      exact eq_sub_of_add_eq h3.symm
  have h2 := hxk (means u, l) ⟨isSlow_means hu, e1, fun i => ?_⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact Prod.ext (by rw [← h1, sub_add_cancel]) rfl
  · have h2 : (w i).1 ⬝ᵥ (u 0).2.1 0 + ⟪(w i).2, (u 0).2.2 0⟫ + Matrix.mulVec 0 l i = y i :=
      congrFun (congrArg Prod.snd hul) i
    show _ = y i - ((w i).1 ⬝ᵥ (u₀ 0).2.1 0 + ⟪(w i).2, (u₀ 0).2.2 0⟫)
    rw [← h2, ← h1, Matrix.zero_mulVec, Pi.zero_apply]
    show _ = _ - ((w i).1 ⬝ᵥ ((u 0).2.1 0 - (means u 0).2.1) +
      ⟪(w i).2, (u 0).2.2 0 - (means u 0).2.2⟫)
    rw [dotProduct_sub, inner_sub_right]
    ring

/-- **The borders along a path in a moving frame** have one equation for each scalar equation whose
coefficient grows from negative to positive, and one unknown if that of the normal falls. -/
theorem IsMovingFrame.isFraming {n : ℝ → ℍ[ℝ]} {l μ : ℝ → ℝ}
    (F : IsMovingFrame (fun t => p t) n l μ) {N K : ℕ} {χ : Fin N → ℝ → ℝ}
    {E₁ : Fin 3 → Prop} {E₂ E₃ : Prop}
    (h1 : ∀ k, IsSolved (fun t => 4 * m t k) ![] (E₁ k))
    (h2 : IsSolved (fun t => -2 * l t) ![] E₂)
    (h3 : IsSolved (fun t => l t + ν ⬝ᵥ m t + β) χ E₃) (hχ : ∀ j, IsSlow (χ j))
    {w : Fin K → (Fin 3 → ℝ) × ℍ[ℝ]}
    (hw : ∀ y : Fin K → ℝ, ∃ b : (Fin 3 → ℝ) × ℍ[ℝ], ∀ a : (Fin 3 → ℝ) × ℍ[ℝ],
      ((∀ k, E₁ k → a.1 k = b.1 k) ∧
        (E₂ → ⟪n 0, a.2⟫ = ⟪n 0, b.2⟫ ∧ ⟪n 0 * unitI, a.2⟫ = ⟪n 0 * unitI, b.2⟫) ∧
          (E₃ → ⟪p 0, a.2⟫ = ⟪p 0, b.2⟫)) ↔ ∀ i, (w i).1 ⬝ᵥ a.1 + ⟪(w i).2, a.2⟫ = y i) :
    (cubeBorder χ (fun t => p t) w).IsFraming (cubeOperator ν β m fun t => p t)
      (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)) := by
  refine isFraming_cubeBorder hc (fun t => (F.norm_eq_one t).1) F.contDiff.1 hχ fun f hf y => ?_
  obtain ⟨b, hb⟩ := hw y
  refine (existsUnique_congr fun x => and_congr_right fun _ => and_congr_right fun _ => ?_).1
    (F.existsUnique h1 h2 h3 hf (0, b))
  exact hb (x.1 0).2

end FurtherTheory.TorusCube
