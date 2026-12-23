/-
The turn of a homotopy of fields round the centre of a bubble.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Joined.SurfaceTurn
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Joined.Windings
import Canon.Lemmas.Sutured.CountedSpinc.Bubble

/-!
# The turn round the centre of a bubble

Where one of the two fields of a homotopy is that of a diagram and the other a bubble about a point
of the surface, the turn of the homotopy has one zero, at the point.  It goes once backwards round
the centre of a bubble of the first field and once forwards round one of the last.

## Main results

* `FurtherNotions.SuturedTransfer.IsFieldTurn.winds_first`,
  `FurtherNotions.SuturedTransfer.IsFieldTurn.winds_last`: the turns.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Topology Metric Sutured Sutured.CountedSpinc PoleDegree

noncomputable section

namespace FurtherNotions.SuturedTransfer

/-- The coordinates of a bubble of height one. -/
theorem bubble_one (a : ℂ) : bubble a 1 = ((Complex.normSq a - 1) / (Complex.normSq a + 1),
    ((2 / (Complex.normSq a + 1) : ℝ) : ℂ) * conj a) := by
  have hn : Complex.normSq a + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg a) one_pos).ne'
  rw [bubble, if_neg one_ne_zero, turn]
  refine Prod.ext ?_ ?_
  · simp [EulerVect.spinorRotation_apply]
    field_simp
  · simp [EulerVect.spinorRotation_apply, Complex.real_smul]
    field_simp

/-- Round the centre of a bubble its coordinate turns once backwards, and it has no other zero. -/
theorem winds_bubble {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {z : S} {r : ℝ}
    (hr : 0 < r) (hrt : closedBall (chartAt ℂ z z) r ⊆ (chartAt ℂ z).target) {g μ : S → ℂ}
    (hμ : ContinuousOn μ ((chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r))
    (h0 : ∀ w ∈ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r, μ w ≠ 0)
    (hg : ∀ w ∈ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r,
      g w = μ w * (bubble (chartAt ℂ z w - chartAt ℂ z z) 1).2) :
    (∀ w ∈ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r, g w = 0 → w = z) ∧
      Winds (fun θ => g ((chartAt ℂ z).symm (chartAt ℂ z z + r * rim θ))) (-1) := by
  have hBs : ∀ w ∈ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r,
      w ∈ (chartAt ℂ z).source := by
    rintro _ ⟨u, hu, rfl⟩
    exact (chartAt ℂ z).map_target (hrt hu)
  have hn : ∀ a : ℂ, 0 < Complex.normSq a + 1 := fun a =>
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg a) one_pos
  simp only [bubble_one, ← mul_assoc] at hg
  have h0' := fun w hw => mul_ne_zero (h0 w hw) (Complex.ofReal_ne_zero.2
    (div_pos two_pos (hn (chartAt ℂ z w - chartAt ℂ z z))).ne')
  refine ⟨fun w hw e => ?_, winds_chart_conj hr hrt (hμ.mul
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.div
      ((Complex.continuous_normSq.comp_continuousOn (((chartAt ℂ z).continuousOn.mono hBs).sub
        continuousOn_const)).add continuousOn_const) fun w _ => (hn _).ne'))) h0' hg⟩
  rw [hg w hw] at e
  exact (chartAt ℂ z).injOn (hBs w hw) (mem_chart_source ℂ z)
    (sub_eq_zero.1 ((map_eq_zero _).1 ((mul_eq_zero.1 e).resolve_left (h0' w hw))))

/-- A bubble of height one is no multiple of the pole, or opposite to it. -/
theorem bubble_one_fst_neg {a : ℂ} (h : (bubble a 1).2 = 0) : (bubble a 1).1 < 0 := by
  have hn : 0 < Complex.normSq a + 1 := add_pos_of_nonneg_of_pos (Complex.normSq_nonneg a) one_pos
  rw [bubble_one] at h ⊢
  have ha := (map_eq_zero _).1 ((mul_eq_zero.1 h).resolve_left
    (Complex.ofReal_ne_zero.2 (div_pos two_pos hn).ne'))
  rw [ha]
  norm_num

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {v : ∀ q : M, TangentSpace (𝓡∂ 3) q}
  {Θ : ℝ → M → M} {s : ℝ} {W : Set D.Surface} {ξ : D.Surface → ℂ}
  {F : ℝ → ∀ q : M, TangentSpace (𝓡∂ 3) q} {K : Set (ℝ × D.Surface)} {τ : ℝ × D.Surface → ℂ}

variable (hτ : IsFieldTurn D Θ F K τ) (h : IsDiagramFlow D v Θ s)
  (hξ : ContinuousOn (fun p => (⟨p, ξ p⟩ : TangentBundle 𝓘(ℝ, ℂ) D.Surface)) W)
  (hξ0 : ∀ p ∈ W, ξ p ≠ 0) {z : D.Surface} {r : ℝ} (hr : 0 < r)
  (hrt : closedBall (chartAt ℂ z z) r ⊆ (chartAt ℂ z).target)
  (hW : ∀ w ∈ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r, w ∈ W ∧ ((0 : ℝ), w) ∈ K)
include hτ h hξ hξ0 hr hrt hW

/-- **The turn round a bubble of the first field** has one zero, with one turn backwards. -/
theorem IsFieldTurn.winds_first
    (hF : ∀ w ∈ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r,
      F 0 (flowMap D Θ (0, w)) = readout D Θ ξ (0, w) (bubble (chartAt ℂ z w - chartAt ℂ z z) 1) ∧
      F 1 (flowMap D Θ (0, w)) = readout D Θ ξ (0, w) (1, 0)) :
    (∀ w ∈ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r, τ (0, w) = 0 → w = z) ∧
      Winds (fun θ => τ (0, (chartAt ℂ z).symm (chartAt ℂ z z + r * rim θ))) (-1) := by
  obtain ⟨μ, hμ, hμ0, e⟩ := hτ.exists_mul_snd h hξ (fun w hw => (hW w hw).1)
    (fun w hw => hξ0 w (hW w hw).1) (fun w hw => (hW w hw).2)
    (a := fun w => bubble (chartAt ℂ z w - chartAt ℂ z z) 1) (fun w _ => bubble_one_fst_neg)
    (fun w hw => (hF w hw).1) fun w hw => (hF w hw).2
  exact winds_bubble (g := fun w => τ (0, w)) hr hrt hμ hμ0 e

/-- **The turn round a bubble of the last field** has one zero, with one turn forwards. -/
theorem IsFieldTurn.winds_last
    (hF : ∀ w ∈ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r,
      F 0 (flowMap D Θ (0, w)) = readout D Θ ξ (0, w) (1, 0) ∧
      F 1 (flowMap D Θ (0, w)) = readout D Θ ξ (0, w) (bubble (chartAt ℂ z w - chartAt ℂ z z) 1)) :
    (∀ w ∈ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r, τ (0, w) = 0 → w = z) ∧
      Winds (fun θ => τ (0, (chartAt ℂ z).symm (chartAt ℂ z z + r * rim θ))) 1 := by
  obtain ⟨μ, hμ, hμ0, e⟩ := hτ.exists_mul_conj_snd h hξ (fun w hw => (hW w hw).1)
    (fun w hw => hξ0 w (hW w hw).1) (fun w hw => (hW w hw).2)
    (a := fun w => bubble (chartAt ℂ z w - chartAt ℂ z z) 1) (fun w _ => bubble_one_fst_neg)
    (fun w hw => (hF w hw).1) fun w hw => (hF w hw).2
  obtain ⟨h1, h2⟩ := winds_bubble (g := fun w => conj (τ (0, w))) hr hrt
    (Complex.continuous_conj.comp_continuousOn hμ) (fun w hw => (map_ne_zero _).2 (hμ0 w hw))
    fun w hw => by simp only [e w hw, map_mul, Complex.conj_conj, comp_apply]
  exact ⟨fun w hw h0 => h1 w hw ((map_eq_zero _).2 h0), by simpa using h2.conj⟩

end FurtherNotions.SuturedTransfer

end
