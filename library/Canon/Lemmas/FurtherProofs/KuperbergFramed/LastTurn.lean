/-
Framings turned about their third vector.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.BlockPath
import Canon.Lemmas.FurtherProofs.KuperbergFramed.HalfTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.TriangularFactors

/-!
# Framings turned about their third vector

The first two vectors of a framing are turned by an angle which depends on the point. On the way no
new zeros may appear at which the first vector is normal to a surface.

## Main definitions

* `lastTurn a`: the turn by the angle `a` about the third axis.

## Main results

* `framingHomotopic_lastTurnFrame`: the turned framing is homotopic to the framing.
* `isSideHomotopic_lastTurnFrame`: the path keeps the form of the framing on one side of a surface.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT Real
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The turn by the angle `a` about the third axis. -/
def lastTurn (a : ℝ) : EndThree := endMatrix.symm !![cos a, -sin a, 0; sin a, cos a, 0; 0, 0, 1]

theorem lastTurn_apply (a : ℝ) (v : VecThree) :
    lastTurn a v = !₂[cos a * v 0 - sin a * v 1, sin a * v 0 + cos a * v 1, v 2] := by
  have h1 : ∀ i j, lastTurn a (EuclideanSpace.single j 1) i =
      !![cos a, -sin a, 0; sin a, cos a, 0; 0, 0, 1] i j :=
    fun i j => by rw [← endMatrix_apply, lastTurn, AlgEquiv.apply_symm_apply]
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  ext i
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, h1]
  fin_cases i <;> simp <;> ring

theorem lastTurn_zero : lastTurn 0 = 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [lastTurn_apply]
  ext i
  fin_cases i <;> simp

theorem lastTurn_add (a b : ℝ) : lastTurn (a + b) = lastTurn a * lastTurn b := by
  refine ContinuousLinearMap.ext fun v => ?_
  change lastTurn (a + b) v = lastTurn a (lastTurn b v)
  rw [lastTurn_apply, lastTurn_apply, lastTurn_apply, cos_add, sin_add]
  ext i
  fin_cases i <;> simp <;> ring

theorem det_lastTurn (a : ℝ) : (lastTurn a).det = 1 := by
  rw [← det_endMatrix, lastTurn, AlgEquiv.apply_symm_apply, Matrix.det_fin_three]
  simp
  linear_combination sin_sq_add_cos_sq a

theorem continuous_lastTurn : Continuous lastTurn := by
  have h1 : Continuous endMatrix.symm := endMatrix.symm.toLinearMap.continuous_of_finiteDimensional
  refine h1.comp (continuous_matrix fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- The half turn about the first axis reverses the direction of the turn. -/
theorem lastTurn_halfTurn (a : ℝ) (v : VecThree) :
    lastTurn a (halfTurn v) = halfTurn (lastTurn (-a) v) := by
  rw [lastTurn_apply, lastTurn_apply, halfTurn_apply, halfTurn_apply, cos_neg, sin_neg]
  ext i
  fin_cases i <;> simp
  ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {σ δ : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ : VecThree → M} {a b : M → ℝ} {p : M}

/-- The framing `F`, turned about its third vector by the angle `a`. -/
def lastTurnFrame (F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (a : M → ℝ) :
    (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  frameMul F fun p => lastTurn (a p)

theorem lastTurnFrame_apply (F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (a : M → ℝ) (p : M)
    (v : VecThree) : lastTurnFrame F a p v = F p (lastTurn (a p) v) :=
  frameMul_apply F _ (bijective_of_det_pos ((det_lastTurn (a p)).symm ▸ one_pos)) v

theorem lastTurnFrame_eq_self (hp : a p = 0) : lastTurnFrame F a p = F p :=
  frameMul_eq_self (by rw [hp, lastTurn_zero])

/-- Two turns, one after the other. -/
theorem lastTurnFrame_lastTurnFrame :
    lastTurnFrame (lastTurnFrame F a) b = lastTurnFrame F fun p => a p + b p := by
  refine funext fun p => LinearEquiv.ext fun v => ?_
  rw [lastTurnFrame_apply, lastTurnFrame_apply, lastTurnFrame_apply, lastTurn_add]
  rfl

/-- The framing turned by a half turn about its first vector. -/
theorem turnFrame_lastTurnFrame :
    turnFrame (lastTurnFrame F a) = lastTurnFrame (turnFrame F) fun p => -a p := by
  refine funext fun p => LinearEquiv.ext fun v => ?_
  rw [turnFrame_apply, lastTurnFrame_apply, lastTurnFrame_apply, turnFrame_apply, lastTurn_halfTurn]

/-- The derivatives along the turned framing. -/
theorem frameGradient_lastTurnFrame :
    frameGradient (lastTurnFrame F a) h p 0 =
        cos (a p) * frameGradient F h p 0 + sin (a p) * frameGradient F h p 1 ∧
      frameGradient (lastTurnFrame F a) h p 1 =
        cos (a p) * frameGradient F h p 1 - sin (a p) * frameGradient F h p 0 ∧
      frameGradient (lastTurnFrame F a) h p 2 = frameGradient F h p 2 := by
  have key : ∀ i, frameGradient (lastTurnFrame F a) h p i =
      ∑ j, lastTurn (a p) (EuclideanSpace.single i 1) j * frameGradient F h p j := fun i => by
    rw [frameGradient, lastTurnFrame_apply, mfderiv_eq_sum_frameGradient F h p,
      LinearEquiv.symm_apply_apply]
  refine ⟨?_, ?_, ?_⟩ <;> rw [key, lastTurn_apply, Fin.sum_univ_three] <;> simp
  ring

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

theorem isFraming_lastTurnFrame (hF : IsFraming o F) (ha : Continuous a) :
    IsFraming o (lastTurnFrame F a) :=
  isFraming_frameMul hF (continuous_lastTurn.comp ha) fun p => (det_lastTurn (a p)).symm ▸ one_pos

/-- The turned framing is homotopic to the framing. -/
theorem framingHomotopic_lastTurnFrame (hF : IsFraming o F) (ha : Continuous a) :
    FramingHomotopic o F (lastTurnFrame F a) := by
  have hk : Continuous fun q : unitInterval × M => lastTurn (q.1 * a q.2) :=
    continuous_lastTurn.comp (by fun_prop)
  refine ⟨fun t => lastTurnFrame F fun p => t * a p, continuous_frameMul_family hF
    (k := fun (t : unitInterval) p => lastTurn (t * a p)) hk
    fun _ _ => (det_lastTurn _).symm ▸ one_pos, fun t => ?_, ?_, ?_⟩
  · exact isFraming_lastTurnFrame hF (continuous_const.mul ha)
  · exact funext fun p => lastTurnFrame_eq_self (zero_mul (a p))
  · exact congrArg (lastTurnFrame F) (funext fun p => one_mul (a p))

/-- **A framing may be turned about its third vector** away from the points at which the first
vector is normal to the surface on the given side, if no other such points appear on the way. -/
theorem isSideHomotopic_lastTurnFrame (hF : IsFraming o F) (hδ : 0 < δ)
    (hp : IsSidePinned h σ γ χ δ F) (hγ : ∀ j, Continuous (γ j)) (ha : Continuous a)
    (ha0 : ∀ᶠ p in 𝓝ˢ (sideZeros γ χ σ), a p = 0)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, h p = 0 → a p ≠ 0 → frameGradient F h p 2 = 0 →
      cos (t * a p) * frameGradient F h p 1 - sin (t * a p) * frameGradient F h p 0 = 0 →
      0 < σ * (cos (t * a p) * frameGradient F h p 0 + sin (t * a p) * frameGradient F h p 1) →
        p ∈ sideZeros γ χ σ) :
    IsSideHomotopic o h σ γ χ F (lastTurnFrame F a) := by
  have key := isSideHomotopic_of_mem hF hδ hp hγ
    (k := fun t p => lastTurn (t * a p)) (by
      exact continuous_lastTurn.comp (by fun_prop)) (fun p => by simp [lastTurn_zero])
    (fun t p => (det_lastTurn _).symm ▸ one_pos)
    (ha0.mono fun p hp t => by simp [hp, lastTurn_zero]) fun t p h0 hz hpos => ?_
  · simpa [lastTurnFrame] using key
  · change IsCombingZero (lastTurnFrame F fun p => t * a p) h p at hz
    change 0 < σ * frameGradient (lastTurnFrame F fun p => t * a p) h p 0 at hpos
    obtain ⟨e0, e1, e2⟩ := frameGradient_lastTurnFrame (F := F) (h := h) (a := fun p => t * a p)
      (p := p)
    rw [IsCombingZero, e1, e2] at hz
    rw [e0] at hpos
    by_cases h1 : a p = 0
    · simp only [h1, mul_zero, cos_zero, sin_zero, one_mul, zero_mul, sub_zero, add_zero] at hz hpos
      exact hp.mem p h0 hz hpos
    · exact hmem t t.2 p h0 h1 hz.2 hz.1 hpos

end FurtherProofs.KuperbergFramed

end
