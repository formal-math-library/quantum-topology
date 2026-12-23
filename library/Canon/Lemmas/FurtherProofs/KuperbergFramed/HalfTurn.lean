/-
The half turn of a frame field about its first vector.
-/
import Canon.Lemmas.Kuperberg.FrameTwist
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# The half turn of a frame field

The half turn of three-space about the first axis exchanges the two half spaces. A frame field
`(b₁, b₂, b₃)` turned by it is `(b₁, -b₂, -b₃)`. If the two sides of a surface are exchanged and the
frame is turned in this way, the rotation of a circle changes its sign and the twist stays.

## Main definitions

* `FurtherProofs.KuperbergFramed.halfTurn`: the half turn about the first axis.
* `FurtherProofs.KuperbergFramed.turnFrame`: the frame field `(b₁, -b₂, -b₃)`.
-/

open Kuperberg Set Filter
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The half turn of three-space about the first axis. -/
def halfTurn : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (planeTurn (1 / 2)).isometryOfInner fun v w => by
    have h := inner_planeTurn_symm (1 / 2) (planeTurn (1 / 2) v) (planeTurn (1 / 2) w)
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h
    exact h.symm

/-- The half turn in coordinates. -/
theorem halfTurn_apply (v : EuclideanSpace ℝ (Fin 3)) : halfTurn v = !₂[v 0, -v 1, -v 2] := by
  refine (planeTurn_apply (1 / 2) v).trans ?_
  rw [show 2 * π * (1 / 2) = π by ring, Real.cos_pi, Real.sin_pi]
  simp

@[simp] theorem halfTurn_apply_zero (v : EuclideanSpace ℝ (Fin 3)) : halfTurn v 0 = v 0 := by
  rw [halfTurn_apply]
  rfl

@[simp] theorem halfTurn_apply_one (v : EuclideanSpace ℝ (Fin 3)) : halfTurn v 1 = -v 1 := by
  rw [halfTurn_apply]
  rfl

@[simp] theorem halfTurn_apply_two (v : EuclideanSpace ℝ (Fin 3)) : halfTurn v 2 = -v 2 := by
  rw [halfTurn_apply]
  rfl

@[simp] theorem halfTurn_halfTurn (v : EuclideanSpace ℝ (Fin 3)) : halfTurn (halfTurn v) = v := by
  ext i
  fin_cases i <;> simp

/-- The half turn keeps the first axis. -/
theorem halfTurn_single_zero (r : ℝ) :
    halfTurn (EuclideanSpace.single 0 r) = EuclideanSpace.single 0 r := by
  ext i
  fin_cases i <;> simp

/-- The half turn reverses the second axis. -/
theorem halfTurn_single_one (r : ℝ) :
    halfTurn (EuclideanSpace.single 1 r) = -EuclideanSpace.single 1 r := by
  ext i
  fin_cases i <;> simp

/-- The half turn reverses the third axis. -/
theorem halfTurn_single_two (r : ℝ) :
    halfTurn (EuclideanSpace.single 2 r) = -EuclideanSpace.single 2 r := by
  ext i
  fin_cases i <;> simp

/-- The half turn is its own inverse. -/
theorem halfTurn_symm : halfTurn.symm = halfTurn :=
  LinearIsometryEquiv.ext fun v => halfTurn.symm_apply_eq.2 (halfTurn_halfTurn v).symm

/-- The half turn is smooth. -/
theorem contMDiff_halfTurn : ContMDiff (𝓡 3) (𝓡 3) ∞ halfTurn :=
  contMDiff_iff_contDiff.2 halfTurn.contDiff

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M]

/-- The differential of a chart turned by the half turn. -/
theorem mfderiv_comp_halfTurn (χ : EuclideanSpace ℝ (Fin 3) → M) (v w : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) I (χ ∘ halfTurn) v w = mfderiv (𝓡 3) I χ (halfTurn v) (halfTurn w) := by
  have hd : ∀ v, MDifferentiableAt (𝓡 3) (𝓡 3) halfTurn v := fun v =>
    contMDiff_halfTurn.mdifferentiableAt (by simp)
  by_cases hχ : MDifferentiableAt (𝓡 3) I χ (halfTurn v)
  · rw [mfderiv_comp v hχ (hd v), mfderiv_eq_fderiv]
    exact congrArg _ (congrArg (· w) halfTurn.toContinuousLinearEquiv.fderiv)
  · have h : ¬ MDifferentiableAt (𝓡 3) I (χ ∘ halfTurn) v := fun h => hχ <| by
      have := MDifferentiableAt.comp (halfTurn v) ((halfTurn_halfTurn v).symm ▸ h) (hd (halfTurn v))
      simpa [Function.comp_def] using this
    rw [mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt hχ]
    rfl

variable (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)

/-- The frame field `(b₁, -b₂, -b₃)`. -/
def turnFrame (p : M) : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p :=
  twistFrame F (fun _ => 1 / 2) p

/-- The turned frame applied to a vector. -/
theorem turnFrame_apply (p : M) (v : EuclideanSpace ℝ (Fin 3)) :
    turnFrame F p v = F p (halfTurn v) :=
  rfl

/-- The components of a tangent vector in the turned frame. -/
theorem turnFrame_symm_apply (p : M) (w : TangentSpace I p) :
    (turnFrame F p).symm w = halfTurn ((F p).symm w) := by
  rw [LinearEquiv.symm_apply_eq, turnFrame_apply, halfTurn_halfTurn, LinearEquiv.apply_symm_apply]

/-- Two half turns give the frame back. -/
theorem turnFrame_turnFrame : turnFrame (turnFrame F) = F :=
  funext fun p => LinearEquiv.ext fun v => by
    rw [turnFrame_apply, turnFrame_apply, halfTurn_halfTurn]

/-- The velocity of a circle in the turned frame. -/
theorem frameVelocity_turnFrame (c : Circle → M) (τ : ℝ) :
    frameVelocity (turnFrame F) c τ = halfTurn (frameVelocity F c τ) :=
  turnFrame_symm_apply F _ _

/-- The normal of a surface in the turned frame, when the two sides change places. -/
theorem frameGradient_turnFrame (h : M → ℝ) (p : M) :
    frameGradient (turnFrame F) (fun q => -h q) p =
      ![-frameGradient F h p 0, frameGradient F h p 1, frameGradient F h p 2] := by
  obtain ⟨h0, h1, h2⟩ := frameGradient_twistFrame F (fun _ => 1 / 2) h p
  rw [show 2 * π * (1 / 2) = π by ring, Real.cos_pi, Real.sin_pi] at h1 h2
  funext i
  rw [frameGradient_neg]
  fin_cases i
  · exact congrArg Neg.neg h0
  · exact (congrArg Neg.neg h1).trans (by simp)
  · exact (congrArg Neg.neg h2).trans (by simp)

/-- The combing has the same zeros. -/
theorem isCombingZero_turnFrame (h : M → ℝ) (p : M) :
    IsCombingZero (turnFrame F) (fun q => -h q) p ↔ IsCombingZero F h p := by
  rw [IsCombingZero, frameGradient_turnFrame]
  rfl

variable {F} {h : M → ℝ}

/-- Rotation and twist along a circle after the exchange of the two sides. -/
theorem isCircleRotation_turnFrame {c : Circle → M} {σ θ ψ₀ : ℝ} {ϑ ψ : ℝ → ℝ}
    (hc : IsCircleRotation F h c σ ϑ ψ θ ψ₀) :
    IsCircleRotation (turnFrame F) (fun q => -h q) c (-σ) (fun s => -ϑ s) ψ (-θ) ψ₀ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hc
  refine ⟨h1, h2.neg, h3, fun τ hτ => ?_, by simpa using h5.neg, h6.neg, h7, by simpa using h8,
    h9, ?_, ?_, ?_⟩
  · obtain ⟨h13, h14⟩ := h4 τ hτ
    simp only [frameGradient_turnFrame, frameVelocity_turnFrame, Fin.sum_univ_three] at h13 h14 ⊢
    refine ⟨?_, h14⟩
    convert h13.neg_right using 1
    · simp
    · simp
      ring
  all_goals rw [frameGradient_turnFrame]
  exacts [h10, h11, by simpa using h12]

/-- The differential of a turned chart, read in the turned frame. -/
theorem turnFrame_symm_mfderiv (χ : EuclideanSpace ℝ (Fin 3) → M)
    {v v' : EuclideanSpace ℝ (Fin 3)} (hv : halfTurn v = v') (w : EuclideanSpace ℝ (Fin 3)) :
    (turnFrame F ((χ ∘ halfTurn) v)).symm (mfderiv (𝓡 3) I (χ ∘ halfTurn) v w) =
      halfTurn ((F (χ v')).symm (mfderiv (𝓡 3) I χ v' (halfTurn w))) := by
  subst hv
  rw [turnFrame_symm_apply, mfderiv_comp_halfTurn]
  rfl

/-- The first components of the two tangent vectors of a turned chart of the surface. -/
theorem turnFrame_symm_mfderiv_single (χ : EuclideanSpace ℝ (Fin 3) → M)
    {v v' : EuclideanSpace ℝ (Fin 3)} (hv : halfTurn v = v') :
    (turnFrame F ((χ ∘ halfTurn) v)).symm
        (mfderiv (𝓡 3) I (χ ∘ halfTurn) v (EuclideanSpace.single 0 (1 : ℝ))) 0 =
      (F (χ v')).symm (mfderiv (𝓡 3) I χ v' (EuclideanSpace.single 0 (1 : ℝ))) 0 ∧
    (turnFrame F ((χ ∘ halfTurn) v)).symm
        (mfderiv (𝓡 3) I (χ ∘ halfTurn) v (EuclideanSpace.single 1 (1 : ℝ))) 0 =
      -(F (χ v')).symm (mfderiv (𝓡 3) I χ v' (EuclideanSpace.single 1 (1 : ℝ))) 0 := by
  rw [turnFrame_symm_mfderiv χ hv, turnFrame_symm_mfderiv χ hv, halfTurn_apply_zero,
    halfTurn_apply_zero, halfTurn_single_zero, halfTurn_single_one]
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (F (χ v')).symm.toLinearMap ∘ₗ (mfderiv (𝓡 3) I χ v').toLinearMap
  exact ⟨rfl, congrArg (· 0) (L.map_neg _)⟩

/-- The half turn keeps the unit disc. -/
theorem halfTurn_mem_unitDisc {v : EuclideanSpace ℝ (Fin 3)} :
    halfTurn v ∈ unitDisc ↔ v ∈ unitDisc := by
  change halfTurn v 2 = 0 ∧ ‖halfTurn v‖ ≤ 1 ↔ v 2 = 0 ∧ ‖v‖ ≤ 1
  rw [halfTurn_apply_two, neg_eq_zero, halfTurn.norm_map]

variable {χ : EuclideanSpace ℝ (Fin 3) → M}

/-- On the unit circle the half turn is complex conjugation. -/
theorem halfTurn_circle (s : ℝ) :
    halfTurn !₂[Real.cos s, Real.sin s, 0] = !₂[Real.cos (-s), Real.sin (-s), 0] := by
  simp [halfTurn_apply]

/-- The index of a zero of the combing, for the other side. -/
theorem hasCombingIndex_turnFrame {w : ℤ} (hχ : HasCombingIndex F χ w) :
    HasCombingIndex (turnFrame F) (χ ∘ halfTurn) w := by
  obtain ⟨a, ha, hw, hang⟩ := hχ
  refine ⟨fun s => -a (-s), by fun_prop, fun s => ?_, fun s => ?_⟩
  · have := hw (-(s + 2 * π))
    rw [show -(s + 2 * π) + 2 * π = -s by ring] at this
    simp only [this]
    ring
  · obtain ⟨h1, h2⟩ := turnFrame_symm_mfderiv_single (F := F) χ (halfTurn_circle s)
    rw [h1, h2]
    exact (hang (-s)).neg_right

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The half turn preserves orientations. -/
theorem preserves_comp_halfTurn (hχ : ContMDiff (𝓡 3) I ∞ χ)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o χ) :
    (Manifold.Orientation.euclidean 3).Preserves o (χ ∘ halfTurn) := fun v =>
  Manifold.Orientation.PreservesAt.comp (ho _)
    (Manifold.Orientation.euclidean_preserves_of_det_pos halfTurn.toContinuousLinearEquiv
      (one_pos.trans_eq (det_planeTurn (1 / 2)).symm) v)
    (hχ.mdifferentiableAt (by simp)) (contMDiff_halfTurn.mdifferentiableAt (by simp))

/-- A chart of the surface for the other side. -/
theorem isSurfaceChart_comp_halfTurn (hχ : IsSurfaceChart o h χ) :
    IsSurfaceChart o (fun q => -h q) (χ ∘ halfTurn) := by
  obtain ⟨h1, h2, h3, h4⟩ := hχ
  refine ⟨h1.comp contMDiff_halfTurn, h2.comp halfTurn.injective, preserves_comp_halfTurn h1 h3,
    fun v => ?_⟩
  rw [Left.sign_neg, Function.comp_apply, h4, halfTurn_apply_two, Left.sign_neg, neg_neg]

/-- A chart around a zero of the combing for the other side. -/
theorem isZeroChart_turnFrame {w : ℤ} (hχ : IsZeroChart o F h χ w) :
    IsZeroChart o (turnFrame F) (fun q => -h q) (χ ∘ halfTurn) w :=
  ⟨isSurfaceChart_comp_halfTurn hχ.1, fun _ hv hz => halfTurn.map_eq_zero_iff.1 <|
    hχ.2.1 _ (halfTurn_mem_unitDisc.2 hv) ((isCombingZero_turnFrame F h _).1 hz),
    hasCombingIndex_turnFrame hχ.2.2⟩

/-- A lower circle is an upper circle for the other side. -/
theorem isUpperCircle_turnFrame {c : Circle → M} {θ ψ₀ : ℝ} {ϑ ψ : ℝ → ℝ}
    (hc : IsLowerCircle o F h c θ ϑ ψ ψ₀) :
    IsUpperCircle o (turnFrame F) (fun q => -h q) c (-θ) (fun s => -ϑ s) ψ ψ₀ := by
  obtain ⟨h1, ⟨m, hm⟩, χ, hχ, h2⟩ := hc
  refine ⟨neg_neg (1 : ℝ) ▸ isCircleRotation_turnFrame h1, ⟨-m - 1, ?_⟩, χ ∘ halfTurn,
    isZeroChart_turnFrame hχ, ?_⟩
  · rw [hm]
    push_cast
    ring
  · rw [Function.comp_apply, map_zero, h2]

/-- An upper circle is a lower circle for the other side. -/
theorem isLowerCircle_turnFrame {c : Circle → M} {θ ψ₀ : ℝ} {ϑ ψ : ℝ → ℝ}
    (hc : IsUpperCircle o F h c θ ϑ ψ ψ₀) :
    IsLowerCircle o (turnFrame F) (fun q => -h q) c (-θ) (fun s => -ϑ s) ψ ψ₀ := by
  obtain ⟨h1, ⟨m, hm⟩, χ, hχ, h2⟩ := hc
  refine ⟨isCircleRotation_turnFrame h1, ⟨-m - 1, ?_⟩, χ ∘ halfTurn, isZeroChart_turnFrame hχ, ?_⟩
  · rw [hm]
    push_cast
    ring
  · rw [Function.comp_apply, map_zero, h2]

end FurtherProofs.KuperbergFramed
