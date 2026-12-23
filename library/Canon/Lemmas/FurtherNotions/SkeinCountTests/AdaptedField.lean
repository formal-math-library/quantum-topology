/-
The direction of the vector field in adapted coordinates.
-/
import Canon.Lemmas.Manifold.PositiveCoordinates
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.SkeinCount.Adapted.Family
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The direction of the field in adapted coordinates

Adapted coordinates carry the vector field to one of the two directions of the third axis.  The map
`(z₁, z₂, z₃) ↦ (z₂, z₁, -z₃)` exchanges them and keeps the rest of the model, so there are always
adapted coordinates with the field along `∂/∂x₃`.

## Main definitions

* `FurtherNotions.SkeinCountTests.axisFlip`: the map.

## Main results

* `FurtherNotions.SkeinCountTests.isAdaptedChart_axisFlip`: it preserves adapted coordinates.
* `FurtherNotions.SkeinCountTests.exists_isAdaptedChart_pos`: coordinates with the field along
  `∂/∂x₃`.
-/

noncomputable section

open Set Module SkeinsOnBranes
open scoped Manifold ContDiff

namespace FurtherNotions.SkeinCountTests

/-- The symmetry of the model that reverses the third axis. -/
def axisFlip (R : Type*) [NormedField R] [NormedAlgebra ℝ R] : (Fin 3 → R) →L[R] Fin 3 → R :=
  ContinuousLinearMap.pi
    ![ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 0, -ContinuousLinearMap.proj 2]

/-- It has determinant one. -/
theorem det_axisFlip (R : Type*) [NormedField R] [NormedAlgebra ℝ R] :
    LinearMap.det (axisFlip R : (Fin 3 → R) →ₗ[R] Fin 3 → R) = 1 := by
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply, axisFlip]

/-- It preserves the orientation of `ℂ³`. -/
theorem det_fderiv_axisFlip_pos (z : Fin 3 → ℂ) : 0 < (fderiv ℝ (axisFlip ℂ) z).det := by
  have h : fderiv ℝ (axisFlip ℂ) z = (axisFlip ℂ).restrictScalars ℝ :=
    ((axisFlip ℂ).restrictScalars ℝ).hasFDerivAt.fderiv
  rw [h, ContinuousLinearMap.det]
  refine one_pos.trans_eq (Eq.symm ?_)
  refine (LinearMap.det_restrictScalars (R := ℝ) (f := (axisFlip ℂ).toLinearMap)).trans ?_
  rw [det_axisFlip, map_one]

/-- It is a bijection. -/
theorem bijective_axisFlip : Function.Bijective (axisFlip ℂ) :=
  Function.Involutive.bijective fun z => by
    funext k
    fin_cases k <;> simp [axisFlip]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M} {s : ℝ} {U : Set X}
  {Φ : X → Fin 3 → ℂ}

/-- The symmetry reverses the direction of the field. -/
theorem mfderiv_axisFlip_vectorField (h : B.IsAdaptedChart s U Φ) {m : M} (hm : B.map s m ∈ U)
    {r : ℝ} (hd : (show Fin 3 → ℂ from mfderiv IM 𝓘(ℝ, Fin 3 → ℂ) (fun m' => Φ (B.map s m')) m
      (B.vectorField s m)) = Pi.single 2 (r : ℂ)) :
    (show Fin 3 → ℂ from mfderiv IM 𝓘(ℝ, Fin 3 → ℂ) (fun m' => (axisFlip ℂ ∘ Φ) (B.map s m')) m
      (B.vectorField s m)) = Pi.single 2 ((-r : ℝ) : ℂ) := by
  have hΦ : MDifferentiableAt IM 𝓘(ℝ, Fin 3 → ℂ) (fun m => Φ (B.map s m)) m :=
    (h.isPointChart.mdifferentiableAt hm).comp m ((B.contMDiff_map_time s).mdifferentiableAt (by simp))
  have hc := (((axisFlip ℂ).restrictScalars ℝ).hasFDerivAt.hasMFDerivAt.comp m
    hΦ.hasMFDerivAt).mfderiv
  refine (DFunLike.congr_fun hc _).trans ((congrArg (axisFlip ℂ) hd).trans ?_)
  funext k
  fin_cases k <;> simp [axisFlip]

/-- **The two directions of the field are exchanged by a symmetry of the model.** -/
theorem isAdaptedChart_axisFlip (h : B.IsAdaptedChart s U Φ) :
    B.IsAdaptedChart s U (axisFlip ℂ ∘ Φ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.isPointChart
  refine BraneFamily.IsPointChart.isAdaptedChart ⟨h1, (bijOn_univ.2 bijective_axisFlip).comp h2,
    ((axisFlip ℂ).restrictScalars ℝ).contMDiff.comp_contMDiffOn h3, fun x hx => ?_,
    fun x hx => (h5 x hx).trans ?_, fun m hm => ?_, fun w hw => ?_,
    fun x hx hxL h0 h1 => h8 x hx hxL h1 h0⟩ fun m hm => ?_
  · exact Manifold.Orientation.PreservesAt.ofModel_comp _ (h4 x hx) (det_fderiv_axisFlip_pos _)
      ((axisFlip ℂ).restrictScalars ℝ).differentiableAt (h.isPointChart.mdifferentiableAt hx)
  · show _ ↔ ∀ k, (axisFlip ℂ (Φ x) k).im = 0
    simp [Fin.forall_fin_succ, axisFlip, and_left_comm (b := (Φ x 0).im = 0)]
  · obtain ⟨r, hr, hd⟩ := h6 m hm
    exact ⟨-r, neg_ne_zero.2 hr, mfderiv_axisFlip_vectorField h hm hd⟩
  · obtain ⟨h0, h1, h⟩ := h7 w hw
    exact ⟨h1, h0, h⟩
  · have e : (fun m' i => ((axisFlip ℂ ∘ Φ) (B.map s m') i).re) =
        axisFlip ℝ ∘ fun m' i => (Φ (B.map s m') i).re := by
      funext m' k
      fin_cases k <;> simp [axisFlip]
    rw [e]
    refine Manifold.Orientation.PreservesAt.ofModel_comp (F := axisFlip ℝ) _ (h.preservesAt_map hm)
      ?_ (axisFlip ℝ).differentiableAt
      ((h.contMDiffAt_lagrangianCoord hm).mdifferentiableAt (by simp))
    rw [(axisFlip ℝ).fderiv, ContinuousLinearMap.det, det_axisFlip]
    exact one_pos

/-- **There are adapted coordinates with the field along the positive third axis.** -/
theorem exists_isAdaptedChart_pos [BoundarylessManifold IM M] (h : B.IsAdaptedChart s U Φ) :
    ∃ Ψ, B.IsAdaptedChart s U Ψ ∧ ∀ m, B.map s m ∈ U → ∃ r : ℝ, 0 < r ∧
      (show Fin 3 → ℂ from mfderiv IM 𝓘(ℝ, Fin 3 → ℂ) (fun m' => Ψ (B.map s m')) m
        (B.vectorField s m)) = Pi.single 2 (r : ℂ) := by
  obtain hM | hM := isEmpty_or_nonempty M
  · exact ⟨Φ, h, fun m => isEmptyElim m⟩
  have hW : IsOpen (B.map s ⁻¹' U) := h.1.preimage (B.contMDiff_map_time s).continuous
  have hcW : IsPreconnected (B.map s ⁻¹' U) := by
    have h1 := (isPreconnected_univ (α := Fin 3 → ℝ)).image (B.lagrangianCoordInv s U Φ)
      h.contMDiff_lagrangianCoordInv.continuous.continuousOn
    convert h1
    exact Subset.antisymm (fun m hm => ⟨_, mem_univ _, h.lagrangianCoordInv_apply hm⟩)
      (image_subset_iff.2 fun v _ => (h.lagrangianCoordInv_spec v).1)
  choose! ρ hρ0 hρ using h.2.2.2.2.2.1
  have hρc : ContinuousOn ρ (B.map s ⁻¹' U) := by
    have h1 := Manifold.continuousOn_mfderiv_snd (I := IM) hW
      (f := fun m => Φ (B.map s m)) fun m hm => (((h.isPointChart.contMDiffAt hm).comp m
        (B.contMDiff_map_time s).contMDiffAt).of_le (by simp)).contMDiffWithinAt
    have h2 : Continuous fun m => (⟨m, B.vectorField s m⟩ : TangentBundle IM M) :=
      B.contMDiff_vectorField.continuous.comp (Continuous.prodMk_right s)
    refine (Complex.continuous_re.comp_continuousOn ((continuous_apply 2).comp_continuousOn
      (h1.comp h2.continuousOn fun m hm => hm))).congr fun m hm => ?_
    exact (congrArg Complex.re ((congrFun (hρ m hm) 2).trans (Pi.single_eq_same _ _))).symm
  by_cases hpos : ∀ m, B.map s m ∈ U → 0 < ρ m
  · exact ⟨Φ, h, fun m hm => ⟨ρ m, hpos m hm, hρ m hm⟩⟩
  push Not at hpos
  obtain ⟨m₀, hm₀, hle⟩ := hpos
  refine ⟨_, isAdaptedChart_axisFlip h, fun m hm => ⟨-ρ m, neg_pos.2 (not_le.1 fun hge => ?_),
    mfderiv_axisFlip_vectorField h hm (hρ m hm)⟩⟩
  obtain ⟨m', hm', h0⟩ := hcW.intermediate_value hm₀ hm hρc ⟨hle, hge⟩
  exact hρ0 m' hm' h0

end FurtherNotions.SkeinCountTests

end
