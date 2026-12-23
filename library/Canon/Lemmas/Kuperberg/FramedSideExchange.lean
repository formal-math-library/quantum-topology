/-
Exchanging the two sides of a surface: base charts for the opposite function.
-/
import Canon.Lemmas.Kuperberg.FramedParaboloid
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Exchanging the two sides of the surface

The conditions of a framed Heegaard diagram at a base point (`Kuperberg.IsBaseChart`) do not
prefer one handlebody: a chart which straightens the surface `f = 0`, taken after the map
`(v₀, v₁, v₂) ↦ (v₁, v₀, -v₂)` of `ℝ³`, which preserves orientation and exchanges the two half
spaces, straightens the surface for the function `-f`, and the index of the combing around the
unit circle of the chart does not change.

## Main results

* `Kuperberg.IsAngle.swap`: exchanging the coordinates of a plane vector turns the angle `a`
  into `1 / 4 - a`.
* `Kuperberg.IsSurfaceChart.neg`, `Kuperberg.HasCombingIndex.comp_sideFlip`,
  `Kuperberg.IsBaseChart.neg`: a base chart for `f` gives a base chart for `-f`.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter

namespace Kuperberg

/-- Exchanging the two coordinates of a plane vector with the angle `a` gives a vector with the
angle `1 / 4 - a`. -/
theorem IsAngle.swap {x y a : ℝ} (h : IsAngle x y a) : IsAngle y x (1 / 4 - a) := by
  obtain ⟨h1, h2⟩ := h
  have e : 2 * π * (1 / 4 - a) = π / 2 - 2 * π * a := by ring
  unfold IsAngle
  rw [e, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  exact ⟨h1.symm, by linarith⟩

/-! ### The map `(v₀, v₁, v₂) ↦ (v₁, v₀, -v₂)` -/

/-- The derivative of the linear map `(v₀, v₁, v₂) ↦ (v₁, v₀, -v₂)` of `ℝ³`. -/
theorem hasFDerivAt_sideFlip (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) =>
        (!₂[v 1, v 0, -v 2] : EuclideanSpace ℝ (Fin 3)))
      (Matrix.toLpLin 2 2 !![(0 : ℝ), 1, 0; 1, 0, 0; 0, 0, -1]).toContinuousLinearMap p := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 0 : ℝ))
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 1 : ℝ))
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 2 : ℝ))
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · refine h1.congr_fderiv ?_
    ext v
    simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  · refine h0.congr_fderiv ?_
    ext v
    simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  · refine h2.neg.congr_fderiv ?_
    ext v
    simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

/-- The Jacobian determinant of the map `(v₀, v₁, v₂) ↦ (v₁, v₀, -v₂)` of `ℝ³` is positive. -/
theorem det_fderiv_sideFlip_pos (p : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) =>
      (!₂[v 1, v 0, -v 2] : EuclideanSpace ℝ (Fin 3))) p).det := by
  rw [(hasFDerivAt_sideFlip p).fderiv, ContinuousLinearMap.det]
  have : ((Matrix.toLpLin 2 2 !![(0 : ℝ), 1, 0; 1, 0, 0; 0, 0, -1]).toContinuousLinearMap :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toLpLin 2 2 !![(0 : ℝ), 1, 0; 1, 0, 0; 0, 0, -1] := rfl
  rw [this, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  simp [Matrix.det_fin_three]

/-- The map `(v₀, v₁, v₂) ↦ (v₁, v₀, -v₂)` of `ℝ³` is smooth. -/
theorem contDiff_sideFlip :
    ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) =>
      (!₂[v 1, v 0, -v 2] : EuclideanSpace ℝ (Fin 3))) := by
  have h0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => (x 0 : ℝ)) :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => (x 1 : ℝ)) :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => (x 2 : ℝ)) :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using h1
  · simpa using h0
  · simpa using h2.neg

/-- The map `(v₀, v₁, v₂) ↦ (v₁, v₀, -v₂)` of `ℝ³` is injective. -/
theorem sideFlip_injective :
    Function.Injective (fun v : EuclideanSpace ℝ (Fin 3) =>
      (!₂[v 1, v 0, -v 2] : EuclideanSpace ℝ (Fin 3))) := by
  intro v w h
  have e0 := congrFun (congrArg WithLp.ofLp h) 0
  have e1 := congrFun (congrArg WithLp.ofLp h) 1
  have e2 := congrFun (congrArg WithLp.ofLp h) 2
  simp at e0 e1 e2
  ext i
  fin_cases i
  · exact e1
  · exact e0
  · exact e2

/-- The map `(v₀, v₁, v₂) ↦ (v₁, v₀, -v₂)` of `ℝ³` keeps the closed unit disc of the plane of
the first two coordinates. -/
theorem sideFlip_mem_unitDisc {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ unitDisc) :
    (!₂[v 1, v 0, -v 2] : EuclideanSpace ℝ (Fin 3)) ∈ unitDisc := by
  obtain ⟨h2, hn⟩ := hv
  refine ⟨by simp [h2], ?_⟩
  rw [EuclideanSpace.norm_eq] at hn ⊢
  have e : ∑ i : Fin 3, ‖(!₂[v 1, v 0, -v 2] : EuclideanSpace ℝ (Fin 3)) i‖ ^ 2 =
      ∑ i : Fin 3, ‖v i‖ ^ 2 := by
    simp [Fin.sum_univ_three]
    ring
  rw [e]
  exact hn

/-! ### Charts for the opposite function -/

section Charts

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A chart which straightens the surface `f = 0`, after the map
`(v₀, v₁, v₂) ↦ (v₁, v₀, -v₂)`, straightens the surface for the function `-f`. -/
theorem IsSurfaceChart.neg {o : Manifold.Orientation I M} {f : M → ℝ}
    {χ : EuclideanSpace ℝ (Fin 3) → M} (h : IsSurfaceChart o f χ) :
    IsSurfaceChart o (fun q => -f q)
      (fun v : EuclideanSpace ℝ (Fin 3) => χ !₂[v 1, v 0, -v 2]) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hS : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun v : EuclideanSpace ℝ (Fin 3) =>
      (!₂[v 1, v 0, -v 2] : EuclideanSpace ℝ (Fin 3))) :=
    contMDiff_iff_contDiff.2 contDiff_sideFlip
  refine ⟨h1.comp hS, h2.comp sideFlip_injective, fun p => ?_, fun v => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (h3 _)
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_sideFlip_pos p))
      (h1.mdifferentiableAt (by simp)) (hS.mdifferentiableAt (by simp))
  · rw [Left.sign_neg, h4]
    simp [Left.sign_neg]

omit [IsManifold I ∞ M] in
/-- The index of the combing around the unit circle of a chart does not change when the chart
is taken after the map `(v₀, v₁, v₂) ↦ (v₁, v₀, -v₂)`: the loop is run backwards and the two
coordinates of the combing are exchanged. -/
theorem HasCombingIndex.comp_sideFlip
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    {χ : EuclideanSpace ℝ (Fin 3) → M} {w : ℤ} (hχ : MDifferentiable (𝓡 3) I χ)
    (h : HasCombingIndex F χ w) :
    HasCombingIndex F (fun v : EuclideanSpace ℝ (Fin 3) => χ !₂[v 1, v 0, -v 2]) w := by
  obtain ⟨a, ha, hw, hang⟩ := h
  refine ⟨fun s => 1 / 4 - a (π / 2 - s), by fun_prop, fun s => ?_, fun s => ?_⟩
  · have e := hw (π / 2 - (s + 2 * π))
    have e' : π / 2 - (s + 2 * π) + 2 * π = π / 2 - s := by ring
    rw [e'] at e
    change 1 / 4 - a (π / 2 - (s + 2 * π)) = 1 / 4 - a (π / 2 - s) + w
    rw [e]
    ring
  · have hpt : (!₂[(!₂[Real.cos s, Real.sin s, 0] : EuclideanSpace ℝ (Fin 3)) 1,
        (!₂[Real.cos s, Real.sin s, 0] : EuclideanSpace ℝ (Fin 3)) 0,
        -(!₂[Real.cos s, Real.sin s, 0] : EuclideanSpace ℝ (Fin 3)) 2] :
        EuclideanSpace ℝ (Fin 3)) = !₂[Real.cos (π / 2 - s), Real.sin (π / 2 - s), 0] := by
      rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
      simp
    have hd : ∀ q : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) I (fun v : EuclideanSpace ℝ (Fin 3) => χ !₂[v 1, v 0, -v 2]) q =
        (mfderiv (𝓡 3) I χ !₂[q 1, q 0, -q 2]).comp
          (Matrix.toLpLin 2 2 !![(0 : ℝ), 1, 0; 1, 0, 0; 0, 0, -1]).toContinuousLinearMap := by
      intro q
      have e := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 3) (I'' := I)
        (f := fun v : EuclideanSpace ℝ (Fin 3) => (!₂[v 1, v 0, -v 2] : EuclideanSpace ℝ (Fin 3)))
        (g := χ) q (hχ _) (hasFDerivAt_sideFlip _).differentiableAt.mdifferentiableAt
      rw [mfderiv_eq_fderiv, (hasFDerivAt_sideFlip _).fderiv] at e
      exact e
    have e0 : (Matrix.toLpLin 2 2 !![(0 : ℝ), 1, 0; 1, 0, 0; 0, 0, -1]).toContinuousLinearMap
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [Matrix.toLpLin_apply]
    have e1 : (Matrix.toLpLin 2 2 !![(0 : ℝ), 1, 0; 1, 0, 0; 0, 0, -1]).toContinuousLinearMap
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [Matrix.toLpLin_apply]
    have k0 : ∀ q : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) I (fun v : EuclideanSpace ℝ (Fin 3) => χ !₂[v 1, v 0, -v 2]) q
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
        mfderiv (𝓡 3) I χ !₂[q 1, q 0, -q 2] (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by
      intro q
      rw [hd q]
      change mfderiv (𝓡 3) I χ !₂[q 1, q 0, -q 2]
        ((Matrix.toLpLin 2 2 !![(0 : ℝ), 1, 0; 1, 0, 0; 0, 0, -1]).toContinuousLinearMap
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) = _
      rw [e0]
    have k1 : ∀ q : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) I (fun v : EuclideanSpace ℝ (Fin 3) => χ !₂[v 1, v 0, -v 2]) q
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
        mfderiv (𝓡 3) I χ !₂[q 1, q 0, -q 2] (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
      intro q
      rw [hd q]
      change mfderiv (𝓡 3) I χ !₂[q 1, q 0, -q 2]
        ((Matrix.toLpLin 2 2 !![(0 : ℝ), 1, 0; 1, 0, 0; 0, 0, -1]).toContinuousLinearMap
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) = _
      rw [e1]
    have main : ∀ q q' : EuclideanSpace ℝ (Fin 3), !₂[q 1, q 0, -q 2] = q' → ∀ b : ℝ,
        IsAngle
          ((F (χ q')).symm (mfderiv (𝓡 3) I χ q' (EuclideanSpace.single 0 (1 : ℝ))) 0)
          ((F (χ q')).symm (mfderiv (𝓡 3) I χ q' (EuclideanSpace.single 1 (1 : ℝ))) 0) b →
        IsAngle
          ((F (χ !₂[q 1, q 0, -q 2])).symm
            (mfderiv (𝓡 3) I (fun v : EuclideanSpace ℝ (Fin 3) => χ !₂[v 1, v 0, -v 2]) q
              (EuclideanSpace.single 0 (1 : ℝ))) 0)
          ((F (χ !₂[q 1, q 0, -q 2])).symm
            (mfderiv (𝓡 3) I (fun v : EuclideanSpace ℝ (Fin 3) => χ !₂[v 1, v 0, -v 2]) q
              (EuclideanSpace.single 1 (1 : ℝ))) 0) (1 / 4 - b) := by
      rintro q q' rfl b hb
      rw [k0 q, k1 q]
      exact hb.swap
    exact main _ _ hpt _ (hang (π / 2 - s))

/-- Exchanging the two sides: a chart which shows a zero of index `-1` of the combing for the
surface `f = 0`, after the map `(v₀, v₁, v₂) ↦ (v₁, v₀, -v₂)`, shows it for the function
`-f`. -/
theorem IsBaseChart.neg {o : Manifold.Orientation I M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {f : M → ℝ}
    {χ : EuclideanSpace ℝ (Fin 3) → M} (h : IsBaseChart o F f χ) :
    IsBaseChart o F (fun q => -f q)
      (fun v : EuclideanSpace ℝ (Fin 3) => χ !₂[v 1, v 0, -v 2]) := by
  obtain ⟨hχ, hz, hidx⟩ := h
  refine ⟨hχ.neg, fun v hv hzero => ?_, hidx.comp_sideFlip (hχ.1.mdifferentiable (by simp))⟩
  have h0 := hz _ (sideFlip_mem_unitDisc hv) ⟨by
    have := hzero.1
    rwa [frameGradient_neg, neg_eq_zero] at this, by
    have := hzero.2
    rwa [frameGradient_neg, neg_eq_zero] at this⟩
  exact sideFlip_injective (h0.trans (by ext i; fin_cases i <;> simp))

end Charts

end Kuperberg
