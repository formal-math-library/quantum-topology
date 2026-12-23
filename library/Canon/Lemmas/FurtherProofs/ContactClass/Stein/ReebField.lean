/-
Smooth fields on a closed contact three-manifold: the Reeb field and the fields dual to functions.
-/
import Canon.Lemmas.Manifold.DifferentialForm.ApplyFields
import Canon.Lemmas.Manifold3.ReebVector
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.SmoothReeb
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedBook
import Canon.Lemmas.FurtherProofs.ContactClass.TurningForm
import Canon.Lemmas.FurtherProofs.LightFloer.Manifold3.SeifertIsotopy.Thin.GeneralPosition.Family

/-!
# The Reeb field and the fields dual to functions

In a frame `p`, `q`, `r` the Reeb vector of a contact form `α` is the combination with coefficients
`dα (q, r)`, `-dα (p, r)`, `dα (p, q)`, divided by the volume of the frame.  So it is smooth.  The
Reeb field `X` of `α / H` satisfies `dα (X, v) = -dH (v)` for `v` in the planes of `α`.  So each
function `u` has a smooth field `Y` in the planes with `dα (Y, v) = du (v)` there.

* `FurtherProofs.ContactClass.exists_scaledReebField`: the Reeb field of `α / H`.
* `FurtherProofs.ContactClass.exists_planeField`: the field in the planes dual to a function.
* `FurtherProofs.ContactClass.differential_scaledReeb`: derivatives along the Reeb field of
  `α / H`.
-/

open Set Module GaugeAnalysis.ContactExistence ContactOpenBook ContactClass
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

omit [T2Space M] [CompactSpace M] in
/-- Every tangent vector is the velocity of a curve. -/
theorem exists_curve (x : M) (v : TangentSpace (𝓡 3) x) : ∃ γ : ℝ → M, γ 0 = x ∧
    ∀ u : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
      HasDerivAt (fun t => u (γ t)) (Manifold.differential (𝓡 3) u x ![v]) 0 := by
  let v' : EuclideanSpace ℝ (Fin 3) := v
  have h0 : extChartAt (𝓡 3) x x + (0 : ℝ) • v' = extChartAt (𝓡 3) x x := by simp
  refine ⟨fun t => (extChartAt (𝓡 3) x).symm (extChartAt (𝓡 3) x x + t • v'), by simp,
    fun u hu => ?_⟩
  have hd := hu.mdifferentiable (by simp) x
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x
  have h : HasFDerivWithinAt (fun z => u ((extChartAt (𝓡 3) x).symm z)) D (range (𝓡 3))
    (extChartAt (𝓡 3) x x) := hd.hasMFDerivAt.2
  rw [Manifold.differential_apply hd]
  exact (h.hasFDerivAt (by simp)).comp_hasDerivAt_of_eq (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).smul_const v').const_add _ |>.congr_deriv (one_smul ℝ v')) h0.symm

/-- The Reeb field of `α / H`. -/
theorem exists_scaledReebField (hα : Manifold3.IsContactForm o α) {H : M → ℝ}
    (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) (hpos : ∀ x, 0 < H x) :
    ∃ X : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, α x ![X x] = H x) ∧
      (∀ x v, Manifold.extDeriv (𝓡 3) (fun y => (H y)⁻¹ • α y) x ![X x, v] = 0) ∧
      ∀ x v, α x ![v] = 0 → Manifold.extDeriv (𝓡 3) α x ![X x, v] =
        -Manifold.differential (𝓡 3) H x ![v] := by
  obtain ⟨β, hβ⟩ : ∃ β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      β = fun y => (H y)⁻¹ • α y := ⟨_, rfl⟩
  have hβc : Manifold3.IsContactForm o β := by
    obtain ⟨-, -, A, -, hA, -, h1⟩ := isContactIsotopic_smul hα
      (hH.inv₀ fun x => (hpos x).ne') fun x => inv_pos.2 (hpos x)
    exact hβ.trans h1.symm ▸ hA 1
  have h : α = fun y => H y • β y := funext fun y => by
    rw [hβ, smul_smul, mul_inv_cancel₀ (hpos y).ne', one_smul]
  obtain ⟨X, hX, hX1, hXd⟩ := exists_reebField hβc
  rw [← hβ]
  refine ⟨X, hX, fun x => ?_, hXd, fun x v hv => ?_⟩
  · rw [h, ContinuousAlternatingMap.smul_apply, hX1, smul_eq_mul, mul_one]
  · have hv' : β x ![v] = 0 := by rw [hβ, ContinuousAlternatingMap.smul_apply, hv, smul_zero]
    rw [h, Manifold.extDeriv_fun_smul hH hβc.1]
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, Manifold.wedgeOne_apply_one,
      ContinuousLinearMap.mul_apply', hv', hX1, hXd]
    simp

/-- The field in the planes that is dual to the differential of a function. -/
theorem exists_planeField (hα : Manifold3.IsContactForm o α) {u : M → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) :
    ∃ Y : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, α x ![Y x] = 0) ∧ ∀ x v, α x ![v] = 0 →
        Manifold.extDeriv (𝓡 3) α x ![Y x, v] = Manifold.differential (𝓡 3) u x ![v] := by
  obtain ⟨R, hR, hR1, hRd⟩ := exists_reebField hα
  have hH := Real.contDiff_exp.contMDiff.comp hu
  obtain ⟨X, hX, hX1, -, hXd⟩ := exists_scaledReebField hα hH fun x => Real.exp_pos _
  refine ⟨fun x => R x - (Real.exp (u x))⁻¹ • X x, hR.sub_section
    ((hH.inv₀ fun x => (Real.exp_pos _).ne').smul_section hX), fun x => ?_, fun x v hv => ?_⟩
  all_goals
    obtain ⟨A, B, hA, hB, -⟩ := exists_linear_bilinear (α x) (Manifold.extDeriv (𝓡 3) α x)
  · have h1 := hR1 x
    have h2 := hX1 x
    rw [hA] at h1 h2 ⊢
    rw [map_sub, map_smul, h1, h2]
    simp
  · have h1 := hRd x v
    have h2 := hXd x v hv
    rw [hB] at h1 h2 ⊢
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1, h2]
    obtain ⟨γ, h0, hγ⟩ := exists_curve x v
    have h3 := (hγ _ hH).unique (hγ u hu).exp
    rw [h0] at h3
    rw [h3]
    simp

omit [T2Space M] [CompactSpace M] in
/-- The derivative of a function along the Reeb field of `α / H`. -/
theorem differential_scaledReeb {x : M} {R X Y : TangentSpace (𝓡 3) x} {H u : M → ℝ}
    (hR : α x ![R] = 1) (hRd : ∀ v, Manifold.extDeriv (𝓡 3) α x ![R, v] = 0)
    (hX : α x ![X] = H x) (hXd : ∀ v, α x ![v] = 0 →
      Manifold.extDeriv (𝓡 3) α x ![X, v] = -Manifold.differential (𝓡 3) H x ![v])
    (hY : α x ![Y] = 0) (hYd : ∀ v, α x ![v] = 0 →
      Manifold.extDeriv (𝓡 3) α x ![Y, v] = Manifold.differential (𝓡 3) u x ![v]) :
    Manifold.differential (𝓡 3) u x ![X] =
      H x * Manifold.differential (𝓡 3) u x ![R] + Manifold.differential (𝓡 3) H x ![Y] := by
  obtain ⟨A, B, hA, hB, hBs⟩ := exists_linear_bilinear (α x) (Manifold.extDeriv (𝓡 3) α x)
  obtain ⟨D, -, hD, -⟩ := exists_linear_bilinear (Manifold.differential (𝓡 3) u x)
    (Manifold.extDeriv (𝓡 3) α x)
  have h1 := hYd (X - H x • R) (by
    rw [hA] at hR hX ⊢
    rw [map_sub, map_smul, hX, hR, smul_eq_mul, mul_one, sub_self])
  have h2 := hXd Y hY
  have h3 := hRd Y
  rw [hB] at h1 h2 h3
  rw [hD, map_sub, map_smul, map_sub, map_smul, hBs R, hBs X, h2, h3, smul_eq_mul,
    smul_eq_mul] at h1
  rw [hD, hD]
  linarith

omit [T2Space M] [CompactSpace M] in
/-- If `ds` is positive on a plane of `α`, so is `dα` on the fields dual to the parts of `s`. -/
theorem pos_of_plane (hα : Manifold3.IsContactForm o α) {s : M → ℂ}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s) {x : M} {R Y Z : TangentSpace (𝓡 3) x}
    (hR : α x ![R] = 1) (hYd : ∀ v, α x ![v] = 0 → Manifold.extDeriv (𝓡 3) α x ![Y, v] =
      Manifold.differential (𝓡 3) (fun y => (s y).re) x ![v])
    (hZd : ∀ v, α x ![v] = 0 → Manifold.extDeriv (𝓡 3) α x ![Z, v] =
      Manifold.differential (𝓡 3) (fun y => (s y).im) x ![v])
    (hplane : ∀ u v, α x ![u] = 0 → α x ![v] = 0 → 0 < Manifold.extDeriv (𝓡 3) α x ![u, v] →
      0 < (conj (dC s x u) * dC s x v).im) :
    0 < Manifold.extDeriv (𝓡 3) α x ![Y, Z] := by
  obtain ⟨A, B, hA, hB, hBs⟩ := exists_linear_bilinear (α x) (Manifold.extDeriv (𝓡 3) α x)
  obtain ⟨b, hb⟩ := exists_positive_basis o x
  obtain ⟨u, v, hu, hv, huv⟩ := exists_pos_area hBs (X := R) (b := frame b)
    (by rw [← hA, hR]; exact one_ne_zero)
    (volume_pos_of_isContactForm hα hb (fun _ => rfl) hA hB).ne'
  rw [← hA] at hu hv
  have h := hplane u v hu hv (by rwa [hB])
  rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, ← differential_re_apply hs,
    ← differential_re_apply hs, ← differential_im_apply hs, ← differential_im_apply hs,
    ← hYd u hu, ← hYd v hv, ← hZd u hu, ← hZd v hv, hB, hB, hB, hB] at h
  rw [hB]
  refine (mul_pos_iff_of_pos_right huv).1 (lt_of_lt_of_eq h ?_)
  linarith [plucker hBs (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis Y Z u v]

end FurtherProofs.ContactClass
