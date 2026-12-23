/-
Covariant derivatives along a frame and the curvature in coordinates.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.CoordinateFrame
import Canon.Published3.Gauge.CovariantDerivative

/-!
# Covariant derivatives for components in a frame

The proofs on the Nahm pole boundary condition describe a connection on an open set `U` of the
coordinate space by its components `A_a` in a frame `E_a`.  The official notions take the connection
itself, `Gauge.DomainConnection G U`.

* `Published3.Links.exists_domainConnection`: smooth components are those of a connection.
* `Published3.Links.covDeriv_eq_covariantDerivative`,
  `Published3.Links.covIter_eq_iteratedCovariantDerivative`: the covariant derivatives agree.
* `Published3.Links.coordCurv_eq_coordinateCurvature`: the curvatures in coordinates agree.
-/

open Set KapustinWitten KapustinWitten.StatementNotions
open scoped ContDiff

noncomputable section

namespace Published3.Links

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {U : Set Coord}
  {E : Coord → Matrix (Fin 4) (Fin 4) ℝ} {A : Coord → Fin 4 → 𝔸}

/-- Smooth functions `A_a` on an open set are the components, in a given smooth frame, of a
connection for the group `G`, if their combinations are in the Lie algebra of `G`. -/
theorem exists_domainConnection (hU : IsOpen U) (hE : ∀ μ a, ContDiffOn ℝ ∞ (fun z => E z μ a) U)
    (hd : ∀ z ∈ U, (E z).det ≠ 0) (hA : ∀ a, ContDiffOn ℝ ∞ (fun z => A z a) U)
    (hG : ∀ z ∈ U, ∀ c : Fin 4 → ℝ, ∑ a, c a • A z a ∈ Gauge.lieAlgebra G) :
    ∃ B : Gauge.DomainConnection G U, ∀ z ∈ U, ∀ a, B.form z (frameVec E a z) = A z a := by
  classical
  let φ (z : Coord) : Coord →L[ℝ] 𝔸 :=
    ∑ a, (∑ μ, (E z)⁻¹ a μ • ContinuousLinearMap.proj (R := ℝ) μ).smulRight (A z a)
  have hφ (z v : Coord) : φ z v = ∑ a, (∑ μ, (E z)⁻¹ a μ * v μ) • A z a := by
    simp [φ]
  refine ⟨⟨fun z => if z ∈ U then φ z else 0, hU.uniqueDiffOn, ?_, fun z hz v => ?_,
    fun z hz => if_neg hz⟩, fun z hz a => ?_⟩
  · refine ContDiffOn.congr (ContDiffOn.sum fun a _ => ContDiffOn.smulRight
      (ContDiffOn.sum fun μ _ => ?_) (hA a)) fun z hz => if_pos hz
    exact (contDiffOn_inv_apply hE hd a μ).smul contDiffOn_const
  · rw [if_pos hz, hφ]
    exact hG z hz _
  · show (if z ∈ U then φ z else 0) _ = _
    have hinv (b : Fin 4) : ∑ μ, (E z)⁻¹ b μ * frameVec E a z μ = if b = a then 1 else 0 := by
      rw [← Matrix.one_apply, ← Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hd z hz)),
        Matrix.mul_apply]
      rfl
    simp [if_pos hz, hφ, hinv]

variable (B : Gauge.DomainConnection G U)

/-- **The covariant derivative.**  For the components of a connection in the frame, the covariant
derivative along a vector of the frame is the official one. -/
theorem covDeriv_eq_covariantDerivative (hU : IsOpen U)
    (hA : ∀ z ∈ U, ∀ a, A z a = B.form z (frameVec E a z)) (a : Fin 4) (f : Coord → 𝔸) :
    EqOn (covDeriv E A a f) (Gauge.covariantDerivative B (frameVec E a) f) U := fun z hz => by
  rw [covDeriv, Gauge.covariantDerivative, fderivWithin_of_isOpen hU hz, ← hA z hz a]
  rfl

/-- **The iterated covariant derivatives.**  For the components of a connection in the frame, the
iterated covariant derivatives along the vectors of the frame are the official ones. -/
theorem covIter_eq_iteratedCovariantDerivative (hU : IsOpen U)
    (hA : ∀ z ∈ U, ∀ a, A z a = B.form z (frameVec E a z)) (l : List (Fin 4)) (f : Coord → 𝔸) :
    EqOn (covIter E A l f) (Gauge.iteratedCovariantDerivative B (frameVec E) l f) U := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons a l ih =>
    exact (covDeriv_congr hU ih a).trans (covDeriv_eq_covariantDerivative B hU hA a _)

/-- **The curvature in coordinates.**  For the components of a connection in the coordinates, the
components of its curvature are the official ones. -/
theorem coordCurv_eq_coordinateCurvature (hU : IsOpen U)
    (hA : ∀ z ∈ U, ∀ μ, A z μ = B.form z (Pi.single μ 1)) (μ ν : Fin 4) :
    EqOn (coordCurv A μ ν) (Gauge.coordinateCurvature B μ ν) U := fun z hz => by
  have hderiv (κ l : Fin 4) : frameDeriv coordFrame κ (fun w => A w l) z =
      B.partialDeriv z (Pi.single κ 1) (Pi.single l 1) := by
    have hform : DifferentiableAt ℝ B.form z :=
      (B.smoothOn.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    rw [frameDeriv_congr hU (fun w hw => hA w hw l) κ hz, frameDeriv_coordFrame,
      _root_.Gauge.DomainConnection.partialDeriv, fderivWithin_of_isOpen hU hz,
      fderiv_clm_apply hform (differentiableAt_const _)]
    simp
  rw [coordCurv, hderiv, hderiv, hA z hz, hA z hz]
  rfl

end Published3.Links

end
