/-
The covariant derivative of 1-forms over the cylinder on the 3-sphere.
-/
import Canon.InstantonFloer.CobordismOperator
import Canon.InstantonFloer.Orientation.SobolevSections
import Canon.Lemmas.InstantonFloer.UnitQuaternion

/-!
# The covariant derivative over the cylinder

## Main results

* `SingularInstanton.gradient_congr`: the covariant derivative depends only on the 1-form and the
  metric near a point.
-/

open scoped Quaternion Topology
open Filter

noncomputable section

namespace SingularInstanton

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {t : ℝ} {x : ℍ[ℝ]}

/-- The derivative along the frame of the cylinder: the time, then the left-invariant fields. -/
private def alongFrame (μ : Fin 4) (f : ℝ → ℍ[ℝ] → F) (t : ℝ) (x : ℍ[ℝ]) : F :=
  Fin.cases (motive := fun _ => F) (deriv (fun s => f s x) t)
    (fun a => deriv (fun s : ℝ =>
      f t (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a))) 0) μ

/-- The components of a 1-form over the cylinder in the frame. -/
private def formComponent (u : PairPath) (μ : Fin 4) (t : ℝ) (x : ℍ[ℝ]) : ℍ[ℝ] :=
  Fin.cases (motive := fun _ => ℍ[ℝ]) ((u t).1 x) (fun a => (u t).2 a x) μ

/-- The component along the field `κ` of the bracket of the fields `μ` and `ν` of the frame. -/
private def frameBracket (μ ν κ : Fin 4) : ℝ :=
  let e : Fin 4 → ℍ[ℝ] := Fin.cases (motive := fun _ => ℍ[ℝ]) 0 (fun a => imUnit a)
  inner ℝ (e μ * e ν - e ν * e μ) (e κ)

/-- The inner product of `∇_μ e_ν` with `e_κ`, by the formula of Koszul. -/
private def koszul (G : Gram4) (μ ν κ : Fin 4) (t : ℝ) (x : ℍ[ℝ]) : ℝ :=
  (alongFrame μ (fun s y => G s y ν κ) t x + alongFrame ν (fun s y => G s y μ κ) t x -
    alongFrame κ (fun s y => G s y μ ν) t x +
    ∑ ρ, (frameBracket μ ν ρ * G t x ρ κ - frameBracket μ κ ρ * G t x ρ ν -
      frameBracket ν κ ρ * G t x ρ μ)) / 2

/-- The component `ν` of the covariant derivative along `e_μ` of the 1-form `u`, for the connection
`A` and the Levi-Civita connection of the metric `G`. -/
private def gradient (G : Gram4) (A u : PairPath) (μ ν : Fin 4) (t : ℝ) (x : ℍ[ℝ]) : ℍ[ℝ] :=
  alongFrame μ (formComponent u ν) t x + ⁅formComponent A μ t x, formComponent u ν t x⁆ -
    ∑ κ, (∑ ρ, koszul G μ ν ρ t x * (G t x)⁻¹ ρ κ) • formComponent u κ t x

/-- The derivatives along the frame depend only on the values near a point of the sphere. -/
theorem alongFrame_congr {f g : ℝ → ℍ[ℝ] → F}
    (h : ∀ᶠ q in 𝓝 (t, x), ‖q.2‖ = ‖x‖ → f q.1 q.2 = g q.1 q.2) (μ : Fin 4) :
    alongFrame μ f t x = alongFrame μ g t x := by
  refine Fin.cases ?_ (fun a => ?_) μ
  · exact EventuallyEq.deriv_eq (((Continuous.prodMk_left x).continuousAt.eventually h).mono
      fun _ hs => hs rfl)
  · have hc : Continuous fun s : ℝ => x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a) := by
      fun_prop
    have h1 := (Continuous.prodMk_right t).comp hc |>.tendsto 0
    rw [Function.comp_apply, frameCurve_zero] at h1
    exact EventuallyEq.deriv_eq ((h1.eventually h).mono fun s hs => hs (norm_frameCurve a x s))

/-- The derivatives along the frame of the zero function. -/
theorem alongFrame_zero (μ : Fin 4) : alongFrame μ (fun _ _ => (0 : F)) t x = 0 :=
  Fin.cases (deriv_const t _) (fun _ => deriv_const 0 _) μ

/-- The covariant derivative depends only on the 1-form and the metric near a point. -/
theorem gradient_congr {G G' : Gram4} {A u u' : PairPath}
    (hG : ∀ᶠ q in 𝓝 (t, x), ‖q.2‖ = ‖x‖ → G q.1 q.2 = G' q.1 q.2)
    (hu : ∀ᶠ q in 𝓝 (t, x), ‖q.2‖ = ‖x‖ →
      ∀ μ, formComponent u μ q.1 q.2 = formComponent u' μ q.1 q.2) (μ ν : Fin 4) :
    gradient G A u μ ν t x = gradient G' A u' μ ν t x := by
  have h1 (κ μ ν) : alongFrame κ (fun s y => G s y μ ν) t x =
      alongFrame κ (fun s y => G' s y μ ν) t x :=
    alongFrame_congr (hG.mono fun q h hq => congrFun (congrFun (h hq) μ) ν) κ
  simp only [gradient, koszul, h1, hG.self_of_nhds rfl, hu.self_of_nhds rfl,
    alongFrame_congr (hu.mono fun q h hq => h hq ν) μ]

/-- The covariant derivative vanishes where the 1-form vanishes. -/
theorem gradient_eq_zero {G : Gram4} {A u : PairPath}
    (hu : ∀ᶠ q in 𝓝 (t, x), ∀ μ, formComponent u μ q.1 q.2 = 0) (μ ν : Fin 4) :
    gradient G A u μ ν t x = 0 := by
  have h (μ : Fin 4) (s : ℝ) (y : ℍ[ℝ]) : formComponent 0 μ s y = 0 :=
    Fin.cases rfl (fun _ => rfl) μ
  rw [gradient_congr (u' := 0) (.of_forall fun _ _ => rfl) (hu.mono fun q hq _ μ => by rw [hq, h])]
  simp only [gradient, h, Ring.lie_def, mul_zero, zero_mul, smul_zero, Finset.sum_const_zero,
    add_zero, sub_zero]
  exact (congrArg (alongFrame μ · t x) (funext fun s => funext fun y => h ν s y)).trans
    (alongFrame_zero μ)

namespace SobolevData

variable {S : SobolevData}

/-- The covariant derivative of a smooth 1-form with compact support vanishes off the part. -/
theorem gradient_eq_zero_of_test {φ : PairPath} (hφ : φ ∈ S.testSections) (hx : x ∉ S.slice t)
    (G : Gram4) (A : PairPath) (μ ν : Fin 4) : gradient G A φ μ ν t x = 0 := by
  obtain ⟨-, -, -, K, hK, hKS, h0⟩ := hφ
  refine gradient_eq_zero ((hK.isClosed.isOpen_compl.eventually_mem fun h => hx (hKS _ h)).mono
    fun q hq μ => ?_) μ ν
  exact Fin.cases (h0 _ _ hq).1 (fun a => (h0 _ _ hq).2 a) μ

end SobolevData

end SingularInstanton
