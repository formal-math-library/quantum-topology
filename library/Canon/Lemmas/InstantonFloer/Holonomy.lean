/-
Lemmas on parallel transport and holonomy of connections over the 3-sphere of unit quaternions.
-/
import Canon.InstantonFloer.Frame
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Mathlib.Analysis.ODE.Gronwall

/-!
# Parallel transport and holonomy: lemmas

The parallel transport `SingularInstanton.transport A c T` is the value at `T` that all the
solutions on `[0, T]` of `u' = -A(c') u`, `u(0) = 1`, share, and the holonomy
`SingularInstanton.holonomyAround A c` is the parallel transport to the time `2π`.  This file shows
that a solution is unique when `A(c')` is bounded, so that the parallel transport is then the
value at `T` of any of them, that the holonomy depends on the connection only through its values
along the curve, and computes it for the zero connection and for the multiples of the
Maurer-Cartan form along a great circle.  The last section bounds a parallel transport: it is a
unit quaternion when `A(c')` has real part zero, and it is within `exp (L T) - 1` of `1` when
`A(c')` is bounded by `L`.
-/

open scoped Quaternion

namespace SingularInstanton

/-- A solution on the whole line of the equation of parallel transport, with value `1` at `0`,
is a parallel transport over every interval `[0, T]`. -/
theorem isTransport_of_hasDerivAt {A : Form} {c u : ℝ → ℍ[ℝ]} (T : ℝ) (hu0 : u 0 = 1)
    (hu : ∀ τ, HasDerivAt u (-(alongCurve A c τ) * u τ) τ) : IsTransport A c T u :=
  ⟨hu0, fun τ _ => (hu τ).hasDerivWithinAt⟩

/-- If the connection form is bounded along the curve, two parallel transports over `[0, T]`
have the same value at `T`. -/
theorem IsTransport.eq_of_bounded {A : Form} {c u v : ℝ → ℍ[ℝ]} {K T : ℝ} (hT : 0 ≤ T)
    (hK : ∀ τ ∈ Set.Ico 0 T, ‖alongCurve A c τ‖ ≤ K) (hu : IsTransport A c T u)
    (hv : IsTransport A c T v) : u T = v T :=
  eqOn_of_hasDerivWithinAt_neg_mul hK hu.2 hv.2 (hu.1.trans hv.1.symm) ⟨hT, le_refl _⟩

/-- If the connection form is bounded along the curve, the parallel transport to the time `T` is
the value at `T` of any solution of the equation of parallel transport over `[0, T]`. -/
theorem transport_eq_of_isTransport {A : Form} {c : ℝ → ℍ[ℝ]} {K T : ℝ} (hT : 0 ≤ T)
    (hK : ∀ τ ∈ Set.Ico 0 T, ‖alongCurve A c τ‖ ≤ K) {u : ℝ → ℍ[ℝ]}
    (hu : IsTransport A c T u) : transport A c T = u T := by
  have hex : ∃! w, ∃ v, IsTransport A c T v ∧ v T = w := by
    refine ⟨u T, ⟨u, hu, rfl⟩, ?_⟩
    rintro w ⟨v, hv, rfl⟩
    exact hv.eq_of_bounded hT hK hu
  rw [transport, dif_pos hex]
  obtain ⟨v, hv, hvw⟩ := hex.choose_spec.1
  rw [← hvw]
  exact hv.eq_of_bounded hT hK hu

/-- If the connection form is bounded along the curve, the holonomy is the value at `2π` of any
parallel transport over `[0, 2π]`. -/
theorem holonomyAround_eq_of_isTransport {A : Form} {c : ℝ → ℍ[ℝ]} {K : ℝ}
    (hK : ∀ τ ∈ Set.Ico 0 (2 * Real.pi), ‖alongCurve A c τ‖ ≤ K) {u : ℝ → ℍ[ℝ]}
    (hu : IsTransport A c (2 * Real.pi) u) : holonomyAround A c = u (2 * Real.pi) :=
  transport_eq_of_isTransport (by positivity) hK hu

/-- If the connection form is bounded along the curve, the holonomy is the value at `2π` of any
solution `u` on the line of `u' = -A(c') u` with `u(0) = 1`. -/
theorem holonomyAround_eq_of_solution {A : Form} {c : ℝ → ℍ[ℝ]} {K : ℝ}
    (hK : ∀ τ ∈ Set.Ico 0 (2 * Real.pi), ‖alongCurve A c τ‖ ≤ K) {u : ℝ → ℍ[ℝ]} (hu0 : u 0 = 1)
    (hu : ∀ τ, HasDerivAt u (-(alongCurve A c τ) * u τ) τ) : holonomyAround A c = u (2 * Real.pi) :=
  holonomyAround_eq_of_isTransport hK (isTransport_of_hasDerivAt _ hu0 hu)

/-- The holonomy depends on the connection form only through its values on the velocity of the
curve. -/
theorem holonomyAround_congr {A A' : Form} {c : ℝ → ℍ[ℝ]}
    (h : ∀ τ, alongCurve A c τ = alongCurve A' c τ) : holonomyAround A c = holonomyAround A' c := by
  have h' : alongCurve A c = alongCurve A' c := funext h
  unfold holonomyAround transport IsTransport
  generalize alongCurve A c = α at h'
  subst h'
  rfl

/-- Two connection forms that agree at the points of a curve take the same values on its
velocity. -/
theorem alongCurve_congr {A A' : Form} {c : ℝ → ℍ[ℝ]} {τ : ℝ} (h : ∀ a, A a (c τ) = A' a (c τ)) :
    alongCurve A c τ = alongCurve A' c τ := by
  simp only [alongCurve, h]

/-- The zero connection takes the value zero on every velocity. -/
theorem alongCurve_zero (c : ℝ → ℍ[ℝ]) (τ : ℝ) : alongCurve 0 c τ = 0 := by
  simp [alongCurve]

/-- The zero connection has holonomy `1` around every curve. -/
theorem holonomyAround_zero_form (c : ℝ → ℍ[ℝ]) : holonomyAround 0 c = 1 := by
  refine holonomyAround_eq_of_solution (K := 0) (u := fun _ => 1)
    (fun τ _ => by rw [alongCurve_zero, norm_zero]) rfl (fun τ => ?_)
  rw [alongCurve_zero, neg_zero, zero_mul]
  exact hasDerivAt_const τ (1 : ℍ[ℝ])

/-- Along the great circle `τ ↦ cos τ + sin τ i`, whose velocity is the left-invariant field
`e₁`, a connection form takes the value of its first component. -/
theorem alongCurve_cos_add_sin (A : Form) (τ : ℝ) :
    alongCurve A (fun τ : ℝ => Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0) τ =
      A 0 (Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0) := by
  have h := star_mul_deriv_cos_add_sin (imUnit_mul_self 0) (star_imUnit 0) τ
  simp only [alongCurve, h]
  have h1 : (imUnit 0).imI = 1 := rfl
  have h2 : (imUnit 0).imJ = 0 := rfl
  have h3 : (imUnit 0).imK = 0 := rfl
  rw [h1, h2, h3, one_smul, zero_smul, zero_smul, add_zero, add_zero]

/-- The holonomy of the left-invariant connection `c θ`, where `θ` is the Maurer-Cartan form,
around the great circle `τ ↦ cos τ + sin τ i` is `cos(2πc) - sin(2πc) i`. -/
theorem holonomyAround_smul_imUnit_cos_add_sin (c : ℝ) :
    holonomyAround (fun b _ => c • imUnit b)
        (fun τ : ℝ => Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0) =
      Real.cos (c * (2 * Real.pi)) • (1 : ℍ[ℝ]) - Real.sin (c * (2 * Real.pi)) • imUnit 0 := by
  refine holonomyAround_eq_of_solution (K := |c|)
    (u := fun τ : ℝ => Real.cos (c * τ) • (1 : ℍ[ℝ]) - Real.sin (c * τ) • imUnit 0)
    (fun τ _ => ?_) (by simp) (fun τ => ?_)
  · rw [alongCurve_cos_add_sin, norm_smul, norm_imUnit, mul_one, Real.norm_eq_abs]
  · rw [alongCurve_cos_add_sin]
    exact hasDerivAt_cos_sub_sin (imUnit_mul_self 0) c τ

/-! ### The size of a parallel transport -/

/-- If the connection form has real part zero on the velocity of the curve over `[0, T]`, its
parallel transport to the time `T` is a unit quaternion: a solution `u` of `u' = -A(c') u` has
constant norm. -/
theorem norm_transport_of_re_eq_zero {A : Form} {c : ℝ → ℍ[ℝ]} {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ τ ∈ Set.Icc 0 T, (alongCurve A c τ).re = 0) : ‖transport A c T‖ = 1 := by
  rw [transport]
  split_ifs with hex
  · obtain ⟨u, hu, huT⟩ := hex.choose_spec.1
    rw [← huT]
    have hconst : ∀ τ ∈ Set.Icc 0 T, ‖u τ‖ ^ 2 = ‖u 0‖ ^ 2 := by
      refine constant_of_has_deriv_right_zero (fun τ hτ => ?_) fun τ hτ => ?_
      · exact ((hu.2 τ hτ).continuousWithinAt.norm).pow 2
      · have h1 := ((hu.2 τ (Set.Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem hτ)).norm_sq
        have h2 : inner ℝ (u τ) (-(alongCurve A c τ) * u τ) = 0 := by
          rw [Quaternion.inner_def, star_mul, ← mul_assoc, Quaternion.self_mul_star,
            Quaternion.coe_mul_eq_smul, Quaternion.re_smul, Quaternion.re_star, Quaternion.re_neg,
            h τ (Set.Ico_subset_Icc_self hτ), neg_zero, smul_zero]
        rwa [h2, mul_zero] at h1
    have h1 := hconst T ⟨hT, le_refl T⟩
    rw [hu.1, norm_one] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h1
  · exact norm_one

/-- If the connection form has real part zero on the velocity of the curve over `[0, 2π]`, its
holonomy around the curve is a unit quaternion. -/
theorem norm_holonomyAround_of_re_eq_zero {A : Form} {c : ℝ → ℍ[ℝ]}
    (h : ∀ τ ∈ Set.Icc 0 (2 * Real.pi), (alongCurve A c τ).re = 0) : ‖holonomyAround A c‖ = 1 :=
  norm_transport_of_re_eq_zero (by positivity) h

/-- If the connection form is bounded by `L` on the velocity of the curve over `[0, T]`, its
parallel transport to the time `T` is within `exp (L T) - 1` of `1`. -/
theorem norm_transport_sub_one_le {A : Form} {c : ℝ → ℍ[ℝ]} {L T : ℝ} (hT : 0 ≤ T)
    (hL : ∀ τ ∈ Set.Icc 0 T, ‖alongCurve A c τ‖ ≤ L) :
    ‖transport A c T - 1‖ ≤ Real.exp (L * T) - 1 := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 ⟨le_refl _, hT⟩)
  have hexp : 0 ≤ Real.exp (L * T) - 1 := by
    have := Real.one_le_exp (mul_nonneg hL0 hT)
    linarith
  rw [transport]
  split_ifs with hex
  · obtain ⟨u, hu, huT⟩ := hex.choose_spec.1
    rw [← huT]
    have hb := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun τ => u τ - 1)
      (f' := fun τ => -(alongCurve A c τ) * u τ) (δ := 0) (K := L) (ε := L) (a := 0) (b := T)
      (fun τ hτ => (hu.2 τ hτ).continuousWithinAt.sub continuousWithinAt_const)
      (fun τ hτ => ((hu.2 τ (Set.Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hτ)).sub_const 1)
      (by simp [hu.1]) (fun τ hτ => ?_) T ⟨hT, le_refl T⟩
    · refine hb.trans (le_of_eq ?_)
      rw [sub_zero]
      by_cases hL' : L = 0
      · simp [hL', gronwallBound_K0]
      · rw [gronwallBound_of_K_ne_0 hL']
        field_simp
        ring
    · have h1 : ‖u τ‖ ≤ ‖u τ - 1‖ + 1 := by
        have := norm_add_le (u τ - 1) 1
        rwa [sub_add_cancel, norm_one] at this
      calc ‖-(alongCurve A c τ) * u τ‖ = ‖alongCurve A c τ‖ * ‖u τ‖ := by
            rw [norm_mul, norm_neg]
        _ ≤ L * (‖u τ - 1‖ + 1) :=
            mul_le_mul (hL τ (Set.Ico_subset_Icc_self hτ)) h1 (norm_nonneg _) hL0
        _ = L * ‖u τ - 1‖ + L := by ring
  · simpa using hexp

/-- If the connection form is bounded by `L` on the velocity of the curve over `[0, 2π]`, its
holonomy around the curve is within `exp (2π L) - 1` of `1`. -/
theorem norm_holonomyAround_sub_one_le {A : Form} {c : ℝ → ℍ[ℝ]} {L : ℝ}
    (hL : ∀ τ ∈ Set.Icc 0 (2 * Real.pi), ‖alongCurve A c τ‖ ≤ L) :
    ‖holonomyAround A c - 1‖ ≤ Real.exp (L * (2 * Real.pi)) - 1 :=
  norm_transport_sub_one_le (by positivity) hL

end SingularInstanton
