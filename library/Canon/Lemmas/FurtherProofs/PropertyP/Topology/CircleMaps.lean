/-
Maps to the circle up to homotopy, and the Euler characteristic of their fibres.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CollarMaps
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps.Core

/-!
# Maps to the circle up to homotopy

Two maps to the circle with one fibre over `1`, which agree next to it, differ by the exponential of
a function, so they are homotopic.  The complexity of a map is the Euler characteristic of its fibre
over `1` with the opposite sign.

## Main definitions and results

* `FurtherProofs.PropertyP.complexity`
* `FurtherProofs.PropertyP.IsCircleMap.exists_path`
* `FurtherProofs.PropertyP.IsCircleMap.exists_eq_mul_exp`
* `FurtherProofs.PropertyP.IsCollar.complexity_eq`
-/

noncomputable section

open Set Filter Function Topology Complex AlgebraicTopology
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {E E' : N → ℂ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The Euler characteristic of the fibre over `1`, with the opposite sign. -/
def complexity (E : N → ℂ) : ℤ :=
  -eulerCharacteristic {x | E x = 1}

namespace IsCircleMap

theorem pow (h : IsCircleMap E) (n : ℕ) : IsCircleMap fun x => E x ^ n :=
  ⟨(contDiff_id.pow n : ContDiff ℝ ∞ fun z : ℂ => z ^ n).contMDiff.comp h.contMDiff,
    fun x => by rw [norm_pow, h.norm_eq_one, one_pow]⟩

theorem star (h : IsCircleMap E) : IsCircleMap fun x => conj (E x) :=
  ⟨conjCLE.contDiff.contMDiff.comp h.contMDiff, fun x => by rw [norm_conj, h.norm_eq_one]⟩

/-- The distance from the fibre is continuous. -/
theorem continuous_abs_arg (h : IsCircleMap E) : Continuous fun x => |arg (E x)| := by
  have h1 : ∀ x, |arg (E x)| = Real.arccos (E x).re := fun x =>
    (Real.arccos_eq_of_eq_cos (abs_nonneg _) (abs_arg_le_pi _) (by
      rw [Real.cos_abs, cos_arg (norm_pos_iff.1 (h.norm_eq_one x ▸ one_pos)), h.norm_eq_one,
        div_one])).symm
  simp only [h1]
  exact Real.continuous_arccos.comp (continuous_re.comp h.contMDiff.continuous)

/-- **A path of maps with one fibre.**  Maps which agree next to their fibre over `1` are joined by
maps with the same fibre. -/
theorem exists_path (h : IsCircleMap E) (h' : IsCircleMap E') (h1 : ∀ x, E' x = 1 → E x = 1)
    (h2 : ∀ x, E x = 1 → E' =ᶠ[𝓝 x] E) :
    ∃ f : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, E' x = E x * Complex.exp (f x * I)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, E x * Complex.exp ((s * f x : ℝ) * I) = 1 → E x = 1 := by
  have hexp : ∀ {z : ℂ}, ‖z‖ = 1 → Complex.exp (arg (-z) * I) = -z := fun {z} hz => by
    have := norm_mul_exp_arg_mul_I (-z)
    rwa [norm_neg, hz, ofReal_one, one_mul] at this
  refine ⟨fun x => arg (-E' x) - arg (-E x), fun x => ?_, fun x => ?_, fun s hs x hx => ?_⟩
  · by_cases hx : E x = 1
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [h2 x hx] with y hy
      rw [hy, sub_self]
    · have hs : ∀ {F : N → ℂ}, IsCircleMap F → F x ≠ 1 →
          ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => arg (-F y)) x := fun {F} hF hx =>
        ((Manifold.contDiffAt_arg (neg_mem_slitPlane (hF.norm_eq_one x) hx)).comp (F x)
          contDiffAt_id.neg).contMDiffAt.comp x hF.contMDiff.contMDiffAt
      exact (hs h' fun h => hx (h1 x h)).sub (hs h hx)
  · rw [ofReal_sub, sub_mul, Complex.exp_sub, hexp (h'.norm_eq_one x), hexp (h.norm_eq_one x)]
    have : E x ≠ 0 := norm_pos_iff.1 (h.norm_eq_one x ▸ one_pos)
    field_simp
  · by_contra h0
    have h3 : ∀ {z : ℂ}, z ≠ 1 → ‖z‖ = 1 → arg (-z) ∈ Ioo (-Real.pi) Real.pi := fun {z} hz hz' =>
      ⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) (mem_slitPlane_iff_arg.1
        (neg_mem_slitPlane hz' hz)).1⟩
    have h4 := (convex_Ioo (-Real.pi) Real.pi).add_smul_sub_mem (h3 h0 (h.norm_eq_one x))
      (h3 (fun h => h0 (h1 x h)) (h'.norm_eq_one x)) hs
    have h5 : Complex.exp ((arg (-E x) + s • (arg (-E' x) - arg (-E x)) : ℝ) * I) = -1 := by
      rw [ofReal_add, add_mul, Complex.exp_add, hexp (h.norm_eq_one x), neg_mul]
      exact congrArg Neg.neg hx
    have h6 := arg_exp_mul_I (arg (-E x) + s • (arg (-E' x) - arg (-E x)))
    rw [h5, arg_neg_one, toIocMod_eq_self Real.two_pi_pos |>.2 ⟨h4.1, by linarith [h4.2]⟩] at h6
    exact h4.2.ne h6.symm

/-- **Maps with one fibre.**  They differ by the exponential of a function if they agree next to the
fibre over `1`. -/
theorem exists_eq_mul_exp (h : IsCircleMap E) (h' : IsCircleMap E') (h1 : ∀ x, E' x = 1 → E x = 1)
    (h2 : ∀ x, E x = 1 → E' =ᶠ[𝓝 x] E) :
    ∃ f : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ x, E' x = E x * Complex.exp (f x * I) :=
  let ⟨f, hf, h3, _⟩ := h.exists_path h' h1 h2
  ⟨f, hf, h3⟩

end IsCircleMap

/-- The fibre is the surface of its collar. -/
theorem IsCollar.complexity_eq [T2Space N] {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [CompactSpace S] {J : S × ℝ → N} {ρ : ℝ}
    (hJ : IsCollar E J ρ) : complexity E = -eulerCharacteristic S := by
  rw [complexity, eulerCharacteristic_eq_of_homeomorph hJ.nonempty_homeomorph.some]

end FurtherProofs.PropertyP
