/-
Hopf maps which differ by positive factors.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic

/-!
# Positive factors of Hopf maps

The two functions of a Hopf map may be multiplied by positive functions.  The orbifold and the
bundle are the same then, and so are the identifications of the fibres with the quaternions.

## Main results

* `FurtherProofs.Orbifold.IsHopfSpace.smul`
* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfBy.smul`
-/

open scoped Manifold ContDiff Quaternion
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- Positive multiples of a root have its sign. -/
theorem rootSign_smul {c : ℝ} (hc : 0 < c) (u : ℂ) : rootSign (c • u) = rootSign u := by
  simp [rootSign, hc, hc.ne']

/-- Positive square roots depend smoothly on positive numbers. -/
private theorem contDiffAt_sqrt_smul {p : (ℝ × ℝ) × ℂ × ℂ} (h : 0 < p.1.1 ∧ 0 < p.1.2) :
    ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℂ × ℂ => (√p.1.1 • p.2.1, √p.1.2 • p.2.2)) p :=
  ((contDiffAt_fst.fst.sqrt h.1.ne').smul contDiffAt_snd.fst).prodMk
    ((contDiffAt_fst.snd.sqrt h.2.ne').smul contDiffAt_snd.snd)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {ψ : X → ℂ × ℂ} {c : X → ℝ × ℝ}

/-- The square roots of positive multiples. -/
theorem IsRoot.smul {W : Set (Cover I X)} {r : Cover I X → ℂ × ℂ} (h : IsRoot I ψ W r)
    (hc : ContMDiff I 𝓘(ℝ, ℝ × ℝ) ∞ fun y : Cover I X => c (proj y))
    (h0 : ∀ x, 0 < (c x).1 ∧ 0 < (c x).2) :
    IsRoot I (fun x => ((c x).1 • (ψ x).1, (c x).2 • (ψ x).2)) W
      fun y => (√(c (proj y)).1 • (r y).1, √(c (proj y)).2 • (r y).2) where
  isOpen := h.isOpen
  contMDiffOn y hy := (contDiffAt_sqrt_smul (h0 _)).comp_contMDiffWithinAt
    (f := fun y => (c (proj y), r y)) ((hc y).contMDiffWithinAt.prodMk_space (h.contMDiffOn y hy))
  sq_eq {y} hy := by
    rw [smul_pow, smul_pow, Real.sq_sqrt (h0 _).1.le, Real.sq_sqrt (h0 _).2.le, ← h.sq_eq hy]

/-- **The orbifold** of positive multiples. -/
theorem IsHopfSpace.smul [ChartedSpace H X] (h : IsHopfSpace I ψ)
    (hc : ContMDiff I 𝓘(ℝ, ℝ × ℝ) ∞ c) (h0 : ∀ x, 0 < (c x).1 ∧ 0 < (c x).2) :
    IsHopfSpace I fun x => ((c x).1 • (ψ x).1, (c x).2 • (ψ x).2) where
  contMDiff_proj := h.contMDiff_proj
  mem_regular_iff {y} := by
    rw [h.mem_regular_iff, smul_ne_zero_iff_right (h0 _).1.ne', smul_ne_zero_iff_right (h0 _).2.ne']
  exists_isRoot y := by
    obtain ⟨W, r, hy, hr, hi⟩ := h.exists_isRoot y
    have h1 := hr.smul (hc.comp h.contMDiff_proj) h0
    refine ⟨W, _, hy, h1, fun z hz => ?_⟩
    set s : Cover I X → ℂ × ℂ := fun y => (√(c (proj y)).1 • (r y).1, √(c (proj y)).2 • (r y).2)
    -- the old roots in terms of the new ones
    let g (p : X × ℂ × ℂ) : X × ℂ × ℂ := (p.1, √(c p.1).1⁻¹ • p.2.1, √(c p.1).2⁻¹ • p.2.2)
    have h2 {a : ℝ} (ha : 0 < a) (u : ℂ) : √a⁻¹ • √a • u = u := by
      rw [smul_smul, ← Real.sqrt_mul (inv_nonneg.2 ha.le), inv_mul_cancel₀ ha.ne', Real.sqrt_one,
        one_smul]
    have h3 : (fun z => (proj z, r z)) = g ∘ fun z => (proj z, s z) := funext fun z =>
      Prod.ext rfl (Prod.ext (h2 (h0 _).1 _).symm (h2 (h0 _).2 _).symm)
    have h4 : ContMDiffAt (I.prod 𝓘(ℝ, ℂ × ℂ)) (I.prod 𝓘(ℝ, ℂ × ℂ)) ∞ g (proj z, s z) := by
      have h5 : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ (fun x => ((c x).1⁻¹, (c x).2⁻¹)) (proj z) :=
        ((contDiffAt_fst.inv (h0 _).1.ne').prodMk
          (contDiffAt_snd.inv (h0 _).2.ne')).comp_contMDiffAt (hc _)
      exact contMDiffAt_fst.prodMk ((contDiffAt_sqrt_smul
        ⟨inv_pos.2 (h0 _).1, inv_pos.2 (h0 _).2⟩).comp_contMDiffAt
          ((h5.comp (proj z, s z) contMDiffAt_fst).prodMk_space contMDiffAt_snd))
    have h5 := hi z hz
    rw [h3, mfderiv_comp (I' := I.prod 𝓘(ℝ, ℂ × ℂ)) z (h4.mdifferentiableAt (by simp))
      ((h.contMDiff_proj.mdifferentiableAt (by simp)).prodMk
        ((h1.contMDiffOn.contMDiffAt (h1.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)))] at h5
    exact .of_comp h5

variable {n : ℕ} {T : MetricFrame I X n}

/-- **The bundle** of positive multiples. -/
theorem QuaternionBundle.IsHopfBy.smul {F : QuaternionBundle T} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h : F.IsHopfBy ψ U) (hc : ContMDiff I 𝓘(ℝ, ℝ × ℝ) ∞ fun y : Cover I X => c (proj y))
    (h0 : ∀ x, 0 < (c x).1 ∧ 0 < (c x).2) :
    F.IsHopfBy (fun x => ((c x).1 • (ψ x).1, (c x).2 • (ψ x).2)) U where
  map_mul := h.map_mul
  exists_frame x := by
    obtain ⟨W, r, V, hx, hr, hV, hVU⟩ := h.exists_frame x
    refine ⟨W, _, V, hx, hr.smul hc h0, hV, fun y hy hy' => ?_⟩
    rw [hVU y hy hy', rootSign_smul (Real.sqrt_pos.2 (h0 _).1),
      rootSign_smul (Real.sqrt_pos.2 (h0 _).2)]

end FurtherProofs.Orbifold

end
