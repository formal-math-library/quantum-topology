/-
Twice the Kähler form of the resolved conifold is not asymptotic to the form of the cone.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldStructures

/-!
# Twice the standard form

The factor of the symplectisation is `e ^ s` for the form of the cone.  For twice a form that is
asymptotic to it the factor is `2 e ^ s`, so this one is not asymptotic to it.

## Main result

* `SkeinCount.not_isAsymptoticToConeForm_of_twice`: twice the standard form is not asymptotic to the
  form of the cone.
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest Filter Real Set
open scoped Topology

namespace SkeinCount

/-- A form that is twice the standard form on the resolved conifold is not asymptotic to the form of
the cone. -/
theorem not_isAsymptoticToConeForm_of_twice {c : ℝ} {η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ y, ∀ v ∈ resolvedConifoldTangent y, ∀ w ∈ resolvedConifoldTangent y,
      η y ![v, w] = 2 * standardForm c y ![v, w]) : ¬ IsAsymptoticToConeForm η := by
  rintro ⟨ε, hε, h1⟩
  obtain ⟨δ, hδ, h2⟩ := standardForm_isAsymptotic c
  obtain ⟨C, hC⟩ := h1 0
  obtain ⟨D, hD⟩ := h2 0
  let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i => EuclideanSpace.single i 1
  have ha : (e 0, e 1) ∈ cotangentSphere := by
    constructor <;> simp [e, EuclideanSpace.inner_single_left]
  let u : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (0, e 2)
  let v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (e 2, 0)
  have hn : ‖u‖ = 1 ∧ ‖v‖ = 1 := by simp [u, v, e, Prod.norm_def]
  have key : ∀ s, 0 ≤ s → exp s ≤ C * exp ((1 - ε) * s) + 2 * (D * exp ((1 - δ) * s)) := by
    intro s hs
    let L : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ]
        EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
      (ContinuousLinearMap.fst ℝ _ _).prod (exp s • ContinuousLinearMap.snd ℝ _ _)
    have hL : liouvilleFlow s = L := rfl
    have has : L (e 0, e 1) ∈ cotangentSphere := by
      constructor <;> simp [L, e, EuclideanSpace.inner_single_left, inner_smul_right]
    have hsp : (L (e 0, e 1)).2 ≠ 0 :=
      smul_ne_zero (exp_pos s).ne' fun h => by simpa [e] using congrArg (fun x => x 1) h
    have htu : L u ∈ cotangentSphereTangent (L (e 0, e 1)) := by
      simp [L, u, e, cotangentSphereTangent, EuclideanSpace.inner_single_left, inner_smul_right]
    have htv : L v ∈ cotangentSphereTangent (L (e 0, e 1)) := by
      simp [L, v, e, cotangentSphereTangent, EuclideanSpace.inner_single_left, inner_smul_right]
    have hval : exp s = pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy η) (e 0, e 1) ![u, v]
        - 2 * pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy (standardForm c)) (e 0, e 1)
          ![u, v] := by
      rw [pullbackTwoForm_apply, pullbackTwoForm_apply, hL, L.fderiv,
        conifoldDiscrepancy_tangent _ has hsp htu htv,
        conifoldDiscrepancy_tangent _ has hsp htu htv, h _ _
          (fderiv_conifoldMap_mem has hsp htu) _ (fderiv_conifoldMap_mem has hsp htv),
        canonicalForm_apply]
      simp [L, u, v, e, inner_smul_left]
      ring
    have hle : ∀ {α : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
        (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) [⋀^Fin 2]→L[ℝ] ℝ} {r : ℝ},
        ‖iteratedFDeriv ℝ 0 α (e 0, e 1)‖ ≤ r → |α (e 0, e 1) ![u, v]| ≤ r := fun {α r} hr => by
      rw [norm_iteratedFDeriv_zero] at hr
      have h3 := (α (e 0, e 1)).le_opNorm ![u, v]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hn.1, hn.2, mul_one,
        norm_eq_abs] at h3
      exact h3.trans hr
    have h3 := abs_le.1 (hle (hC s hs (e 0, e 1) ha (by simp [e])))
    have h4 := abs_le.1 (hle (hD s hs (e 0, e 1) ha (by simp [e])))
    linarith [h3.2, h4.1]
  have hlim : ∀ {r : ℝ}, 0 < r → Tendsto (fun s : ℝ => exp (-(r * s))) atTop (𝓝 0) := fun hr =>
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)
  have h0 := ((hlim hε).const_mul C).add (((hlim hδ).const_mul D).const_mul 2)
  have h1 := ge_of_tendsto h0 (b := 1) <| (eventually_ge_atTop (0 : ℝ)).mono fun s hs => by
    have h3 := key s hs
    rw [sub_mul, one_mul, sub_mul, one_mul, sub_eq_add_neg, sub_eq_add_neg, exp_add, exp_add] at h3
    refine le_of_mul_le_mul_left ?_ (exp_pos s)
    linarith
  norm_num at h1

end SkeinCount
