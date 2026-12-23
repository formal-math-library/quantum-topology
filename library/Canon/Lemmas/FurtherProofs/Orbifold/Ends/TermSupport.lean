/-
Gradients of perturbations which only see the connection on a part of the slice.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTerm

/-!
# Perturbations on a part of the slice

A perturbation of the Chern-Simons function which only depends on the connection on a closed part of
the slice has no gradient off this part.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.toFun_eq_zero_of_notMem`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- **The gradient of a slice term** vanishes off a closed set if its majorant only depends on the
values in this set. -/
theorem toFun_eq_zero_of_notMem (S : SliceTerm F) {B : Set N} (hB : IsClosed B)
    (hS : DependsOn S.majorant.toFun B) {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F.IsConnection A) {y : N} (hy : y ∉ B) : S.toFun A y = 0 := by
  -- the gradient does not see forms which vanish on `B`
  have h1 {a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnection a) (h0 : ∀ x ∈ B, a x = 0) :
      S.toFun (A + a) = S.toFun A := by
    funext x
    have h1 := S.enorm_mul_sub_le x hA (hA.add ha) QuaternionBundle.isSmooth_one
    have h2 : S.majorant.toFun (fun _ => 0) x = 0 := by
      simpa using congrFun (S.majorant.smul 0 (f := fun _ => 0) measurable_const) x
    rw [hS (y := fun _ => 0) fun z hz => ?_, h2, nonpos_iff_eq_zero, enorm_eq_zero] at h1
    · ext i : 1
      simpa [sub_eq_zero] using congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) h1
    · rw [enorm_eq_zero]
      ext i : 1
      simp [QuaternionBundle.deriv_one, h0 z hz]
  -- so the function is linear along them, and constant as it is bounded
  have h2 {a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnection a) (h0 : ∀ x ∈ B, a x = 0) :
      ∫ x, ⟪S.toFun A x, a x⟫ ∂T.volume = 0 := by
    set c := ∫ x, ⟪S.toFun A x, a x⟫ ∂T.volume
    have h3 (s : ℝ) : HasDerivAt (fun s : ℝ => S.function (A + s • a) - s * c) 0 s := by
      have h4 := S.hasDerivAt_function s (hA.line ha)
      have h5 (x : N) : deriv (fun s : ℝ => (A + s • a) x) s = a x := by
        simpa using (((hasDerivAt_id s).smul_const (a x)).const_add (A x)).deriv
      simp only [h5, h1 (ha.const_smul s) fun x hx => by simp [h0 x hx]] at h4
      refine (h4.sub ((hasDerivAt_id s).mul_const c)).congr_deriv ?_
      rw [one_mul, sub_self]
    have h4 (s : ℝ) := is_const_of_deriv_eq_zero (fun s => (h3 s).differentiableAt)
      (fun s => (h3 s).deriv) s 0
    have h5 (s : ℝ) := S.abs_function_le ((hA.line ha).isConnection s)
    by_contra h0
    have h6 := h4 ((2 * S.bound + 1) / c)
    have h7 := abs_le.1 (h5 0)
    have h8 := abs_le.1 (h5 ((2 * S.bound + 1) / c))
    rw [div_mul_cancel₀ _ h0] at h6
    linarith
  obtain ⟨χ, hχ, h1χ, h0χ, hχ'⟩ := exists_isSmoothFunction_one_nhds I (isClosed_singleton (x := y))
    (t := Bᶜ) (by simpa [hB.isOpen_compl.interior_eq] using hy)
  have h3 := h2 ((S.isConnection hA).smul hχ) fun x hx => by simp [h0χ x (not_not.2 hx)]
  have h4 := (S.isConnection hA).1.contMDiff_inner ((S.isConnection hA).smul hχ).1
  have h5 (x : N) : 0 ≤ ⟪S.toFun A x, χ x • S.toFun A x⟫ := by
    rw [real_inner_smul_right]
    exact mul_nonneg (hχ' x).1 real_inner_self_nonneg
  have h6 := (integral_eq_zero_iff_of_nonneg h5 (h4.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).1 h3
  have h7 : ⟪S.toFun A y, χ y • S.toFun A y⟫ = 0 :=
    congrFun ((h4.continuous.ae_eq_iff_eq _ continuous_const).1 h6) y
  rwa [h1χ.self_of_nhdsSet y rfl, one_smul, inner_self_eq_zero] at h7

end FurtherProofs.Orbifold.SliceTerm
