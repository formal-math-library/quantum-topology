/-
Stokes' formula for smooth singular chains of dimension three.
-/
import Canon.Lemmas.Analysis.AffineSimplexStokes
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush

/-!
# Stokes' formula for chains of dimension three

The integral of `dη` over a smooth singular chain `B` of dimension three is the integral of `η`
over `∂B`, for a smooth two-form `η`. In particular an exact form has integral zero over every
cycle.

## Main results

* `Manifold.chainIntegral_extDeriv_three`: Stokes' formula.
-/

open CategoryTheory MeasureTheory Set
open scoped Manifold ContDiff Topology

universe u

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- The four faces of the affine simplex of dimension three in coordinates. -/
theorem faceMap_eq (a : Fin 2 → ℝ) :
    AffineSimplex.faceMap 0 a = ![1 - a 0 - a 1, a 0, a 1] ∧
      AffineSimplex.faceMap 1 a = ![0, a 0, a 1] ∧ AffineSimplex.faceMap 2 a = ![a 0, 0, a 1] ∧
        AffineSimplex.faceMap 3 a = ![a 0, a 1, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext l <;> fin_cases l
  all_goals first
    | rfl
    | (show 1 - ∑ m, a m = _
       rw [Fin.sum_univ_two]
       simp
       ring)

/-- The face of the standard simplex of dimension three opposite a vertex, in the coordinates of
the affine simplex. -/
theorem affineSimplex_toStdSimplex_faceMap (i : Fin 4) (a : Fin 2 → ℝ) (ha : a ∈ affineSimplex 2)
    (h : AffineSimplex.faceMap i a ∈ affineSimplex 3) :
    affineSimplex.toStdSimplex ⟨AffineSimplex.faceMap i a, h⟩ =
      stdSimplex.map i.succAbove (affineSimplex.toStdSimplex ⟨a, ha⟩) := by
  refine Subtype.ext (funext fun l => ?_)
  show (Fin.cons (1 - ∑ j, AffineSimplex.faceMap i a j) (AffineSimplex.faceMap i a) :
      Fin 4 → ℝ) l = FunOnFinite.linearMap ℝ ℝ i.succAbove
        (Fin.cons (1 - ∑ j, a j) a : Fin 3 → ℝ) l
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_three]
  obtain ⟨h0, h1, h2, h3⟩ := faceMap_eq a
  rw [show (Fin.cons (1 - ∑ j, a j) a : Fin 3 → ℝ) = AffineSimplex.faceMap 0 a from rfl, h0]
  fin_cases i <;> fin_cases l <;>
    simp [h0, h1, h2, h3, Fin.sum_univ_three, Fin.succAbove] <;> ring

/-- A face of the affine simplex of dimension three lies in it. -/
theorem faceMap_mem_affineSimplex (i : Fin 4) {a : Fin 2 → ℝ} (ha : a ∈ affineSimplex 2) :
    AffineSimplex.faceMap i a ∈ affineSimplex 3 := by
  have hle : (0 : ℝ) ≤ 1 - ∑ l, a l := by linarith [ha.2]
  induction i using Fin.cases with
  | zero =>
    have h := (AffineSimplex.insertNth_mem_iff 0 (1 - ∑ l, a l) a).2 ⟨ha, hle, le_rfl⟩
    simp only [Fin.insertNth_zero] at h
    exact h
  | succ j => exact (AffineSimplex.insertNth_mem_iff j 0 a).2 ⟨ha, le_rfl, hle⟩

/-- The derivative of an affine map of the plane into space. -/
theorem hasFDerivAt_faceMap (i : Fin 4) :
    ∃ D : (Fin 2 → ℝ) →L[ℝ] Fin 3 → ℝ, (∀ a, HasFDerivAt (AffineSimplex.faceMap i) D a) ∧
      ∀ a, D a = AffineSimplex.faceMap i a - AffineSimplex.faceMap i 0 := by
  have hlin : IsLinearMap ℝ fun a => AffineSimplex.faceMap i a - AffineSimplex.faceMap i 0 := by
    obtain ⟨z0, z1, z2, z3⟩ := faceMap_eq 0
    refine ⟨fun a b => funext fun l => ?_, fun c a => funext fun l => ?_⟩
    · obtain ⟨a0, a1, a2, a3⟩ := faceMap_eq a
      obtain ⟨b0, b1, b2, b3⟩ := faceMap_eq b
      obtain ⟨s0, s1, s2, s3⟩ := faceMap_eq (a + b)
      fin_cases i <;> fin_cases l <;>
        simp [a0, a1, a2, a3, b0, b1, b2, b3, s0, s1, s2, s3, z0, z1, z2, z3] <;> ring
    · obtain ⟨a0, a1, a2, a3⟩ := faceMap_eq a
      obtain ⟨s0, s1, s2, s3⟩ := faceMap_eq (c • a)
      fin_cases i <;> fin_cases l <;>
        simp [a0, a1, a2, a3, s0, s1, s2, s3, z0, z1, z2, z3] <;> ring
  let D : (Fin 2 → ℝ) →L[ℝ] Fin 3 → ℝ := LinearMap.toContinuousLinearMap hlin.mk'
  refine ⟨D, fun a => ?_, fun l => rfl⟩
  have h : AffineSimplex.faceMap i = fun a => D a + AffineSimplex.faceMap i 0 :=
    funext fun a => (sub_add_cancel _ _).symm
  rw [h]
  exact D.hasFDerivAt.add_const _

variable [IsManifold I ∞ M]

/-- Stokes' formula on a single simplex of dimension three. -/
theorem SmoothSimplex.integral_extDeriv_three {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : IsSmoothForm I η) (σ : SmoothSimplex I M 3) :
    σ.integral I (extDeriv I η) =
      ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * (σ.comap i.succAbove).integral I η := by
  obtain ⟨V, f, hV, hsub, hf, hσ⟩ := σ.exists_contMDiffOn_affine
  let ξ : (Fin 3 → ℝ) → (Fin 3 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
    fun y => pullback 𝓘(ℝ, Fin 3 → ℝ) I f η y
  have hfy : ∀ y ∈ V, ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, Fin 3 → ℝ) I ∞ f z := fun y hy => by
    filter_upwards [hV.mem_nhds hy] with z hz
    exact (hf z hz).contMDiffAt (hV.mem_nhds hz)
  have hξ : ContDiffOn ℝ ∞ ξ V := fun y hy => by
    have h := contDiffWithinAt_formInChart_pullback (I := 𝓘(ℝ, Fin 3 → ℝ)) (hfy y hy)
      (hη.contDiffWithinAt (f y))
    rw [formInChart_modelSpace] at h
    simp only [modelWithCornersSelf_coe_symm, id_eq, modelWithCornersSelf_coe, range_id,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe] at h
    exact h.mono (subset_univ _)
  have hdξ : ∀ y ∈ V, _root_.extDeriv ξ y =
      pullback 𝓘(ℝ, Fin 3 → ℝ) I f (extDeriv I η) y := fun y hy => by
    refine Eq.trans ?_ (extDeriv_pullback_apply (I := 𝓘(ℝ, Fin 3 → ℝ)) (hfy y hy)
      (hη.differentiableWithinAt (f y)))
    rw [extDeriv_modelSpace]
    simp only [modelWithCornersSelf_coe_symm, id_eq, modelWithCornersSelf_coe, range_id]
    exact (congrFun (extDerivWithin_univ ξ) y).symm
  have hint : σ.integral I (extDeriv I η) =
      ∫ y in affineSimplex 3, _root_.extDeriv ξ y (fun l => Pi.single l (1 : ℝ)) := by
    refine setIntegral_congr_fun (AffineSimplex.isClosed 3).measurableSet fun y hy => ?_
    exact (σ.integrand_eq _ hV hsub hf hσ hy).trans
      (congrArg (fun β : (Fin 3 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ => β fun l => Pi.single l (1 : ℝ))
        (hdξ y (hsub hy)).symm)
  have hface : ∀ i : Fin 4, (σ.comap i.succAbove).integral I η =
      ∫ a in affineSimplex 2, ξ (AffineSimplex.faceMap i a) fun l =>
        AffineSimplex.faceMap i (Pi.single l 1) - AffineSimplex.faceMap i 0 := by
    intro i
    obtain ⟨D, hD, hDe⟩ := hasFDerivAt_faceMap i
    have hA : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ (AffineSimplex.faceMap i) := by
      refine contMDiff_iff_contDiff.2 ?_
      have e : AffineSimplex.faceMap i = fun a => D a + AffineSimplex.faceMap i 0 :=
        funext fun a => by rw [hDe, sub_add_cancel]
      rw [e]
      exact D.contDiff.add contDiff_const
    refine setIntegral_congr_fun (AffineSimplex.isClosed 2).measurableSet fun a ha => ?_
    have hsub' : affineSimplex 2 ⊆ AffineSimplex.faceMap i ⁻¹' V := fun b hb =>
      hsub (faceMap_mem_affineSimplex i hb)
    have hσ' : ∀ b ∈ affineSimplex 2,
        (σ.comap i.succAbove).affine I b = (f ∘ AffineSimplex.faceMap i) b := fun b hb => by
      rw [SmoothSimplex.affine_of_mem _ hb, Function.comp_apply,
        ← hσ _ (faceMap_mem_affineSimplex i hb), σ.affine_of_mem (faceMap_mem_affineSimplex i hb),
        affineSimplex_toStdSimplex_faceMap i b hb]
      rfl
    refine ((σ.comap i.succAbove).integrand_eq η (hV.preimage hA.continuous) hsub'
      (hf.comp hA.contMDiffOn fun _ hb => hb) hσ' ha).trans ?_
    have hm : mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (f ∘ AffineSimplex.faceMap i) a =
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I f (AffineSimplex.faceMap i a)).comp D := by
      have h1 := mfderiv_comp a
        ((hfy _ (hsub' ha)).self_of_nhds.mdifferentiableAt (by simp))
        ((hA a).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv, (hD a).fderiv] at h1
      exact h1
    show (show E [⋀^Fin 2]→L[ℝ] ℝ from η ((f ∘ AffineSimplex.faceMap i) a))
        (fun l => mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (f ∘ AffineSimplex.faceMap i) a (Pi.single l 1)) =
      (show E [⋀^Fin 2]→L[ℝ] ℝ from η (f (AffineSimplex.faceMap i a)))
        (fun l => mfderiv 𝓘(ℝ, Fin 3 → ℝ) I f (AffineSimplex.faceMap i a)
          (AffineSimplex.faceMap i (Pi.single l 1) - AffineSimplex.faceMap i 0))
    refine congrArg (show E [⋀^Fin 2]→L[ℝ] ℝ from η (f (AffineSimplex.faceMap i a))) ?_
    funext l
    rw [← hDe (Pi.single l 1)]
    exact congrArg (fun T : (Fin 2 → ℝ) →L[ℝ] E => T (Pi.single l 1)) hm
  rw [hint]
  refine (AffineSimplex.setIntegral_extDeriv_three hV hsub hξ).trans ?_
  simp only [hface, Fin.sum_univ_succ (n := 3), Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
  · refine setIntegral_congr_fun (AffineSimplex.isClosed 2).measurableSet fun a _ =>
      congrArg (ξ (AffineSimplex.faceMap 0 a)) (funext fun l => funext fun m => ?_)
    obtain ⟨b0, -, -, -⟩ := faceMap_eq (Pi.single l (1 : ℝ))
    obtain ⟨z0, -, -, -⟩ := faceMap_eq 0
    rw [b0, z0]
    fin_cases l <;> fin_cases m <;> simp [AffineSimplex.planeFrame, Fin.succAbove]
  · refine congrArg ((-1 : ℝ) ^ ((j : ℕ) + 1) * ·)
      (setIntegral_congr_fun (AffineSimplex.isClosed 2).measurableSet fun a _ =>
        congrArg (ξ (AffineSimplex.faceMap j.succ a)) (funext fun l => funext fun m => ?_))
    obtain ⟨-, b1, b2, b3⟩ := faceMap_eq (Pi.single l (1 : ℝ))
    obtain ⟨-, z1, z2, z3⟩ := faceMap_eq 0
    fin_cases j <;> fin_cases l <;> fin_cases m <;>
      simp_all [AffineSimplex.planeFrame, Fin.succAbove]

/-- **Stokes' formula**: the integral of `dη` over a chain of dimension three is the integral of
`η` over its boundary. -/
theorem chainIntegral_extDeriv_three {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : IsSmoothForm I η) (B : SmoothSimplex I M 3 →₀ ℤ) :
    chainIntegral I (extDeriv I η) B = chainIntegral I η (chainBoundary 2 B) := by
  induction B using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, map_add, hc, hd]
  | single σ n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul,
      chainBoundary_single, map_sum, chainIntegral_single, σ.integral_extDeriv_three hη]
    congr 1
    rw [Int.cast_one, one_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, chainIntegral_single, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      one_mul]

end Manifold
