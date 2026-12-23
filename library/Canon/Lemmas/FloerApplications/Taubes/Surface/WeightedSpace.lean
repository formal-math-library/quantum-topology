/-
Functions with weights on a punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.TameGrowth
import Canon.Lemmas.FloerApplications.Taubes.Surface.Index
import Canon.Lemmas.FloerApplications.Taubes.Surface.WeightedSolution

/-!
# Weights on a punctured surface

Let `H` be a height on a punctured surface.  The multiplication by `exp (-H)` carries the functions
that grow like `exp H` to the functions on which the operators of Cauchy–Riemann type act.  So the
index of an operator on the functions with a weight is the index of another operator, whose limits
differ by the slopes of the height.

## Main definition

* `FarFloer.Taubes.weightedSpace v σ H`: the functions with the weight `exp H`.

## Main results

* `FarFloer.Taubes.mem_weightedSpace_iff`: the functions with a weight on the half-cylinders.
* `FarFloer.Taubes.hasSurfaceIndex_add_height_iff`: the index on functions with a weight.
-/

universe u

open Asymptotics Complex EmbeddedContact Filter Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {f g : v.Domain → ℂ} {p : v.Domain} {s : ℤˣ}
  {a H : v.Domain → ℝ}

theorem eventually_nhdsNE_iff_atTop [T1Space v.Domain] {P : v.Domain → Prop} (s : ℤˣ) :
    (∀ᶠ z in 𝓝[≠] p, P z) ↔ ∀ᶠ x in atTop, ∀ t, P (halfCylinder v p s x t) := by
  rw [eventually_nhdsNE_iff s, atTop_basis_Ioi.eventually_iff]
  simp

theorem isBigO_exp_iff_hasGrowth [T1Space v.Domain] (c : ℝ) :
    (f =O[𝓝[≠] p] fun z => Real.exp (-c * (endCoordinate v p s z).re)) ↔
      HasGrowth (-((s : ℤ) * c)) fun x t => f (halfCylinder v p s x t) := by
  rw [isBigO_exp_iff, HasGrowth]
  refine exists_congr fun C => ?_
  rw [atTop_basis_Ioi.eventually_iff]
  simp

/-- The functions on which the operators act, on the half-cylinders. -/
theorem mem_surfaceSpace_iff [T1Space v.Domain] : f ∈ surfaceSpace v σ ↔
    (∀ p ∈ v.punctures, f p = 0) ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior ∧
      ∀ p ∈ v.punctures, IsTame (σ p) 0 fun x t => f (halfCylinder v p (σ p) x t) := by
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun p _ => ?_
  simp only [isBigO_exp_iff_hasGrowth]
  refine and_congr (imp_congr_right fun hs => ?_) (imp_congr_right fun hs => ?_) <;> simp [hs]

/-- The multiplication by `exp (-H)`. -/
def expWeight (H : v.Domain → ℝ) : (v.Domain → ℂ) ≃ₗ[ℝ] (v.Domain → ℂ) :=
  LinearEquiv.piCongrRight fun z =>
    LinearEquiv.smulOfNeZero ℝ ℂ (Real.exp (-H z)) (Real.exp_ne_zero _)

theorem expWeight_apply (f : v.Domain → ℂ) (z : v.Domain) :
    expWeight H f z = Real.exp (-H z) • f z := rfl

variable (v σ H) in
/-- The functions that grow like the functions on which the operators act times `exp H`. -/
def weightedSpace : Submodule ℝ (v.Domain → ℂ) := (surfaceSpace v σ).comap (expWeight H).toLinearMap

theorem mem_weightedSpace_iff [T1Space v.Domain] (hH : IsHeight v σ a H) :
    f ∈ weightedSpace v σ H ↔ (∀ p ∈ v.punctures, f p = 0) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior ∧ ∀ p ∈ v.punctures,
        IsTame (σ p) ((σ p : ℤ) * a p) fun x t => f (halfCylinder v p (σ p) x t) := by
  rw [weightedSpace, Submodule.mem_comap]
  refine mem_surfaceSpace_iff.trans (and_congr ?_ (and_congr ?_ (forall₂_congr fun p hp => ?_)))
  · exact forall₂_congr fun p _ => smul_eq_zero_iff_right (Real.exp_ne_zero _)
  · have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.exp := Real.contDiff_exp.contMDiff
    refine ⟨fun h => ?_, fun h => (h1.comp_contMDiffOn hH.contMDiffOn.neg).smul h⟩
    refine ((h1.comp_contMDiffOn hH.contMDiffOn).smul h).congr fun z _ => ?_
    change f z = Real.exp (H z) • Real.exp (-H z) • f z
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  · have h1 : ∀ᶠ x in atTop, ∀ t, ‖expWeight H f (halfCylinder v p (σ p) x t)‖ =
        ‖Real.exp (-((σ p : ℤ) * a p * x)) • f (halfCylinder v p (σ p) x t)‖ := by
      obtain ⟨R, hR⟩ := exists_endCoordinate_halfCylinder v p (σ p)
      filter_upwards [(eventually_nhdsNE_iff_atTop (σ p)).1 (hH.eventually_eq p hp),
        eventually_gt_atTop R] with x h1 h2 t
      obtain ⟨n, hn⟩ := hR x h2 t
      rw [expWeight_apply, h1, hn]
      congr 4
      simp
      ring
    refine (isTame_congr h1).trans ?_
    simp only [IsTame, hasGrowth_exp_smul]
    refine and_congr (imp_congr_right fun hs => ?_) (imp_congr_right fun hs => ?_)
    · simp [sub_eq_add_neg, add_comm]
    · simp [add_comm]

/-- The operator with weights. -/
theorem surfaceOperator_expWeight [T1Space v.Domain]
    (hH : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H v.interior)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior) :
    surfaceOperator v X
      (fun z => T z + ContinuousLinearMap.mul ℝ ℂ (surfaceOperator v X 0 (fun z => (H z : ℂ)) z))
        (expWeight H f) = expWeight H (surfaceOperator v X T f) := by
  refine (surfaceOperator_exp_neg_smul hH hf).trans ?_
  simp only [neg_add_cancel_comm_assoc]
  rfl

/-- **The index on functions with weights.** -/
theorem hasSurfaceIndex_add_height_iff [T1Space v.Domain] (hH : IsHeight v σ a H) {n : ℤ} :
    HasSurfaceIndex v σ X
      (fun z => T z + ContinuousLinearMap.mul ℝ ℂ (surfaceOperator v X 0 (fun z => (H z : ℂ)) z))
        n ↔ HasIndexOn (weightedSpace v σ H) (surfaceOperator v X T) n :=
  hasSurfaceIndex_iff.trans (hasIndexOn_congr (isLinearMap_surfaceOperator fun _ hf =>
    ((mem_weightedSpace_iff hH).1 hf).2.1) (isLinearMap_surfaceOperator (W := surfaceSpace v σ)
      fun _ hf => hf.2.1) (expWeight H) (fun _ => Iff.rfl) fun _ hf =>
        surfaceOperator_expWeight hH.contMDiffOn ((mem_weightedSpace_iff hH).1 hf).2.1).symm

/-- The slopes of the height are added to the limits of the potential. -/
theorem IsSurfacePotential.add_height [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hX : IsSurfaceField v σ l X) {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    (hT : IsSurfacePotential v σ l T A) (hH : IsHeight v σ a H) :
    IsSurfacePotential v σ l
      (fun z => T z + ContinuousLinearMap.mul ℝ ℂ (surfaceOperator v X 0 (fun z => (H z : ℂ)) z))
      fun p t => A p t + a p • .id ℝ ℂ := by
  have h1 := contMDiffOn_surfaceOperator (T := 0) (fun _ => exists_isCoordinate hX)
    contMDiffOn_const (ofRealCLM.contMDiff.comp_contMDiffOn hH.contMDiffOn)
  refine ⟨hT.contMDiffOn.add ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn h1),
    fun p hp => (hT.isSymmetricLoop p hp).add_smul_id _, fun p hp => (hT.tendsto p hp).congr' ?_⟩
  filter_upwards [hH.eventually_surfaceOperator hX hp] with z hz
  have h2 : endTurn v p (σ p) (l p) z * conj (endTurn v p (σ p) (l p) z) = 1 := by
    rw [mul_conj', norm_endTurn, ofReal_one, one_pow]
  rw [hz]
  ext1 w
  simp
  linear_combination -(a p * w) * h2

/-- The growth at a puncture depends on the function near the puncture. -/
theorem isTame_congr_nhdsNE [T1Space v.Domain] {c : ℝ} (h : f =ᶠ[𝓝[≠] p] g) :
    IsTame s c (fun x t => f (halfCylinder v p s x t)) ↔
      IsTame s c fun x t => g (halfCylinder v p s x t) :=
  isTame_congr <| ((eventually_nhdsNE_iff_atTop s).1 h).mono fun _ hx t => congrArg norm (hx t)

end FarFloer.Taubes
