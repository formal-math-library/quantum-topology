/-
Almost complex structures on `ℂ³` that are bent near the origin.
-/
import Canon.Lemmas.Manifold.AlmostComplexShear
import Canon.Lemmas.FurtherProofs.SkeinCount.DiscMaps
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Bent complex structures

The endomorphisms `i + c N` of `ℂ³`, where `N v = (0, conj v₁, 0)`, are complex structures.  A bump
function about the origin vanishes near the Lagrangian cylinder, one about `(2i, 0, 0)` near `ℝ³`.
-/

open Set Bundle
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace SkeinCount.BentStructure

open DiscMaps SkeinsOnBranes

/-- The map `v ↦ (0, conj v₁, 0)` of `ℂ³`. -/
def bend : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ :=
  (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) 1).comp
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj 0))

/-- The structure `i + c N`, where `N v = (0, conj v₁, 0)`. -/
def bent (c : ℝ) : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ := Flat.mulI + c • bend

/-- The bent structure in coordinates. -/
theorem bent_apply (c : ℝ) (v : Fin 3 → ℂ) :
    bent c v = Complex.I • v + c • (Pi.single 1 (conj (v 0)) : Fin 3 → ℂ) := rfl

/-- Without bending the structure is multiplication by `i`. -/
theorem bent_zero : bent 0 = Flat.mulI :=
  ContinuousLinearMap.ext fun v => by rw [bent_apply, zero_smul, add_zero, Flat.mulI_apply]

/-- The bent structure has the square `-1`. -/
theorem bent_bent (c : ℝ) : (bent c).comp (bent c) = -ContinuousLinearMap.id ℝ (Fin 3 → ℂ) := by
  ext v k
  rw [ContinuousLinearMap.comp_apply, bent_apply, bent_apply]
  fin_cases k
  · simp [← mul_assoc]
  · simp [← mul_assoc, Complex.conj_I]
    ring
  · simp [← mul_assoc]

/-- How the bent structure acts on the first axis. -/
theorem bent_axis (c : ℝ) (z : ℂ) :
    bent c (axis z) = axis (z * Complex.I) + c • (Pi.single 1 (conj z) : Fin 3 → ℂ) := by
  rw [bent_apply]
  congr 1
  rw [mul_comm, ← smul_eq_mul, map_smul]

/-- Different parameters give different structures. -/
theorem bent_injective : Function.Injective bent := fun a b h => by
  have h1 := congrFun (DFunLike.congr_fun h (axis 1)) 1
  rw [bent_axis, bent_axis] at h1
  simpa [axis] using h1

/-- The square of the norm is the sum of the squares of the moduli. -/
theorem symplectic_complexStructure (x v : Fin 3 → ℂ) :
    Flat.symplectic.toFun x ![v, Flat.complexStructure x v] = ∑ k, ‖v k‖ ^ 2 := by
  refine (Flat.form_apply v (Complex.I • v)).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp

/-- The square of the norm of `(bent a - bent b) v`. -/
theorem symplectic_bent_sub_bent (a b : ℝ) (x v : Fin 3 → ℂ) :
    Flat.symplectic.toFun x
      ![(bent a - bent b) v, Flat.complexStructure x ((bent a - bent b) v)] =
        (a - b) ^ 2 * ‖v 0‖ ^ 2 := by
  have h : (bent a - bent b) v = (a - b) • (Pi.single 1 (conj (v 0)) : Fin 3 → ℂ) := by
    rw [sub_apply, bent_apply, bent_apply, sub_smul]
    abel
  rw [h, symplectic_complexStructure]
  simp only [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp [Fin.sum_univ_three]

/-- The symplectic form on the complex line of a vector for the bent structure. -/
theorem form_bent (c : ℝ) (v : Fin 3 → ℂ) : Flat.form ![v, bent c v] =
    ∑ k, ‖v k‖ ^ 2 - c * ((v 1).re * (v 0).im + (v 1).im * (v 0).re) := by
  rw [← symplectic_complexStructure 0 v]
  show _ = Flat.form ![v, Complex.I • v] - _
  rw [bent_apply, Flat.form_apply, Flat.form_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp
  ring

/-- A bound for the change of the symplectic form on a complex line. -/
theorem two_mul_abs_le (v : Fin 3 → ℂ) :
    2 * |(v 1).re * (v 0).im + (v 1).im * (v 0).re| ≤ ∑ k, ‖v k‖ ^ 2 := by
  rw [Fin.sum_univ_three, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply, Complex.normSq_apply, ← abs_two, ← abs_mul]
  refine abs_le.2 ⟨?_, ?_⟩
  · nlinarith [sq_nonneg ((v 1).re + (v 0).im), sq_nonneg ((v 1).im + (v 0).re),
      mul_self_nonneg (v 2).re, mul_self_nonneg (v 2).im]
  · nlinarith [sq_nonneg ((v 1).re - (v 0).im), sq_nonneg ((v 1).im - (v 0).re),
      mul_self_nonneg (v 2).re, mul_self_nonneg (v 2).im]

/-- Structures that are bent by a smooth function are almost complex. -/
theorem isAlmostComplexStructure_bentField {c : (Fin 3 → ℂ) → ℝ} (hs : ContDiff ℝ ∞ c) :
    IsAlmostComplexStructure fun x : Fin 3 → ℂ =>
      (bent (c x) : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x) where
  comp_self _ := bent_bent _
  contMDiff x := (contMDiffAt_endSection_model_iff _ x).2
    ((contDiff_const.add (contDiff_id.smul contDiff_const) :
      ContDiff ℝ ∞ bent).comp hs).contDiffAt

/-- Structures that are bent by at most one are tame. -/
theorem isTamed_bent {c : (Fin 3 → ℂ) → ℝ} (hs : ContDiff ℝ ∞ c) (hc : ∀ x, |c x| ≤ 1) :
    Flat.symplectic.IsTamed fun x => bent (c x) :=
  ⟨isAlmostComplexStructure_bentField hs, fun x (v : Fin 3 → ℂ) hv => by
    have h1 := (Flat.isTamed x v hv).trans_eq (symplectic_complexStructure x v)
    have h2 : c x * ((v 1).re * (v 0).im + (v 1).im * (v 0).re) ≤
        |(v 1).re * (v 0).im + (v 1).im * (v 0).re| :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _) (hc x)))
    show 0 < Flat.form ![v, bent (c x) v]
    rw [form_bent]
    linarith [two_mul_abs_le v]⟩

/-- A smooth function that is one near the origin and vanishes off the ball of radius a half. -/
def bump : ContDiffBump (0 : Fin 3 → ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The bump function is one at the origin. -/
theorem bump_zero : bump 0 = 1 :=
  bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)

/-- Bent by two at the origin the structure is not tame. -/
theorem not_isTamed_bent : ¬ Flat.symplectic.IsTamed fun x => bent (2 * bump x) := fun h => by
  have h1 : 0 < Flat.form ![![1, Complex.I, 0], bent (2 * bump 0) ![1, Complex.I, 0]] :=
    h.pos 0 ![1, Complex.I, 0] fun h => one_ne_zero (congrFun h 0)
  rw [Flat.form_apply, bent_apply, bump_zero, Fin.sum_univ_three] at h1
  norm_num [show ![1, Complex.I, 0] 2 = 0 from rfl, show ![Complex.I, -1, 0] 2 = 0 from rfl,
    Pi.single_apply] at h1

/-- The support of the bump function misses the cylinder. -/
theorem disjoint_cylinder : Disjoint (Metric.closedBall (0 : Fin 3 → ℂ) (1 / 2)) cylinder :=
  Set.disjoint_left.2 fun z hz hc => by
    have := (norm_le_pi_norm z 0).trans (mem_closedBall_zero_iff.1 hz)
    rw [hc.1] at this
    norm_num at this

/-- A smooth function that is one near the point `(2i, 0, 0)` and vanishes off the ball of radius a
half. -/
def raisedBump : ContDiffBump (axis (2 * Complex.I)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- Its support misses `ℝ³`. -/
theorem disjoint_range_real :
    Disjoint (Metric.closedBall (axis (2 * Complex.I)) (1 / 2)) (range Flat.real) :=
  Set.disjoint_left.2 fun z hz ⟨x, hx⟩ => by
    have h1 := (Complex.abs_im_le_norm _).trans
      ((norm_le_pi_norm _ 0).trans (mem_closedBall_iff_norm.1 hz))
    rw [← hx] at h1
    norm_num [axis, Flat.real_apply] at h1

/-- Families of bent structures are smooth. -/
theorem contMDiff_bent {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    {c : S × (Fin 3 → ℂ) → ℝ} (hc : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, Fin 3 → ℂ)) 𝓘(ℝ, ℝ) ∞ c) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, Fin 3 → ℂ))
      (𝓘(ℝ, Fin 3 → ℂ).prod 𝓘(ℝ, (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ)) ∞
      fun q : S × (Fin 3 → ℂ) => TotalSpace.mk' (E := fun x : Fin 3 → ℂ =>
        TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x)
          ((Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ) q.2 (bent (c q)) := fun q => by
  have h : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin 3 → ℂ)) 𝓘(ℝ, (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ) ∞
      (fun q => bent (c q)) q :=
    (contDiff_const.add (contDiff_id.smul contDiff_const) :
      ContDiff ℝ ∞ bent).contMDiff.contMDiffAt.comp q (hc q)
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_snd, h.congr_of_eventuallyEq (.of_eq (funext fun r => ?_))⟩
  ext v
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    TangentBundle.continuousLinearMapAt_model_space, TangentBundle.symmL_model_space]
  rfl

end SkeinCount.BentStructure
