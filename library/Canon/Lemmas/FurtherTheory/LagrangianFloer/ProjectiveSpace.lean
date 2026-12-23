/-
Complex projective spaces as complex manifolds.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Complex projective spaces

## Main definitions

* `FurtherTheory.LagrangianFloer.ProjectiveSpace n`: the complex projective space of dimension `n`,
  a complex manifold with the affine charts.
-/

open Set
open scoped Manifold ContDiff LinearAlgebra.Projectivization

noncomputable section

namespace FurtherTheory.LagrangianFloer

/-- The complex projective space of dimension `n`. -/
def ProjectiveSpace (n : ℕ) : Type := ℙ ℂ (Fin (n + 1) → ℂ)

namespace ProjectiveSpace

variable {n : ℕ}

/-- The quotient of two homogeneous coordinates of a point. -/
def ratio (p : ProjectiveSpace n) (k i : Fin (n + 1)) : ℂ :=
  Projectivization.rep p k / Projectivization.rep p i

/-- The vector with coordinate one in one place and given other coordinates. -/
theorem insertNth_ne_zero (i : Fin (n + 1)) (u : Fin n → ℂ) :
    (i.insertNth 1 u : Fin (n + 1) → ℂ) ≠ 0 := fun h => by
  have := congrFun h i
  simp at this

/-- The point whose homogeneous coordinates are one in one place and given elsewhere. -/
def point (i : Fin (n + 1)) (u : Fin n → ℂ) : ProjectiveSpace n :=
  Projectivization.mk ℂ (i.insertNth 1 u) (insertNth_ne_zero i u)

theorem exists_rep_point (i : Fin (n + 1)) (u : Fin n → ℂ) : ∃ a : ℂ, a ≠ 0 ∧
    Projectivization.rep (point i u) = a • (i.insertNth 1 u : Fin (n + 1) → ℂ) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ _ (insertNth_ne_zero i u)
  exact ⟨a, a.ne_zero, ha.symm⟩

/-- The affine chart of the points whose `i`-th homogeneous coordinate is not zero. -/
def affineChart (i : Fin (n + 1)) : PartialEquiv (ProjectiveSpace n) (Fin n → ℂ) where
  toFun p j := ratio p (i.succAbove j) i
  invFun := point i
  source := {p | Projectivization.rep p i ≠ 0}
  target := univ
  map_source' _ _ := trivial
  map_target' u _ := by
    obtain ⟨a, ha, h⟩ := exists_rep_point i u
    simp [h, ha]
  left_inv' p hp := by
    have hp' : Projectivization.rep p i ≠ 0 := hp
    refine ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ (Projectivization.rep_nonzero p)).2
      ⟨(Projectivization.rep p i)⁻¹, ?_⟩).trans (Projectivization.mk_rep p)
    refine (Fin.insertNth_eq_iff.2 ⟨?_, ?_⟩).symm
    · simp [hp']
    · funext j
      simp [ratio, Fin.removeNth, div_eq_inv_mul]
  right_inv' u _ := by
    obtain ⟨a, ha, h⟩ := exists_rep_point i u
    funext j
    simp [ratio, h, ha]

/-- The change of affine coordinates. -/
theorem affineChart_point (i k : Fin (n + 1)) (u : Fin n → ℂ) : affineChart k (point i u) =
    fun j => (i.insertNth 1 u : Fin (n + 1) → ℂ) (k.succAbove j) /
      (i.insertNth 1 u : Fin (n + 1) → ℂ) k := by
  obtain ⟨a, ha, h⟩ := exists_rep_point i u
  funext j
  show Projectivization.rep (point i u) _ / Projectivization.rep (point i u) _ = _
  rw [h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ ha]

/-- The domain of the change of affine coordinates. -/
theorem source_trans (i k : Fin (n + 1)) : ((affineChart i).symm.trans (affineChart k)).source =
    {u | (i.insertNth 1 u : Fin (n + 1) → ℂ) k ≠ 0} := by
  ext u
  obtain ⟨a, ha, h⟩ := exists_rep_point i u
  have : Projectivization.rep (point i u) k ≠ 0 ↔
      (i.insertNth 1 u : Fin (n + 1) → ℂ) k ≠ 0 := by
    simp [h, ha]
  exact (and_iff_right (mem_univ u)).trans this

/-- The homogeneous coordinates are holomorphic in the affine ones. -/
theorem contDiff_insertNth (i k : Fin (n + 1)) :
    ContDiff ℂ ω fun u : Fin n → ℂ => (i.insertNth 1 u : Fin (n + 1) → ℂ) k := by
  induction k using Fin.succAboveCases i with
  | x => simpa using contDiff_const
  | p j => simpa using contDiff_apply ℂ ℂ j

/-- The changes of affine coordinates are holomorphic. -/
theorem contDiffOn_trans (i k : Fin (n + 1)) :
    ContDiffOn ℂ ω ((affineChart i).symm.trans (affineChart k))
      ((affineChart i).symm.trans (affineChart k)).source := by
  rw [source_trans]
  refine contDiffOn_pi.2 fun j => ContDiffOn.congr (f := fun u =>
    (i.insertNth 1 u : Fin (n + 1) → ℂ) (k.succAbove j) / (i.insertNth 1 u : Fin (n + 1) → ℂ) k)
    ((contDiff_insertNth i _).contDiffOn.div (contDiff_insertNth i k).contDiffOn fun u hu => hu)
    fun u _ => congrFun (affineChart_point i k u) j

/-- The affine charts. -/
def core (n : ℕ) : ChartedSpaceCore (Fin n → ℂ) (ProjectiveSpace n) where
  atlas := range affineChart
  chartAt p := affineChart (Function.ne_iff.1 (Projectivization.rep_nonzero p)).choose
  mem_chart_source p := (Function.ne_iff.1 (Projectivization.rep_nonzero p)).choose_spec
  chart_mem_atlas p := mem_range_self _
  open_source := by
    rintro _ _ ⟨i, rfl⟩ ⟨k, rfl⟩
    rw [source_trans]
    exact isOpen_ne_fun (contDiff_insertNth i k).continuous continuous_const
  continuousOn_toFun := by
    rintro _ _ ⟨i, rfl⟩ ⟨k, rfl⟩
    exact (contDiffOn_trans i k).continuousOn

instance : TopologicalSpace (ProjectiveSpace n) := (core n).toTopologicalSpace

instance : ChartedSpace (Fin n → ℂ) (ProjectiveSpace n) := (core n).toChartedSpace

instance : IsManifold 𝓘(ℂ, Fin n → ℂ) ω (ProjectiveSpace n) := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨_, ⟨_, rfl⟩, _, ⟨⟨i, rfl⟩, rfl⟩, rfl⟩ := he
  obtain ⟨_, ⟨_, rfl⟩, _, ⟨⟨k, rfl⟩, rfl⟩, rfl⟩ := he'
  exact (contDiffOn_trans i k).mono fun u hu => hu.1

/-- The affine charts are charts of the manifold. -/
theorem exists_chart (i : Fin (n + 1)) : ∃ e ∈ atlas (Fin n → ℂ) (ProjectiveSpace n),
    e.target = univ ∧ e.symm = point i :=
  ⟨(core n).openPartialHomeomorph (affineChart i) (mem_range_self i),
    mem_iUnion₂.2 ⟨_, mem_range_self i, rfl⟩, rfl, rfl⟩

/-- The affine parametrisations are holomorphic. -/
theorem contMDiff_point (i : Fin (n + 1)) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (point i) := by
  obtain ⟨e, he, ht, hs⟩ := exists_chart i
  rw [← hs, ← contMDiffOn_univ, ← ht]
  exact contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)

/-- The affine parametrisations have injective differentials. -/
theorem injective_mfderiv_point (i : Fin (n + 1)) (u : Fin n → ℂ) :
    Function.Injective (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (point i) u) := by
  obtain ⟨e, he, ht, hs⟩ := exists_chart i
  rw [← hs]
  have h := (mdifferentiable_of_mem_atlas (I := 𝓘(ℂ, Fin n → ℂ)) he).comp_symm_deriv
    (x := u) (ht ▸ mem_univ u)
  exact Function.LeftInverse.injective fun v => congrArg (fun f : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) => f v) h

/-- The change from the coordinates of the first affine chart to those of the second. -/
def change (u : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  Fin.cons (u 0)⁻¹ fun j => u j.succ / u 0

/-- The change of coordinates keeps the points. -/
theorem point_change {u : Fin (n + 1) → ℂ} (hu : u 0 ≠ 0) : point 1 (change u) = point 0 u := by
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(u 0)⁻¹, ?_⟩
  refine (Fin.insertNth_eq_iff.2 ⟨?_, ?_⟩).symm
  · simp [hu]
  · funext j
    induction j using Fin.cases with
    | zero => simp [change, Fin.removeNth]
    | succ j => simp [change, Fin.removeNth, div_eq_inv_mul]

/-- The change of coordinates is differentiable. -/
theorem differentiableAt_change {u : Fin (n + 1) → ℂ} (hu : u 0 ≠ 0) :
    DifferentiableAt ℂ change u := by
  have h0 : DifferentiableAt ℂ (fun u : Fin (n + 1) → ℂ => (u 0)⁻¹) u :=
    (differentiableAt_inv hu).comp u (differentiableAt_apply 0 u)
  refine differentiableAt_pi.2 fun j => ?_
  induction j using Fin.cases with
  | zero => exact h0
  | succ j => exact (differentiableAt_apply j.succ u).mul h0

/-- The derivative of the change of coordinates on the first axis. -/
theorem fderiv_change {z : ℂ} (hz : z ≠ 0) (v : Fin (n + 1) → ℂ) :
    fderiv ℂ change (Pi.single 0 z) v = Fin.cons (-v 0 / z ^ 2) fun j => v j.succ / z := by
  have hd := differentiableAt_change (u := Pi.single (0 : Fin (n + 1)) z) (by simpa using hz)
  rw [← hd.lineDeriv_eq_fderiv]
  refine HasDerivAt.deriv (hasDerivAt_pi.2 fun j => ?_)
  have h0 : HasDerivAt (fun t : ℂ => z + t * v 0) (v 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (v 0)).const_add z
  have hz' : z + 0 * v 0 ≠ 0 := by simpa using hz
  induction j using Fin.cases with
  | zero => simpa [change] using h0.fun_inv hz'
  | succ j =>
    have h1 : HasDerivAt (fun t : ℂ => t * v j.succ) (v j.succ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const (v j.succ)
    have h2 := h1.div h0 hz'
    refine HasDerivAt.congr_deriv (h2.congr_of_eventuallyEq (.of_forall fun t => ?_)) ?_
    · simp [change]
    · simp
      field_simp

/-- The derivatives of the first two affine parametrisations differ by that of the change of
coordinates. -/
theorem mfderiv_point {u : Fin (n + 1) → ℂ} (hu : u 0 ≠ 0) (v : Fin (n + 1) → ℂ) :
    (mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) (point 0) u v : Fin (n + 1) → ℂ) =
      mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) (point 1) (change u)
        (fderiv ℂ change u v) := by
  have h : point 0 =ᶠ[nhds u] point 1 ∘ change :=
    Filter.eventually_of_mem ((isOpen_ne_fun (continuous_apply 0) continuous_const).mem_nhds hu)
      fun w hw => (point_change hw).symm
  have h1 := mfderiv_comp (I := 𝓘(ℂ, Fin (n + 1) → ℂ)) u
    ((contMDiff_point 1).mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℂ, Fin (n + 1) → ℂ)
      𝓘(ℂ, Fin (n + 1) → ℂ) (point 1) (change u)) (differentiableAt_change hu).mdifferentiableAt
  rw [mfderiv_eq_fderiv] at h1
  exact congrArg (fun f : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) => f v) (h.mfderiv_eq.trans h1)

end ProjectiveSpace

end FurtherTheory.LagrangianFloer

end
