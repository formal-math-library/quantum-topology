/-
A flat disc and round spheres in the half-space of dimension four.
-/
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.TopologicalFour.Immersion.HalfSpaceModels
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# A flat disc and round spheres in the half-space of dimension four

* `Published3.Links.FourManifold.flatDisc`: the plane `u ↦ (3, u₀, u₁, a)`, a unit disc of which is
  meant.
* `Published3.Links.FourManifold.crossingSphere`: the sphere `y ↦ (3 + y₀, c + y₁, 0, a + y₂)`.
* `Published3.Links.FourManifold.tangentSphere`: the sphere `y ↦ (4 + y₀, y₁, y₂, 0)`, which
  touches the plane.

The plane and the crossing sphere for the same `a` meet where `u = (c ± 1, 0)`.

* `Published3.Links.FourManifold.bentDisc`, `Published3.Links.FourManifold.bentSphere`: a plane and
  a sphere which are bent along a curve, and so are not smooth.
-/

open scoped Manifold ContDiff
open Function TopologicalFour.HalfSpaceModels

noncomputable section

namespace Published3.Links.FourManifold

/-- The plane `u ↦ (3, u₀, u₁, a)` in the half-space. -/
def flatDisc (a : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : EuclideanHalfSpace 4 :=
  ⟨!₂[3, u 0, u 1, a], by simp⟩

/-- The linear part `u ↦ (0, u₀, u₁, 0)` of the plane. -/
def flatDeriv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => !₂[0, u 0, u 1, 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c u => by ext i; fin_cases i <;> simp }

theorem flatDeriv_apply (u : EuclideanSpace ℝ (Fin 2)) : flatDeriv u = !₂[0, u 0, u 1, 0] := rfl

theorem hasMFDerivAt_flatDisc (a : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    HasMFDerivAt (𝓡 2) (𝓡∂ 4) (flatDisc a) u flatDeriv := by
  refine hasMFDerivAt_of_val ?_
  rw [show (fun x => (flatDisc a x).1) = fun x => !₂[3, 0, 0, a] + flatDeriv x from
    funext fun x => by ext i; fin_cases i <;> simp [flatDisc, flatDeriv_apply]]
  exact (flatDeriv.hasFDerivAt.const_add _).hasMFDerivAt

/-- The plane is smooth. -/
theorem contMDiff_flatDisc (a : ℝ) : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ (flatDisc a) := by
  refine contMDiff_of_val ?_
  rw [show (fun x => (flatDisc a x).1) = fun x => !₂[3, 0, 0, a] + flatDeriv x from
    funext fun x => by ext i; fin_cases i <;> simp [flatDisc, flatDeriv_apply]]
  exact (contDiff_const.add flatDeriv.contDiff).contMDiff

/-- The round sphere `y ↦ (3 + y₀, c + y₁, 0, a + y₂)` in the half-space. -/
def crossingSphere (c a : ℝ) (y : Sphere) : EuclideanHalfSpace 4 :=
  ⟨!₂[3 + y.1 0, c + y.1 1, 0, a + y.1 2], by
    have := sq_le_one y 0
    simp only [Matrix.cons_val_zero]
    nlinarith⟩

/-- The linear part `y ↦ (y₀, y₁, 0, y₂)` of the crossing sphere. -/
def crossingDeriv : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => !₂[u 0, u 1, 0, u 2]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c u => by ext i; fin_cases i <;> simp }

theorem crossingDeriv_apply (u : EuclideanSpace ℝ (Fin 3)) :
    crossingDeriv u = !₂[u 0, u 1, 0, u 2] := rfl

theorem hasMFDerivAt_crossingSphere (c a : ℝ) (y : Sphere) :
    HasMFDerivAt (𝓡 2) (𝓡∂ 4) (crossingSphere c a) y (crossingDeriv.comp (inclusionDeriv y)) := by
  have := fact_finrank
  refine hasMFDerivAt_of_val ?_
  rw [show (fun x => (crossingSphere c a x).1) =
    (fun x => !₂[3, c, 0, a] + crossingDeriv x) ∘ Subtype.val from
    funext fun x => by ext i; fin_cases i <;> simp [crossingSphere, crossingDeriv_apply]]
  exact ((crossingDeriv.hasFDerivAt.const_add _).hasMFDerivAt).comp y
    ((contMDiff_coe_sphere (n := 2) (m := ∞) y).mdifferentiableAt (by simp)).hasMFDerivAt

/-- The crossing sphere is smooth. -/
theorem contMDiff_crossingSphere (c a : ℝ) : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ (crossingSphere c a) := by
  have := fact_finrank
  refine contMDiff_of_val ?_
  rw [show (fun x => (crossingSphere c a x).1) =
    (fun x => !₂[3, c, 0, a] + crossingDeriv x) ∘ Subtype.val from
    funext fun x => by ext i; fin_cases i <;> simp [crossingSphere, crossingDeriv_apply]]
  exact (contDiff_const.add crossingDeriv.contDiff).contMDiff.comp (contMDiff_coe_sphere (n := 2))

/-- The round sphere `y ↦ (4 + y₀, y₁, y₂, 0)` in the half-space. -/
def tangentSphere (y : Sphere) : EuclideanHalfSpace 4 :=
  ⟨!₂[4 + y.1 0, y.1 1, y.1 2, 0], by
    have := sq_le_one y 0
    simp only [Matrix.cons_val_zero]
    nlinarith⟩

/-- The linear part `y ↦ (y₀, y₁, y₂, 0)` of the tangent sphere. -/
def tangentDeriv : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => !₂[u 0, u 1, u 2, 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c u => by ext i; fin_cases i <;> simp }

theorem tangentDeriv_apply (u : EuclideanSpace ℝ (Fin 3)) :
    tangentDeriv u = !₂[u 0, u 1, u 2, 0] := rfl

theorem hasMFDerivAt_tangentSphere (y : Sphere) :
    HasMFDerivAt (𝓡 2) (𝓡∂ 4) tangentSphere y (tangentDeriv.comp (inclusionDeriv y)) := by
  have := fact_finrank
  refine hasMFDerivAt_of_val ?_
  rw [show (fun x => (tangentSphere x).1) =
    (fun x => !₂[4, 0, 0, 0] + tangentDeriv x) ∘ Subtype.val from
    funext fun x => by ext i; fin_cases i <;> simp [tangentSphere, tangentDeriv_apply]]
  exact ((tangentDeriv.hasFDerivAt.const_add _).hasMFDerivAt).comp y
    ((contMDiff_coe_sphere (n := 2) (m := ∞) y).mdifferentiableAt (by simp)).hasMFDerivAt

/-- The plane meets the crossing sphere of the same height in the points `u = (c ± 1, 0)`. -/
theorem flatDisc_eq_crossingSphere_iff (c a b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (y : Sphere) :
    flatDisc a u = crossingSphere c b y ↔
      y.1 0 = 0 ∧ u 0 = c + y.1 1 ∧ u 1 = 0 ∧ a = b + y.1 2 := by
  rw [Subtype.ext_iff]
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
    simp [flatDisc, crossingSphere] at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    ext i
    fin_cases i <;> simp [flatDisc, crossingSphere, h0, h1, h2, h3]

/-- The pole `(0, -1, 0)`, at which the sphere `crossingSphere c a` meets the plane. -/
def westPole : Sphere := ⟨!₂[0, -1, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩

/-- In a stack of unit discs and spheres of distance three each disc meets at most the sphere of its
height, and this in one point at distance `|c - 1|` from its centre. -/
theorem flatDisc_eq_crossingSphere_iff_of_mem {c : ℝ} (hc : 0 < c) (m n : ℕ)
    {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (y : Sphere) :
    flatDisc (3 * m) u = crossingSphere c (3 * n) y ↔
      m = n ∧ u = EuclideanSpace.single 0 (c - 1) ∧ y = westPole := by
  rw [flatDisc_eq_crossingSphere_iff]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    have hs := sum_sq_eq_one y
    have hz := sq_le_one y 2
    have hmn : m = n := by
      have h4 : ((m : ℤ) - n) ^ 2 < 1 := by
        have h5 : (3 * ((m : ℝ) - n)) ^ 2 ≤ 1 := by
          rw [show 3 * ((m : ℝ) - n) = y.1 2 by linarith]
          exact hz
        have h6 : ((m : ℝ) - n) ^ 2 < 1 := by nlinarith
        exact_mod_cast h6
      have h7 : (m : ℤ) - n = 0 := by
        rw [sq_lt_one_iff_abs_lt_one] at h4
        exact Int.abs_lt_one_iff.1 h4
      omega
    subst hmn
    have hy2 : y.1 2 = 0 := by linarith
    have hu0 : u 0 ≤ 1 := by
      have h := PiLp.norm_apply_le u 0
      have h' := h.trans (mem_closedBall_zero_iff.1 hu)
      rw [Real.norm_eq_abs] at h'
      exact (abs_le.1 h').2
    have hy1 : y.1 1 = -1 := by
      rw [h0, hy2] at hs
      have h8 : (y.1 1 - 1) * (y.1 1 + 1) = 0 := by linarith
      rcases mul_eq_zero.1 h8 with h9 | h9 <;> linarith
    refine ⟨rfl, ?_, Subtype.ext ?_⟩
    · ext i
      fin_cases i
      · simp [h1, hy1, sub_eq_add_neg]
      · simpa using h2
    · ext i
      fin_cases i
      · simpa [westPole] using h0
      · simpa [westPole] using hy1
      · simpa [westPole] using hy2
  · rintro ⟨rfl, rfl, rfl⟩
    simp [westPole, sub_eq_add_neg]

/-- For `c = 1` the common point is the centre of the disc. -/
theorem flatDisc_eq_crossingSphere_one_iff (m n : ℕ) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (y : Sphere) :
    flatDisc (3 * m) u = crossingSphere 1 (3 * n) y ↔ m = n ∧ u = 0 ∧ y = westPole := by
  rw [flatDisc_eq_crossingSphere_iff_of_mem one_pos m n hu y, sub_self,
    show EuclideanSpace.single (0 : Fin 2) (0 : ℝ) = 0 by ext i; fin_cases i <;> simp]

/-- The plane is transverse to the crossing sphere at its west pole. -/
theorem surjective_sumDeriv_flatDisc (a b c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    Surjective
      (Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) (flatDisc a) (crossingSphere c b) u westPole) := by
  intro (w : EuclideanSpace ℝ (Fin 4))
  obtain ⟨v, hv⟩ := (mem_range_inclusionDeriv_iff westPole !₂[w 0, 0, w 3]).2 (by
    simp [westPole, PiLp.inner_apply, Fin.sum_univ_three])
  refine ⟨((!₂[w 1, w 2] : EuclideanSpace ℝ (Fin 2)), v), ?_⟩
  rw [Manifold.sumDeriv_apply, (hasMFDerivAt_flatDisc a u).mfderiv,
    (hasMFDerivAt_crossingSphere c b westPole).mfderiv]
  change flatDeriv _ + crossingDeriv (inclusionDeriv westPole v) = w
  rw [hv]
  ext k
  fin_cases k <;> simp [flatDeriv_apply, crossingDeriv_apply]

/-- The plane is not transverse to the tangent sphere. -/
theorem not_surjective_sumDeriv_tangentSphere (a : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (y : Sphere) :
    ¬ Surjective
      (Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) (flatDisc a) tangentSphere u y) := by
  intro h
  obtain ⟨⟨v, w⟩, hvw⟩ := h (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
  rw [Manifold.sumDeriv_apply, (hasMFDerivAt_flatDisc a u).mfderiv,
    (hasMFDerivAt_tangentSphere y).mfderiv] at hvw
  change flatDeriv v + tangentDeriv (inclusionDeriv y w) = _ at hvw
  simpa [flatDeriv_apply, tangentDeriv_apply] using
    congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) hvw

/-- The plane `u ↦ (|u₀|, u₀, u₁, 0)`, which is bent along a line. -/
def bentDisc (u : EuclideanSpace ℝ (Fin 2)) : EuclideanHalfSpace 4 :=
  ⟨!₂[|u 0|, u 0, u 1, 0], by simp⟩

/-- The sphere `y ↦ (|y₀|, y₁, y₂, 0)`, which is folded along a circle. -/
def bentSphere (y : Sphere) : EuclideanHalfSpace 4 := ⟨!₂[|y.1 0|, y.1 1, y.1 2, 0], by simp⟩

/-- A map into the half-space whose height is `|t|` along a smooth curve is not smooth. -/
theorem not_contMDiffAt_of_abs {A H : Type*} [TopologicalSpace H] [TopologicalSpace A]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} [ChartedSpace H A]
    {f : A → EuclideanHalfSpace 4} {γ : ℝ → A} (hγ : ContMDiffAt 𝓘(ℝ) I ∞ γ 0)
    (h : ∀ᶠ t in nhds (0 : ℝ), (f (γ t)).1 0 = |t|) : ¬ ContMDiffAt I (𝓡∂ 4) ∞ f (γ 0) := by
  intro hf
  have h1 : ContMDiffAt 𝓘(ℝ) (𝓡 4) ∞ (fun t => (f (γ t)).1) 0 :=
    ((𝓡∂ 4).contMDiff.contMDiffAt.comp 0 (hf.comp 0 hγ))
  have h2 : DifferentiableAt ℝ (fun t => (f (γ t)).1 0) 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiableAt.comp _
      (h1.contDiffAt.differentiableAt (by simp)))
  exact not_differentiableAt_abs_zero (h2.congr_of_eventuallyEq (h.mono fun t ht => ht.symm))

/-- The bent plane is not smooth on the unit disc. -/
theorem not_contMDiffOn_bentDisc :
    ¬ ContMDiffOn (𝓡 2) (𝓡∂ 4) ∞ bentDisc (Metric.closedBall 0 1) := by
  intro h
  have hγ : ContDiff ℝ ∞ fun t : ℝ => t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by fun_prop
  refine not_contMDiffAt_of_abs (f := bentDisc) hγ.contMDiff.contMDiffAt
    (.of_forall fun t => by simp [bentDisc]) ?_
  rw [zero_smul]
  exact h.contMDiffAt (Metric.closedBall_mem_nhds 0 one_pos)

/-- The folded sphere is not smooth. -/
theorem not_contMDiff_bentSphere : ¬ ContMDiff (𝓡 2) (𝓡∂ 4) ∞ bentSphere := by
  have := fact_finrank
  intro h
  let c (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[Real.sin t, Real.cos t, 0]
  have hc : ∀ t, c t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun t => by
    simp [c, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hc' : ContDiff ℝ ∞ c := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [Real.contDiff_sin, Real.contDiff_cos, contDiff_const]
  have hγ : ContMDiffAt 𝓘(ℝ) (𝓡 2) ∞ (fun t => (⟨c (Real.arcsin t), hc _⟩ : Sphere)) 0 := 
    ((hc'.contMDiff.codRestrict_sphere hc).contMDiffAt (x := Real.arcsin 0)).comp 0
      (Real.contDiffAt_arcsin (by norm_num) (by norm_num)).contMDiffAt
  refine not_contMDiffAt_of_abs hγ ?_ h.contMDiffAt
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
  simp [bentSphere, c, Real.sin_arcsin ht.1.le ht.2.le]

end Published3.Links.FourManifold
