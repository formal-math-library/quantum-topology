/-
Closed curves on the flat torus given by their lifts to the plane.
-/
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Curves on the flat torus

A smooth curve in the plane whose translate by the period projects to the same curve of the
torus gives a closed curve on the torus.  Straight lines of integral direction are the main
example; their classes, velocities and products are computed.
-/

open scoped Manifold ContDiff
open Manifold Set Real

noncomputable section

namespace Goldman.Torus

/-- A lift of a closed curve of the torus: a smooth plane curve whose projection has period
`2π`. -/
structure Lift where
  /-- The plane curve. -/
  toFun : ℝ → EuclideanSpace ℝ (Fin 2)
  /-- It is smooth. -/
  smooth : ContDiff ℝ ∞ toFun
  /-- Its projection has period `2π`. -/
  periodic : ∀ (t : ℝ) (k : ℤ), FlatTorus.proj (toFun (t + k * (2 * π))) =
    FlatTorus.proj (toFun t)

/-- The map of the circle into the torus with a given lift. -/
def Lift.map (L : Lift) (z : Circle) : FlatTorus 2 :=
  FlatTorus.proj (L.toFun (Complex.arg z))

/-- The map at `exp t` is the projection of the lift at `t`. -/
theorem Lift.map_exp (L : Lift) (t : ℝ) :
    L.map (Circle.exp t) = FlatTorus.proj (L.toFun t) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
    ((Circle.exp_arg (Circle.exp t)).symm.symm)
  show FlatTorus.proj (L.toFun (Complex.arg (Circle.exp t : ℂ))) = _
  rw [hk, L.periodic]

/-- The imaginary part of the logarithm is smooth near `1`. -/
theorem contDiffAt_log_im_one : ContDiffAt ℝ ∞ (fun w : ℂ => (Complex.log w).im) 1 :=
  Complex.imCLM.contDiff.contDiffAt.comp (1 : ℂ)
    ((Complex.contDiffAt_log (x := 1) (by simp)).restrict_scalars ℝ)

/-- The map with a given lift is smooth. -/
theorem Lift.contMDiff_map (L : Lift) : ContMDiff (𝓡 1) (𝓡 2) ∞ L.map := by
  haveI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  intro z₀
  have heq : L.map = fun z => FlatTorus.proj
      (L.toFun (Complex.arg z₀ + (Complex.log ((z * z₀⁻¹ : Circle) : ℂ)).im)) := by
    funext z
    rw [← L.map_exp, Circle.exp_add, Circle.exp_arg, Complex.log_im, Circle.exp_arg]
    simp
  rw [heq]
  have h1 : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (fun z : Circle => ((z * z₀⁻¹ : Circle) : ℂ)) z₀ :=
    (contMDiff_coe_sphere.comp (contMDiff_mul_right :
      ContMDiff (𝓡 1) (𝓡 1) ∞ fun z : Circle => z * z₀⁻¹)).contMDiffAt
  have h2 : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun z : Circle => Complex.arg z₀ + (Complex.log ((z * z₀⁻¹ : Circle) : ℂ)).im) z₀ := by
    refine ContMDiffAt.comp (g := fun w : ℂ => Complex.arg z₀ + (Complex.log w).im) z₀ ?_ h1
    rw [mul_inv_cancel, Circle.coe_one]
    exact (contDiffAt_const.add contDiffAt_log_im_one).contMDiffAt
  exact ((FlatTorus.contMDiff_proj ∞).comp L.smooth.contMDiff).contMDiffAt.comp z₀ h2

/-- The closed curve with a given lift. -/
def Lift.curve (L : Lift) : C^∞⟮𝓡 1, Circle; 𝓡 2, FlatTorus 2⟯ :=
  ⟨L.map, L.contMDiff_map⟩

/-- The curve at `exp t` is the projection of the lift at `t`. -/
theorem Lift.curve_exp (L : Lift) (t : ℝ) :
    L.curve (Circle.exp t) = FlatTorus.proj (L.toFun t) :=
  L.map_exp t

/-- The velocity of the curve at `exp a` is the derivative of the lift at `a`. -/
theorem Lift.mfderiv_curve (L : Lift) {a : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (h : HasDerivAt L.toFun v a) : (show EuclideanSpace ℝ (Fin 2) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun u : ℝ => L.curve (Circle.exp a * Circle.exp u)) 0 (1 : ℝ)) = v := by
  have hfun : (fun u : ℝ => L.curve (Circle.exp a * Circle.exp u)) =
      FlatTorus.proj ∘ fun u : ℝ => L.toFun (a + u) := by
    funext u
    rw [← Circle.exp_add, L.curve_exp]
    rfl
  have hd : HasDerivAt (fun u : ℝ => L.toFun (a + u)) v 0 :=
    HasDerivAt.comp_const_add a 0 (by rwa [add_zero])
  show (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun u : ℝ => L.curve (Circle.exp a * Circle.exp u)) 0) (1 : ℝ) = v
  rw [hfun, mfderiv_comp (0 : ℝ)
    ((FlatTorus.contMDiff_proj (d := 2) 1 _).mdifferentiableAt one_ne_zero)
    hd.differentiableAt.mdifferentiableAt, FlatTorus.mfderiv_proj, mfderiv_eq_fderiv,
    hd.hasFDerivAt.fderiv]
  show (1 : ℝ) • v = v
  rw [one_smul]

/-- The vector with two integral coordinates. -/
def vec (m n : ℤ) : EuclideanSpace ℝ (Fin 2) := !₂[(m : ℝ), (n : ℝ)]

/-- The first coordinate. -/
theorem vec_zero (m n : ℤ) : vec m n 0 = m := rfl

/-- The second coordinate. -/
theorem vec_one (m n : ℤ) : vec m n 1 = n := rfl

/-- An integral vector projects to zero. -/
theorem proj_add_smul_vec (x : EuclideanSpace ℝ (Fin 2)) (k m n : ℤ) :
    FlatTorus.proj (x + (k : ℝ) • vec m n) = FlatTorus.proj x := by
  refine (FlatTorus.proj_eq_proj_iff.2 fun i => ?_).symm
  fin_cases i
  · exact ⟨k * m, by simp [vec]⟩
  · exact ⟨k * n, by simp [vec]⟩

/-- The straight line of direction `(m, n)` through `q`, run once in time `2π`. -/
def line (m n : ℤ) (q : EuclideanSpace ℝ (Fin 2)) : Lift where
  toFun t := q + (t / (2 * π)) • vec m n
  smooth := contDiff_const.add ((contDiff_id.div_const _).smul contDiff_const)
  periodic t k := by
    rw [show (t + k * (2 * π)) / (2 * π) = t / (2 * π) + k by field_simp, add_smul, ← add_assoc,
      proj_add_smul_vec]

/-- Two loops of the torus with lifts of the same increment are freely homotopic. -/
theorem homotopic_of_lifts {f g : C(Circle, FlatTorus 2)} (L M : ℝ → EuclideanSpace ℝ (Fin 2))
    (hL : Continuous L) (hM : Continuous M)
    (hf : ∀ u ∈ Icc (0 : ℝ) 1, f (Circle.exp (2 * π * u)) = FlatTorus.proj (L u))
    (hg : ∀ u ∈ Icc (0 : ℝ) 1, g (Circle.exp (2 * π * u)) = FlatTorus.proj (M u))
    (h : M 1 - M 0 = L 1 - L 0) : f.Homotopic g := by
  have hD : M 0 - L 0 = M 1 - L 1 := by
    rw [sub_eq_sub_iff_add_eq_add] at h ⊢
    rw [add_comm (M 1), add_comm (L 1)] at h
    rw [add_comm (M 1)]
    exact h.symm
  set D : C(Circle, EuclideanSpace ℝ (Fin 2)) :=
    ⟨AddCircle.liftIco 1 0 (fun u => M u - L u) ∘
        (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm,
      (AddCircle.liftIco_zero_continuous hD (hM.sub hL).continuousOn).comp
        (Homeomorph.continuous _)⟩ with hDdef
  have hgf : ∀ z, g z = f z + FlatTorus.proj (D z) := by
    intro z
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z
    have hu : Circle.exp a = Circle.exp (2 * π * Int.fract (a / (2 * π))) := by
      refine Circle.exp_eq_exp.2 ⟨⌊a / (2 * π)⌋, ?_⟩
      rw [Int.fract]
      field_simp
      ring
    have hmem : Int.fract (a / (2 * π)) ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    rw [hu, hg _ (Ico_subset_Icc_self hmem), hf _ (Ico_subset_Icc_self hmem), ← FlatTorus.proj_add]
    congr 1
    have h' : (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
        (Circle.exp (2 * π * Int.fract (a / (2 * π)))) =
          ((Int.fract (a / (2 * π)) : ℝ) : AddCircle (1 : ℝ)) := by
      rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply,
        AddCircle.toCircle_apply_mk, div_one]
    simp only [hDdef, ContinuousMap.coe_mk, Function.comp_apply, h']
    rw [AddCircle.liftIco_coe_apply ⟨hmem.1, by simpa using hmem.2⟩]
    abel
  exact ⟨{ toFun := fun p => f p.2 + FlatTorus.proj ((p.1 : ℝ) • D p.2)
           continuous_toFun := (f.continuous.comp continuous_snd).add
            (FlatTorus.continuous_proj.comp
              ((continuous_subtype_val.comp continuous_fst).smul (D.continuous.comp continuous_snd)))
           map_zero_left := fun z => by simp [FlatTorus.proj_zero]
           map_one_left := fun z => by simp [hgf z] }⟩

/-- The `i`-th coordinate of a loop of the torus, as a self-map of the circle. -/
def coord (i : Fin 2) (f : C(Circle, FlatTorus 2)) : C(Circle, Circle) :=
  ⟨fun z => AddCircle.homeomorphCircle one_ne_zero (f z i),
    (Homeomorph.continuous _).comp ((continuous_apply i).comp f.continuous)⟩

/-- The degree of a coordinate of a straight line is the coordinate of its direction. -/
theorem degree_coord_line (m n : ℤ) (q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    Circle.degree (coord i ⟨(line m n q).curve, (line m n q).curve.contMDiff.continuous⟩) =
      ![m, n] i := by
  refine Circle.degree_eq_of_lift (F := fun t => 2 * π * (q i + t / (2 * π) * vec m n i))
    (by fun_prop) (fun t => ?_) (t := 0) ?_
  · show _ = AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
      ((line m n q).curve (Circle.exp t) i)
    rw [Lift.curve_exp]
    show _ = AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
      (((q + (t / (2 * π)) • vec m n) i : ℝ) : AddCircle (1 : ℝ))
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
    congr 1
  · fin_cases i <;> simp [vec, mul_add] <;> ring

/-- Straight lines are homotopic only if their directions agree. -/
theorem eq_of_homotopic_line {m n m' n' : ℤ} {q r : EuclideanSpace ℝ (Fin 2)}
    (h : ContinuousMap.Homotopic
      (⟨(line m n q).curve, (line m n q).curve.contMDiff.continuous⟩ : C(Circle, FlatTorus 2))
      ⟨(line m' n' r).curve, (line m' n' r).curve.contMDiff.continuous⟩) :
    m = m' ∧ n = n' := by
  have key : ∀ i, ![m, n] i = ![m', n'] i := fun i => by
    rw [← degree_coord_line m n q i, ← degree_coord_line m' n' r i]
    refine Circle.degree_eq_of_homotopic ?_
    let c : C(FlatTorus 2, Circle) := ⟨fun x => AddCircle.homeomorphCircle one_ne_zero (x i),
      (Homeomorph.continuous _).comp (continuous_apply i)⟩
    exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl c) h
  exact ⟨key 0, key 1⟩

/-- The meridian through the origin. -/
abbrev meridian := (line 1 0 0).curve

/-- The longitude through the origin. -/
abbrev longitude := (line 0 1 0).curve

/-- A figure eight about the origin. -/
def eight : Lift where
  toFun t := !₂[Real.sin t / 4, Real.sin (2 * t) / 4]
  smooth := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  periodic t k := by
    refine congrArg _ ?_
    ext i
    fin_cases i
    · simp [Real.sin_add_int_mul_two_pi]
    · show Real.sin (2 * (t + k * (2 * π))) / 4 = Real.sin (2 * t) / 4
      rw [show 2 * (t + k * (2 * π)) = 2 * t + ((2 * k : ℤ) : ℝ) * (2 * π) by push_cast; ring,
        Real.sin_add_int_mul_two_pi]

/-- A curve in the direction of the meridian that touches it at the origin and nowhere else. -/
def touching : Lift where
  toFun t := !₂[t / (2 * π), (1 - Real.cos t) / 4]
  smooth := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  periodic t k := by
    refine (FlatTorus.proj_eq_proj_iff.2 fun i => ?_)
    fin_cases i
    · exact ⟨-k, by simp; field_simp; ring⟩
    · exact ⟨0, by simp [Real.cos_add_int_mul_two_pi]⟩

end Goldman.Torus

end
