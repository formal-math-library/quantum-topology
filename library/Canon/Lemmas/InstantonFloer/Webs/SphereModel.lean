/-
The 3-sphere with two signed stereographic charts, as a bifold without singular points.
-/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Tactic
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# The round 3-sphere as a bifold

Inverse stereographic projection, followed by sign changes of the coordinates of `ℝ⁴`, and the
bifold atlas of two such charts with different poles.  The determinant that compares such a chart
with the orientation of the boundary of the unit ball has the sign of the product of the signs.
These serve the tests of the instanton homology of webs.
-/

noncomputable section

namespace InstantonWeb

open scoped Manifold ContDiff RealInnerProductSpace
open Set Metric

namespace SphereModel

open FlatModel

/-- Three-space, the domain of the charts. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The 3-sphere of unit vectors. -/
abbrev Sphere3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The ambient space of the 3-sphere. -/
abbrev Four : Type := EuclideanSpace ℝ (Fin 4)

theorem fact_four : Fact (Module.finrank ℝ Four = 3 + 1) :=
  ⟨by simp⟩

attribute [local instance] fact_four

theorem four_ext {p q : Four} (h : ∀ k, p k = q k) : p = q := by
  ext k
  exact h k

theorem sphere_ext {p q : Sphere3} (h : ∀ k, (p : Four) k = (q : Four) k) : p = q :=
  Subtype.ext (four_ext h)

theorem sum_sq (p : Sphere3) :
    (p : Four) 0 ^ 2 + (p : Four) 1 ^ 2 + (p : Four) 2 ^ 2 + (p : Four) 3 ^ 2 = 1 := by
  have h : ‖(p : Four)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 p.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h
  simpa using h

theorem norm_sq_space (x : Space3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-! ### The oriented atlas of the 3-sphere -/

/-- Inverse stereographic projection followed by the sign changes `ε` of the coordinates of `ℝ⁴`. -/
def signedPoint (ε : Fin 4 → ℤˣ) (x : Space3) : Sphere3 :=
  ⟨WithLp.toLp 2 fun k =>
      ((ε k : ℤ) : ℝ) * (![2 * x 0, 2 * x 1, 2 * x 2, ‖x‖ ^ 2 - 1] k / (‖x‖ ^ 2 + 1)), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    have h := norm_sq_space x
    have s : ∀ k, (((ε k : ℤ) : ℝ)) ^ 2 = 1 := fun k => by
      rcases Int.units_eq_one_or (ε k) with e | e <;> simp [e]
    simp [Fin.sum_univ_four, mul_pow, s, div_pow, h]
    field_simp
    ring⟩

theorem sign_mul_self {ι : Type*} (ε : ι → ℤˣ) (k : ι) :
    ((ε k : ℤ) : ℝ) * ((ε k : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or (ε k) with e | e <;> simp [e]

/-- The half space on which the inverse of `signedPoint ε` is defined. -/
def half (ε : Fin 4 → ℤˣ) : Set Four := {p | ((ε 3 : ℤ) : ℝ) * p 3 < 1}

/-- The inverse of `signedPoint ε`. -/
def coords (ε : Fin 4 → ℤˣ) (p : Four) : Space3 :=
  WithLp.toLp 2 fun k : Fin 3 =>
    ((ε k.castSucc : ℤ) : ℝ) * p k.castSucc / (1 - ((ε 3 : ℤ) : ℝ) * p 3)

theorem signedPoint_apply (ε : Fin 4 → ℤˣ) (x : Space3) (k : Fin 4) :
    (signedPoint ε x : Four) k =
      ((ε k : ℤ) : ℝ) * (![2 * x 0, 2 * x 1, 2 * x 2, ‖x‖ ^ 2 - 1] k / (‖x‖ ^ 2 + 1)) := rfl

theorem signedPoint_mem_half (ε : Fin 4 → ℤˣ) (x : Space3) :
    (signedPoint ε x : Four) ∈ half ε := by
  simp only [half, mem_ofPred_eq, signedPoint_apply, ← mul_assoc, sign_mul_self, one_mul]
  rw [show (![2 * x 0, 2 * x 1, 2 * x 2, ‖x‖ ^ 2 - 1] (3 : Fin 4)) = ‖x‖ ^ 2 - 1 from rfl,
    div_lt_one (by positivity)]
  linarith

theorem coords_signedPoint (ε : Fin 4 → ℤˣ) (x : Space3) :
    coords ε (signedPoint ε x) = x := by
  refine coord_ext fun k => ?_
  change ((ε k.castSucc : ℤ) : ℝ) * (signedPoint ε x : Four) k.castSucc /
    (1 - ((ε 3 : ℤ) : ℝ) * (signedPoint ε x : Four) 3) = x k
  simp only [signedPoint_apply, ← mul_assoc, sign_mul_self, one_mul]
  have h : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
  fin_cases k <;> simp <;> field_simp <;> ring

theorem signedPoint_coords (ε : Fin 4 → ℤˣ) {p : Sphere3} (hp : (p : Four) ∈ half ε) :
    signedPoint ε (coords ε p) = p := by
  change ((ε 3 : ℤ) : ℝ) * (p : Four) 3 < 1 at hp
  have h1 : 1 - ((ε 3 : ℤ) : ℝ) * (p : Four) 3 ≠ 0 := by linarith
  have sq : ∀ k : Fin 4, (((ε k : ℤ) : ℝ) * (p : Four) k) ^ 2 = (p : Four) k ^ 2 := fun k => by
    linear_combination ((p : Four) k ^ 2) * sign_mul_self ε k
  have hs : ‖coords ε p‖ ^ 2 =
      (1 + ((ε 3 : ℤ) : ℝ) * (p : Four) 3) / (1 - ((ε 3 : ℤ) : ℝ) * (p : Four) 3) := by
    rw [norm_sq_space]
    simp only [coords, div_pow, sq, ← add_div]
    rw [show (p : Four) (0 : Fin 3).castSucc ^ 2 + (p : Four) (1 : Fin 3).castSucc ^ 2 +
        (p : Four) (2 : Fin 3).castSucc ^ 2 = 1 - (p : Four) 3 ^ 2 by
      have := sum_sq p
      simp
      linarith, ← sq 3, div_eq_div_iff (pow_ne_zero _ h1) h1]
    ring
  refine sphere_ext fun k => ?_
  rw [signedPoint_apply, hs]
  fin_cases k <;> simp [coords] <;> field_simp <;> ring_nf <;>
    simp [show ∀ j : Fin 4, (((ε j : ℤ) : ℝ)) ^ 2 = 1 from fun j => by
      rw [pow_two]; exact sign_mul_self ε j]

theorem isOpen_half (ε : Fin 4 → ℤˣ) : IsOpen (half ε) :=
  isOpen_lt (continuous_const.mul (PiLp.continuous_apply 2 _ 3)) continuous_const

theorem contDiffOn_coords (ε : Fin 4 → ℤˣ) : ContDiffOn ℝ ∞ (coords ε) (half ε) := by
  have c : ∀ k : Fin 4, ContDiffOn ℝ ∞ (fun p : Four => ((ε k : ℤ) : ℝ) * p k) (half ε) :=
    fun k => contDiffOn_const.mul
      (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 4 => ℝ) (i := k)).contDiffOn
  refine contDiffOn_euclidean.2 fun k => ?_
  exact (c k.castSucc).div (contDiffOn_const.sub (c 3)) fun p hp => by
    change ((ε 3 : ℤ) : ℝ) * p 3 < 1 at hp
    linarith

theorem contDiff_signedPoint (ε : Fin 4 → ℤˣ) :
    ContDiff ℝ ∞ fun x => (signedPoint ε x : Four) := by
  have c : ∀ k : Fin 3, ContDiff ℝ ∞ fun x : Space3 => x k := fun k =>
    contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)
  refine contDiff_euclidean.2 fun k => ?_
  simp only [signedPoint_apply]
  refine contDiff_const.mul (ContDiff.div ?_ ((contDiff_id.norm_sq ℝ).add contDiff_const)
    fun x => by positivity)
  fin_cases k
  · exact contDiff_const.mul (c 0)
  · exact contDiff_const.mul (c 1)
  · exact contDiff_const.mul (c 2)
  · exact (contDiff_id.norm_sq ℝ).sub contDiff_const

theorem contMDiff_signedPoint (ε : Fin 4 → ℤˣ) :
    ContMDiff 𝓘(ℝ, Space3) (𝓡 3) ∞ (signedPoint ε) :=
  (contMDiff_iff_contDiff.2 (contDiff_signedPoint ε)).codRestrict_sphere
    fun x => (signedPoint ε x).2

theorem continuous_signedPoint (ε : Fin 4 → ℤˣ) : Continuous (signedPoint ε) :=
  (contMDiff_signedPoint ε).continuous

theorem image_signedPoint (ε : Fin 4 → ℤˣ) (U : Set Space3) :
    signedPoint ε '' U = Subtype.val ⁻¹' (half ε ∩ coords ε ⁻¹' U) := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨signedPoint_mem_half ε x, by rwa [mem_preimage, coords_signedPoint]⟩
  · rintro ⟨hp, hU⟩
    exact ⟨_, hU, signedPoint_coords ε hp⟩

theorem injective_mfderiv_signedPoint (ε : Fin 4 → ℤˣ) (x : Space3) :
    Function.Injective (mfderiv 𝓘(ℝ, Space3) (𝓡 3) (signedPoint ε) x) := by
  have hF := (contMDiff_signedPoint ε x).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Four) (Subtype.val : Sphere3 → Four)
      (signedPoint ε x) := (contMDiff_coe_sphere (m := ∞) _).mdifferentiableAt (by simp)
  have hG : DifferentiableAt ℝ (coords ε) (signedPoint ε x) :=
    ((contDiffOn_coords ε).contDiffAt ((isOpen_half ε).mem_nhds
      (signedPoint_mem_half ε x))).differentiableAt (by simp)
  have hd : fderiv ℝ (fun y => (signedPoint ε y : Four)) x =
      (mfderiv (𝓡 3) 𝓘(ℝ, Four) (Subtype.val : Sphere3 → Four) (signedPoint ε x)).comp
        (mfderiv 𝓘(ℝ, Space3) (𝓡 3) (signedPoint ε) x) := by
    rw [← mfderiv_comp x hc hF, mfderiv_eq_fderiv]
    rfl
  have hid : (fderiv ℝ (coords ε) (signedPoint ε x : Four)).comp
      (fderiv ℝ (fun y => (signedPoint ε y : Four)) x) = ContinuousLinearMap.id ℝ Space3 := by
    rw [← fderiv_comp x hG ((contDiff_signedPoint ε).differentiable (by simp) x),
      show coords ε ∘ (fun y => (signedPoint ε y : Four)) = id from
        funext (coords_signedPoint ε), fderiv_id]
  intro v v' h
  have hv := DFunLike.congr_fun hid
  have e : fderiv ℝ (fun y => (signedPoint ε y : Four)) x v =
      fderiv ℝ (fun y => (signedPoint ε y : Four)) x v' := by
    rw [hd]
    exact congrArg
      (mfderiv (𝓡 3) 𝓘(ℝ, Four) (Subtype.val : Sphere3 → Four) (signedPoint ε x)) h
  exact (hv v).symm.trans ((congrArg (fderiv ℝ (coords ε) (signedPoint ε x : Four)) e).trans (hv v'))

/-- The sign changes of the two charts of the 3-sphere. -/
def standardSigns : Bool → Fin 4 → ℤˣ
  | true => 1
  | false => ![1, 1, -1, -1]

/-- The sign changes of the two charts of the mirrored 3-sphere. -/
def mirrorSigns : Bool → Fin 4 → ℤˣ
  | true => ![1, 1, -1, 1]
  | false => ![1, 1, 1, -1]


/-- A bifold atlas of the 3-sphere without singular points from two signed projections with
different poles. -/
def sphereAtlas (σ : Bool → Fin 4 → ℤˣ) (hσ : σ false 3 = -σ true 3) :
    BifoldAtlas 3 (𝓡 3) Sphere3 ∅ where
  Index := Bool
  axes _ := ∅
  card_axes _ := by simp
  domain _ := univ
  isOpen_domain _ := isOpen_univ
  stable_domain _ _ _ _ _ := mem_univ _
  chart b := signedPoint (σ b)
  continuousOn_chart b := (continuous_signedPoint _).continuousOn
  isOpen_image b U hU _ := by
    rw [image_signedPoint]
    exact ((contDiffOn_coords _).continuousOn.isOpen_inter_preimage (isOpen_half _) hU).preimage
      continuous_subtype_val
  chart_eq_iff b x _ y _ := by
    constructor
    · intro h
      refine ⟨1, one_mem_signGroup _, ?_⟩
      rw [signAct_one, ← coords_signedPoint (σ b) x, ← coords_signedPoint (σ b) y, h]
    · rintro ⟨s, hs, rfl⟩
      rw [mem_signGroup_empty.1 hs, signAct_one]
  chart_mem_iff b x _ := by simp [isFree_empty]
  exists_chart p := by
    have h : (p : Four) ∈ half (σ true) ∨ (p : Four) ∈ half (σ false) := by
      by_contra h
      simp only [half, mem_ofPred_eq, not_or, not_lt, hσ, Units.val_neg, Int.cast_neg] at h
      linarith [h.1, h.2]
    rcases h with h | h <;> exact ⟨_, _, mem_univ _, signedPoint_coords _ h⟩
  contMDiffAt_chart b x _ _ := contMDiff_signedPoint _ x
  bijective_mfderiv b x _ _ := by
    have inj := injective_mfderiv_signedPoint (σ b) x
    refine ⟨inj, ?_⟩
    let L : Space3 →L[ℝ] Space3 := mfderiv 𝓘(ℝ, Space3) (𝓡 3) (signedPoint (σ b)) x
    exact (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 inj
  exists_lift b c x _ y _ h := by
    refine ⟨(fun r => (signedPoint (σ b) r : Four)) ⁻¹' half (σ c),
      fun r => coords (σ c) (signedPoint (σ b) r),
      (isOpen_half _).preimage (contDiff_signedPoint _).continuous, ?_, subset_univ _, ?_,
      fun _ _ => mem_univ _, ?_, fun r hr => signedPoint_coords _ hr⟩
    · rw [mem_preimage, h]
      exact signedPoint_mem_half _ _
    · change coords (σ c) (signedPoint (σ b) x : Four) = y
      rw [h, coords_signedPoint]
    · exact (contDiffOn_coords _).comp (contDiff_signedPoint _).contDiffOn fun _ hr => hr

/-- The partial derivatives of stereographic projection. -/
def slope (x : Space3) (k : Fin 4) (μ : Fin 3) : ℝ :=
  (![if μ = 0 then 2 else 0, if μ = 1 then 2 else 0, if μ = 2 then 2 else 0, 2 * x μ] k *
      (‖x‖ ^ 2 + 1) - ![2 * x 0, 2 * x 1, 2 * x 2, ‖x‖ ^ 2 - 1] k * (2 * x μ)) /
    (‖x‖ ^ 2 + 1) ^ 2

theorem fderiv_signedPoint (ε : Fin 4 → ℤˣ) (x : Space3) (k : Fin 4) (μ : Fin 3) :
    fderiv ℝ (fun y => (signedPoint ε y : Four)) x (EuclideanSpace.single μ 1) k =
      ((ε k : ℤ) : ℝ) * slope x k μ := by
  have hd := ((contDiff_signedPoint ε).differentiable (by simp) x).hasFDerivAt
  have hk := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x hd).fderiv
  have c : ∀ j : Fin 3, HasFDerivAt (fun y : Space3 => 2 * y j)
      ((2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) j : Space3 →L[ℝ] ℝ)) x := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.const_mul (2 : ℝ)
  have e := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hnum : HasFDerivAt (fun y : Space3 => ![2 * y 0, 2 * y 1, 2 * y 2, ‖y‖ ^ 2 - 1] k)
      (![(2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : Space3 →L[ℝ] ℝ),
        (2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : Space3 →L[ℝ] ℝ),
        (2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space3 →L[ℝ] ℝ),
        2 • innerSL ℝ x] k) x := by
    fin_cases k
    · exact c 0
    · exact c 1
    · exact c 2
    · exact e.sub_const 1
  have hne : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
  have hq := ((hnum.mul ((hasDerivAt_inv hne).comp_hasFDerivAt x (e.add_const (1 : ℝ)))).const_mul
    ((ε k : ℤ) : ℝ)).fderiv
  have := DFunLike.congr_fun (hk.symm.trans hq) (EuclideanSpace.single μ 1)
  refine this.trans ?_
  fin_cases k <;> fin_cases μ <;> simp [slope, EuclideanSpace.inner_single_right] <;> field_simp <;>
    ring

/-- The determinant that gives the orientation of a signed projection. -/
theorem det_signedPoint (ε : Fin 4 → ℤˣ) (x : Space3) :
    (Matrix.of fun (r c : Fin 4) =>
      (Fin.cons (signedPoint ε x : Four)
        (fun μ => fderiv ℝ (fun y => (signedPoint ε y : Four)) x
          (EuclideanSpace.single μ 1)) : Fin 4 → Four) r c).det =
      (∏ k, ((ε k : ℤ) : ℝ)) * (8 / (‖x‖ ^ 2 + 1) ^ 3) := by
  set M : Matrix (Fin 4) (Fin 4) ℝ :=
    !![2 * x 0 / (‖x‖ ^ 2 + 1), 2 * x 1 / (‖x‖ ^ 2 + 1), 2 * x 2 / (‖x‖ ^ 2 + 1),
        (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1);
      slope x 0 0, slope x 1 0, slope x 2 0, slope x 3 0;
      slope x 0 1, slope x 1 1, slope x 2 1, slope x 3 1;
      slope x 0 2, slope x 1 2, slope x 2 2, slope x 3 2] with hM
  have h : (Matrix.of fun (r c : Fin 4) =>
      (Fin.cons (signedPoint ε x : Four)
        (fun μ => fderiv ℝ (fun y => (signedPoint ε y : Four)) x
          (EuclideanSpace.single μ 1)) : Fin 4 → Four) r c) =
      Matrix.of fun r c => ((ε c : ℤ) : ℝ) * M r c := by
    ext r c
    cases r using Fin.cases with
    | zero => fin_cases c <;> simp [hM, signedPoint_apply]
    | succ μ =>
      refine (fderiv_signedPoint ε x c μ).trans ?_
      fin_cases μ <;> fin_cases c <;> simp [hM]
  refine (congrArg Matrix.det h).trans ((Matrix.det_mul_row _ M).trans ?_)
  congr 1
  have hx := norm_sq_space x
  have : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 1 ≠ 0 := by positivity
  rw [hM]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, slope, hx]
  field_simp
  ring

end SphereModel

end InstantonWeb

end
