/-
Lines with flat bands on the three-torus, and connections with constant coefficients.
-/
import Canon.Geometry.Manifold.ChernSimons.Action
import Canon.Skein.FramedLinks
import Canon.Gauge.ChernSimonsActionAtLevel
import Canon.Gauge.HolonomyRepresentation
import Canon.Lemmas.Gauge.ChernSimons.Complex
import Canon.Lemmas.Gauge.ChernSimons.Euclidean
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Gauge.KirkKlassen.Holonomy
import Canon.Lemmas.Manifold.FlatTorus
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Lines on the flat three-torus

* `ChernSimons.TorusLines.lines r`: `r` parallel lines in the first direction of
  `ℝ³ / ℤ³`, and `flatAnnuli r`, flat annuli around them.
* The holonomy `exp X₀` of a connection with constant coefficients along them.
* An `SU(2)`-connection whose action at level one is `-π / 2` and an `SU(3)`-connection whose
  holonomy along the lines is `diag(-i, -i, -1)`.
-/

noncomputable section

namespace ChernSimons.TorusLines

set_option maxSynthPendingDepth 3

open MeasureTheory Complex Manifold Set
open scoped Manifold ContDiff Real Matrix.Norms.L2Operator

/-- The model space `ℝ³`. -/
abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The flat torus `ℝ³ / ℤ³`. -/
abbrev T₃ : Type := FlatTorus 3

/-- Two real numbers of an interval of length less than one with the same class are equal. -/
theorem eq_of_coe_eq {x y : ℝ} (h : (x : AddCircle (1 : ℝ)) = y) (hb : |x - y| < 1) : x = y := by
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
    (show ((x - y : ℝ) : AddCircle (1 : ℝ)) = 0 by rw [AddCircle.coe_sub, h, sub_self])
  rw [zsmul_eq_mul, mul_one] at hm
  rw [← hm] at hb
  have : |m| < 1 := by exact_mod_cast hb
  have hm0 : m = 0 := Int.abs_lt_one_iff.1 this
  rw [hm0, Int.cast_zero] at hm
  linarith

/-- The inverse of `t ↦ e^{2πit}` from the circle to `ℝ / ℤ`. -/
def angle : Circle → AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm

/-- The angle of `e^{2πit}` is `t`. -/
theorem angle_exp (t : ℝ) : angle (Circle.exp (2 * π * t)) = (t : AddCircle (1 : ℝ)) := by
  refine (Homeomorph.symm_apply_eq _).2 ?_
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  simp

/-- A band around `r` lines in the first direction of the torus: the transverse coordinates
are `f₁` and `f₂`. -/
def bandMap {r : ℕ} (f₁ f₂ : Fin r × Circle × unitInterval × Canon.Skein.TrackInterval → ℝ)
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    C(Fin r × Circle × unitInterval × Canon.Skein.TrackInterval, T₃) :=
  ⟨fun p => ![angle p.2.1, (f₁ p : AddCircle (1 : ℝ)), (f₂ p : AddCircle (1 : ℝ))], by
    refine continuous_pi fun j => ?_
    fin_cases j
    · exact (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp
        (continuous_fst.comp continuous_snd)
    · exact (AddCircle.continuous_mk' 1).comp h₁
    · exact (AddCircle.continuous_mk' 1).comp h₂⟩

/-- The middle of the third coordinate. -/
def mid : Canon.Skein.TrackInterval := ⟨0, by norm_num, by norm_num⟩

/-- The line `t ↦ (t, (4i + 1) / 4r, 0)` of the torus. -/
def line (r : ℕ) (i : Fin r) : SmoothLoop T₃ where
  toFun t := FlatTorus.proj (t • EuclideanSpace.single 0 1 +
    EuclideanSpace.single 1 (((i : ℝ) + 1 / 4) / r))
  periodic t := by
    refine (FlatTorus.proj_eq_proj_iff.2 fun j => ?_).symm
    fin_cases j
    · exact ⟨1, by simp⟩
    all_goals exact ⟨0, by simp⟩
  contMDiff := (FlatTorus.contMDiff_proj ∞).comp
    (((contDiff_id.smul contDiff_const).add contDiff_const).contMDiff)

/-- The lines are pairwise disjoint embedded curves. -/
def lines (r : ℕ) : Link T₃ r where
  component := line r
  injOn i s hs t ht h := by
    refine eq_of_coe_eq (x := s) (y := t) ?_ (abs_lt.2 ⟨by linarith [hs.1, ht.2],
      by linarith [hs.2, ht.1]⟩)
    have h0 := congrFun h 0
    simpa [line, FlatTorus.proj] using h0
  mfderiv_ne_zero i t := by
    rw [show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (line r i).toFun t (1 : ℝ) =
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) from ?_]
    · intro h
      have h' : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = (0 : E₃) := h
      simpa using congrArg (fun v : E₃ => v 0) h'
    · have he : HasFDerivAt (fun s : ℝ => s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          EuclideanSpace.single 1 (((i : ℝ) + 1 / 4) / r))
          (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) t :=
        (ContinuousLinearMap.toSpanSingleton ℝ
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).hasFDerivAt.add_const _
      have h := mfderiv_comp (I' := 𝓡 3) t
        ((FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero)
        he.hasMFDerivAt.mdifferentiableAt
      rw [he.hasMFDerivAt.mfderiv, FlatTorus.mfderiv_proj] at h
      refine (congrArg (fun L : ℝ →L[ℝ] E₃ => L (1 : ℝ)) h).trans ?_
      exact one_smul ℝ _
  disjoint i j hij := by
    refine Set.disjoint_left.2 ?_
    rintro x ⟨s, rfl⟩ ⟨t, h⟩
    have hr : (0 : ℝ) < r := by exact_mod_cast i.pos
    have hi : (i : ℝ) + 1 ≤ r := by exact_mod_cast i.isLt
    have hj : (j : ℝ) + 1 ≤ r := by exact_mod_cast j.isLt
    have h1 := congrFun h 1
    have h1' : ((((j : ℝ) + 1 / 4) / r : ℝ) : AddCircle (1 : ℝ)) =
        ((((i : ℝ) + 1 / 4) / r : ℝ) : AddCircle (1 : ℝ)) := by
      simpa [line, FlatTorus.proj] using h1
    have := eq_of_coe_eq h1' (by
      rw [← sub_div, abs_div, abs_of_pos hr, div_lt_one hr, abs_lt]
      constructor <;> linarith [(i : ℕ).cast_nonneg (α := ℝ), (j : ℕ).cast_nonneg (α := ℝ)])
    field_simp at this
    exact hij (Fin.ext (by exact_mod_cast (by linarith : (i : ℝ) = j)))

/-- The core of a band whose transverse coordinates on it are those of the line. -/
theorem bandMap_core {r : ℕ} {f₁ f₂ : Fin r × Circle × unitInterval × Canon.Skein.TrackInterval → ℝ}
    {h₁ : Continuous f₁} {h₂ : Continuous f₂} (i : Fin r) (t : ℝ) (u : unitInterval)
    (e₁ : f₁ (i, Circle.exp (2 * π * t), u, mid) = ((i : ℝ) + 1 / 4) / r)
    (e₂ : f₂ (i, Circle.exp (2 * π * t), u, mid) = 0) :
    bandMap f₁ f₂ h₁ h₂ (i, Circle.exp (2 * π * t), u, mid) = (line r i).toFun t := by
  funext j
  show (![angle (Circle.exp (2 * π * t)),
    (f₁ (i, Circle.exp (2 * π * t), u, mid) : AddCircle (1 : ℝ)),
    (f₂ (i, Circle.exp (2 * π * t), u, mid) : AddCircle (1 : ℝ))] : Fin 3 → AddCircle (1 : ℝ)) j = _
  fin_cases j <;> simp [line, FlatTorus.proj, e₁, e₂, angle_exp]

/-- The middle of a solid band: the annuli. -/
def atMid (r : ℕ) :
    C(Fin r × Circle × unitInterval, Fin r × Circle × unitInterval × Canon.Skein.TrackInterval) :=
  ⟨fun p => (p.1, p.2.1, p.2.2, mid), continuous_fst.prodMk
    ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).prodMk continuous_const))⟩

/-- The annuli of an injective solid band are embedded. -/
theorem isEmbedding_atMid {r : ℕ}
    {f : C(Fin r × Circle × unitInterval × Canon.Skein.TrackInterval, T₃)}
    (hf : Function.Injective f) : Topology.IsEmbedding (f.comp (atMid r)) := by
  refine ((f.comp (atMid r)).continuous.isClosedEmbedding ?_).isEmbedding
  intro p q h
  have := hf (show f (atMid r p) = f (atMid r q) from h)
  exact congrArg (fun x : Fin r × Circle × unitInterval × Canon.Skein.TrackInterval =>
    (x.1, x.2.1, x.2.2.1)) this

/-- The annuli of an injective solid band. -/
def annuliOfBand {r : ℕ} (f₁ f₂ : Fin r × Circle × unitInterval × Canon.Skein.TrackInterval → ℝ)
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (hinj : Function.Injective (bandMap f₁ f₂ h₁ h₂)) :
    Canon.Skein.FramedLink T₃ (∅ : Set T₃) where
  n := r
  toFun := (bandMap f₁ f₂ h₁ h₂).comp (atMid r)
  isEmbedding := isEmbedding_atMid hinj
  notMem := fun _ => Set.notMem_empty _
  tame := ⟨bandMap f₁ f₂ h₁ h₂,
    ((bandMap f₁ f₂ h₁ h₂).continuous.isClosedEmbedding hinj).isEmbedding,
    fun x u hu => congrArg (fun v => bandMap f₁ f₂ h₁ h₂ (x.1, x.2.1, x.2.2, v))
      (Subtype.ext hu : u = mid)⟩

/-- The second coordinate of the flat bands. -/
def flat₁ {r : ℕ} (p : Fin r × Circle × unitInterval × Canon.Skein.TrackInterval) : ℝ :=
  ((p.1 : ℕ) + (p.2.2.1 : ℝ) / 2) / r

/-- The third coordinate of the flat bands. -/
def flat₂ {r : ℕ} (p : Fin r × Circle × unitInterval × Canon.Skein.TrackInterval) : ℝ :=
  (p.2.2.2 : ℝ) / 4

/-- The transverse coordinates of the flat bands are continuous. -/
theorem continuous_flat (r : ℕ) : Continuous (flat₁ (r := r)) ∧ Continuous (flat₂ (r := r)) := by
  have hi : Continuous fun p : Fin r × Circle × unitInterval × Canon.Skein.TrackInterval =>
      ((p.1 : ℕ) : ℝ) := (continuous_of_discreteTopology (f := fun i : Fin r => ((i : ℕ) : ℝ))).comp
    continuous_fst
  unfold flat₁ flat₂
  exact ⟨(hi.add (by fun_prop)).div_const _, by fun_prop⟩

/-- The flat solid bands are injective. -/
theorem injective_flat (r : ℕ) :
    Function.Injective
      (bandMap (flat₁ (r := r)) flat₂ (continuous_flat r).1 (continuous_flat r).2) :=
    (fun ⟨i, z, u, v⟩ ⟨j, z', u', v'⟩ h => by
      have e0 : z = z' :=
        (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm.injective (congrFun h 0)
      have hr : (0 : ℝ) < r := by exact_mod_cast i.pos
      have hi : (i : ℝ) + 1 ≤ r := by exact_mod_cast i.isLt
      have hj : (j : ℝ) + 1 ≤ r := by exact_mod_cast j.isLt
      have e1 := eq_of_coe_eq (congrFun h 1) (by
        simp only [flat₁]
        rw [← sub_div, abs_div, abs_of_pos hr, div_lt_one hr, abs_lt]
        constructor <;> linarith [(i : ℕ).cast_nonneg (α := ℝ), (j : ℕ).cast_nonneg (α := ℝ),
          u.2.1, u.2.2, u'.2.1, u'.2.2])
      have e2 := eq_of_coe_eq (congrFun h 2) (by
        simp only [flat₂]
        rw [abs_lt]
        constructor <;> linarith [v.2.1, v.2.2, v'.2.1, v'.2.2])
      simp only [flat₁, flat₂] at e1 e2
      field_simp at e1 e2
      have hij : (i : ℕ) = j := by
        rcases lt_trichotomy (i : ℕ) j with hlt | he | hlt
        · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
          linarith [u.2.1, u.2.2, u'.2.1, u'.2.2]
        · exact he
        · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
          linarith [u.2.1, u.2.2, u'.2.1, u'.2.2]
      have hij' : (i : ℝ) = j := by exact_mod_cast hij
      simp [Fin.ext hij, e0, Subtype.ext (by linarith : (u : ℝ) = u'),
        Subtype.ext (by linarith : (v : ℝ) = v')])

/-- The flat annuli around the lines. -/
def flatAnnuli (r : ℕ) : Canon.Skein.FramedLink T₃ (∅ : Set T₃) :=
  annuliOfBand flat₁ flat₂ (continuous_flat r).1 (continuous_flat r).2 (injective_flat r)

/-- Their cores are the lines. -/
theorem flatAnnuli_core (r : ℕ) (i : Fin r) (t : ℝ) :
    (flatAnnuli r).toFun (i, Circle.exp (2 * π * t),
      (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) = (line r i).toFun t :=
  bandMap_core (h₁ := (continuous_flat r).1) (h₂ := (continuous_flat r).2) i t _
    (by simp [flat₁]; norm_num) (by simp [flat₂, mid])

variable {n : ℕ}

/-- Around each line a connection with constant coefficients has the holonomy `exp X₀`. -/
theorem hasHolonomyAlong_line
    (Λ : E₃ →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hΛ : ∀ v, Λ v ∈ Gauge.lieAlgebra (Matrix.specialUnitaryGroup (Fin n) ℂ)) (r : ℕ) (i : Fin r) :
    (Gauge.Connection.flatTorusLinear Λ hΛ).HasHolonomyAlong (line r i).toFun
      (NormedSpace.exp (Λ (EuclideanSpace.single 0 1))) := by
  set X := Λ (EuclideanSpace.single 0 1)
  have hv : ∀ t ∈ Icc (0 : ℝ) 1,
      Gauge.Connection.flatTorusLinear Λ hΛ ((line r i).toFun t)
        ![mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) (line r i).toFun (Icc 0 1) t (1 : ℝ)] = X := by
    intro t ht
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
      (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
    rw [mfderivWithin_eq_mfderiv hu
      (((line r i).contMDiff t).mdifferentiableAt (by simp))]
    have he : HasFDerivAt (fun s : ℝ => s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        EuclideanSpace.single 1 (((i : ℝ) + 1 / 4) / r))
        (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) t :=
      (ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).hasFDerivAt.add_const _
    have h := mfderiv_comp (I' := 𝓡 3) t
      ((FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero)
      he.hasMFDerivAt.mdifferentiableAt
    rw [he.hasMFDerivAt.mfderiv, FlatTorus.mfderiv_proj] at h
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (line r i).toFun t (1 : ℝ) =
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :=
      (congrArg (fun L : ℝ →L[ℝ] E₃ => L (1 : ℝ)) h).trans (one_smul ℝ _)
    rw [h1]
    rfl
  exact (Gauge.Connection.flatTorusLinear Λ hΛ).hasHolonomyAlong_of_forall_eq
    (line r i).contMDiff.contMDiffOn hv

/-- The action of a connection with constant coefficients at level one. -/
theorem action_flatTorusLinear (Λ : E₃ →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hΛ : ∀ v, Λ v ∈ Gauge.lieAlgebra (Matrix.specialUnitaryGroup (Fin n) ℂ)) :
    Gauge.chernSimonsActionAtLevel (FlatTorus.orientation 3) 1
        (Gauge.Connection.flatTorusLinear Λ hΛ) =
      1 / (2 * π) *
        (Λ (EuclideanSpace.single 0 1) *
          (Λ (EuclideanSpace.single 1 1) * Λ (EuclideanSpace.single 2 1) -
            Λ (EuclideanSpace.single 2 1) * Λ (EuclideanSpace.single 1 1))).trace := by
  have h := Gauge.integral_csFormOf_flatTorusLinear Λ hΛ (τ := Gauge.traceCLM n)
    Gauge.traceCLM_mul_comm (2 / 3)
  rw [Gauge.traceCLM_apply] at h
  unfold Gauge.chernSimonsActionAtLevel
  rw [show Gauge.chernSimonsActionAtLevel.form (Gauge.Connection.flatTorusLinear Λ hΛ) =
    (Gauge.Connection.flatTorusLinear Λ hΛ).csFormOf (Gauge.traceCLM n) (2 / 3) from rfl, h,
    Complex.real_smul]
  push_cast
  ring

/-- The coefficients `(π² / 4) I`, `J`, `K` of an `SU(2)`-connection. -/
def phaseCoeff : E₃ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight
      ((π ^ 2 / 4) • Gauge.su2Linear (EuclideanSpace.single 0 1)) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (Gauge.su2Linear (EuclideanSpace.single 1 1)) +
    (EuclideanSpace.proj (2 : Fin 3)).smulRight (Gauge.su2Linear (EuclideanSpace.single 2 1))

/-- They lie in the Lie algebra of `SU(2)`. -/
theorem phaseCoeff_mem (v : E₃) :
    phaseCoeff v ∈ Gauge.lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  have e : phaseCoeff v = Gauge.su2Linear ((v 0 * (π ^ 2 / 4)) • EuclideanSpace.single 0 1 +
      v 1 • EuclideanSpace.single 1 1 + v 2 • EuclideanSpace.single 2 1) := by
    simp [phaseCoeff, map_add, map_smul, smul_smul]
  rw [e]
  exact Gauge.su2Linear_mem_lieAlgebra _

/-- The generator `(π / 2) diag(-i, -i, 2i)` of `su(3)`. -/
def generator : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![-((π : ℂ) / 2 * I), -((π : ℂ) / 2 * I), π * I]

/-- The coefficients `generator`, `0`, `0` of an `SU(3)`-connection. -/
def lineCoeff : E₃ →L[ℝ] Matrix (Fin 3) (Fin 3) ℂ :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight generator

/-- They lie in the Lie algebra of `SU(3)`. -/
theorem lineCoeff_mem (v : E₃) :
    lineCoeff v ∈ Gauge.lieAlgebra (Matrix.specialUnitaryGroup (Fin 3) ℂ) := by
  refine (Gauge.mem_lieAlgebra_specialUnitaryGroup_iff _).2 ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [lineCoeff, generator, Matrix.diagonal]
  · simp [lineCoeff, generator, Fin.sum_univ_three, Matrix.trace]
    ring

/-- The holonomy `diag(-i, -i, -1)`, a point of `SU(3)`. -/
def lineHolonomy : Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  ⟨NormedSpace.exp (lineCoeff (EuclideanSpace.single 0 1)), by
    have h := lineCoeff_mem (EuclideanSpace.single 0 1) 1
    rwa [one_smul] at h⟩

/-- Its trace is `-1 - 2i`. -/
theorem trace_lineHolonomy :
    (lineHolonomy : Matrix (Fin 3) (Fin 3) ℂ).trace = -1 - 2 * I := by
  have h : lineCoeff (EuclideanSpace.single 0 1) =
      Matrix.diagonal ![-((π : ℂ) / 2 * I), -((π : ℂ) / 2 * I), (π : ℂ) * I] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lineCoeff, generator]
  show (NormedSpace.exp (lineCoeff (EuclideanSpace.single 0 1))).trace = _
  rw [h, Matrix.exp_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]
  have e : Complex.exp ((π : ℂ) / 2 * I) = I := by
    rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp
  simp [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.exp_neg, e, Complex.exp_pi_mul_I,
    Complex.inv_I]
  ring

/-- The defining representation of `SU(3)` on each component. -/
def defining (r : ℕ) (_ : Fin r) :
    Matrix.specialUnitaryGroup (Fin 3) ℂ →* Matrix (Fin 3) (Fin 3) ℂ :=
  (Matrix.specialUnitaryGroup (Fin 3) ℂ).subtype

/-- The action of the connection with the coefficients `phaseCoeff` is `-π / 2`. -/
theorem action_phaseCoeff :
    Gauge.chernSimonsActionAtLevel (FlatTorus.orientation 3) 1
      (Gauge.Connection.flatTorusLinear phaseCoeff phaseCoeff_mem) = -((π : ℂ) / 2) := by
  rw [action_flatTorusLinear]
  have h0 : phaseCoeff (EuclideanSpace.single 0 1) =
      (π ^ 2 / 4) • Gauge.su2Linear (EuclideanSpace.single 0 1) := by simp [phaseCoeff]
  have h1 : phaseCoeff (EuclideanSpace.single 1 1) =
      Gauge.su2Linear (EuclideanSpace.single 1 1) := by simp [phaseCoeff]
  have h2 : phaseCoeff (EuclideanSpace.single 2 1) =
      Gauge.su2Linear (EuclideanSpace.single 2 1) := by simp [phaseCoeff]
  rw [h0, h1, h2, smul_mul_assoc, Matrix.trace_smul, Gauge.trace_su2Linear_single,
    Complex.real_smul]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- The action of the connection with the coefficients `lineCoeff` is zero. -/
theorem action_lineCoeff :
    Gauge.chernSimonsActionAtLevel (FlatTorus.orientation 3) 1
      (Gauge.Connection.flatTorusLinear lineCoeff lineCoeff_mem) = 0 := by
  rw [action_flatTorusLinear]
  simp [lineCoeff]

/-- `e^{iπ/2} = i`. -/
theorem exp_half_pi : Complex.exp ((π : ℂ) / 2 * I) = I := by
  rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  simp

end ChernSimons.TorusLines

end
