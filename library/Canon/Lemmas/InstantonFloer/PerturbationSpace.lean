/-
Lemmas on the Banach spaces of holonomy perturbations: convergence and smoothness of the series,
and the constant cylinder functions.
-/
import Canon.InstantonFloer.Homology
import Canon.Lemmas.InstantonFloer.LeftInvariant
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Banach spaces of holonomy perturbations: lemmas

* For a perturbation space with functions `F i` and weights `C i`, and a sequence `π` with
  `∑ C i |π i| < ∞`, the series `∑ π i F i` converges absolutely on the configuration space to a
  function that is bounded by a multiple of `∑ C i |π i|`, and that is smooth along every line of
  the configuration space whose direction is bounded by one.
* The constant functions are cylinder functions, of an empty family of circles, and constants
  `c i` form a perturbation space with the weights `C i` when `|c i|` is at most a multiple of
  `C i`.
-/

open scoped Quaternion ContDiff
open Metric MeasureTheory

noncomputable section

namespace SingularInstanton

variable {V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form}

/-- Every iterate of the extended Hessian vanishes on the zero pair. -/
theorem iterate_extendedHessian_zero (G : Gram) (A : Form) (l : ℕ) :
    (extendedHessian G A)^[l] 0 = 0 := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, extendedHessian_zero, ih]

/-- The zero pair is bounded by every non-negative number in every seminorm. -/
theorem hasHessianBound_zero (V : Set ℍ[ℝ]) (G : Gram) (A₀ : Form) (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    HasHessianBound V G A₀ m R 0 := fun l _ x _ => by
  rwa [iterate_extendedHessian_zero, pairNorm_zero]

/-- The zero direction is a smooth orbifold pair. -/
theorem isOrbifoldSmooth_zero_direction (V : Set ℍ[ℝ]) (G : Gram) (A₀ : Form) :
    IsOrbifoldSmooth V G A₀ (0, (0 : Form)) :=
  ⟨contDiffOn_const, fun _ => contDiffOn_const, fun _ _ => ⟨rfl, fun _ => rfl⟩, fun l =>
    ⟨0, fun x hx => hasHessianBound_zero V G A₀ l le_rfl l le_rfl x hx⟩⟩

namespace IsPerturbationSpace

variable {F : ℕ → Form → ℝ} {C : ℕ → ℝ}

/-- The functions of a perturbation space are bounded by a common multiple of their weights. -/
theorem exists_abs_le (h : IsPerturbationSpace V G A₀ F C) :
    ∃ K, 0 ≤ K ∧ ∀ i, ∀ B ∈ configurationSpace V G A₀, |F i B| ≤ K * C i := by
  obtain ⟨K, hK⟩ := h.2.2.2.2.1 0
  refine ⟨max K 0, le_max_right _ _, fun i B hB => ?_⟩
  have h1 := hK i B hB 0 (isOrbifoldSmooth_zero_direction V G A₀)
    (hasHessianBound_zero V G A₀ 0 zero_le_one)
  simp only [iteratedDeriv_zero, smul_zero, add_zero] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.1 i).le)

/-- The series of an element of a perturbation space converges absolutely at every connection of
the configuration space. -/
theorem summable_mul (h : IsPerturbationSpace V G A₀ F C) {π : ℕ → ℝ}
    (hπ : π ∈ perturbationSequences C) {B : Form} (hB : B ∈ configurationSpace V G A₀) :
    Summable fun i => |π i * F i B| := by
  obtain ⟨K, -, hK⟩ := h.exists_abs_le
  refine (hπ.mul_left K).of_nonneg_of_le (fun i => abs_nonneg _) fun i => ?_
  calc |π i * F i B| = |F i B| * |π i| := by rw [abs_mul, mul_comm]
    _ ≤ K * C i * |π i| := mul_le_mul_of_nonneg_right (hK i B hB) (abs_nonneg _)
    _ = K * (C i * |π i|) := mul_assoc _ _ _

/-- The function of an element of a perturbation space is bounded on the configuration space by a
multiple, independent of the element, of the norm `∑ C i |π i|`. -/
theorem exists_abs_tsum_le (h : IsPerturbationSpace V G A₀ F C) :
    ∃ K, ∀ π ∈ perturbationSequences C, ∀ B ∈ configurationSpace V G A₀,
      |∑' i, π i * F i B| ≤ K * ∑' i, C i * |π i| := by
  obtain ⟨K, -, hK⟩ := h.exists_abs_le
  refine ⟨K, fun π hπ B hB => ?_⟩
  have hs := h.summable_mul hπ hB
  rw [← tsum_mul_left]
  refine le_trans ?_ (hs.tsum_le_tsum (fun i => ?_) (hπ.mul_left K))
  · simpa [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (f := fun i => π i * F i B) (by simpa [Real.norm_eq_abs] using hs)
  · calc |π i * F i B| = |F i B| * |π i| := by rw [abs_mul, mul_comm]
      _ ≤ K * C i * |π i| := mul_le_mul_of_nonneg_right (hK i B hB) (abs_nonneg _)
      _ = K * (C i * |π i|) := mul_assoc _ _ _

/-- The function of an element of a perturbation space is smooth along a line of the
configuration space whose direction is bounded by one: the derivatives of every order of the
series converge uniformly. -/
theorem contDiff_tsum_line (h : IsPerturbationSpace V G A₀ F C) {π : ℕ → ℝ}
    (hπ : π ∈ perturbationSequences C) {B b : Form}
    (hline : ∀ s : ℝ, B + s • b ∈ configurationSpace V G A₀)
    (hb : IsOrbifoldSmooth V G A₀ (0, b)) (hb1 : HasHessianBound V G A₀ 0 1 (0, b)) :
    ContDiff ℝ ∞ fun s : ℝ => ∑' i, π i * F i (B + s • b) := by
  have hB : B ∈ configurationSpace V G A₀ := by simpa using hline 0
  choose K hK using fun j => h.2.2.2.2.1 j
  have hsm : ∀ i, ContDiff ℝ ∞ fun s : ℝ => F i (B + s • b) := fun i =>
    (h.2.2.2.1 i B hB b hb).1
  refine contDiff_tsum (v := fun k i => K k * (C i * |π i|))
    (fun i => contDiff_const.mul (hsm i)) (fun k _ => hπ.mul_left (K k)) fun k i s _ => ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, iteratedDeriv_const_mul_field,
    abs_mul]
  have hshift : iteratedDeriv k (fun t : ℝ => F i (B + s • b + t • b)) 0 =
      iteratedDeriv k (fun t : ℝ => F i (B + t • b)) s := by
    have e : (fun t : ℝ => F i (B + s • b + t • b)) =
        fun t : ℝ => (fun r : ℝ => F i (B + r • b)) (s + t) := by
      funext t
      simp [add_smul, add_assoc]
    have h1 := congrFun (iteratedDeriv_comp_const_add (n := k)
      (f := fun r : ℝ => F i (B + r • b)) (s := s)) 0
    rw [e]
    simpa using h1
  rw [← hshift]
  calc |π i| * |iteratedDeriv k (fun t : ℝ => F i (B + s • b + t • b)) 0| ≤
        |π i| * (K k * C i) :=
        mul_le_mul_of_nonneg_left (hK k i _ (hline s) b hb hb1) (abs_nonneg _)
    _ = K k * (C i * |π i|) := by ring

end IsPerturbationSpace

/-! ### Constant cylinder functions -/

/-- A smooth non-negative density on the plane with support in the disc of radius `1/2` and
integral one. -/
theorem exists_discDensity : ∃ μ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ μ ∧
    (∀ y, 0 ≤ μ y) ∧ (∃ r < 1, ∀ y, r ≤ ‖y‖ → μ y = 0) ∧ ∫ y, μ y = 1 := by
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨φ.normed volume, φ.contDiff_normed, φ.nonneg_normed, ⟨1 / 2, by norm_num, fun y hy => ?_⟩,
    φ.integral_normed⟩
  have hmem : y ∉ Function.support (φ.normed volume) := by
    rw [φ.support_normed_eq, mem_ball_zero_iff]
    exact not_lt.2 hy
  simpa [Function.mem_support] using hmem

/-- Every constant function of connections is a cylinder function over every set: that of an
empty family of circles. -/
theorem exists_isCylinder_const (V : Set ℍ[ℝ]) (c : ℝ) :
    ∃ (l : ℕ) (q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ])
      (h : (Fin l → ℍ[ℝ]) → ℝ) (μ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsCylinder V q h μ ∧ (fun _ => c) = cylinderFunctional q h μ := by
  obtain ⟨μ, hμ1, hμ2, hμ3, hμ4⟩ := exists_discDensity
  refine ⟨0, Fin.elim0, fun _ => c, μ, ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, contDiff_const, fun _ _ _ => rfl, hμ1, hμ2, hμ3, hμ4⟩, ?_⟩
  funext B
  rw [cylinderFunctional, integral_const_mul, hμ4, mul_one]

/-- A constant function of connections over an open subset of the sphere has variation zero. -/
theorem variation_const {U : Set ℍ[ℝ]} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) (c : ℝ)
    (B : Form) : variation V (fun _ => c) B = 0 := by
  have h0 : IsVariation V (fun _ => c) B 0 := by
    refine ⟨fun a => contDiffOn_const, fun a x => rfl, fun a x _ => rfl, fun b _ _ _ => ?_⟩
    rw [show (sphereIntegral fun x => ∑ a, inner ℝ ((0 : Form) a x) (b a x)) = 0 by
      simp [sphereIntegral]]
    exact hasDerivAt_const (0 : ℝ) c
  rw [variation, dif_pos ⟨0, h0⟩]
  have h := Classical.choose_spec (⟨0, h0⟩ : ∃ ν, IsVariation V (fun _ => c) B ν)
  exact form_eq_of_forall_sphere_integral_eq hU hV h.1 h0.1 h.2.1 h0.2.1 h.2.2.1 h0.2.2.1
    fun b hb1 hb2 hb3 => (h.2.2.2 b hb1 hb2 hb3).unique (h0.2.2.2 b hb1 hb2 hb3)

/-- A multiple of a component of the connection at a point outside `V` has variation zero on `V`,
as variations are tested on forms with support in `V`. -/
theorem variation_apply_notMem {U : Set ℍ[ℝ]} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    {x₀ : ℍ[ℝ]} (hx₀ : x₀ ∉ V) (c : ℝ) (B : Form) :
    variation V (fun A => c * (A 0 x₀).re) B = 0 := by
  have h0 : IsVariation V (fun A => c * (A 0 x₀).re) B 0 := by
    refine ⟨fun a => contDiffOn_const, fun a x => rfl, fun a x _ => rfl, fun b _ _ hb => ?_⟩
    obtain ⟨K, hKV, -, hK⟩ := hb
    rw [show (sphereIntegral fun x => ∑ a, inner ℝ ((0 : Form) a x) (b a x)) = 0 by
      simp [sphereIntegral]]
    simpa [hK 0 x₀ fun h => hx₀ (hKV h)] using hasDerivAt_const (0 : ℝ) (c * (B 0 x₀).re)
  rw [variation, dif_pos ⟨0, h0⟩]
  have h := Classical.choose_spec (⟨0, h0⟩ : ∃ ν, IsVariation V (fun A => c * (A 0 x₀).re) B ν)
  exact form_eq_of_forall_sphere_integral_eq hU hV h.1 h0.1 h.2.1 h0.2.1 h.2.2.1 h0.2.2.1
    fun b hb1 hb2 hb3 => (h.2.2.2 b hb1 hb2 hb3).unique (h0.2.2.2 b hb1 hb2 hb3)

/-- The linear function of connections with the gradient form `ν`. -/
def linearFunctional (ν : Form) (B : Form) : ℝ :=
  sphereIntegral fun x => ∑ a, inner ℝ (ν a x) (B a x)

/-- A multiple of the linear function of `ν` has variation that multiple of `ν` at the connections
that are smooth on the whole sphere. -/
theorem variation_linearFunctional {ν : Form} (hν : ∀ a, SmoothOn (ν a) (sphere 0 1))
    (hre : ∀ a x, (ν a x).re = 0) (hout : ∀ a x, x ∉ sphere (0 : ℍ[ℝ]) 1 → ν a x = 0) (c : ℝ)
    {B : Form} (hB : ∀ a, SmoothOn (B a) (sphere 0 1)) :
    variation (sphere 0 1) (fun B => c * linearFunctional ν B) B = c • ν := by
  have h0 : IsVariation (sphere 0 1) (fun B => c * linearFunctional ν B) B (c • ν) := by
    refine ⟨fun a => ContDiffOn.const_smul c (hν a), fun a x => by simp [hre a x],
      fun a x hx => by simp [hout a x hx], fun b hb _ _ => ?_⟩
    have hint : ∀ B : Form, (∀ a, SmoothOn (B a) (sphere 0 1)) → Integrable
        (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          ∑ a, inner ℝ (ν a (toQuaternion p)) (B a (toQuaternion p)))
        (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere := fun B hB =>
      integrable_comp_toQuaternion (F := fun x => ∑ a, inner ℝ (ν a x) (B a x))
        (continuousOn_finsetSum _ fun a _ =>
          (SmoothOn.continuousOn (hν a) subset_rfl).inner
            (SmoothOn.continuousOn (hB a) subset_rfl))
    have hlin : ∀ r : ℝ, c * linearFunctional ν (B + r • b) =
        c * linearFunctional ν B + r * (c * linearFunctional ν b) := fun r => by
      have e : (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          ∑ a, inner ℝ (ν a (toQuaternion p)) ((B + r • b) a (toQuaternion p))) =
          fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (∑ a, inner ℝ (ν a (toQuaternion p)) (B a (toQuaternion p))) +
            r * ∑ a, inner ℝ (ν a (toQuaternion p)) (b a (toQuaternion p)) := by
        funext p
        simp [inner_add_right, inner_smul_right, Finset.sum_add_distrib, Finset.mul_sum]
      simp only [linearFunctional, sphereIntegral]
      rw [e, integral_add (hint B hB) ((hint b hb).const_mul r), integral_const_mul]
      ring
    have hval : (sphereIntegral fun x => ∑ a, inner ℝ ((c • ν) a x) (b a x)) =
        c * linearFunctional ν b := by
      simp only [linearFunctional, sphereIntegral, ← integral_const_mul]
      congr 1
      funext p
      simp [inner_smul_left, Finset.mul_sum]
    rw [hval]
    simp only [hlin]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (c * linearFunctional ν b)).const_add
      (c * linearFunctional ν B)
  rw [variation, dif_pos ⟨c • ν, h0⟩]
  have h := Classical.choose_spec (⟨c • ν, h0⟩ :
    ∃ μ, IsVariation (sphere 0 1) (fun B => c * linearFunctional ν B) B μ)
  exact form_eq_of_forall_sphere_integral_eq isOpen_univ (Set.univ_inter _).symm h.1 h0.1 h.2.1
    h0.2.1 h.2.2.1 h0.2.2.1 fun b hb1 hb2 hb3 =>
      (h.2.2.2 b hb1 hb2 hb3).unique (h0.2.2.2 b hb1 hb2 hb3)

/-- The left-invariant field `u₀` on the sphere, zero elsewhere, as a 2-form in the frame. -/
def sphereUnitForm : Form := fun _ => (sphere (0 : ℍ[ℝ]) 1).indicator fun _ => imUnit 0

/-- It is smooth on the sphere, imaginary and zero off the sphere. -/
theorem sphereUnitForm_spec : (∀ a, SmoothOn (sphereUnitForm a) (sphere 0 1)) ∧
    (∀ a x, (sphereUnitForm a x).re = 0) ∧
    ∀ a x, x ∉ sphere (0 : ℍ[ℝ]) 1 → sphereUnitForm a x = 0 := by
  refine ⟨fun a => (contDiffOn_const (c := imUnit 0)).congr fun x hx =>
      Set.indicator_of_mem (show ‖x‖⁻¹ • x ∈ sphere (0 : ℍ[ℝ]) 1 from hx) _,
    fun a x => ?_, fun a x hx => Set.indicator_of_notMem hx _⟩
  have hre : (imUnit 0).re = 0 := rfl
  by_cases hx : x ∈ sphere (0 : ℍ[ℝ]) 1
  · simp only [sphereUnitForm, Set.indicator_of_mem hx, hre]
  · simp only [sphereUnitForm, Set.indicator_of_notMem hx]
    rfl

/-- Constant functions `c i` and positive weights `C i` with `|c i| ≤ K C i` give a perturbation
space over an open subset of the sphere. -/
theorem isPerturbationSpace_const {U : Set ℍ[ℝ]} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    (G : Gram) (A₀ : Form) {c C : ℕ → ℝ} {K : ℝ} (hC : ∀ i, 0 < C i)
    (hc : ∀ i, |c i| ≤ K * C i) :
    IsPerturbationSpace V G A₀ (fun i _ => c i) C := by
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hc 0)) (hC 0)
  have hvar : ∀ i (B : Form), IsVariation V (fun _ => c i) B 0 := by
    intro i B
    refine ⟨fun a => contDiffOn_const, fun a x => rfl, fun a x _ => rfl, fun b _ _ _ => ?_⟩
    have h0 : (sphereIntegral fun x => ∑ a, inner ℝ ((0 : Form) a x) (b a x)) = 0 := by
      simp [sphereIntegral]
    rw [h0]
    exact hasDerivAt_const (0 : ℝ) (c i)
  have hv : ∀ i (B : Form), variation V (fun _ => c i) B = 0 := fun i =>
    variation_const hU hV (c i)
  have hgrad : ∀ i j (B b : Form), gradientDeriv V G (fun _ => c i) j B b = 0 := by
    intro i j B b
    have e : (fun (a : Fin 3) (x : ℍ[ℝ]) =>
        iteratedDeriv j (fun s : ℝ => variation V (fun _ => c i) (B + s • b) a x) 0) =
          (0 : Form) := by
      funext a x
      simp only [hv]
      rw [Pi.zero_apply, Pi.zero_apply, iteratedDeriv_const]
      simp
    rw [gradientDeriv, e, starTwo_zero]
    rfl
  refine ⟨hC, fun i => exists_isCylinder_const V (c i), fun i B _ => ⟨0, hvar i B⟩,
    fun i B _ b _ => ⟨contDiff_const, fun a x _ => ?_⟩, fun j => ⟨K, fun i B _ b _ _ => ?_⟩,
    fun j => ⟨0, fun i B _ b _ _ => ?_⟩,
    fun j m => ⟨0, fun R => ⟨0, fun i B _ b _ _ _ => ?_⟩⟩⟩
  · simp only [hv]
    exact contDiff_const
  · rw [iteratedDeriv_const]
    split_ifs
    · exact hc i
    · rw [abs_zero]
      exact mul_nonneg hK (hC i).le
  · rw [hgrad, zero_mul]
    exact hasHessianBound_zero V G A₀ 0 le_rfl
  · rw [hgrad, zero_mul]
    exact hasHessianBound_zero V G A₀ m le_rfl

/-- The zero function is a holonomy perturbation on every open subset of the sphere. -/
theorem isHolonomyPerturbation_zero_of_isOpen {U : Set ℍ[ℝ]} (hU : IsOpen U)
    (hV : V = U ∩ sphere 0 1) (G : Gram) (A₀ : Form) :
    IsHolonomyPerturbation V G A₀ fun _ => 0 :=
  ⟨fun _ _ => 0, fun _ => 1,
    isPerturbationSpace_const hU hV G A₀ (K := 0) (fun _ => one_pos) (fun _ => by simp),
    0, by simp [perturbationSequences, summable_zero], by simp⟩

end SingularInstanton
