/-
Minima of perturbations of the Chern-Simons function over a closed orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Perturbed
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The second derivative at a minimum

If a perturbation of the Chern-Simons function over a closed orbifold grows at least like a square
along a line of connections, then its second derivative is at least that of the square.  So at a
connection where the perturbation is least, its term in the extended Hessian is not negative.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.two_mul_le_integral_inner_deriv`
* `FurtherProofs.Orbifold.SliceTerm.inner_hessianTerm_nonneg`
-/

open scoped Manifold NNReal Quaternion Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {T : MetricFrame I X 3} {F : QuaternionBundle T}
  {A a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The second derivative of a function which grows at least like a square** is not less than that
of the square. -/
theorem two_mul_le_integral_inner_deriv (S : SliceTerm F) (hA : F.IsConnection A)
    (ha : F.IsConnection a) {c : ℝ}
    (h : ∀ᶠ s : ℝ in 𝓝 0, S.function A + c * s ^ 2 ≤ S.function (A + s • a)) :
    2 * c ≤ ∫ x, ⟪S.deriv A a x, a x⟫ ∂T.volume := by
  have hl (s : ℝ) : (fun x => _root_.deriv (fun s : ℝ => (A + s • a) x) s) = a := funext fun x =>
    (((hasDerivAt_id s).smul_const (a x)).const_add (A x)).deriv.trans (one_smul ℝ (a x))
  have hi {c : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hc : F.IsConnection c) :
      Integrable (fun x => ⟪c x, a x⟫) T.volume :=
    (hc.1.contMDiff_inner ha.1).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs (s : ℝ) := (hA.line ha).isConnection s
  obtain ⟨R, hR⟩ := ha.1.exists_orderSize_le 0
  have hb (s : ℝ) (x : X) : ‖⟪S.deriv (A + s • a) a x, a x⟫‖ ≤ R * S.bound * R := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ (enorm_le_coe.1 (hR x)) (norm_nonneg _)
      (by positivity))
    have h1 : ‖S.deriv (A + s • a) a x‖ₑ ≤ (R * S.bound : ℝ≥0) := by
      refine (S.enorm_deriv_le x (hs s) ha).trans ((S.majorant.mono (h := fun _ => R * 1)
        (fun y => (hR y).trans_eq (mul_one _).symm) x).trans ?_)
      rw [S.majorant.smul R measurable_const, ENNReal.coe_mul]
      exact mul_le_mul_right (S.majorant_one_le x) _
    exact enorm_le_coe.1 h1
  set f : ℝ → ℝ := fun s => S.function (A + s • a) - c * s ^ 2
  have h1 (s : ℝ) : HasDerivAt f (∫ x, ⟪S.toFun (A + s • a) x, a x⟫ ∂T.volume - 2 * c * s) s := by
    have h1 := S.hasDerivAt_function s (hA.line ha)
    simp only [congrFun (hl s)] at h1
    refine h1.sub (((hasDerivAt_pow 2 s).const_mul c).congr_deriv ?_)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have h2 : HasDerivAt (fun s : ℝ => ∫ x, ⟪S.toFun (A + s • a) x, a x⟫ ∂T.volume - 2 * c * s)
      (∫ x, ⟪S.deriv (A + (0 : ℝ) • a) a x, a x⟫ ∂T.volume - 2 * c) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
      (bound := fun _ => R * S.bound * R) (F' := fun s x => ⟪S.deriv (A + s • a) a x, a x⟫)
      univ_mem (.of_forall fun s => (hi (isConnection (hs s))).1) (hi (isConnection (hs 0)))
      (hi (isConnection_deriv (hs 0) ha)).1 (ae_of_all _ fun x s _ => hb s x)
      (continuous_const.integrable_of_hasCompactSupport (.of_compactSpace _))
      (ae_of_all _ fun x s _ => ?_)).2.sub (hasDerivAt_const_mul (2 * c))
    have h3 := S.hasDerivAt s x (hA.line ha)
    rw [hl] at h3
    simpa using h3.inner ℝ (hasDerivAt_const s (a x))
  have h3 : _root_.deriv f = fun s : ℝ => ∫ x, ⟪S.toFun (A + s • a) x, a x⟫ ∂T.volume - 2 * c * s :=
    funext fun s => (h1 s).deriv
  have h4 : IsLocalMin f 0 := h.mono fun s hs => by simpa [f, le_sub_iff_add_le] using hs
  by_contra! hn
  have h5 := isLocalMax_of_deriv_deriv_neg (f := f) (x₀ := 0)
    (by rw [h3, h2.deriv, zero_smul, add_zero]; linarith) h4.deriv_eq_zero (h1 0).continuousAt
  have h6 : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [h4, h5] with s h6 h7 using le_antisymm h7 h6
  have h7 := h6.deriv.deriv_eq
  simp only [h3, h2.deriv, zero_smul, add_zero, deriv_const', deriv_const] at h7
  linarith

/-- **The term in the extended Hessian at a minimum** is not negative. -/
theorem inner_hessianTerm_nonneg (S : SliceTerm F) (hA : F.IsConnection A)
    (h : ∀ B, F.IsConnection B → S.function A ≤ S.function B)
    (u : SmoothSection F.imaginaryPairs) : 0 ≤ ⟪S.hessianTerm hA u, u⟫ := by
  rw [SmoothSection.inner_def]
  have hu := isConnection_snd u
  have h1 := S.two_mul_le_integral_inner_deriv hA hu (c := 0)
    (.of_forall fun s => by simpa using h _ ((hA.line hu).isConnection s))
  rw [mul_zero] at h1
  refine h1.trans_eq (integral_congr_ae (ae_of_all _ fun x => ?_))
  exact ((WithLp.prod_inner_apply _ _).trans ((congrArg (· + _) (inner_zero_left _)).trans
    (zero_add _))).symm

end FurtherProofs.Orbifold.SliceTerm
