/-
The flat bundles over the circle and their cohomology of degree zero.
-/
import Canon.Lemmas.Gauge.MatrixBundle.LocallyConstant
import Canon.Lemmas.Gauge.SU2
import Canon.Lemmas.Manifold.CircleTangent

/-!
# The flat bundle over the circle with a given holonomy

For an element `ρ` of a group `G` of matrices, the bundle over the circle with two arcs as cover
and the transition function `1` on the upper and `ρ` on the lower half circle has the flat
connection with local forms zero.  Its cohomology of degree zero is the space of the elements `X`
of the span of the Lie algebra of `G` with `ρ X = X ρ`.  For `SU(2)` its dimension is one if `ρ` is
not `1` or `-1`, and three otherwise.

## Main definitions

* `Gauge.MatrixBundle.flatCircle ρ hρ hρ'`: the flat bundle of holonomy `ρ`.
* `Gauge.MatrixBundle.flatCircleConnection ρ hρ hρ'`: its flat connection.
* `Gauge.MatrixBundle.flatCircleZeroEquiv ρ hρ hρ'`: the cohomology of degree zero.

## Main results

* `Gauge.MatrixBundle.finrank_twistedCohomology_zero_flatCircle_of_ne`,
  `Gauge.MatrixBundle.finrank_twistedCohomology_zero_flatCircle_of_eq`: the dimensions for `SU(2)`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.MatrixBundle

/-! ### The bundle -/

/-- The circle without the point `1` (for `false`) and without the point `-1` (for `true`). -/
def circleArc (b : Bool) : Set Circle := {z | (z : ℂ) ≠ if b then -1 else 1}

/-- A point that lies in both arcs is not real. -/
theorem im_ne_zero_of_mem_circleArc {z : Circle} {i j : Bool} (hij : i ≠ j)
    (h : z ∈ circleArc i ∩ circleArc j) : (z : ℂ).im ≠ 0 := fun h0 => by
  have hn := Circle.normSq_coe z
  rw [Complex.normSq_apply, h0, mul_zero, add_zero] at hn
  have h1 : (z : ℂ) = 1 ∨ (z : ℂ) = -1 := (mul_self_eq_one_iff.1 hn).imp
    (fun h => Complex.ext (by simpa using h) (by simpa using h0))
    fun h => Complex.ext (by simpa using h) (by simpa using h0)
  cases i <;> cases j
  · exact hij rfl
  · exact h1.elim h.1 h.2
  · exact h1.elim h.2 h.1
  · exact hij rfl

variable {𝔸 : Type*} [NormedRing 𝔸]

/-- The transition functions of the flat bundle of holonomy `ρ` over the circle: `1` on the upper
half circle; on the lower half circle the second local section is the first times `ρ`. -/
def circleTransition (ρ : 𝔸ˣ) (i j : Bool) (z : Circle) : 𝔸 :=
  if 0 < (z : ℂ).im then 1 else ((ρ ^ ((j.toNat : ℤ) - i.toNat) : 𝔸ˣ) : 𝔸)

/-- On the upper half circle the conjugation by the transition function is trivial. -/
theorem circleTransition_mul_mul_of_pos (ρ : 𝔸ˣ) {z : Circle} (hz : 0 < (z : ℂ).im) (X : 𝔸) :
    circleTransition ρ true false z * X * circleTransition ρ false true z = X := by
  simp [circleTransition, hz]

/-- On the lower half circle the conjugation by the transition function is `X ↦ ρ⁻¹ X ρ`. -/
theorem circleTransition_mul_mul_of_not_pos (ρ : 𝔸ˣ) {z : Circle} (hz : ¬ 0 < (z : ℂ).im) (X : 𝔸) :
    circleTransition ρ true false z * X * circleTransition ρ false true z =
      (ρ⁻¹ : 𝔸ˣ) * X * ρ := by
  simp [circleTransition, hz]

/-- The transition functions are locally constant. -/
theorem circleTransition_eventuallyEq (ρ : 𝔸ˣ) (i j : Bool) {z : Circle}
    (hz : z ∈ circleArc i ∩ circleArc j) :
    circleTransition ρ i j =ᶠ[𝓝 z] fun _ => circleTransition ρ i j z := by
  rcases eq_or_ne i j with rfl | h
  · exact Eventually.of_forall fun w => by simp [circleTransition]
  · have hc : ContinuousAt (fun w : Circle => (w : ℂ).im) z :=
      (Complex.continuous_im.comp continuous_subtype_val).continuousAt
    rcases lt_or_gt_of_ne (im_ne_zero_of_mem_circleArc h hz) with h0 | h0
    · filter_upwards [hc.eventually (eventually_lt_nhds h0)] with w hw
      simp [circleTransition, hw.not_gt, h0.not_gt]
    · filter_upwards [hc.eventually (eventually_gt_nhds h0)] with w hw
      simp [circleTransition, hw, h0]

/-- An element that commutes with `ρ` is fixed by the transition functions. -/
theorem circleTransition_mul_mul (ρ : 𝔸ˣ) {X : 𝔸} (hX : (ρ : 𝔸) * X = X * ρ) (i j : Bool)
    (z : Circle) : circleTransition ρ j i z * X * circleTransition ρ i j z = X := by
  unfold circleTransition
  split_ifs
  · rw [one_mul, mul_one]
  · have h : Commute ((ρ ^ ((i.toNat : ℤ) - j.toNat) : 𝔸ˣ) : 𝔸) X :=
      Commute.units_zpow_left hX _
    rw [h.eq, mul_assoc, ← Units.val_mul, ← zpow_add]
    simp

variable [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- **The flat bundle over the circle with holonomy `ρ`**: two arcs, with the transition function
`1` on the upper half circle and `ρ` on the lower half circle. -/
def flatCircle (ρ : 𝔸ˣ) (hρ : (ρ : 𝔸) ∈ G) (hρ' : ((ρ⁻¹ : 𝔸ˣ) : 𝔸) ∈ G) :
    MatrixBundle.{0} (𝓡 1) Circle G where
  ι := Bool
  baseSet := circleArc
  isOpen_baseSet _ := isOpen_compl_singleton.preimage continuous_subtype_val
  exists_mem z := by
    by_cases h : (z : ℂ) = 1
    · exact ⟨true, show (z : ℂ) ≠ -1 by rw [h]; norm_num⟩
    · exact ⟨false, h⟩
  transition := circleTransition ρ
  contMDiffOn_transition i j z hz :=
    (contMDiffAt_const.congr_of_eventuallyEq
      (circleTransition_eventuallyEq ρ i j hz)).contMDiffWithinAt
  transition_mem i j z _ := by
    unfold circleTransition
    split_ifs
    · exact G.one_mem
    · cases i <;> cases j <;> simp [hρ, hρ']
  transition_self i z _ := by simp [circleTransition]
  transition_mul i j k z _ := by
    unfold circleTransition
    split_ifs
    · exact one_mul 1
    · rw [← Units.val_mul, ← zpow_add]
      congr 2
      ring

/-- The connection with local forms zero on the flat bundle of holonomy `ρ`. -/
def flatCircleConnection (ρ : 𝔸ˣ) (hρ : (ρ : 𝔸) ∈ G) (hρ' : ((ρ⁻¹ : 𝔸ˣ) : 𝔸) ∈ G) :
    (flatCircle ρ hρ hρ').Connection :=
  Connection.ofLocallyConstant _ fun i j _ hz => circleTransition_eventuallyEq ρ i j hz

/-- The open interval of length `2π` that the map `t ↦ exp (i t)` carries onto an arc. -/
def circleArcInterval (b : Bool) : Set ℝ :=
  if b then Ioo (-Real.pi) Real.pi else Ioo 0 (2 * Real.pi)

/-- A point of an arc is `exp (i t)` for a number `t` of an open interval of length `2π`. -/
theorem exists_mem_Ioo_of_mem_circleArc {b : Bool} {z : Circle} (hz : z ∈ circleArc b) :
    ∃ t ∈ circleArcInterval b, Circle.exp t = z := by
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ioc (-Real.pi) Real.pi, Circle.exp t = z :=
    ⟨Complex.arg z, Complex.arg_mem_Ioc _, Circle.exp_arg z⟩
  cases b
  · rcases lt_trichotomy t 0 with h | h | h
    · exact ⟨t + 2 * Real.pi, ⟨by linarith [ht.1], by linarith⟩, Circle.exp_add_two_pi t⟩
    · exact absurd (by simp [h]) hz
    · exact ⟨t, ⟨h, by linarith [ht.2, Real.pi_pos]⟩, rfl⟩
  · refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 fun h => hz ?_⟩, rfl⟩
    simp [h]

/-- For `t` in the interval the point `exp (i t)` lies in the arc. -/
theorem circleExp_mem_circleArc {b : Bool} {t : ℝ}
    (ht : t ∈ circleArcInterval b) :
    Circle.exp t ∈ circleArc b := by
  intro h
  cases b
  · have h1 : Circle.exp t = 1 := Circle.coe_eq_one.1 (by simpa using h)
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h1
    simp only [circleArcInterval, Bool.false_eq_true, if_false, mem_Ioo] at ht
    have h2 : (0 : ℝ) < n := by nlinarith [Real.pi_pos]
    have h3 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h4 : (0 : ℤ) < n := by exact_mod_cast h2
    have h5 : n < 1 := by exact_mod_cast h3
    omega
  · have h1 : Circle.exp t = Circle.exp Real.pi := Subtype.ext (by simpa using h)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
    simp only [circleArcInterval, if_true, mem_Ioo] at ht
    have h2 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos]
    have h3 : (n : ℝ) < 0 := by nlinarith [Real.pi_pos]
    have h4 : (-1 : ℤ) < n := by exact_mod_cast h2
    have h5 : n < 0 := by exact_mod_cast h3
    omega

/-- The derivative along `t ↦ exp (i t)` of a function on the circle, in terms of the exterior
derivative of the form of degree zero. -/
theorem hasDerivAt_apply_circleExp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ζ : (z : Circle) → TangentSpace (𝓡 1) z [⋀^Fin 0]→L[ℝ] V} {t : ℝ}
    (hζ : ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡 1) (Circle.exp t) ζ) (range (𝓡 1))
      (extChartAt (𝓡 1) (Circle.exp t) (Circle.exp t))) :
    HasDerivAt (fun s => ζ (Circle.exp s) ![])
      (Manifold.extDeriv (𝓡 1) ζ (Circle.exp t) ![Manifold.circleExpVelocity t]) t := by
  have he : ζ = fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) y) (Fin 0)
      (ζ y ![]) := by
    funext y
    ext v
    simp [Subsingleton.elim v ![]]
  rw [he, Manifold.contDiffWithinAt_formInChart_constOfIsEmpty_iff] at hζ
  have hm := hζ.mdifferentiableAt (by simp)
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ((fun y => ζ y ![]) ∘ Circle.exp) t :=
    hm.comp t (Manifold.mdifferentiableAt_circleExp t)
  have h2 := h1.differentiableAt.hasDerivAt
  refine h2.congr_deriv ?_
  rw [← Manifold.mvfderiv_circleExpVelocity hm]
  conv_rhs => rw [he]
  exact (Manifold.extDeriv_constOfIsEmpty_apply (fun y => ζ y ![]) (Circle.exp t) hm
    (Manifold.circleExpVelocity t)).symm

/-- A closed form of degree zero on an arc is constant. -/
theorem apply_eq_apply_of_extDeriv_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b : Bool} {ζ : (z : Circle) → TangentSpace (𝓡 1) z [⋀^Fin 0]→L[ℝ] V}
    (hζ : ∀ z ∈ circleArc b, ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡 1) z ζ)
      (range (𝓡 1)) (extChartAt (𝓡 1) z z))
    (hd : ∀ z ∈ circleArc b, Manifold.extDeriv (𝓡 1) ζ z = 0) {z w : Circle}
    (hz : z ∈ circleArc b) (hw : w ∈ circleArc b) : ζ z ![] = ζ w ![] := by
  obtain ⟨t, ht, rfl⟩ := exists_mem_Ioo_of_mem_circleArc hz
  obtain ⟨s, hs, rfl⟩ := exists_mem_Ioo_of_mem_circleArc hw
  have hder : ∀ r ∈ circleArcInterval b, HasDerivAt (fun s => ζ (Circle.exp s) ![]) 0 r :=
    fun r hr => (hasDerivAt_apply_circleExp (hζ _ (circleExp_mem_circleArc hr))).congr_deriv (by
      rw [hd _ (circleExp_mem_circleArc hr)]
      rfl)
  have ho : IsOpen (circleArcInterval b) := by cases b <;> exact isOpen_Ioo
  have hp : IsPreconnected (circleArcInterval b) := by cases b <;> exact isPreconnected_Ioo
  exact ho.is_const_of_deriv_eq_zero hp
    (fun r hr => (hder r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hder r hr).deriv) ht hs

/-! ### The cohomology of degree zero -/

variable [FiniteDimensional ℝ 𝔸] (ρ : 𝔸ˣ) (hρ : (ρ : 𝔸) ∈ G) (hρ' : ((ρ⁻¹ : 𝔸ˣ) : 𝔸) ∈ G)

/-- The map `X ↦ X - ρ⁻¹ X ρ` on the span of the Lie algebra. -/
def subConj : Submodule.span ℝ (lieAlgebra G) →ₗ[ℝ] Submodule.span ℝ (lieAlgebra G) where
  toFun X := ⟨X - (ρ⁻¹ : 𝔸ˣ) * X * ρ, by
    have := FiniteDimensional.complete ℝ 𝔸
    have h := units_conj_mem_span_lieAlgebra ρ⁻¹ hρ' (by rwa [inv_inv]) X.2
    rw [inv_inv] at h
    exact Submodule.sub_mem _ X.2 h⟩
  map_add' X Y := Subtype.ext (by
    simp only [Submodule.coe_add, mul_add, add_mul]
    abel)
  map_smul' c X := Subtype.ext (by
    simp only [Submodule.coe_smul, mul_smul_comm, smul_mul_assoc, smul_sub, RingHom.id_apply])

/-- The kernel of this map are the elements that commute with `ρ`. -/
theorem mem_ker_subConj_iff (X : Submodule.span ℝ (lieAlgebra G)) :
    X ∈ LinearMap.ker (subConj ρ hρ hρ') ↔ (ρ : 𝔸) * X = X * ρ := by
  rw [LinearMap.mem_ker, Subtype.ext_iff]
  show (X : 𝔸) - (ρ⁻¹ : 𝔸ˣ) * X * ρ = 0 ↔ _
  rw [sub_eq_zero, mul_assoc, Units.eq_inv_mul_iff_mul_eq]

/-- The section of the adjoint bundle with constant value `X`, for `X` commuting with `ρ`: a
closed form of degree zero. -/
def flatCircleSection : LinearMap.ker (subConj ρ hρ hρ') →ₗ[ℝ]
    LinearMap.ker ((flatCircleConnection ρ hρ hρ').covariantExtDerivLinear 0) where
  toFun X := ⟨⟨(flatCircle ρ hρ hρ').zeroForm fun _ _ => X.1.1,
      zeroForm_mem_adjointForms (fun _ _ _ => contMDiffAt_const) (fun _ _ _ => X.1.2)
        fun i j z _ => (circleTransition_mul_mul ρ ((mem_ker_subConj_iff ρ hρ hρ' X.1).1 X.2)
          i j z).symm⟩, by
    refine LinearMap.mem_ker.2 (funext fun i => funext fun z => ?_)
    by_cases hz : z ∈ (flatCircle ρ hρ hρ').baseSet i
    · refine (Connection.covariantExtDeriv_ofLocallyConstant _ hz).trans ?_
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [show v = ![v 0] from funext fun k => by fin_cases k; rfl]
      refine (extDeriv_zeroForm_apply hz mdifferentiableAt_const (v 0)).trans ?_
      rw [mfderiv_const]
      rfl
    · exact if_neg hz⟩
  map_add' X Y := Subtype.ext (Subtype.ext
    ((flatCircle ρ hρ hρ').zeroForm_add (fun _ _ => X.1.1) fun _ _ => Y.1.1))
  map_smul' c X := Subtype.ext (Subtype.ext
    ((flatCircle ρ hρ hρ').zeroForm_smul c fun _ _ => X.1.1))

/-- The point `i` of the circle lies on both arcs, in the upper half circle. -/
theorem circleExp_pi_div_two_mem (b : Bool) :
    Circle.exp (Real.pi / 2) ∈ circleArc b ∧ 0 < (Circle.exp (Real.pi / 2) : ℂ).im := by
  cases b <;> simp [circleArc, Complex.ext_iff]

/-- The point `-i` of the circle lies on both arcs, in the lower half circle. -/
theorem circleExp_neg_pi_div_two_mem (b : Bool) :
    Circle.exp (-(Real.pi / 2)) ∈ circleArc b ∧ ¬ 0 < (Circle.exp (-(Real.pi / 2)) : ℂ).im := by
  cases b <;> simp [circleArc, Complex.ext_iff]

/-- A closed form of degree zero is a constant section. -/
theorem flatCircleSection_surjective : Function.Surjective (flatCircleSection ρ hρ hρ') := by
  intro η
  have hη := η.1.2
  have hd : ∀ b, ∀ z ∈ circleArc b, Manifold.extDeriv (𝓡 1) (η.1.1 b) z = 0 := fun b z hz =>
    (Connection.covariantExtDeriv_ofLocallyConstant (P := flatCircle ρ hρ hρ') η.1.1 hz).symm.trans
      (congrFun (congrFun (LinearMap.mem_ker.1 η.2) b) z)
  have hconst : ∀ b, ∀ z ∈ circleArc b, ∀ w ∈ circleArc b, η.1.1 b z ![] = η.1.1 b w ![] :=
    fun b z hz w hw => apply_eq_apply_of_extDeriv_eq_zero
      (contDiffOn_chartDomain_iff.1 (hη.1 b)) (hd b) hz hw
  set p := Circle.exp (Real.pi / 2) with hp
  set q := Circle.exp (-(Real.pi / 2)) with hq
  have hpm := circleExp_pi_div_two_mem
  have hqm := circleExp_neg_pi_div_two_mem
  have h1 : η.1.1 true p ![] = η.1.1 false p ![] :=
    (hη.2.2.2 false true p ⟨(hpm false).1, (hpm true).1⟩ ![]).trans
      (circleTransition_mul_mul_of_pos ρ (hpm true).2 _)
  have h2 : η.1.1 true q ![] = (ρ⁻¹ : 𝔸ˣ) * η.1.1 false q ![] * ρ :=
    (hη.2.2.2 false true q ⟨(hqm false).1, (hqm true).1⟩ ![]).trans
      (circleTransition_mul_mul_of_not_pos ρ (hqm true).2 _)
  obtain ⟨X, hX⟩ : ∃ X : 𝔸, η.1.1 true p ![] = X := ⟨_, rfl⟩
  have hXm : X ∈ Submodule.span ℝ (lieAlgebra G) := hX ▸ hη.2.1 true p ![]
  have hXf : ∀ b, ∀ z ∈ circleArc b, η.1.1 b z ![] = X := by
    rintro (_ | _) z hz
    · exact (hconst false z hz p (hpm false).1).trans (h1.symm.trans hX)
    · exact (hconst true z hz p (hpm true).1).trans hX
  have hXk : (⟨X, hXm⟩ : Submodule.span ℝ (lieAlgebra G)) ∈ LinearMap.ker (subConj ρ hρ hρ') := by
    have h3 : X = (ρ⁻¹ : 𝔸ˣ) * X * ρ := (hXf _ _ (hqm true).1).symm.trans (h2.trans
      (congrArg (fun Y : 𝔸 => (ρ⁻¹ : 𝔸ˣ) * Y * ρ) (hXf _ _ (hqm false).1)))
    rw [mul_assoc, Units.eq_inv_mul_iff_mul_eq] at h3
    exact (mem_ker_subConj_iff ρ hρ hρ' _).2 h3
  refine ⟨⟨⟨X, hXm⟩, hXk⟩, Subtype.ext (Subtype.ext (funext fun b => funext fun z => ?_))⟩
  by_cases hz : z ∈ circleArc b
  · refine (if_pos hz).trans (ContinuousAlternatingMap.ext fun v => ?_)
    rw [show v = ![] from Subsingleton.elim _ _]
    exact (hXf b z hz).symm
  · exact (if_neg hz).trans (hη.2.2.1 b z hz).symm

/-- The constant sections are different. -/
theorem flatCircleSection_injective : Function.Injective (flatCircleSection ρ hρ hρ') := by
  intro X Y h
  have h1 := congrFun (congrFun (congrArg (fun η => η.1.1) h) true) (Circle.exp (Real.pi / 2))
  have h2 : ∀ Z, (flatCircleSection ρ hρ hρ' Z).1.1 true (Circle.exp (Real.pi / 2)) ![] = Z.1.1 :=
    fun Z => congrArg (fun F : TangentSpace (𝓡 1) (Circle.exp (Real.pi / 2)) [⋀^Fin 0]→L[ℝ] 𝔸 =>
      F ![]) (if_pos (circleExp_pi_div_two_mem true).1)
  exact Subtype.ext (Subtype.ext (by rw [← h2 X, ← h2 Y]; exact congrArg (fun F => F ![]) h1))

/-- **The cohomology of degree zero of the flat bundle of holonomy `ρ` over the circle** is the
space of the elements `X` of the span of the Lie algebra with `ρ X = X ρ`. -/
def flatCircleZeroEquiv : LinearMap.ker (subConj ρ hρ hρ') ≃ₗ[ℝ]
    (flatCircleConnection ρ hρ hρ').twistedCohomology 0 :=
  LinearEquiv.ofBijective ((Submodule.mkQ _).comp (flatCircleSection ρ hρ hρ')) (by
    refine ⟨LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun X hX => ?_),
      (Submodule.mkQ_surjective _).comp (flatCircleSection_surjective ρ hρ hρ')⟩
    have h1 : (flatCircleSection ρ hρ hρ' X).1.1 = 0 := (Submodule.Quotient.mk_eq_zero _).1 hX
    exact flatCircleSection_injective ρ hρ hρ' ((Subtype.ext (Subtype.ext h1)).trans
      (map_zero (flatCircleSection ρ hρ hρ')).symm))

/-! ### The group `SU(2)` -/

section SU2

open SU2Rep
open scoped Matrix.Norms.L2Operator

variable (U : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
  (hU : (U : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
  (hU' : ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) ∈
    Matrix.specialUnitaryGroup (Fin 2) ℂ)

/-- For `U = 1` and `U = -1` the whole Lie algebra of `SU(2)` commutes with `U`. -/
theorem finrank_ker_subConj_of_eq (h : (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨
    (U : Matrix (Fin 2) (Fin 2) ℂ) = -1) :
    Module.finrank ℝ (LinearMap.ker (subConj U hU hU')) = 3 := by
  have h1 : LinearMap.ker (subConj U hU hU') = ⊤ := by
    refine eq_top_iff.2 fun X _ => (mem_ker_subConj_iff U hU hU' X).2 ?_
    rcases h with h | h <;> rw [h] <;> simp
  rw [h1, finrank_top, span_lieAlgebra_specialUnitaryGroup_two, finrank_su2]

/-- For `U` in `SU(2)` different from `1` and `-1` the elements of the Lie algebra that commute with
`U` make a line. -/
theorem finrank_ker_subConj_of_ne (h1 : (U : Matrix (Fin 2) (Fin 2) ℂ) ≠ 1)
    (h2 : (U : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1) :
    Module.finrank ℝ (LinearMap.ker (subConj U hU hU')) = 1 := by
  have hv : vecPart (U : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := fun h =>
    ((vecPart_eq_zero_iff ⟨U, hU⟩).1 h).elim h1 h2
  obtain ⟨a, b, c, habc⟩ := mem_su2_iff_exists.1 (vecPart_mem (U : Matrix (Fin 2) (Fin 2) ℂ))
  have hcomm : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (U : Matrix (Fin 2) (Fin 2) ℂ) * X = X * U ↔
      su2Mat a b c * X = X * su2Mat a b c := fun X => by
    rw [← habc]
    exact commute_iff_commute_vecPart ⟨U, hU⟩ X
  have hmem : su2Mat a b c ∈
      Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) := by
    rw [span_lieAlgebra_specialUnitaryGroup_two]
    exact su2Mat_mem a b c
  refine (finrank_eq_one_iff_of_nonzero' (⟨⟨su2Mat a b c, hmem⟩,
    (mem_ker_subConj_iff U hU hU' _).2 ((hcomm _).2 rfl)⟩ : LinearMap.ker (subConj U hU hU'))
    fun h => hv (habc.trans (congrArg (fun X => X.1.1) h))).2 fun X => ?_
  have hX := (hcomm _).1 ((mem_ker_subConj_iff U hU hU' X.1).1 X.2)
  have hX2 : (X.1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ su2 := by
    rw [← span_lieAlgebra_specialUnitaryGroup_two]
    exact X.1.2
  obtain ⟨x, y, z, hxyz⟩ := mem_su2_iff_exists.1 hX2
  rw [hxyz, su2Mat_commute_iff] at hX
  have hn : a * a + b * b + c * c ≠ 0 := fun h => hv (by
    rw [habc, su2Mat_eq_zero_iff]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩)
  refine ⟨(a * x + b * y + c * z) / (a * a + b * b + c * c), Subtype.ext (Subtype.ext ?_)⟩
  show _ • su2Mat a b c = X.1.1
  rw [hxyz, smul_su2Mat]
  obtain ⟨e1, e2, e3⟩ := hX
  congr 1 <;> rw [div_mul_eq_mul_div, div_eq_iff hn]
  · linear_combination b * e3 - c * e2
  · linear_combination c * e1 - a * e3
  · linear_combination a * e2 - b * e1

/-- The flat `SU(2)`-bundle over the circle of holonomy different from `1` and `-1` has cohomology
of dimension one in degree zero. -/
theorem finrank_twistedCohomology_zero_flatCircle_of_ne
    (h1 : (U : Matrix (Fin 2) (Fin 2) ℂ) ≠ 1) (h2 : (U : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1) :
    Module.finrank ℝ ((flatCircleConnection U hU hU').twistedCohomology 0) = 1 := by
  rw [← (flatCircleZeroEquiv U hU hU').finrank_eq, finrank_ker_subConj_of_ne U hU hU' h1 h2]

/-- The flat `SU(2)`-bundle over the circle of holonomy `1` or `-1` has cohomology of dimension
three in degree zero. -/
theorem finrank_twistedCohomology_zero_flatCircle_of_eq
    (h : (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (U : Matrix (Fin 2) (Fin 2) ℂ) = -1) :
    Module.finrank ℝ ((flatCircleConnection U hU hU').twistedCohomology 0) = 3 := by
  rw [← (flatCircleZeroEquiv U hU hU').finrank_eq, finrank_ker_subConj_of_eq U hU hU' h]

end SU2

end Gauge.MatrixBundle

end
