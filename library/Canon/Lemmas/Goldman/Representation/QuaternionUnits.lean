/-
Representations of the integers in the units of the quaternions, near the trivial one.
-/
import Canon.Goldman.LiouvilleMeasure
import Canon.Lemmas.Goldman.LieGroup.UnitsCurve
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Quaternion
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Representations of `ℤ` in `ℍˣ` near the trivial one

The representations of `ℤ` are the units, and `q ↦ 1 + q` parametrises them by an open set of
quaternions, invariant under conjugation.  At the trivial representation the centraliser is the
whole group, which is not commutative, and the first cohomology is the space of quaternions, on
which it acts by conjugation.

## Main results

* `Goldman.QuaternionLine.isOpen_image_mk_rep`: open sets of parameters have open sets of classes.
* `Goldman.QuaternionLine.velocity_rep`: the velocity at `n` along `v` is `n v`.
* `Goldman.QuaternionLine.existsUnique_velocity_rep`,
  `Goldman.QuaternionLine.velocity_equivariant_rep`: they identify the parameters with the first
  cohomology, equivariantly.
-/

open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology Quaternion

noncomputable section

namespace Goldman.QuaternionLine

/-- The integers, written multiplicatively. -/
abbrev Line : Type := Multiplicative ℤ

/-- The generator. -/
abbrev gen : Line := Multiplicative.ofAdd 1

/-- Four real parameters. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 4)

/-- The parameters as quaternions. -/
def coord : Space ≃L[ℝ] ℍ[ℝ] :=
  Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv

/-- The parameters `q` with `1 + q` a unit. -/
def domain : TopologicalSpace.Opens Space :=
  ⟨{q | 1 + coord q ≠ 0},
    (isClosed_singleton.preimage (continuous_const.add coord.continuous)).isOpen_compl⟩

theorem mem_domain {q : Space} : q ∈ domain ↔ 1 + coord q ≠ 0 := Iff.rfl

theorem zero_mem_domain : (0 : Space) ∈ domain := by
  rw [mem_domain, map_zero, add_zero]
  exact one_ne_zero

/-- The unit `1 + q`, and `1` where this is zero. -/
def unit (q : Space) : ℍ[ℝ]ˣ :=
  open Classical in if h : 1 + coord q = 0 then 1 else Units.mk0 _ h

theorem val_unit {q : Space} (hq : q ∈ domain) : ((unit q : ℍ[ℝ]ˣ) : ℍ[ℝ]) = 1 + coord q := by
  rw [unit, dif_neg (mem_domain.1 hq), Units.val_mk0]

/-- The representation with value `1 + q` at the generator. -/
def rep (q : Space) : Line →* ℍ[ℝ]ˣ := zpowersHom _ (unit q)

theorem rep_gen (q : Space) : rep q gen = unit q := zpow_one _

theorem rep_apply (q : Space) (γ : Line) : rep q γ = unit q ^ γ.toAdd := rfl

theorem unit_zero : unit 0 = 1 := Units.ext (by rw [val_unit zero_mem_domain]; simp)

theorem rep_zero : rep 0 = 1 := MonoidHom.ext fun γ => by
  rw [rep_apply, unit_zero, one_zpow, MonoidHom.one_apply]

/-- The parameter of a representation. -/
def param (φ : Line →* ℍ[ℝ]ˣ) : Space := coord.symm ((φ gen : ℍ[ℝ]) - 1)

theorem param_mem (φ : Line →* ℍ[ℝ]ˣ) : param φ ∈ domain := by
  rw [mem_domain, param, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  exact Units.ne_zero _

theorem rep_param (φ : Line →* ℍ[ℝ]ˣ) : rep (param φ) = φ :=
  MonoidHom.ext_mint <| (rep_gen _).trans <| Units.ext <| by
    rw [val_unit (param_mem φ), param, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]

theorem param_rep {q : Space} (hq : q ∈ domain) : param (rep q) = q := by
  rw [param, rep_gen, val_unit hq, add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]

/-- Conjugation of the parameters. -/
def act (h : ℍ[ℝ]ˣ) (q : Space) : Space := coord.symm ((h : ℍ[ℝ]) * coord q * (↑h⁻¹ : ℍ[ℝ]))

theorem one_add_act (h : ℍ[ℝ]ˣ) (q : Space) :
    1 + coord (act h q) = (h : ℍ[ℝ]) * (1 + coord q) * (↑h⁻¹ : ℍ[ℝ]) := by
  rw [act, ContinuousLinearEquiv.apply_symm_apply, mul_add, add_mul, mul_one, Units.mul_inv]

theorem act_mem (h : ℍ[ℝ]ˣ) {q : Space} (hq : q ∈ domain) : act h q ∈ domain := by
  rw [mem_domain, one_add_act]
  exact mul_ne_zero (mul_ne_zero h.ne_zero (mem_domain.1 hq)) (h⁻¹).ne_zero

theorem act_zero (h : ℍ[ℝ]ˣ) : act h 0 = 0 := by simp [act]

theorem act_mul (h k : ℍ[ℝ]ˣ) (q : Space) : act (h * k) q = act h (act k q) := by
  simp [act, mul_assoc, mul_inv_rev]

theorem act_center {h : ℍ[ℝ]ˣ} (hh : h ∈ Subgroup.center ℍ[ℝ]ˣ) {q : Space} (hq : q ∈ domain) :
    act h q = q := by
  have e : (unit q : ℍ[ℝ]ˣ) * h = h * unit q := Subgroup.mem_center_iff.1 hh (unit q)
  have e' := congrArg Units.val e
  simp only [Units.val_mul, val_unit hq] at e'
  refine coord.injective (add_left_cancel (a := (1 : ℍ[ℝ])) ?_)
  rw [one_add_act, ← e', mul_assoc, Units.mul_inv, mul_one]

theorem rep_act (h : ℍ[ℝ]ˣ) {q : Space} (hq : q ∈ domain) :
    rep (act h q) = (MulAut.conj h).toMonoidHom.comp (rep q) :=
  MonoidHom.ext_mint <| Units.ext <| by
    show ((rep (act h q) gen : ℍ[ℝ]ˣ) : ℍ[ℝ]) = ((h * rep q gen * h⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])
    rw [rep_gen, rep_gen, val_unit (act_mem h hq), one_add_act, Units.val_mul, Units.val_mul,
      val_unit hq]

/-- Conjugation is the linear map `v ↦ h v h⁻¹`. -/
def actL (h : ℍ[ℝ]ˣ) : Space →L[ℝ] Space :=
  (coord.symm : ℍ[ℝ] →L[ℝ] Space).comp
    ((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (h : ℍ[ℝ]) (↑h⁻¹ : ℍ[ℝ])).comp
      (coord : Space →L[ℝ] ℍ[ℝ]))

theorem act_eq_actL (h : ℍ[ℝ]ˣ) : act h = actL h :=
  funext fun q => by simp [act, actL]

theorem contDiff_act (h : ℍ[ℝ]ˣ) : ContDiff ℝ ∞ (act h) := by
  rw [act_eq_actL]
  exact (actL h).contDiff

theorem fderiv_act (h : ℍ[ℝ]ˣ) (x v : Space) : fderiv ℝ (act h) x v = act h v := by
  rw [act_eq_actL, ContinuousLinearMap.fderiv]

/-- Two parameters have one class exactly when they are conjugate. -/
theorem mk_rep_eq_iff {q q' : Space} (hq : q ∈ domain) (hq' : q' ∈ domain) :
    HomConj.mk (rep q) = HomConj.mk (rep q') ↔ ∃ h, act h q = q' := by
  constructor
  · intro e
    obtain ⟨g, hg⟩ := Quotient.exact e
    refine ⟨g, ?_⟩
    rw [← param_rep hq', hg, ← rep_act g hq, param_rep (act_mem g hq)]
  · rintro ⟨h, rfl⟩
    exact Quotient.sound ⟨h, rep_act h hq⟩

theorem continuous_value :
    Continuous[homTopology Line ℍ[ℝ]ˣ, _] fun φ : Line →* ℍ[ℝ]ˣ => ((φ gen : ℍ[ℝ]ˣ) : ℍ[ℝ]) := by
  let _ := homTopology Line ℍ[ℝ]ˣ
  exact Units.continuous_val.comp ((continuous_apply (A := fun _ : Line => ℍ[ℝ]ˣ) gen).comp
    (continuous_induced_dom (f := fun φ : Line →* ℍ[ℝ]ˣ => (φ : Line → ℍ[ℝ]ˣ))))

/-- Open sets of parameters have open sets of classes. -/
theorem isOpen_image_mk_rep {O : Set Space} (hO : IsOpen O) (hOD : O ⊆ (domain : Set Space)) :
    IsOpen[homConjTopology Line ℍ[ℝ]ˣ] ((fun q => HomConj.mk (rep q)) '' O) := by
  let _ := homTopology Line ℍ[ℝ]ˣ
  refine isOpen_coinduced.2 ?_
  have key : HomConj.mk ⁻¹' ((fun q => HomConj.mk (rep q)) '' O) =
      ⋃ h : ℍ[ℝ]ˣ, (fun φ => act h (param φ)) ⁻¹' O := by
    ext φ
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨q, hq, e⟩
      rw [← rep_param φ] at e
      obtain ⟨h, hh⟩ := (mk_rep_eq_iff (param_mem φ) (hOD hq)).1 e.symm
      exact ⟨h, hh.symm ▸ hq⟩
    · rintro ⟨h, hh⟩
      refine ⟨_, hh, ?_⟩
      conv_rhs => rw [← rep_param φ]
      exact ((mk_rep_eq_iff (param_mem φ) (act_mem h (param_mem φ))).2 ⟨h, rfl⟩).symm
  rw [key]
  exact isOpen_iUnion fun h => hO.preimage <| (contDiff_act h).continuous.comp
    (coord.symm.continuous.comp (continuous_value.sub continuous_const))

/-- The family is smooth. -/
theorem contMDiffOn_rep (γ : Line) :
    ContMDiffOn 𝓘(ℝ, Space) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q => rep q γ) (domain : Set Space) := by
  have hu : ContMDiffOn 𝓘(ℝ, Space) 𝓘(ℝ, ℍ[ℝ]) ∞ unit (domain : Set Space) := by
    have hv : ContMDiffOn 𝓘(ℝ, Space) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : Space => 1 + coord q)
        (domain : Set Space) :=
      ((contDiff_const.add coord.contDiff).contDiffOn).contMDiffOn
    intro q hq
    have hc : ContMDiffWithinAt 𝓘(ℝ, Space) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q => ((unit q : ℍ[ℝ]ˣ) : ℍ[ℝ]))
        (domain : Set Space) q :=
      (hv q hq).congr (fun y hy => val_unit hy) (val_unit hq)
    exact contMDiffWithinAt_iff_target.2 ⟨Units.isOpenEmbedding_val.toIsInducing.continuousWithinAt_iff.2
      hc.continuousWithinAt, by simpa [Function.comp_def, mfld_simps] using hc⟩
  rcases Int.eq_nat_or_neg γ.toAdd with ⟨n, hn | hn⟩
  · exact ((contMDiff_pow n).comp_contMDiffOn hu).congr fun q _ => by simp [rep_apply, hn]
  · exact ((contMDiff_pow n).comp_contMDiffOn hu).inv.congr fun q _ => by simp [rep_apply, hn]

/-- The derivative at a point where a curve of units is `1` of its powers. -/
theorem hasDerivAt_zpow {c : ℝ → ℍ[ℝ]ˣ} {w : ℍ[ℝ]}
    (hc : HasDerivAt (fun t => (c t : ℍ[ℝ])) w 0) (h0 : c 0 = 1) (n : ℤ) :
    HasDerivAt (fun t => ((c t ^ n : ℍ[ℝ]ˣ) : ℍ[ℝ])) ((n : ℝ) • w) 0 := by
  have hn : ∀ m : ℕ, HasDerivAt (fun t => ((c t ^ m : ℍ[ℝ]ˣ) : ℍ[ℝ])) ((m : ℝ) • w) 0 := by
    intro m
    induction m with
    | zero => simpa using hasDerivAt_const (0 : ℝ) (1 : ℍ[ℝ])
    | succ m ih =>
      have := ih.mul hc
      simp only [h0, Units.val_one, one_pow, mul_one, one_mul] at this
      simpa [pow_succ, add_smul, Pi.mul_def] using this
  have hi : HasDerivAt (fun t => (((c t)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) (-w) 0 := by
    have h1 := (hasFDerivAt_ringInverse (1 : ℍ[ℝ]ˣ)).comp_hasDerivAt_of_eq (0 : ℝ) hc
      (by rw [h0])
    simpa [Function.comp_def] using h1
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hn m
  · have hm : HasDerivAt (fun t => (((c t)⁻¹ ^ m : ℍ[ℝ]ˣ) : ℍ[ℝ])) ((m : ℝ) • -w) 0 := by
      clear hn
      induction m with
      | zero => simpa using hasDerivAt_const (0 : ℝ) (1 : ℍ[ℝ])
      | succ m ih =>
        have := ih.mul hi
        simp only [h0, inv_one, Units.val_one, one_pow, mul_one, one_mul] at this
        simpa [pow_succ, add_smul, Pi.mul_def, neg_add, add_comm] using this
    simpa [smul_neg] using hm

/-- The velocity at `γ` along `v` is `γ v`. -/
theorem velocity_rep (v : Space) (γ : Line) :
    @id ℍ[ℝ] (velocity 𝓘(ℝ, ℍ[ℝ]) (fun t : ℝ => rep (t • v)) γ) =
      (γ.toAdd : ℝ) • coord v := by
  refine Units.mfderiv_curve_apply_one ?_
  have hl : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h1 : HasDerivAt (fun t : ℝ => 1 + coord (t • v)) (coord v) 0 :=
    (coord.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl).const_add 1
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t • v ∈ domain :=
    hl.continuousAt.eventually_mem (domain.isOpen.mem_nhds (by simpa using zero_mem_domain))
  have hc : HasDerivAt (fun t : ℝ => ((unit (t • v) : ℍ[ℝ]ˣ) : ℍ[ℝ])) (coord v) 0 :=
    h1.congr_of_eventuallyEq (hev.mono fun t ht => val_unit ht)
  refine (hasDerivAt_zpow hc (by simp [unit_zero]) γ.toAdd).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_)
  simp [rep_apply, unit_zero]

/-- The adjoint action of the units. -/
theorem ad_eq (h : ℍ[ℝ]ˣ) (X : GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ) :
    @id ℍ[ℝ] (LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ h X) =
      (h : ℍ[ℝ]) * @id ℍ[ℝ] X * (↑h⁻¹ : ℍ[ℝ]) :=
  Units.mfderiv_conj_apply h (@id ℍ[ℝ] X)

/-- A cocycle at the trivial representation is `γ u₁`. -/
theorem cocycle_eq (u : groupCohomology.cocycles₁
      (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ).comp (1 : Line →* ℍ[ℝ]ˣ))))
    (γ : Line) : @id ℍ[ℝ] (u γ) = (γ.toAdd : ℝ) • @id ℍ[ℝ] (u gen) := by
  let f : Additive Line →+ ℍ[ℝ] := AddMonoidHom.mk' (fun a => @id ℍ[ℝ] (u (Additive.toMul a)))
    fun a b => by
      have h := (groupCohomology.mem_cocycles₁_iff (u : Line → _)).1 u.2
        (Additive.toMul a) (Additive.toMul b)
      refine h.trans ((add_comm _ _).trans ?_)
      exact congrArg (fun z : ℍ[ℝ] => @id ℍ[ℝ] (u (Additive.toMul a)) + z)
        ((ad_eq _ _).trans (by simp))
  show f (Additive.ofMul γ) = _
  have e : γ = gen ^ γ.toAdd := Multiplicative.toAdd.injective (by simp)
  conv_lhs => rw [e, ofMul_zpow, map_zsmul]
  exact (Int.cast_smul_eq_zsmul ℝ _ _).symm

/-- The velocities identify the parameters with the first cohomology at the trivial
representation. -/
theorem existsUnique_velocity_rep (u : groupCohomology.cocycles₁
      (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ).comp (1 : Line →* ℍ[ℝ]ˣ)))) :
    ∃! v, ∃ X, ∀ γ, u γ = velocity 𝓘(ℝ, ℍ[ℝ]) (fun t : ℝ => rep (t • v)) γ +
      (LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ ((1 : Line →* ℍ[ℝ]ˣ) γ) X - X) := by
  have key : ∀ v, (∃ X, ∀ γ, u γ = velocity 𝓘(ℝ, ℍ[ℝ]) (fun t : ℝ => rep (t • v)) γ +
      (LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ ((1 : Line →* ℍ[ℝ]ˣ) γ) X - X)) ↔
      coord v = @id ℍ[ℝ] (u gen) := by
    intro v
    constructor
    · rintro ⟨X, hX⟩
      have h := hX gen
      rw [MonoidHom.one_apply, map_one, Module.End.one_apply, sub_self, add_zero] at h
      simpa using ((congrArg (@id ℍ[ℝ]) h).trans (velocity_rep v gen)).symm
    · intro h
      refine ⟨0, fun γ => ?_⟩
      rw [map_zero, sub_zero, add_zero]
      exact (cocycle_eq u γ).trans ((h ▸ velocity_rep v γ).symm)
  exact ⟨coord.symm (@id ℍ[ℝ] (u gen)), (key _).2 (coord.apply_symm_apply _),
    fun w hw => coord.injective (((key w).1 hw).trans (coord.apply_symm_apply _).symm)⟩

/-- With conjugation the velocities are equivariant. -/
theorem velocity_equivariant_rep (h : ℍ[ℝ]ˣ) (v : Space) : ∃ X, ∀ γ,
    LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ h
        (velocity 𝓘(ℝ, ℍ[ℝ]) (fun t : ℝ => rep (t • v)) γ) =
      velocity 𝓘(ℝ, ℍ[ℝ]) (fun t : ℝ => rep (t • act h v)) γ +
        (LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ ((1 : Line →* ℍ[ℝ]ˣ) γ) X - X) := by
  refine ⟨0, fun γ => ?_⟩
  rw [map_zero, sub_zero, add_zero]
  refine (ad_eq _ _).trans (Eq.trans ?_ (velocity_rep (act h v) γ).symm)
  rw [velocity_rep, act, ContinuousLinearEquiv.apply_symm_apply, mul_smul_comm, smul_mul_assoc]

/-- Smooth families lift through every parameter of their class. -/
theorem exists_lift_rep {d : ℕ} (τ : EuclideanSpace ℝ (Fin d) → (Line →* ℍ[ℝ]ˣ))
    (y : EuclideanSpace ℝ (Fin d))
    (hτ : ∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun w => τ w γ) y)
    {q : Space} (hq : q ∈ domain) (e : HomConj.mk (τ y) = HomConj.mk (rep q)) :
    ∃ s : EuclideanSpace ℝ (Fin d) → Space, ContDiffAt ℝ ∞ s y ∧ s y = q ∧
      ∀ᶠ w in 𝓝 y, s w ∈ domain ∧ HomConj.mk (τ w) = HomConj.mk (rep (s w)) := by
  rw [← rep_param (τ y)] at e
  obtain ⟨h, hh⟩ := (mk_rep_eq_iff (param_mem _) hq).1 e
  have hv : ContDiffAt ℝ ∞ (fun w => ((τ w gen : ℍ[ℝ]ˣ) : ℍ[ℝ])) y :=
    (Units.contMDiff_val.contMDiffAt.comp y (hτ gen)).contDiffAt
  refine ⟨fun w => act h (param (τ w)), (contDiff_act h).contDiffAt.comp y
    (coord.symm.contDiff.contDiffAt.comp y (hv.sub contDiffAt_const)), hh,
    Filter.Eventually.of_forall fun w => ⟨act_mem h (param_mem _), ?_⟩⟩
  conv_lhs => rw [← rep_param (τ w)]
  exact (mk_rep_eq_iff (param_mem _) (act_mem h (param_mem _))).2 ⟨h, rfl⟩

/-! ### Coordinates of two units -/

/-- The quaternion `i` as a unit. -/
def unitI : ℍ[ℝ]ˣ :=
  Units.mk0 ⟨0, 1, 0, 0⟩ fun h => by simpa using congrArg QuaternionAlgebra.imI h

/-- The quaternion `j` as a unit. -/
def unitJ : ℍ[ℝ]ˣ :=
  Units.mk0 ⟨0, 0, 1, 0⟩ fun h => by simpa using congrArg QuaternionAlgebra.imJ h

/-- The coordinates of `i` and `j`. -/
theorem units_apply :
    ((unitI : ℍ[ℝ]).re = 0 ∧ (unitI : ℍ[ℝ]).imI = 1 ∧ (unitI : ℍ[ℝ]).imJ = 0 ∧
        (unitI : ℍ[ℝ]).imK = 0) ∧
      ((unitJ : ℍ[ℝ]).re = 0 ∧ (unitJ : ℍ[ℝ]).imI = 0 ∧ (unitJ : ℍ[ℝ]).imJ = 1 ∧
        (unitJ : ℍ[ℝ]).imK = 0) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

end Goldman.QuaternionLine

end
