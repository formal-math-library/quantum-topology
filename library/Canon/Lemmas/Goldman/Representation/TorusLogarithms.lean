/-
Positive representations of the fundamental group of the torus by their logarithms.
-/
import Canon.Goldman.LiouvilleMeasure
import Canon.Lemmas.Goldman.Representation.RealLine
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Positive representations of `ℤ × ℤ` in the real units

The positive representations are the exponentials of the pairs of logarithms at the generators,
their classes are the representations themselves, and velocities are derivatives of logarithms.

## Main results

* `Goldman.TorusLog.isOpen_image_mk_rep`: open sets of logarithms have open sets of classes.
* `Goldman.TorusLog.velocity_rep`: the velocity of a family given by its logarithms.
* `Goldman.TorusLog.existsUnique_velocity_rep`: velocities of a family whose logarithms have
  bijective differential identify the parameters with the first cohomology.
* `Goldman.TorusLog.cubicLogs`, `Goldman.TorusLog.sheetLogs`: a bijection with a critical point,
  and two sheets with a common strip, used to separate the conditions on charts.
-/

open CharacterVariety (HomConj)
open Goldman.RealLine (expUnit)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.TorusLog

/-- The fundamental group `ℤ × ℤ` of the torus, written multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ℤ × ℤ)

/-- The first generator. -/
abbrev genA : Z2 := Multiplicative.ofAdd (1, 0)

/-- The second generator. -/
abbrev genB : Z2 := Multiplicative.ofAdd (0, 1)

/-- The plane of pairs of logarithms. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The homomorphism to `ℝ` with values `x 0` and `x 1` at the generators. -/
def lin (x : Plane) (γ : Z2) : ℝ := (γ.toAdd.1 : ℝ) * x 0 + (γ.toAdd.2 : ℝ) * x 1

theorem lin_mul (x : Plane) (γ δ : Z2) : lin x (γ * δ) = lin x γ + lin x δ := by
  simp only [lin, toAdd_mul, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

theorem lin_genA (x : Plane) : lin x genA = x 0 := by simp [lin]

theorem lin_genB (x : Plane) : lin x genB = x 1 := by simp [lin]

/-- The positive representation with logarithms `x` at the generators. -/
def rep (x : Plane) : Z2 →* ℝˣ where
  toFun γ := expUnit (lin x γ)
  map_one' := Units.ext (by simp [expUnit, lin])
  map_mul' γ δ := Units.ext (by simp [expUnit, lin_mul, Real.exp_add])

theorem rep_apply (x : Plane) (γ : Z2) : rep x γ = expUnit (lin x γ) := rfl

/-- The representations with positive values at the generators. -/
def positive : Set (Z2 →* ℝˣ) := {φ | 0 < ((φ genA : ℝˣ) : ℝ) ∧ 0 < ((φ genB : ℝˣ) : ℝ)}

/-- The logarithms of the values at the generators. -/
def logs (φ : Z2 →* ℝˣ) : Plane :=
  WithLp.toLp 2 ![RealLine.logUnit (φ genA), RealLine.logUnit (φ genB)]

theorem logs_rep (x : Plane) : logs (rep x) = x := by
  ext i
  fin_cases i <;> simp [logs, rep_apply, RealLine.logUnit_expUnit, lin_genA, lin_genB]

theorem rep_injective : Function.Injective rep := Function.LeftInverse.injective logs_rep

theorem rep_mem_positive (x : Plane) : rep x ∈ positive := ⟨Real.exp_pos _, Real.exp_pos _⟩

theorem eq_zpow_mul_zpow (γ : Z2) : γ = genA ^ γ.toAdd.1 * genB ^ γ.toAdd.2 := by
  apply Multiplicative.toAdd.injective
  ext <;> simp

theorem rep_logs {φ : Z2 →* ℝˣ} (hφ : φ ∈ positive) : rep (logs φ) = φ := by
  have hA : rep (logs φ) genA = φ genA := by
    simp [rep_apply, lin_genA, logs, RealLine.expUnit_logUnit hφ.1]
  have hB : rep (logs φ) genB = φ genB := by
    simp [rep_apply, lin_genB, logs, RealLine.expUnit_logUnit hφ.2]
  refine MonoidHom.ext fun γ => ?_
  rw [eq_zpow_mul_zpow γ]
  simp only [map_mul, map_zpow, hA, hB]

/-- Conjugation is trivial in a commutative group. -/
theorem conj_comp (g : ℝˣ) (φ : Z2 →* ℝˣ) : (MulAut.conj g).toMonoidHom.comp φ = φ :=
  MonoidHom.ext fun γ => by simp

theorem mk_injective : Function.Injective (HomConj.mk (π := Z2) (G := ℝˣ)) := fun φ ψ h => by
  obtain ⟨g, hg⟩ := Quotient.exact h
  rw [hg, conj_comp]

theorem mk_rep_eq_iff {x y : Plane} : HomConj.mk (rep x) = HomConj.mk (rep y) ↔ x = y :=
  ⟨fun h => rep_injective (mk_injective h), congrArg fun z => HomConj.mk (rep z)⟩

theorem continuous_logs : Continuous[homTopology Z2 ℝˣ, _] logs := by
  let _ := homTopology Z2 ℝˣ
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact RealLine.contMDiff_logUnit.continuous.comp
      ((continuous_apply (A := fun _ : Z2 => ℝˣ) genA).comp continuous_induced_dom)
  · exact RealLine.contMDiff_logUnit.continuous.comp
      ((continuous_apply (A := fun _ : Z2 => ℝˣ) genB).comp continuous_induced_dom)

theorem isOpen_positive : IsOpen[homTopology Z2 ℝˣ] positive := by
  let _ := homTopology Z2 ℝˣ
  exact (isOpen_lt continuous_const (Units.continuous_val.comp
    ((continuous_apply (A := fun _ : Z2 => ℝˣ) genA).comp continuous_induced_dom))).inter
    (isOpen_lt continuous_const (Units.continuous_val.comp
      ((continuous_apply (A := fun _ : Z2 => ℝˣ) genB).comp continuous_induced_dom)))

/-- Open sets of logarithms have open sets of classes. -/
theorem isOpen_image_mk_rep {S : Set Plane} (hS : IsOpen S) :
    IsOpen[homConjTopology Z2 ℝˣ] ((fun x => HomConj.mk (rep x)) '' S) := by
  let _ := homTopology Z2 ℝˣ
  refine isOpen_coinduced.2 ?_
  convert isOpen_positive.inter (hS.preimage continuous_logs) using 1
  ext φ
  constructor
  · rintro ⟨x, hx, h⟩
    obtain rfl := mk_injective h
    exact ⟨rep_mem_positive x, by rwa [Set.mem_preimage, logs_rep]⟩
  · rintro ⟨hp, hl⟩
    exact ⟨logs φ, hl, congrArg HomConj.mk (rep_logs hp)⟩

theorem contDiff_lin (γ : Z2) : ContDiff ℝ ∞ fun x : Plane => lin x γ := by
  unfold lin
  exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

/-- A family given by smooth logarithms is smooth. -/
theorem contMDiffAt_rep {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → Plane}
    {y : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ ∞ f y) (γ : Z2) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ) ∞ (fun w => rep (f w) γ) y :=
  RealLine.contMDiff_expUnit.contMDiffAt.comp y
    (((contDiff_lin γ).contDiffAt.comp y hf).contMDiffAt)

/-- The logarithms of a smooth family are smooth. -/
theorem contDiffAt_logs {d : ℕ} {τ : EuclideanSpace ℝ (Fin d) → (Z2 →* ℝˣ)}
    {y : EuclideanSpace ℝ (Fin d)}
    (hτ : ∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ) ∞ (fun w => τ w γ) y) :
    ContDiffAt ℝ ∞ (fun w => logs (τ w)) y :=
  contDiffAt_euclidean.2 fun i => by
    fin_cases i
    · exact (RealLine.contMDiff_logUnit.contMDiffAt.comp y (hτ genA)).contDiffAt
    · exact (RealLine.contMDiff_logUnit.contMDiffAt.comp y (hτ genB)).contDiffAt

/-- Near a point where a smooth family is a positive representation it is the exponential of its
logarithms. -/
theorem eventually_rep_logs {d : ℕ} {τ : EuclideanSpace ℝ (Fin d) → (Z2 →* ℝˣ)}
    {y : EuclideanSpace ℝ (Fin d)}
    (hτ : ∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ) ∞ (fun w => τ w γ) y)
    (hy : τ y ∈ positive) : ∀ᶠ w in 𝓝 y, rep (logs (τ w)) = τ w := by
  have h : ∀ γ, 0 < ((τ y γ : ℝˣ) : ℝ) → ∀ᶠ w in 𝓝 y, 0 < ((τ w γ : ℝˣ) : ℝ) := fun γ hγ =>
    (Units.continuous_val.continuousAt.comp (f := fun w => τ w γ)
      (hτ γ).continuousAt).eventually_mem ((isOpen_lt continuous_const continuous_id).mem_nhds hγ)
  exact ((h genA hy.1).and (h genB hy.2)).mono fun w hw => rep_logs hw

/-- The adjoint action of a commutative group of units is trivial. -/
theorem ad_eq (g : ℝˣ) (v : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) :
    LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ g v = v := by
  show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝˣ => g * x * g⁻¹) 1 v = v
  rw [show (fun x : ℝˣ => g * x * g⁻¹) = id from funext fun x => by simp, mfderiv_id]
  rfl

/-- The velocity of a family given by its logarithms. -/
theorem velocity_rep {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → Plane}
    (hf : DifferentiableAt ℝ f 0) (v : EuclideanSpace ℝ (Fin d)) (γ : Z2) :
    @id ℝ (velocity 𝓘(ℝ, ℝ) (fun t : ℝ => rep (f (t • v))) γ) = lin (fderiv ℝ f 0 v) γ := by
  have hl : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h1 : HasDerivAt (fun t : ℝ => f (t • v)) (fderiv ℝ f 0 v) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hc : ∀ k : Fin 2, HasDerivAt (fun t : ℝ => f (t • v) k) (fderiv ℝ f 0 v k) 0 := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt 0 h1
  have h2 : HasDerivAt (fun t : ℝ => lin (f (t • v)) γ) (lin (fderiv ℝ f 0 v) γ) 0 :=
    ((hc 0).const_mul _).add ((hc 1).const_mul _)
  have h3 := h2.exp.mul_const (Real.exp (lin (f ((0 : ℝ) • v)) γ))⁻¹
  rw [show Real.exp (lin (f ((0 : ℝ) • v)) γ) * lin (fderiv ℝ f 0 v) γ *
      (Real.exp (lin (f ((0 : ℝ) • v)) γ))⁻¹ = lin (fderiv ℝ f 0 v) γ by
    field_simp] at h3
  exact Units.mfderiv_curve_apply_one (f := fun t : ℝ => rep (f (t • v)) γ *
    (rep (f ((0 : ℝ) • v)) γ)⁻¹) (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      simp [rep_apply, expUnit]))

/-- A cocycle is the homomorphism with its values at the generators. -/
theorem cocycle_eq_lin (φ : Z2 →* ℝˣ) (u : groupCohomology.cocycles₁
    (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ).comp φ))) (γ : Z2) :
    @id ℝ (u γ) = lin (WithLp.toLp 2 ![@id ℝ (u genA), @id ℝ (u genB)]) γ := by
  let f : Additive Z2 →+ ℝ := AddMonoidHom.mk' (fun a => @id ℝ (u (Additive.toMul a)))
    fun a b => by
      have h := (groupCohomology.mem_cocycles₁_iff (u : Z2 → _)).1 u.2
        (Additive.toMul a) (Additive.toMul b)
      refine h.trans ((add_comm _ _).trans ?_)
      exact congrArg (fun z : ℝ => @id ℝ (u (Additive.toMul a)) + z) (ad_eq _ _)
  show f (Additive.ofMul γ) = _
  conv_lhs => rw [eq_zpow_mul_zpow γ, ofMul_mul, ofMul_zpow, ofMul_zpow, map_add, map_zsmul,
    map_zsmul]
  simp [lin, f, zsmul_eq_mul]
  rfl

/-- The velocities of a family whose logarithms have bijective differential at the origin
identify the parameters with the first cohomology. -/
theorem existsUnique_velocity_rep {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → Plane}
    (hf : DifferentiableAt ℝ f 0) (hbij : Function.Bijective (fderiv ℝ f 0)) (φ : Z2 →* ℝˣ)
    (u : groupCohomology.cocycles₁
      (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ).comp φ))) :
    ∃! v, ∃ X, ∀ γ, u γ = velocity 𝓘(ℝ, ℝ) (fun t : ℝ => rep (f (t • v))) γ +
      (LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ (φ γ) X - X) := by
  have key : ∀ v, (∃ X, ∀ γ, u γ = velocity 𝓘(ℝ, ℝ) (fun t : ℝ => rep (f (t • v))) γ +
      (LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ (φ γ) X - X)) ↔
      fderiv ℝ f 0 v = WithLp.toLp 2 ![@id ℝ (u genA), @id ℝ (u genB)] := by
    intro v
    constructor
    · rintro ⟨X, hX⟩
      have h : ∀ γ, @id ℝ (u γ) = lin (fderiv ℝ f 0 v) γ := fun γ => by
        have e := hX γ
        rw [ad_eq, sub_self, add_zero] at e
        exact (congrArg (@id ℝ) e).trans (velocity_rep hf v γ)
      ext i
      fin_cases i
      · simpa [lin_genA] using (h genA).symm
      · simpa [lin_genB] using (h genB).symm
    · intro h
      refine ⟨0, fun γ => ?_⟩
      rw [map_zero, sub_zero, add_zero]
      exact (cocycle_eq_lin φ u γ).trans ((by rw [h] : _ = lin (fderiv ℝ f 0 v) γ).trans
        (velocity_rep hf v γ).symm)
  obtain ⟨v, hv⟩ := hbij.2 (WithLp.toLp 2 ![@id ℝ (u genA), @id ℝ (u genB)])
  exact ⟨v, (key v).2 hv, fun w hw => hbij.1 (((key w).1 hw).trans hv.symm)⟩

/-- With the trivial action of the centraliser the velocities are equivariant. -/
theorem velocity_equivariant_rep {d : ℕ} (σ : EuclideanSpace ℝ (Fin d) → (Z2 →* ℝˣ))
    (φ : Z2 →* ℝˣ) (h : ℝˣ) (v : EuclideanSpace ℝ (Fin d)) : ∃ X, ∀ γ,
      LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ h (velocity 𝓘(ℝ, ℝ) (fun t : ℝ => σ (t • v)) γ) =
        velocity 𝓘(ℝ, ℝ) (fun t : ℝ => σ (t • fderiv ℝ (id : EuclideanSpace ℝ (Fin d) → _) 0 v)) γ +
          (LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ (φ γ) X - X) :=
  ⟨0, fun γ => by rw [ad_eq, fderiv_id, map_zero, sub_zero, add_zero]; rfl⟩

/-- Smooth families of representations through the class of `rep (f q)` lift where `f` has a
smooth local inverse. -/
theorem exists_lift_rep {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → Plane}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (inv : Plane → EuclideanSpace ℝ (Fin d)) {q : EuclideanSpace ℝ (Fin d)}
    (hinv : ContDiff ℝ ∞ inv)
    (hq : inv (f q) = q) (hD : IsOpen D) (hqD : q ∈ D) (hg : ∀ᶠ z in 𝓝 q, g z = f z)
    (hright : ∀ x, g (inv x) = x)
    (τ : EuclideanSpace ℝ (Fin d) → (Z2 →* ℝˣ)) (y : EuclideanSpace ℝ (Fin d))
    (hτ : ∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ) ∞ (fun w => τ w γ) y)
    (hy : HomConj.mk (τ y) = HomConj.mk (rep (f q))) :
    ∃ s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), ContDiffAt ℝ ∞ s y ∧ s y = q ∧
      ∀ᶠ w in 𝓝 y, s w ∈ D ∧ HomConj.mk (τ w) = HomConj.mk (rep (f (s w))) := by
  have e : τ y = rep (f q) := mk_injective hy
  have hs : ContDiffAt ℝ ∞ (fun w => inv (logs (τ w))) y :=
    hinv.contDiffAt.comp y (contDiffAt_logs hτ)
  have hsy : inv (logs (τ y)) = q := by rw [e, logs_rep, hq]
  refine ⟨_, hs, hsy, ?_⟩
  filter_upwards [eventually_rep_logs hτ (e ▸ rep_mem_positive _),
    hs.continuousAt.eventually_mem (hD.mem_nhds (hsy.symm ▸ hqD)),
    hs.continuousAt.tendsto.eventually (hsy.symm ▸ hg)] with w h1 h2 h3
  exact ⟨h2, congrArg HomConj.mk (h1.symm.trans (congrArg rep ((hright _).symm.trans h3)))⟩

/-- The cubic `x ↦ (x - 1)³ + 1` in the first logarithm. -/
def cubicLogs (q : Plane) : Plane := WithLp.toLp 2 ![(q 0 - 1) ^ 3 + 1, q 1]

theorem cubicLogs_zero : cubicLogs 0 = 0 := by
  ext i
  fin_cases i <;> norm_num [cubicLogs]

theorem contDiff_cubicLogs : ContDiff ℝ ∞ cubicLogs :=
  contDiff_euclidean.2 fun i => by
    fin_cases i
    · exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 3).add
        contDiff_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

/-- The cubic family has bijective differential at the origin. -/
theorem bijective_fderiv_cubicLogs : Function.Bijective (fderiv ℝ cubicLogs 0) := by
  have hd := (contDiff_cubicLogs.differentiable (by simp)) (0 : Plane)
  have hv : ∀ v : Plane, fderiv ℝ cubicLogs 0 v = WithLp.toLp 2 ![3 * v 0, v 1] := fun v => by
    have hl : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hc := fun k : Fin 2 => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp))
    have hp := fun k : Fin 2 => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hl
    ext i
    fin_cases i
    · exact (hc 0).unique (HasDerivAt.congr_deriv ((((hp 0).sub_const 1).pow 3).add_const 1)
        (by simp))
    · exact (hc 1).unique (hp 1)
  refine ⟨fun v w e => ?_, fun x => ⟨WithLp.toLp 2 ![x 0 / 3, x 1], ?_⟩⟩
  · rw [hv, hv] at e
    have e0 := congrArg (fun z : Plane => z 0) e
    have e1 := congrArg (fun z : Plane => z 1) e
    ext i
    fin_cases i
    · simpa using e0
    · simpa using e1
  · rw [hv]
    ext i
    fin_cases i
    · simp [mul_div_cancel₀]
    · simp

theorem isHomeomorph_cubicLogs : IsHomeomorph cubicLogs := by
  let c : ℝ → ℝ := fun x => (x - 1) ^ 3 + 1
  have hc : StrictMono c := ((show Odd 3 by decide).strictMono_pow.comp
    fun _ _ h => sub_lt_sub_right h 1).add_const 1
  have hs : Function.Surjective c := fun y => by
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r ^ 3 = y - 1 := by
      rcases le_total 0 (y - 1) with h | h
      · exact ⟨(y - 1) ^ ((3 : ℕ) : ℝ)⁻¹, Real.rpow_inv_natCast_pow h (by simp)⟩
      · exact ⟨-(-(y - 1)) ^ ((3 : ℕ) : ℝ)⁻¹, by
          rw [(show Odd 3 by decide).neg_pow, Real.rpow_inv_natCast_pow (neg_nonneg.2 h) (by simp),
            neg_neg]⟩
    exact ⟨r + 1, by simp [c, hr]⟩
  let e := (hc.orderIsoOfSurjective c hs).toHomeomorph
  have hsplit : ∀ x : Plane, x = WithLp.toLp 2 ![x 0, x 1] := fun x => by
    ext i
    fin_cases i <;> simp
  refine isHomeomorph_iff_exists_homeomorph.2 ⟨
    { toFun := cubicLogs
      invFun := fun x => WithLp.toLp 2 ![e.symm (x 0), x 1]
      left_inv := fun q => ?_
      right_inv := fun x => ?_
      continuous_toFun := contDiff_cubicLogs.continuous
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_) }, rfl⟩
  · conv_rhs => rw [hsplit q]
    simp only [cubicLogs]
    rw [show (q 0 - 1) ^ 3 + 1 = e (q 0) from rfl]
    simp
  · conv_rhs => rw [hsplit x]
    simp only [cubicLogs]
    rw [show ((WithLp.toLp 2 ![e.symm (x 0), x 1] : Plane) 0 - 1) ^ 3 + 1 =
      e (e.symm (x 0)) from rfl, e.apply_symm_apply]
    simp
  · fin_cases i
    · exact e.symm.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous

/-- The logarithms of two sheets with a strip of classes in common. -/
def sheetLogs (q : Plane) : Plane :=
  if q 0 < 3 / 2 then q else q - EuclideanSpace.single 0 2

/-- The parameters of the two sheets. -/
def sheetDomain : TopologicalSpace.Opens Plane where
  carrier := {q | q 0 < 1 ∨ 2 < q 0}
  is_open' :=
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    (isOpen_lt hc continuous_const).union (isOpen_lt continuous_const hc)

/-- The two sheets are translations near each point off the seam. -/
theorem eventually_sheetLogs {q : Plane} (hq : q 0 < 1 ∨ 2 < q 0) :
    ∃ p : Plane, ∀ᶠ z in 𝓝 q, sheetLogs z = z + p := by
  have hc := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt (x := q)
  rcases hq with h | h
  · exact ⟨0, (hc.eventually_mem
      (isOpen_Iio.mem_nhds (h.trans (by norm_num : (1 : ℝ) < 3 / 2)))).mono
      fun z hz => (if_pos hz).trans (add_zero z).symm⟩
  · exact ⟨-EuclideanSpace.single 0 2, (hc.eventually_mem
      (isOpen_Ioi.mem_nhds ((by norm_num : (3 / 2 : ℝ) < 2).trans h))).mono
      fun z hz => (if_neg (not_lt.2 (le_of_lt hz))).trans (sub_eq_add_neg _ _)⟩

end Goldman.TorusLog

end
