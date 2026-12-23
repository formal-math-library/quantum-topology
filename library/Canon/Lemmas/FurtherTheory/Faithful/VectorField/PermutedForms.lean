/-
Holomorphic forms of a closed surface with values in the functions on a finite set that its group
permutes.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Forms

/-!
# Forms with permuted components

A group acts on the half-plane through matrices `ι γ` and on a finite set through permutations
`σ γ`.  The holomorphic forms with one component for every element of the set and sum zero, permuted
by the group, are the holomorphic differentials of a covering of the surface with trace zero.  The
imaginary parts of their potentials have arbitrary periods, by the Hodge theorem.

## Main definitions

* `FurtherTheory.Faithful.permutedForms`: the space of these forms.
* `FurtherTheory.Faithful.potential`: their primitives.
* `FurtherTheory.Faithful.formPhase`: the periods of twice the imaginary parts of the primitives.

## Main results

* `FurtherTheory.Faithful.exists_formPhase_eq`: every cocycle is the cocycle of phases of a form, up
  to a coboundary.
* `FurtherTheory.Faithful.eq_zero_of_formPhase_eq`: the form is determined by the class.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] (ι : Γ →* SL(2, ℝ)) {κ : Type*} [Fintype κ]
  (σ : Γ →* Equiv.Perm κ)

/-- The holomorphic forms with values in the functions of sum zero on a finite set, permuted by the
group and continued by zero outside the half-plane. -/
def permutedForms : Submodule ℂ (ℂ → κ → ℂ) where
  carrier := {q | DifferentiableOn ℂ q upperHalfPlaneSet ∧ (∀ z, ∑ j, q z j = 0) ∧
    (∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ j,
      q (moebius (ι γ) z) (σ γ j) = automorphyFactor (ι γ) z ^ 2 * q z j) ∧
    ∀ z ∉ upperHalfPlaneSet, q z = 0}
  add_mem' := fun {p q} hp hq => ⟨hp.1.add hq.1, fun z => by
    simp only [Pi.add_apply, Finset.sum_add_distrib, hp.2.1 z, hq.2.1 z, add_zero],
    fun γ z hz j => by
      simp only [Pi.add_apply, hp.2.2.1 γ z hz j, hq.2.2.1 γ z hz j, mul_add], fun z hz => by
      rw [Pi.add_apply, hp.2.2.2 z hz, hq.2.2.2 z hz, add_zero]⟩
  zero_mem' := ⟨differentiableOn_const 0, by simp, by simp, by simp⟩
  smul_mem' := fun a q hq => ⟨hq.1.const_smul a, fun z => by
    simp only [Pi.smul_apply, ← Finset.smul_sum, hq.2.1 z, smul_zero], fun γ z hz j => by
    simp only [Pi.smul_apply, hq.2.2.1 γ z hz j, smul_eq_mul, mul_left_comm],
    fun z hz => by rw [Pi.smul_apply, hq.2.2.2 z hz, smul_zero]⟩

variable {ι σ}

/-- The components of a form are holomorphic. -/
theorem differentiableOn_component (q : permutedForms ι σ) (j : κ) :
    DifferentiableOn ℂ (fun z => q.1 z j) upperHalfPlaneSet :=
  differentiableOn_pi.1 q.2.1 j

/-- The primitives of the components of a form that vanish at `i`. -/
def potential (q : permutedForms ι σ) (z : ℂ) (j : κ) : ℂ :=
  (exists_primitive_eq_zero (differentiableOn_component q j)).choose z

/-- The derivative of the potential. -/
theorem hasDerivAt_potential (q : permutedForms ι σ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) (j : κ) :
    HasDerivAt (fun z => potential q z j) (q.1 z j) z :=
  (exists_primitive_eq_zero (differentiableOn_component q j)).choose_spec.1 z hz

/-- The value of the potential at `i`. -/
theorem potential_I (q : permutedForms ι σ) (j : κ) : potential q I j = 0 :=
  (exists_primitive_eq_zero (differentiableOn_component q j)).choose_spec.2

/-- The potential of a sum. -/
theorem potential_add (p q : permutedForms ι σ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) (j : κ) :
    potential (p + q) z j = potential p z j + potential q z j :=
  eqOn_of_hasDerivAt (fun _ hz => hasDerivAt_potential (p + q) hz j)
    (fun _ hz => (hasDerivAt_potential p hz j).add (hasDerivAt_potential q hz j))
    (by simp [potential_I]) hz

/-- The potential of a multiple. -/
theorem potential_smul (a : ℂ) (q : permutedForms ι σ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (j : κ) : potential (a • q) z j = a * potential q z j :=
  eqOn_of_hasDerivAt (fun _ hz => hasDerivAt_potential (a • q) hz j)
    (fun _ hz => (hasDerivAt_potential q hz j).const_mul a) (by simp [potential_I]) hz

/-- The components of the potential have sum zero. -/
theorem sum_potential (q : permutedForms ι σ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ∑ j, potential q z j = 0 :=
  eqOn_of_hasDerivAt (F := fun z => ∑ j, potential q z j) (G := fun _ => 0) (q := fun _ => 0)
    (fun z hz => (HasDerivAt.fun_sum fun j _ => hasDerivAt_potential q hz j).congr_deriv
      (q.2.2.1 z)) (fun z _ => hasDerivAt_const z 0) (by simp [potential_I]) hz

/-- The potential changes by a constant under a transformation. -/
theorem potential_moebius (q : permutedForms ι σ) (γ : Γ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (j : κ) : potential q (moebius (ι γ) z) (σ γ j) =
      potential q (moebius (ι γ) I) (σ γ j) + potential q z j := by
  refine eqOn_of_hasDerivAt (q := fun z => q.1 z j)
    (F := fun z => potential q (moebius (ι γ) z) (σ γ j))
    (G := fun z => potential q (moebius (ι γ) I) (σ γ j) + potential q z j) (fun w hw => ?_)
    (fun w hw => (hasDerivAt_potential q hw j).const_add _) (by simp [potential_I]) hz
  refine ((hasDerivAt_potential q (moebius_mem (ι γ) hw) (σ γ j)).comp w
    (hasDerivAt_moebius (ι γ) hw)).congr_deriv ?_
  show q.1 (moebius (ι γ) w) (σ γ j) * (automorphyFactor (ι γ) w ^ 2)⁻¹ = _
  rw [q.2.2.2.1 γ w hw, mul_right_comm,
    mul_inv_cancel₀ (pow_ne_zero 2 (automorphyFactor_ne_zero _ hw)), one_mul]

/-- The periods of twice the imaginary parts of the potentials. -/
def formPhase (q : permutedForms ι σ) (γ : Γ) (j : κ) : ℝ :=
  2 * (potential q (moebius (ι γ) I) j).im

/-- The change of twice the imaginary part of the potential under a transformation. -/
theorem im_potential_moebius (q : permutedForms ι σ) (γ : Γ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (j : κ) : 2 * (potential q (moebius (ι γ) z) (σ γ j)).im =
      formPhase q γ (σ γ j) + 2 * (potential q z j).im := by
  rw [potential_moebius q γ hz, add_im, formPhase, mul_add]

/-- The phases of a real combination. -/
theorem formPhase_add_smul (a : ℝ) (p q : permutedForms ι σ) (γ : Γ) (j : κ) :
    formPhase (a • p + q) γ j = a * formPhase p γ j + formPhase q γ j := by
  have hz := moebius_mem (ι γ) (z := I) (by simp [upperHalfPlaneSet])
  have e : a • p = (a : ℂ) • p := Subtype.ext (funext fun z => funext fun j => by simp)
  rw [formPhase, potential_add _ _ hz, e, potential_smul _ _ hz, add_im, im_ofReal_mul, formPhase,
    formPhase]
  ring

/-- The phases of the unit are zero. -/
theorem formPhase_one (q : permutedForms ι σ) : formPhase q 1 = 0 := by
  funext j
  rw [formPhase, map_one, moebius_one (by simp [upperHalfPlaneSet]), potential_I]
  simp

/-- The phases form a cocycle. -/
theorem formPhase_mul (q : permutedForms ι σ) (γ δ : Γ) (j : κ) :
    formPhase q (γ * δ) (σ γ j) = formPhase q γ (σ γ j) + formPhase q δ j := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  rw [formPhase, map_mul, moebius_mul _ _ hI, im_potential_moebius q γ (moebius_mem _ hI),
    formPhase, formPhase]

/-- The phases have sum zero. -/
theorem sum_formPhase (q : permutedForms ι σ) (γ : Γ) : ∑ j, formPhase q γ j = 0 := by
  simp only [formPhase, ← Finset.mul_sum, ← im_sum,
    sum_potential q (moebius_mem (ι γ) (z := I) (by simp [upperHalfPlaneSet])), zero_im, mul_zero]

/-! ### The Hodge theorem -/

variable (σ) in
/-- The group permutes the coordinates of vectors. -/
def permuteHom : Γ →* (EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ) where
  toFun γ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (σ γ)
  map_one' := by
    rw [map_one]
    rfl
  map_mul' γ δ := LinearIsometryEquiv.ext fun v => by
    rw [map_mul]
    rfl

/-- The coordinates of a permuted vector. -/
theorem permuteHom_apply (γ : Γ) (v : EuclideanSpace ℂ κ) (j : κ) :
    permuteHom σ γ v (σ γ j) = v j := by
  simp [permuteHom, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- **The Hodge theorem for permuted forms**: every real cocycle of sum zero is, up to a coboundary,
the cocycle of phases of a form. -/
theorem exists_formPhase_eq (h : IsProperCocompact ι) {θ : Γ → κ → ℝ} (h0 : ∀ γ, ∑ j, θ γ j = 0)
    (hθ : ∀ γ δ j, θ (γ * δ) (σ γ j) = θ γ (σ γ j) + θ δ j) :
    ∃ (q : permutedForms ι σ) (δ : κ → ℝ),
      ∀ γ j, formPhase q γ (σ γ j) = θ γ (σ γ j) + (δ (σ γ j) - δ j) := by
  classical
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨P, hP, hPs, hPz, hPb⟩ := exists_harmonic_equivariant h (R := permuteHom σ)
    (c := fun γ => WithLp.toLp 2 fun j => (θ γ j : ℂ)) fun γ δ => by
      ext j
      obtain ⟨j, rfl⟩ := (σ γ).surjective j
      simp [permuteHom_apply, hθ]
  have hP1 : ContDiffOn ℝ 1 P upperHalfPlaneSet := hPs.of_le (by norm_num)
  -- the components of the form, before the mean value is taken off
  let E (j : κ) : EuclideanSpace ℂ κ →L[ℂ] ℂ := EuclideanSpace.proj j
  set A : ℂ → κ → ℂ := fun z j => E j (dz P z) + conj (E j (dzbar P z)) with hA
  have hAd : ∀ j, DifferentiableOn ℂ (fun z => A z j) upperHalfPlaneSet := fun j => by
    have h1 := (E j).differentiable.comp_differentiableOn hPz
    have h2 := hPb (EuclideanSpace.single j 1)
    refine (h1.add h2).congr fun z hz => ?_
    simp [hA, E, EuclideanSpace.inner_single_right]
  have hAe : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ j,
      A (moebius (ι γ) z) (σ γ j) = automorphyFactor (ι γ) z ^ 2 * A z j := fun γ z hz j => by
    obtain ⟨h1, h2⟩ := hP.dz_moebius hP1 γ hz
    have h0 := pow_ne_zero 2 (automorphyFactor_ne_zero (ι γ) hz)
    rw [deriv_moebius_eq _ hz] at h1 h2
    have hE : ∀ v, E (σ γ j) (permuteHom σ γ v) = E j v := fun v => permuteHom_apply γ v j
    have h3 := congrArg (E (σ γ j)) h1
    have h4 := congrArg (fun v => conj (E (σ γ j) v)) h2
    simp only [hE, map_smul, smul_eq_mul, map_mul, conj_conj] at h3 h4
    simp only [hA]
    rw [← h3, ← h4, ← mul_add, mul_inv_cancel_left₀ h0]
  have hre : ∀ z ∈ upperHalfPlaneSet, ∀ j, HasFDerivAt (fun w => (P w j).re)
      (reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ (A z j)).restrictScalars ℝ)) z :=
    fun z hz j => by
      refine ((reCLM.comp ((E j).restrictScalars ℝ)).hasFDerivAt.comp z
        ((hP1.differentiableOn one_ne_zero).differentiableAt
        (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasFDerivAt).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      show (E j (fderiv ℝ P z v)).re = (v * A z j).re
      rw [fderiv_apply_eq_dz, hA, mul_add, add_re, map_add, add_re, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, ← conj_re (conj v * E j (dzbar P z)), map_mul, conj_conj]
  set N : ℂ := (Fintype.card κ : ℂ) with hN
  set q : ℂ → κ → ℂ := upperHalfPlaneSet.indicator fun z j =>
    I / 2 * (A z j - (∑ i, A z i) / N) with hq
  have hqz : ∀ z ∈ upperHalfPlaneSet, ∀ j, q z j = I / 2 * (A z j - (∑ i, A z i) / N) :=
    fun z hz j => congrFun (indicator_of_mem hz _) j
  have hqm : q ∈ permutedForms ι σ := by
    refine ⟨differentiableOn_pi.2 fun j => ?_, fun z => ?_, fun γ z hz j => ?_, fun z hz =>
      indicator_of_notMem hz _⟩
    · exact (((hAd j).sub ((DifferentiableOn.fun_sum fun i _ => hAd i).div_const N)).const_mul
        (I / 2)).congr fun z hz => hqz z hz j
    · by_cases hz : z ∈ upperHalfPlaneSet
      · simp only [hqz z hz, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        rcases isEmpty_or_nonempty κ with hκ | hκ
        · simp
        · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), sub_self, mul_zero]
      · simp [hq, hz]
    · rw [hqz _ (moebius_mem _ hz), hqz z hz, hAe γ z hz, ← Equiv.sum_comp (σ γ)]
      simp only [hAe γ z hz, ← Finset.mul_sum]
      ring
  -- the real part of the harmonic map, without its mean value, is the potential up to a constant
  set S : ℂ → κ → ℝ := fun z j => (P z j).re - (∑ i, (P z i).re) / Fintype.card κ with hS
  have hSd : ∀ z ∈ upperHalfPlaneSet, ∀ j,
      2 * (potential ⟨q, hqm⟩ z j).im + S I j = S z j := fun z hz j => by
    have h1 := fun w (hw : w ∈ upperHalfPlaneSet) => ((imCLM.hasFDerivAt.comp w
      ((hasDerivAt_potential ⟨q, hqm⟩ hw j).hasFDerivAt.restrictScalars ℝ)).const_mul 2).add_const
        (S I j)
    have h2 := fun w (hw : w ∈ upperHalfPlaneSet) => (hre w hw j).sub
      ((HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hre w hw i).mul_const'
        ((Fintype.card κ : ℝ)⁻¹))
    simp only [← div_eq_mul_inv] at h2
    refine isOpen_upperHalfPlaneSet.eqOn_of_fderiv_eq convex_upperHalfPlaneSet.isPreconnected
      (f := fun z => 2 * (potential ⟨q, hqm⟩ z j).im + S I j) (g := fun z => S z j) (𝕜 := ℝ)
      (fun w hw => (h1 w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (h2 w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (h1 w hw).fderiv.trans (Eq.trans ?_ (h2 w hw).fderiv.symm)) hI
      (by simp [potential_I]) hz
    refine ContinuousLinearMap.ext fun v => ?_
    have e : (v * q w j).im = (v * (A w j - (∑ i, A w i) / N)).re / 2 := by
      rw [hqz w hw, mul_left_comm, div_mul_eq_mul_div, div_ofNat_im, I_mul_im]
    have e2 : (v * ((∑ i, A w i) / N)).re = (∑ i, (v * A w i).re) / Fintype.card κ := by
      rw [← re_sum, ← Finset.mul_sum, ← mul_div_assoc, hN, div_natCast_re]
    have e3 : (2 : ℝ) * (v * q w j).im = (v * A w j).re - (∑ i, (v * A w i).re) /
        Fintype.card κ := by
      rw [e, mul_sub, sub_re, e2]
      ring
    simpa [div_eq_mul_inv] using e3
  refine ⟨⟨q, hqm⟩, fun j => -S I j, fun γ j => ?_⟩
  have h1 := hSd _ (moebius_mem (ι γ) hI) (σ γ j)
  have h2 : ∀ j, (P (moebius (ι γ) I) (σ γ j)).re = θ γ (σ γ j) + (P I j).re := fun j => by
    rw [hP γ I hI]
    simp [permuteHom_apply]
  have h3 : S (moebius (ι γ) I) (σ γ j) = θ γ (σ γ j) + S I j := by
    simp only [hS]
    rw [← Equiv.sum_comp (σ γ)]
    simp only [h2, Finset.sum_add_distrib]
    rw [Equiv.sum_comp (σ γ) (θ γ), h0, zero_add, add_sub_assoc]
  rw [formPhase]
  linarith

/-- **Uniqueness in the Hodge theorem**: a form whose phases are a coboundary is zero. -/
theorem eq_zero_of_formPhase_eq (h : IsProperCocompact ι) {q : permutedForms ι σ} {δ : κ → ℝ}
    (hq : ∀ γ j, formPhase q γ (σ γ j) = δ (σ γ j) - δ j) : q = 0 := by
  classical
  let E (j : κ) : EuclideanSpace ℂ κ →L[ℂ] ℂ := EuclideanSpace.proj j
  set P : ℂ → EuclideanSpace ℂ κ := fun z =>
    ∑ j, ((2 * (potential q z j).im : ℝ) : ℂ) • EuclideanSpace.single j 1 with hP
  have hEP : ∀ z j, E j (P z) = ((2 * (potential q z j).im : ℝ) : ℂ) := fun z j => by
    simp [hP, E]
  have hPs : ContDiffOn ℝ ∞ P upperHalfPlaneSet := ContDiffOn.sum fun j _ => by
    have h1 : DifferentiableOn ℂ (fun z => potential q z j) upperHalfPlaneSet := fun z hz =>
      (hasDerivAt_potential q hz j).differentiableAt.differentiableWithinAt
    have h2 : ContDiffOn ℝ ∞ (fun z => potential q z j) upperHalfPlaneSet :=
      ((h1.analyticOnNhd isOpen_upperHalfPlaneSet).contDiffOn
        isOpen_upperHalfPlaneSet.uniqueDiffOn).restrict_scalars ℝ
    exact (ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul
      (imCLM.contDiff.comp_contDiffOn h2))).smul contDiffOn_const
  have hdz : ∀ z ∈ upperHalfPlaneSet, ∀ j, E j (dz P z) = -I * q.1 z j ∧
      E j (dzbar P z) = I * conj (q.1 z j) := fun z hz j => by
    have h1 := (hPs.differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)
    rw [← (dz_clm (E j) h1).1, ← (dz_clm (E j) h1).2]
    simp only [hEP]
    refine dz_eq_of_hasFDerivAt (ofRealCLM.hasFDerivAt.comp z ((imCLM.hasFDerivAt.comp z
      ((hasDerivAt_potential q hz j).hasFDerivAt.restrictScalars ℝ)).const_mul 2)) fun v => ?_
    show ((2 * (v * q.1 z j).im : ℝ) : ℂ) = v * (-I * q.1 z j) + conj v * (I * conj (q.1 z j))
    apply Complex.ext
    · simp
      ring
    · simp
  refine Subtype.ext (funext fun z => ?_)
  by_cases hz : z ∈ upperHalfPlaneSet
  swap
  · exact q.2.2.2.2 z hz
  have key := (harmonic_coboundary_eq_zero (R := permuteHom σ) h
    (X := WithLp.toLp 2 fun j => (δ j : ℂ)) (P := P) (fun γ w hw => ?_) hPs ?_ ?_ hz).1
  · funext j
    have := congrArg (E j) key
    rw [(hdz z hz j).1, map_zero] at this
    simpa using this
  · ext j
    obtain ⟨j, rfl⟩ := (σ γ).surjective j
    have e1 : P (moebius (ι γ) w) (σ γ j) = _ := hEP _ _
    have e2 : P w j = _ := hEP _ _
    rw [e1, im_potential_moebius q γ hw, hq, PiLp.add_apply, PiLp.sub_apply, permuteHom_apply,
      permuteHom_apply, e2]
    push_cast
    ring
  · refine (differentiableOn_euclidean (𝕜 := ℂ)).2 fun j => ?_
    exact ((differentiableOn_component q j).const_mul (-I)).congr fun w hw => (hdz w hw j).1
  · intro v
    refine (DifferentiableOn.fun_sum (u := Finset.univ) fun j _ =>
      ((differentiableOn_component q j).const_mul (-I)).const_mul (v j)).congr fun w hw => ?_
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : dzbar P w j = _ := (hdz w hw j).2
    simp [e1]

/-- **The permuted forms of a closed surface** form a space of finite dimension. -/
theorem finiteDimensional_permutedForms {g : ℕ} {ι : RelatorGroup g →* SL(2, ℝ)}
    {σ : RelatorGroup g →* Equiv.Perm κ} (h : IsProperCocompact ι) :
    FiniteDimensional ℂ (permutedForms ι σ) := by
  let L : permutedForms ι σ →ₗ[ℝ] (Fin g × Fin 2 → κ → ℝ) :=
    { toFun := fun q x j => formPhase q (PresentedGroup.of x) j
      map_add' := fun p q => funext fun x => funext fun j => by
        simpa using formPhase_add_smul 1 p q (PresentedGroup.of x) j
      map_smul' := fun a q => funext fun x => funext fun j => by
        have h0 : formPhase (0 : permutedForms ι σ) (PresentedGroup.of x) j = 0 := by
          simpa using formPhase_add_smul 1 0 0 (ι := ι) (σ := σ) (PresentedGroup.of x) j
        simpa [h0] using formPhase_add_smul a q 0 (PresentedGroup.of x) j }
  have hL : Function.Injective L := (injective_iff_map_eq_zero _).2 fun q hq => by
    have h1 : ∀ γ, formPhase q γ = 0 := fun γ => by
      have hγ : γ ∈ Subgroup.closure (range PresentedGroup.of) := by
        rw [PresentedGroup.closure_range_of]
        trivial
      induction hγ using Subgroup.closure_induction with
      | mem γ hγ =>
        obtain ⟨x, rfl⟩ := hγ
        exact congrFun hq x
      | one => exact formPhase_one q
      | mul γ δ _ _ h1 h2 =>
        funext j
        obtain ⟨j, rfl⟩ := (σ γ).surjective j
        rw [formPhase_mul, h1, h2]
        simp
      | inv γ _ h1 =>
        funext j
        simpa [formPhase_one, h1] using (formPhase_mul q γ γ⁻¹ j).symm
    exact eq_zero_of_formPhase_eq h (δ := 0) fun γ j => by simp [h1]
  have : FiniteDimensional ℝ (permutedForms ι σ) := FiniteDimensional.of_injective L hL
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ _

end FurtherTheory.Faithful
