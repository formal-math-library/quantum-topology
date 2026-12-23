import Canon.Lemmas.FurtherNotions.FredholmK.Gradation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# The second gradation of a Fredholm family

Functions of a family of odd Fredholm operators, the second gradations which they give, and the
proof that the class of such a family is the class of its second gradation.

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.OddFredholm.map`: an odd function of a family.
* `FurtherNotions.TwistedHilbertBundle.OddFredholm.turned`: the gradation turned by an odd function of a
  family.
-/

noncomputable section

open KTheory

namespace FurtherNotions

section Quarter

variable {R : Type*} [Ring R] [Algebra ℂ R] {g A : R} (hg : g * g = 1)

/-- The unit which is `1` where an involution is `1`, and the imaginary unit where it is `-1`. -/
def quarter : Rˣ where
  val := ((1 + Complex.I) / 2) • 1 + ((1 - Complex.I) / 2) • g
  inv := ((1 - Complex.I) / 2) • 1 + ((1 + Complex.I) / 2) • g
  val_inv := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hg, one_mul, mul_one]
    match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]
  inv_val := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hg, one_mul, mul_one]
    match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]

lemma quarter_conj_of_odd (hA : A * g = -(g * A)) :
    (quarter hg : R) * (Complex.I • A) * (quarter hg)⁻¹ = g * A := by
  show (_ • 1 + _ • g) * (Complex.I • A) * (_ • 1 + _ • g) = _
  have h : g * A * g = -A := by rw [mul_assoc, hA, mul_neg, ← mul_assoc, hg, one_mul]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hA, h, one_mul, mul_one, smul_smul]
  match_scalars <;> ring_nf
  simp

lemma quarter_conj_of_commute (hA : Commute A g) :
    (quarter hg : R) * A * (quarter hg)⁻¹ = A := by
  rw [Units.mul_inv_eq_iff_eq_mul]
  exact (((Commute.one_left A).smul_left _).add_left (hA.symm.smul_left _)).eq

end Quarter

/-- The exponential of an imaginary multiple of a self-adjoint operator. -/
theorem exp_I_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (r : ℝ) :
    NormedSpace.exp ((r * Complex.I) • A) =
      cfc (fun t => Real.cos (r * t)) A + Complex.I • cfc (fun t => Real.sin (r * t)) A := by
  have hn := hA.isStarNormal
  have hs : IsStarNormal ((r * Complex.I) • A) := by infer_instance
  rw [← CFC.complex_exp_eq_normedSpace_exp hs, ← cfc_comp_smul (r * Complex.I) Complex.exp A,
    cfc_real_eq_complex _ hA, cfc_real_eq_complex _ hA, ← cfc_smul _ _ _ (by fun_prop),
    ← cfc_add _ _ _ (by fun_prop) (by fun_prop)]
  refine cfc_congr fun z hz => ?_
  rw [hA.mem_spectrum_eq_re hz]
  simp only [smul_eq_mul, Complex.ofReal_re]
  rw [show (r * Complex.I * z.re : ℂ) = (r * z.re : ℝ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, mul_comm Complex.I]

variable {τ : EquivariantTwist}

namespace TwistedHilbertBundle.OddFredholm

variable {H : TwistedHilbertBundle τ} (F : H.OddFredholm)

/-- A map that intertwines an operator with its negative intertwines functions of it with the
functions of the reflected variable. -/
lemma _root_.FurtherNotions.map_cfc_of_intertwine_neg {V V' : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
    [CompleteSpace V'] {A : V →L[ℂ] V} {A' : V' →L[ℂ] V'} (hA : IsSelfAdjoint A)
    (hA' : IsSelfAdjoint A') {W : V →L[ℝ] V'} (h : ∀ v, W (A v) = -A' (W v)) {f : ℝ → ℝ}
    (hf : Continuous f) (v : V) : W (cfc f A v) = cfc (fun t => f (-t)) A' (W v) := by
  rw [map_cfc_of_intertwine hA hA'.neg h hf, cfc_comp_neg f A' hf.continuousOn hA']

/-- Even functions of a family commute with the gradation. -/
lemma commute_cfc_grading {f : ℝ → ℝ} (hf : Continuous f) (he : ∀ t, f (-t) = f t) (x : τ.space) :
    Commute (cfc f (F.toFun x)) (H.grading x) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h := map_cfc_of_intertwine_neg (F.isSelfAdjoint x) (F.isSelfAdjoint x)
    (W := (H.grading x).restrictScalars ℝ) (fun v => by simp [F.odd]) hf v
  simp only [he] at h
  exact h.symm

/-- Odd functions of a family anticommute with the gradation. -/
lemma cfc_mul_grading {f : ℝ → ℝ} (hf : Continuous f) (ho : ∀ t, f (-t) = -f t) (x : τ.space) :
    cfc f (F.toFun x) * H.grading x = -(H.grading x * cfc f (F.toFun x)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h := map_cfc_of_intertwine_neg (F.isSelfAdjoint x) (F.isSelfAdjoint x)
    (W := (H.grading x).restrictScalars ℝ) (fun v => by simp [F.odd]) hf v
  simp only [ho, cfc_neg] at h
  exact (neg_eq_iff_eq_neg.2 h).symm

/-- Even functions of a family are preserved by the action. -/
lemma op_cfc_of_even {f : ℝ → ℝ} (hf : Continuous f) (he : ∀ t, f (-t) = f t)
    (e : τ.extension.carrier) (x : τ.space) (v : H.fiber) : H.op e x (cfc f (F.toFun x) v) =
      cfc f (F.toFun (τ.act (τ.extension.ext.rightHom e) x)) (H.op e x v) := by
  have h := F.op_toFun e x
  rcases Int.units_eq_one_or (τ.paritySign (τ.extension.ext.rightHom e)) with hs | hs
  · exact map_cfc_of_intertwine (F.isSelfAdjoint _) (F.isSelfAdjoint _) (fun v => by simp [h, hs])
      hf v
  · have := map_cfc_of_intertwine_neg (F.isSelfAdjoint x)
      (F.isSelfAdjoint (τ.act (τ.extension.ext.rightHom e) x)) (W := H.op e x)
      (fun v => by simp [h, hs]) hf v
    simpa only [he] using this

/-- Odd functions of a family have the parity `c`. -/
lemma op_cfc_of_odd {f : ℝ → ℝ} (hf : Continuous f) (ho : ∀ t, f (-t) = -f t)
    (e : τ.extension.carrier) (x : τ.space) (v : H.fiber) : H.op e x (cfc f (F.toFun x) v) =
      ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) •
        cfc f (F.toFun (τ.act (τ.extension.ext.rightHom e) x)) (H.op e x v) := by
  have h := F.op_toFun e x
  rcases Int.units_eq_one_or (τ.paritySign (τ.extension.ext.rightHom e)) with hs | hs
  · simpa [hs] using map_cfc_of_intertwine (F.isSelfAdjoint _) (F.isSelfAdjoint _)
      (fun v => by simp [h, hs]) hf v
  · have := map_cfc_of_intertwine_neg (F.isSelfAdjoint x)
      (F.isSelfAdjoint (τ.act (τ.extension.ext.rightHom e) x)) (W := H.op e x)
      (fun v => by simp [h, hs]) hf v
    simpa [ho, cfc_neg, hs] using this

/-- Functions of a family are continuous. -/
lemma continuous_cfc {f : ℝ → ℝ} (hf : Continuous f) : Continuous fun x => cfc f (F.toFun x) :=
  continuous_cfc_operator F.toFun.continuous F.isSelfAdjoint hf

/-- Functions of a family are compact if they vanish at `1` and `-1`. -/
lemma isCompactOperator_cfc {f : ℝ → ℝ} (hf : Continuous f) (h₁ : f 1 = 0) (h₂ : f (-1) = 0)
    (x : τ.space) : IsCompactOperator (cfc f (F.toFun x) : H.fiber →L[ℂ] H.fiber) := by
  refine FurtherNotions.isCompactOperator_cfc (g := fun t => t * t - 1) hf (by fun_prop) ?_
    fun t ht => ?_
  · have hF := F.isSelfAdjoint x
    rw [cfc_sub _ _ _ (by fun_prop) (by fun_prop), cfc_mul _ _ _ (by fun_prop) (by fun_prop),
      cfc_id' ℝ (F.toFun x), cfc_const_one ℝ (F.toFun x)]
    exact F.isCompactOperator x
  · rcases mul_self_eq_one_iff.1 (sub_eq_zero.1 ht) with rfl | rfl
    exacts [h₁, h₂]

/-- An odd function of a family. -/
def map (f : ℝ → ℝ) (hf : Continuous f) (ho : ∀ t, f (-t) = -f t) (h₁ : f 1 = 1) :
    H.OddFredholm where
  toFun := ⟨fun x => cfc f (F.toFun x), F.continuous_cfc hf⟩
  isSelfAdjoint x := cfc_predicate _ _
  odd x := DFunLike.congr_fun (F.cfc_mul_grading hf ho x)
  isCompactOperator x := by
    have hF := F.isSelfAdjoint x
    have h := F.isCompactOperator_cfc (f := fun t => f t * f t - 1) (by fun_prop) (by simp [h₁])
      (by simp [ho, h₁]) x
    rwa [cfc_sub _ _ _ (by fun_prop) (by fun_prop), cfc_mul _ _ _ (by fun_prop) (by fun_prop),
      cfc_const_one ℝ (F.toFun x)] at h
  op_toFun := F.op_cfc_of_odd hf ho

/-- An odd function of a family that is `1` at `1` has the same class. -/
lemma mk_map (f : ℝ → ℝ) (hf : Continuous f) (ho : ∀ t, f (-t) = -f t) (h₁ : f 1 = 1) :
    FredholmK.mk ⟨H, F.map f hf ho h₁⟩ = FredholmK.mk ⟨H, F⟩ :=
  (FredholmK.mk_eq_of_isCompactOperator_sub F (F.map f hf ho h₁) fun x => by
    have hF := F.isSelfAdjoint x
    have h := F.isCompactOperator_cfc (f := fun t => f t - t) (by fun_prop) (by simp [h₁])
      (by simp [ho, h₁]) x
    rwa [cfc_sub _ _ _ (by fun_prop) (by fun_prop), cfc_id' ℝ (F.toFun x)] at h).symm

section Turned

variable {u : ℝ → ℝ} (hu : Continuous u) (ho : ∀ t, u (-t) = -u t)

include hu ho

lemma commute_cos_cfc_grading (x : τ.space) :
    Commute (cfc (fun t => Real.cos (Real.pi * u t)) (F.toFun x)) (H.grading x) :=
  F.commute_cfc_grading (by fun_prop) (fun t => by simp [ho]) x

lemma sin_cfc_mul_grading (x : τ.space) :
    cfc (fun t => Real.sin (Real.pi * u t)) (F.toFun x) * H.grading x =
      -(H.grading x * cfc (fun t => Real.sin (Real.pi * u t)) (F.toFun x)) :=
  F.cfc_mul_grading (by fun_prop) (fun t => by simp [ho]) x

/-- The gradation turned by an odd function of a family. -/
def turned : H.SecondGradation where
  toFun := ⟨fun x => -(H.grading x * cfc (fun t => Real.cos (Real.pi * u t)) (F.toFun x) +
    cfc (fun t => Real.sin (Real.pi * u t)) (F.toFun x)),
    ((H.grading.continuous.mul (F.continuous_cfc (by fun_prop))).add
      (F.continuous_cfc (by fun_prop))).neg⟩
  isField :=
    { isSelfAdjoint := fun x => ((((H.isSelfAdjoint_grading x).commute_iff (cfc_predicate _ _)).1
        (F.commute_cos_cfc_grading hu ho x).symm).add (cfc_predicate _ _)).neg
      op_apply := fun e x v => by
        show H.op e x (-(H.grading x (cfc (fun t => Real.cos (Real.pi * u t)) (F.toFun x) v) +
          cfc (fun t => Real.sin (Real.pi * u t)) (F.toFun x) v)) =
          ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) •
            -(H.grading _ (cfc (fun t => Real.cos (Real.pi * u t)) (F.toFun _) (H.op e x v)) +
              cfc (fun t => Real.sin (Real.pi * u t)) (F.toFun _) (H.op e x v))
        rw [map_neg, map_add, H.op_grading, F.op_cfc_of_even (by fun_prop) (fun t => by simp [ho]),
          F.op_cfc_of_odd (by fun_prop) (fun t => by simp [ho]), smul_neg, smul_add] }
  mul_self x := by
    have hF := F.isSelfAdjoint x
    have h₁ := (F.commute_cos_cfc_grading hu ho x).eq
    have h₂ := F.sin_cfc_mul_grading hu ho x
    have h₃ := (cfc_commute_cfc (fun t => Real.cos (Real.pi * u t))
      (fun t => Real.sin (Real.pi * u t)) (F.toFun x)).eq
    have h₄ : cfc (fun t => Real.cos (Real.pi * u t)) (F.toFun x) *
        cfc (fun t => Real.cos (Real.pi * u t)) (F.toFun x) +
        cfc (fun t => Real.sin (Real.pi * u t)) (F.toFun x) *
        cfc (fun t => Real.sin (Real.pi * u t)) (F.toFun x) = 1 := by
      rw [← cfc_mul _ _ _ (by fun_prop) (by fun_prop), ← cfc_mul _ _ _ (by fun_prop) (by fun_prop),
        ← cfc_add _ _ _ (by fun_prop) (by fun_prop)]
      simp only [← sq, Real.cos_sq_add_sin_sq, cfc_const_one ℝ (F.toFun x)]
    show -(_ * _ + _) * -(_ * _ + _) = _
    generalize cfc (fun t => Real.cos (Real.pi * u t)) (F.toFun x) = c at *
    generalize cfc (fun t => Real.sin (Real.pi * u t)) (F.toFun x) = s at *
    rw [neg_mul_neg, add_mul, mul_add, mul_add, SecondGradation.grading_mul_mul h₁, ← mul_assoc s,
      h₂, neg_mul, mul_assoc, mul_assoc, h₃, ← h₄]
    abel

lemma cos_turned (x : τ.space) : (F.turned hu ho).cos x =
    cfc (fun t => -Real.cos (Real.pi * u t)) (F.toFun x) := by
  have h₁ := (F.commute_cos_cfc_grading hu ho x).eq
  have h₂ := F.sin_cfc_mul_grading hu ho x
  rw [cfc_neg]
  show (2⁻¹ : ℝ) • (H.grading x * -(_ * _ + _) + -(_ * _ + _) * H.grading x) = _
  generalize cfc (fun t => Real.cos (Real.pi * u t)) (F.toFun x) = c at *
  generalize cfc (fun t => Real.sin (Real.pi * u t)) (F.toFun x) = s at *
  rw [mul_neg, neg_mul, mul_add, add_mul, h₂, mul_assoc, h₁, ← mul_assoc, H.grading_mul_self,
    one_mul]
  module

lemma sin_turned (x : τ.space) : (F.turned hu ho).sin x =
    cfc (fun t => Real.sin (Real.pi * u t)) (F.toFun x) := by
  rw [SecondGradation.sin, cos_turned, cfc_neg, neg_mul, (F.commute_cos_cfc_grading hu ho x).eq]
  show _ - -(_ * _ + _) = _
  abel

lemma pos_turned (x : τ.space) : (F.turned hu ho).pos x =
    cfc (fun t => max (-Real.cos (Real.pi * u t)) 0) (F.toFun x) := by
  rw [SecondGradation.pos, cos_turned, ← cfc_comp' _ _ _ (by fun_prop) (by fun_prop)
    (F.isSelfAdjoint x)]

lemma neg_turned (x : τ.space) : (F.turned hu ho).neg x =
    cfc (fun t => max (Real.cos (Real.pi * u t)) 0) (F.toFun x) := by
  rw [SecondGradation.neg, cos_turned, ← cfc_comp' _ _ _ (by fun_prop) (by fun_prop)
    (F.isSelfAdjoint x)]
  simp only [neg_neg]

/-- The turned gradation is admissible if the angle at `1` is at least a right angle. -/
lemma isCompactOperator_neg_turned (h : Real.cos (Real.pi * u 1) ≤ 0) (x : τ.space) :
    IsCompactOperator ((F.turned hu ho).neg x) := by
  rw [F.neg_turned hu ho]
  exact F.isCompactOperator_cfc (by fun_prop) (by simp [h]) (by simp [ho, h]) x

end Turned

/-- The second gradation of a family is the gradation turned by it. -/
lemma turned_id (x : τ.space) :
    (F.turned continuous_id' fun _ => rfl).toFun x = F.rotated x := by
  let +nondep : NormedAlgebra ℚ (H.fiber →L[ℂ] H.fiber) := .restrictScalars ℚ ℂ _
  have hg := H.grading_mul_self x
  have ho : ((Real.pi : ℂ) • F.toFun x) * H.grading x =
      -(H.grading x * ((Real.pi : ℂ) • F.toFun x)) := by
    ext v
    simp [F.odd]
  have h₁ := F.commute_cos_cfc_grading continuous_id' (fun _ => rfl) x
  have h₂ := F.sin_cfc_mul_grading continuous_id' (fun _ => rfl) x
  show -(_ * _ + _) = -(_ * NormedSpace.exp (_ • (_ * _)))
  rw [← mul_smul_comm, ← quarter_conj_of_odd hg ho, smul_smul, NormedSpace.exp_units_conj,
    mul_comm Complex.I, exp_I_smul (F.isSelfAdjoint x), mul_add, add_mul,
    quarter_conj_of_commute hg h₁, quarter_conj_of_odd hg h₂, mul_add, ← mul_assoc, hg, one_mul]

/-- The second gradation of a family is the first up to compact operators. -/
lemma isCompactOperator_rotated_sub (x : τ.space) :
    IsCompactOperator (F.rotated x - H.grading x : H.fiber →L[ℂ] H.fiber) := by
  have hF := F.isSelfAdjoint x
  have h₁ := F.isCompactOperator_cfc (f := fun t => Real.cos (Real.pi * t) + 1) (by fun_prop)
    (by simp) (by simp) x
  have h₂ := F.isCompactOperator_cfc (f := fun t => Real.sin (Real.pi * t)) (by fun_prop)
    (by simp) (by simp) x
  rw [cfc_add _ _ _ (by fun_prop) (by fun_prop), cfc_const_one ℝ (F.toFun x)] at h₁
  have e : F.rotated x - H.grading x =
      -(H.grading x * (cfc (fun t => Real.cos (Real.pi * t)) (F.toFun x) + 1) +
        cfc (fun t => Real.sin (Real.pi * t)) (F.toFun x)) := by
    rw [← F.turned_id, mul_add, mul_one]
    show -(_ * _ + _) - _ = _
    abel
  rw [e]
  exact ((h₁.clm_comp (H.grading x)).add h₂).neg

/-- **The class of a family is that of its second gradation.** -/
lemma cls_turned : (F.turned continuous_id' fun _ => rfl).cls
    (F.isCompactOperator_neg_turned continuous_id' (fun _ => rfl) (by simp)) =
      FredholmK.mk ⟨H, F⟩ := by
  let u (r : unitInterval) (t : ℝ) : ℝ := (1 - r) * t + r * (max (-1) (min 1 t) / 2)
  have hu (r : unitInterval) : Continuous (u r) := by fun_prop
  have hm (t : ℝ) : max (-1) (min 1 (-t)) = -max (-1) (min 1 t) := by
    simp only [max_def, min_def]
    split_ifs <;> linarith
  have ho (r : unitInterval) (t : ℝ) : u r (-t) = -u r t := by
    simp only [u, hm]
    ring
  have h₁ (r : unitInterval) : Real.cos (Real.pi * u r 1) ≤ 0 := by
    have h0 := r.2.1
    have h1 := r.2.2
    have hp := Real.pi_pos
    have e : u r 1 = 1 - r / 2 := by
      simp only [u, min_self]
      norm_num
      ring
    rw [e]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
  have hc (f : ℝ → ℝ) (hf : Continuous f) : Continuous fun p : unitInterval × τ.space =>
      cfc (fun t => f (u p.1 t)) (F.toFun p.2) := by
    have hA : Continuous fun p : unitInterval × τ.space => cfc (u p.1) (F.toFun p.2) := by
      have h : Continuous fun p : unitInterval × τ.space => (1 - (p.1 : ℝ)) • F.toFun p.2 +
          (p.1 : ℝ) • cfc (fun t : ℝ => max (-1) (min 1 t) / 2) (F.toFun p.2) :=
        (by fun_prop : Continuous fun p : unitInterval × τ.space =>
          (1 - (p.1 : ℝ)) • F.toFun p.2).add ((by fun_prop : Continuous
            fun p : unitInterval × τ.space => (p.1 : ℝ)).smul
              ((F.continuous_cfc (f := fun t => max (-1) (min 1 t) / 2) (by fun_prop)).comp
                continuous_snd))
      refine h.congr fun p => ?_
      have hF := F.isSelfAdjoint p.2
      rw [cfc_add _ _ _ (by fun_prop) (by fun_prop), cfc_const_mul _ _ _ (by fun_prop),
        cfc_const_mul _ _ _ (by fun_prop), cfc_id' ℝ (F.toFun p.2)]
    refine (continuous_cfc_operator hA (fun _ => cfc_predicate _ _) hf).congr fun p => ?_
    rw [← cfc_comp' f (u p.1) _ hf.continuousOn (hu p.1).continuousOn (F.isSelfAdjoint p.2)]
  have hpath := SecondGradation.cls_eq_of_path (fun r => F.turned (hu r) (ho r))
    (((H.grading.continuous.comp continuous_snd).mul (hc (fun t => Real.cos (Real.pi * t))
      (by fun_prop))).add (hc (fun t => Real.sin (Real.pi * t)) (by fun_prop))).neg
    fun r => F.isCompactOperator_neg_turned (hu r) (ho r) (h₁ r)
  have e₀ (w : ℝ → ℝ) (hw : Continuous w) (hw' : ∀ t, w (-t) = -w t) (h) (hwid : w = fun t => t) :
      (F.turned continuous_id' fun _ => rfl).cls
        (F.isCompactOperator_neg_turned continuous_id' (fun _ => rfl) (by simp)) =
          (F.turned hw hw').cls h := by
    subst hwid
    rfl
  have e₁ (t : ℝ) : u 1 t = max (-1) (min 1 t) / 2 := by simp [u]
  refine (e₀ _ (hu 0) (ho 0) _ (funext fun t => by simp [u])).trans (hpath.trans ?_)
  have hpos (x : τ.space) : (F.turned (hu 1) (ho 1)).pos x = 0 := by
    rw [F.pos_turned (hu 1) (ho 1), show (fun t => max (-Real.cos (Real.pi * u 1 t)) 0) = 0 from
      funext fun t => max_eq_right (neg_nonpos.2 ?_), cfc_zero]
    rw [e₁]
    have h₂ : max (-1) (min 1 t) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    have h₃ : -1 ≤ max (-1) (min 1 t) := le_max_left _ _
    have hp := Real.pi_pos
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
  refine (Hopping.cls_eq_mk ((F.turned (hu 1) (ho 1)).hopping _) (fun x => ?_)
    (F.map (fun t => Real.sin (Real.pi * u 1 t)) (by fun_prop) (fun t => by simp [ho])
      (by simp [e₁, ← div_eq_mul_inv])) fun x => (F.sin_turned (hu 1) (ho 1) x).symm).trans
        (F.mk_map _ _ _ _)
  show H.grading x * (F.turned (hu 1) (ho 1)).pos x = 0
  rw [hpos, mul_zero]

end TwistedHilbertBundle.OddFredholm

end FurtherNotions

end
