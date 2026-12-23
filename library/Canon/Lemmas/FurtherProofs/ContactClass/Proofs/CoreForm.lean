/-
A one-form that is positive along the binding of an open book and on the pages near it.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.AdaptedExistence

/-!
# The core form of an open book

The angle along the binding of an open book, with a weight that falls with the distance from the
binding, gives a one-form near the binding that is positive along it and whose differential is
positive on the pages.

## Main definitions

* `ContactClass.coreFunction T`: the angle along the binding with its weight; the one-form is its
  turning form.
* `ContactClass.pageVolume π T ν`: a three-form that is positive where the differential of the
  one-form `ν` is positive on the pages.

## Main results

* `ContactClass.extDeriv_turningForm_coreFunction_apply`: the differential of the one-form.
* `ContactClass.exists_extDeriv_tube`: the sign of the differential of a one-form on the pages.
-/

open Set Filter Module Manifold3 GaugeAnalysis.ContactExistence FarFloer.Contact
open scoped Manifold ContDiff Topology ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace ContactClass

/-- The weight of the angle along the binding: it vanishes off the disc of radius a half. -/
def coreWeight (w : ℂ) : ℝ := expNegInvGlue (1 / 4 - ‖w‖ ^ 2)

/-- The weight is smooth. -/
theorem contDiff_coreWeight : ContDiff ℝ ∞ coreWeight :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

/-- The derivative of the weight. -/
theorem fderiv_coreWeight_apply (w u : ℂ) : fderiv ℝ coreWeight w u =
    -(2 * (conj w * u).re * ((1 / 4 - ‖w‖ ^ 2)⁻¹ ^ 2 * coreWeight w)) := by
  have h1 := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (1 / 4 - ‖w‖ ^ 2)
  simp only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, sub_zero, mul_one,
    Polynomial.eval_pow, Polynomial.eval_X] at h1
  have h2 : HasFDerivAt (fun z : ℂ => 1 / 4 - ‖z‖ ^ 2) (-(2 • innerSL ℝ w)) w := by
    simpa using (hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_sub (1 / 4)
  have h3 := h1.comp_hasFDerivAt w h2
  rw [show coreWeight = expNegInvGlue ∘ fun z => 1 / 4 - ‖z‖ ^ 2 from rfl, h3.fderiv]
  simp [Complex.inner]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}

open scoped Classical in
/-- The angle along the binding as a complex function, with the weight in the tubes. -/
def coreFunction (T : Knot.Tube L) (x : M) : ℂ :=
  if h : ∃ i, ∃ p : ℝ × ℂ, T i p = x then
    coreWeight h.choose_spec.choose.2 • Complex.exp (h.choose_spec.choose.1 * Complex.I) else 0

variable {T : Knot.Tube L}

/-- The function in a tube. -/
theorem coreFunction_apply (i : Fin n) (p : ℝ × ℂ) :
    coreFunction T (T i p) = coreWeight p.2 • Complex.exp (p.1 * Complex.I) := by
  have key : ∀ j (q : ℝ × ℂ), T j q = T i p → coreWeight q.2 • Complex.exp (q.1 * Complex.I) =
      coreWeight p.2 • Complex.exp (p.1 * Complex.I) := fun j q hq => by
    obtain ⟨-, h2, k, hk⟩ := T.injective hq
    rw [h2, sub_eq_iff_eq_add.1 hk]
    push_cast
    rw [add_mul, Complex.exp_add, mul_assoc, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have h : ∃ j, ∃ q : ℝ × ℂ, T j q = T i p := ⟨i, p, rfl⟩
  rw [coreFunction, dif_pos h]
  exact key _ _ h.choose_spec.choose_spec

/-- Off the solid tori of radius a half the function vanishes. -/
theorem coreFunction_of_notMem {x : M} (hx : x ∉ (T.scale (1 / 2) (by norm_num)).closedTube) :
    coreFunction T x = 0 := by
  by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = x
  · obtain ⟨i, p, rfl⟩ := h
    have hp : 1 / 2 < ‖p.2‖ := not_le.1 fun hq => hx <|
      T.apply_mem_closedTube_scale _ i p.1 (hq.trans_eq (abs_of_pos one_half_pos).symm)
    rw [coreFunction_apply, coreWeight, expNegInvGlue.zero_of_nonpos (by nlinarith), zero_smul]
  · rw [coreFunction, dif_neg h]

/-- The points of a tube off its core are off the binding. -/
theorem apply_notMem_binding (T : Knot.Tube L) (i : Fin n) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    T i (t, w) ∉ ⋃ i, range (L i) := fun h => by
  obtain ⟨j, s, h⟩ := mem_iUnion.1 h
  rw [← T.core j s] at h
  exact hw (T.injective h).2.1.symm

/-- Where the book function is small the points lie in the tubes. -/
theorem exists_apply_eq_of_norm_lt (hone : ∀ x ∉ ⋃ i, range (L i), ‖π x‖ = 1)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {x : M}
    (hx : ‖bookFunction π T x‖ < 1 / 2) : ∃ i, ∃ p : ℝ × ℂ, T i p = x ∧ ‖p.2‖ < 1 / 2 := by
  by_cases h : x ∈ T.closedTube
  · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
    refine ⟨i, p, rfl, lt_of_not_ge fun hp => hx.not_ge ?_⟩
    have hn : 0 < ‖p.2‖ := one_half_pos.trans_le hp
    rw [bookFunction_apply, radialMap, norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ hn.ne',
      Real.norm_of_nonneg (radialWeight_pos hn).le]
    exact (radialWeight_of_le le_rfl).symm.le.trans (radialWeight_mono hp)
  · have hxB : x ∉ ⋃ i, range (L i) := fun hb => h <| by
      obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hb
      exact mem_iUnion.2 ⟨j, (s, 0), ⟨mem_univ _, by simp⟩, T.core j s⟩
    rw [bookFunction_of_notMem hπ h, hone x hxB] at hx
    norm_num at hx

variable [T2Space M]

/-- The function is smooth. -/
theorem contMDiff_coreFunction : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (coreFunction T) := by
  intro x
  by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = x
  · obtain ⟨i, p, rfl⟩ := h
    refine Manifold.contMDiffAt_of_comp_eventuallyEq
      (f' := fun q : ℝ × ℂ => coreWeight q.2 • Complex.exp (q.1 * Complex.I))
      (by simp) ((T.contMDiff_self i) p) (T.mfderiv_self_bijective i p)
      ((contDiff_coreWeight.comp contDiff_snd).smul ?_).contMDiff.contMDiffAt
      (Eventually.of_forall fun q => coreFunction_apply i q)
    exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
  · refine contMDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℂ)) ?_
    filter_upwards [(T.scale (1 / 2) _).isCompact_closedTube.isClosed.isOpen_compl.mem_nhds
      fun hx => by
        obtain ⟨j, q, -, hq⟩ := mem_iUnion.1 hx
        exact h ⟨j, _, hq⟩] with y hy
    exact coreFunction_of_notMem hy

/-- The differential of the function in a tube. -/
theorem dC_coreFunction_apply (i : Fin n) (p v : ℝ × ℂ) :
    dC (coreFunction T) (T i p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p v) =
      ((fderiv ℝ coreWeight p.2 v.2 : ℂ) + (v.1 * coreWeight p.2 : ℝ) * Complex.I) *
        Complex.exp (p.1 * Complex.I) := by
  have h := mfderiv_comp_apply p ((contMDiff_coreFunction (T := T)).mdifferentiableAt (by simp))
    ((T.contMDiff_self i).mdifferentiableAt (by simp)) v
  refine h.symm.trans ?_
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => coreWeight q.2)
      ((fderiv ℝ coreWeight p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    (contDiff_coreWeight.differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd
  have h2 : HasFDerivAt (fun q : ℝ × ℂ => Complex.exp (q.1 * Complex.I)) _ p :=
    ((Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst).mul_const Complex.I).cexp
  rw [show coreFunction T ∘ T i = fun q : ℝ × ℂ => coreWeight q.2 • Complex.exp (q.1 * Complex.I)
    from funext fun q => coreFunction_apply i q, mfderiv_eq_fderiv]
  refine (congrArg (fun A : ℝ × ℂ →L[ℝ] ℂ => A v) (h1.smul h2).fderiv).trans ?_
  simp
  ring

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The turning form of the function in a tube. -/
theorem turningForm_coreFunction_apply (i : Fin n) (p v : ℝ × ℂ) :
    turningForm (coreFunction T) (T i p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p v] =
      v.1 * coreWeight p.2 ^ 2 := by
  have he : conj (Complex.exp (p.1 * Complex.I)) * Complex.exp (p.1 * Complex.I) = 1 := by
    rw [Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [turningForm_apply contMDiff_coreFunction, dC_coreFunction_apply, coreFunction_apply,
    Complex.real_smul, map_mul, Complex.conj_ofReal]
  rw [show ∀ a b c d : ℂ, a * b * (c * d) = a * c * (b * d) from fun a b c d => by ring, he]
  simp [Complex.mul_im]
  ring

/-- The exterior derivative of the turning form in a tube. -/
theorem extDeriv_turningForm_coreFunction_apply (i : Fin n) (p : ℝ × ℂ) (u : ℂ) :
    Manifold.extDeriv (𝓡 3) (turningForm (coreFunction T)) (T i p)
      ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), u)] =
      4 * (conj p.2 * u).re * ((1 / 4 - ‖p.2‖ ^ 2)⁻¹ * coreWeight p.2) ^ 2 := by
  have he : conj (Complex.exp (p.1 * Complex.I)) * Complex.exp (p.1 * Complex.I) = 1 := by
    rw [Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [extDeriv_turningForm_apply contMDiff_coreFunction, dC_coreFunction_apply,
    dC_coreFunction_apply, map_mul, map_zero,
    show ∀ a b c d : ℂ, a * b * (c * d) = a * c * (b * d) from fun a b c d => by ring, he]
  have hu := fderiv_coreWeight_apply p.2 u
  generalize fderiv ℝ coreWeight p.2 u = D at hu
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hu ⊢
  simp
  rw [hu]
  ring

omit [T2Space M] in
/-- On a compact set a large multiple of a positive three-form outweighs every other. -/
theorem exists_isPositiveAt_add_smul_of_isCompact {S : Set M} (hS : IsCompact S)
    {Ω Ω' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ}
    (hΩ : Manifold.IsSmoothForm (𝓡 3) Ω) (hΩ' : Manifold.IsSmoothForm (𝓡 3) Ω')
    (h : ∀ x ∈ S, IsPositiveAt o Ω' x) :
    ∃ N : ℝ, 0 < N ∧ ∀ x ∈ S, IsPositiveAt o (Ω + N • Ω') x := by
  let V : ℕ → Set M := fun k =>
    {x | IsPositiveAt o Ω' x} ∩ {x | IsPositiveAt o (Ω + (k : ℝ) • Ω') x}
  have hmono : ∀ {i j : ℕ}, i ≤ j → V i ⊆ V j := fun {i j} hij x hx => ⟨hx.1, fun b hb => by
    have h1 := hx.2 b hb
    have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hij) (hx.1 b hb).le
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h1 ⊢
    linarith⟩
  obtain ⟨k, hk⟩ := hS.elim_directed_cover V
    (fun k => (isOpen_setOf_isPositiveAt hΩ').inter
      (isOpen_setOf_isPositiveAt (hΩ.add (hΩ'.const_smul k))))
    (fun x hx => by
      obtain ⟨b, hb⟩ := exists_positive_basis o x
      obtain ⟨k, hk⟩ := exists_nat_gt (-Ω x (frame b) / Ω' x (frame b))
      refine mem_iUnion.2 ⟨k, h x hx, (isPositiveAt_iff _ hb).2 ?_⟩
      have h1 := (div_lt_iff₀ (h x hx b hb)).1 hk
      simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      linarith)
    (directed_of_isDirected_le fun i j hij => hmono hij)
  exact ⟨(k + 1 : ℕ), by positivity, fun x hx => (hmono k.le_succ (hk hx)).2⟩


/-- Off the binding the turning form of the book function is a multiple of that of the angle. -/
theorem turningForm_bookFunction_apply (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {x : M}
    (hx : x ∉ ⋃ i, range (L i)) (v : TangentSpace (𝓡 3) x) :
    turningForm (bookFunction π T) x ![v] =
      ‖bookFunction π T x‖ ^ 2 * (conj (π x) * dC π x v).im := by
  have hone := fun x hx => (hB.1 x hx).2.1
  have hF := contMDiff_bookFunction (fun x hx => (hB.1 x hx).1) hπ
  have h0 := (bookFunction_eq_norm_mul hone hπ hx).2
  have hu : ∀ y ∉ ⋃ i, range (L i), π y = bookFunction π T y / (‖bookFunction π T y‖ : ℂ) :=
    fun y hy => by
      have h1 := bookFunction_eq_norm_mul hone hπ hy
      rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h1.2)), mul_comm]
      exact h1.1.symm
  have he : π =ᶠ[𝓝 x] (fun z : ℂ => z / (‖z‖ : ℂ)) ∘ bookFunction π T := by
    filter_upwards [L.isClosed_carrier.isOpen_compl.mem_nhds hx] with y hy
    exact hu y hy
  have hd : dC π x v = fderiv ℝ (fun z : ℂ => z / (‖z‖ : ℂ)) (bookFunction π T x)
      (dC (bookFunction π T) x v) := by
    have h2 := mfderiv_comp_apply x ((ContactOpenBook.contDiffAt_unit h0).differentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)).mdifferentiableAt (hF.mdifferentiableAt (by simp)) v
    rw [mfderiv_eq_fderiv] at h2
    exact (congrArg (fun A : Space3 →L[ℝ] ℂ => A v) he.mfderiv_eq).trans h2
  rw [turningForm_apply hF, hd, hu x hx, ContactOpenBook.im_conj_unit_fderiv h0,
    mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))]

/-- The three-form that is positive where the differential of a one-form is positive on the
pages. -/
def pageVolume (π : M → ℂ) (T : Knot.Tube L)
    (ν : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
    (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ :=
  Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (turningForm (bookFunction π T))
    (Manifold.extDeriv (𝓡 3) ν)

/-- The three-form on a frame of the pages. -/
theorem exists_pageVolume_apply (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {x : M}
    (hx : x ∉ ⋃ i, range (L i)) {b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x)}
    (h0 : (conj (π x) * dC π x (frame b 0)).im = 0) (h1 : (conj (π x) * dC π x (frame b 1)).im = 0)
    (h2 : 0 < (conj (π x) * dC π x (frame b 2)).im) : ∃ r : ℝ, 0 < r ∧ ∀ ν,
      pageVolume π T ν x (frame b) = r * Manifold.extDeriv (𝓡 3) ν x ![frame b 0, frame b 1] := by
  have hF := (bookFunction_eq_norm_mul (fun x hx => (hB.1 x hx).2.1) hπ hx).2
  refine ⟨_, mul_pos (pow_pos (norm_pos_iff.2 hF) 2) h2, fun ν => ?_⟩
  rw [show frame b = ![frame b 0, frame b 1, frame b 2] by funext i; fin_cases i <;> rfl,
    pageVolume, Manifold.wedgeOne_apply_two]
  simp only [turningForm_bookFunction_apply hB hπ hx, ContinuousLinearMap.mul_apply']
  simp [h0, h1]

/-- The three-form on a frame of the tube. -/
theorem exists_pageVolume_tube (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) (i : Fin n) {p : ℝ × ℂ}
    (hp : p.2 ≠ 0) :
    ∃ b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) (T i p)),
      b.orientation = o.toFun (T i p) ∧ ∃ r : ℝ, 0 < r ∧ ∀ ν, pageVolume π T ν (T i p) (frame b) =
        r * Manifold.extDeriv (𝓡 3) ν (T i p)
          ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ)),
            mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), p.2)] := by
  have hsm := fun x hx => (hB.1 x hx).1
  have hF := contMDiff_bookFunction hsm hπ
  have hd : ∀ v, dC (bookFunction π T) (T i p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p v) =
      fderiv ℝ radialMap p.2 v.2 := mfderiv_bookFunction_apply hsm hπ i p
  have hr : 0 < radialWeight ‖p.2‖ / ‖p.2‖ :=
    div_pos (radialWeight_pos (norm_pos_iff.2 hp)) (norm_pos_iff.2 hp)
  have hR : radialMap p.2 ≠ 0 := smul_ne_zero hr.ne' hp
  obtain ⟨a, -, -, ha⟩ := exists_fderiv_radialMap_self hp
  have d0 : dC (bookFunction π T) (T i p)
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ))) = 0 := (hd _).trans (map_zero _)
  have d1 : dC (bookFunction π T) (T i p)
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), p.2)) = a • p.2 := (hd _).trans ha
  have d2 : dC (bookFunction π T) (T i p)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), Complex.I * p.2)) =
    Complex.I * radialMap p.2 := (hd _).trans (fderiv_radialMap_rotate _)
  obtain ⟨b, hb, hbe⟩ := exists_tube_frame hT i p hp
  refine ⟨b, hb, _, pow_pos (norm_pos_iff.2 hR) 2, fun ν => ?_⟩
  have h1 : (conj (radialMap p.2) * a • p.2).im = 0 := by
    rw [radialMap]
    simp [Complex.mul_im]
    ring
  have h2 : (conj (radialMap p.2) * (Complex.I * radialMap p.2)).im = ‖radialMap p.2‖ ^ 2 := by
    rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_mul_ofReal, Complex.I_im,
      one_mul]
  rw [hbe, pageVolume, Manifold.wedgeOne_apply_two]
  simp only [turningForm_apply hF, d0, d1, d2, bookFunction_apply, mul_zero, Complex.zero_im, h1,
    h2, ContinuousLinearMap.mul_apply', zero_mul, sub_self, zero_add]

/-- On the frames of a page the differential of a one-form has the sign that it has in the tube. -/
theorem exists_extDeriv_tube (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) (i : Fin n) {p : ℝ × ℂ}
    (hp : p.2 ≠ 0) {b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) (T i p))}
    (hb : b.orientation = o.toFun (T i p))
    (h0 : (conj (π (T i p)) * dC π (T i p) (frame b 0)).im = 0)
    (h1 : (conj (π (T i p)) * dC π (T i p) (frame b 1)).im = 0)
    (h2 : 0 < (conj (π (T i p)) * dC π (T i p) (frame b 2)).im) : ∃ r : ℝ, 0 < r ∧ ∀ ν,
      Manifold.extDeriv (𝓡 3) ν (T i p) ![frame b 0, frame b 1] =
        r * Manifold.extDeriv (𝓡 3) ν (T i p)
          ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ)),
            mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), p.2)] := by
  obtain ⟨r, hr, h3⟩ := exists_pageVolume_apply hB hπ (apply_notMem_binding T i p.1 hp) h0 h1 h2
  obtain ⟨b', hb', r', hr', h4⟩ := exists_pageVolume_tube hB hT hπ i hp
  have hd := (Basis.orientation_eq_iff_det_pos b' b).1 (hb'.trans hb.symm)
  refine ⟨r⁻¹ * (b'.det b * r'), by positivity, fun ν => ?_⟩
  have h5 := apply_frame_eq (pageVolume π T ν) b b'
  rw [h3, h4] at h5
  rw [mul_assoc, mul_assoc, ← h5, inv_mul_cancel_left₀ hr.ne']

end ContactClass
