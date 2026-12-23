/-
The holomorphic differentials of a closed quotient of the half-plane.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Harmonic
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Surface

/-!
# Holomorphic differentials of a closed surface

A group acts on the half-plane through matrices `ι γ`.  The holomorphic differentials of the
quotient are the holomorphic functions `q` with `q (γ z) = (c z + d)² q(z)`.  For the surface group
of genus `g` they form a space of dimension `g`: the real parts of their periods are arbitrary, by
the Hodge theorem, and determine them.

## Main definitions

* `FurtherTheory.Faithful.differentials`: the space of holomorphic differentials.

## Main results

* `FurtherTheory.Faithful.exists_re_periods`: every real character consists of the real parts of
  the periods of a differential.
* `FurtherTheory.Faithful.finrank_differentials`: the dimension is the genus.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] (ι : Γ →* SL(2, ℝ))

/-- The holomorphic differentials of the quotient, continued by zero outside the half-plane. -/
def differentials : Submodule ℂ (ℂ → ℂ) where
  carrier := {q | DifferentiableOn ℂ q upperHalfPlaneSet ∧
    (∀ γ, ∀ z ∈ upperHalfPlaneSet, q (moebius (ι γ) z) = automorphyFactor (ι γ) z ^ 2 * q z) ∧
    ∀ z ∉ upperHalfPlaneSet, q z = 0}
  add_mem' := fun {p q} hp hq => ⟨hp.1.add hq.1, fun γ z hz => by
    rw [Pi.add_apply, Pi.add_apply, hp.2.1 γ z hz, hq.2.1 γ z hz, mul_add], fun z hz => by
    rw [Pi.add_apply, hp.2.2 z hz, hq.2.2 z hz, add_zero]⟩
  zero_mem' := ⟨differentiableOn_const 0, by simp, by simp⟩
  smul_mem' := fun a q hq => ⟨hq.1.const_smul a, fun γ z hz => by
    rw [Pi.smul_apply, Pi.smul_apply, hq.2.1 γ z hz, smul_eq_mul, smul_eq_mul, mul_left_comm],
    fun z hz => by rw [Pi.smul_apply, hq.2.2 z hz, smul_zero]⟩

/-- The derivative of a transformation is the inverse square of its factor. -/
theorem deriv_moebius_eq (a : SL(2, ℝ)) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    deriv (moebius a) z = (automorphyFactor a z ^ 2)⁻¹ :=
  (hasDerivAt_moebius a hz).deriv

/-- The factor does not vanish on the half-plane. -/
theorem automorphyFactor_ne_zero (a : SL(2, ℝ)) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    automorphyFactor a z ≠ 0 :=
  denom_moebius_ne_zero a hz

/-- The half-plane is convex. -/
theorem convex_upperHalfPlaneSet : Convex ℝ upperHalfPlaneSet :=
  convex_halfSpace_im_gt 0

/-- A holomorphic function on the half-plane has a primitive that vanishes at `i`. -/
theorem exists_primitive_eq_zero {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q upperHalfPlaneSet) :
    ∃ F : ℂ → ℂ, (∀ z ∈ upperHalfPlaneSet, HasDerivAt F (q z) z) ∧ F I = 0 := by
  obtain ⟨F, hF⟩ := convex_upperHalfPlaneSet.exists_forall_hasDerivWithinAt hq
  exact ⟨fun z => F z - F I, fun z hz =>
    ((hF z hz).hasDerivAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).sub_const _, sub_self _⟩

/-- Two functions on the half-plane with one derivative that agree at `i` are equal. -/
theorem eqOn_of_hasDerivAt {q F G : ℂ → ℂ} (hF : ∀ z ∈ upperHalfPlaneSet, HasDerivAt F (q z) z)
    (hG : ∀ z ∈ upperHalfPlaneSet, HasDerivAt G (q z) z) (h : F I = G I) :
    EqOn F G upperHalfPlaneSet :=
  isOpen_upperHalfPlaneSet.eqOn_of_deriv_eq convex_upperHalfPlaneSet.isPreconnected
    (fun z hz => (hF z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hG z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hF z hz).deriv.trans (hG z hz).deriv.symm) (by simp [upperHalfPlaneSet]) h

variable {ι}

/-- The primitive of a differential that vanishes at `i`. -/
def primitive (q : differentials ι) : ℂ → ℂ :=
  (exists_primitive_eq_zero q.2.1).choose

/-- Its derivative. -/
theorem hasDerivAt_primitive (q : differentials ι) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    HasDerivAt (primitive q) (q.1 z) z :=
  (exists_primitive_eq_zero q.2.1).choose_spec.1 z hz

/-- Its value at `i`. -/
theorem primitive_I (q : differentials ι) : primitive q I = 0 :=
  (exists_primitive_eq_zero q.2.1).choose_spec.2

/-- The primitive changes by a constant under a transformation. -/
theorem primitive_moebius (q : differentials ι) (γ : Γ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    primitive q (moebius (ι γ) z) = primitive q (moebius (ι γ) I) + primitive q z := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  refine eqOn_of_hasDerivAt (q := q.1) (F := fun z => primitive q (moebius (ι γ) z))
    (G := fun z => primitive q (moebius (ι γ) I) + primitive q z) (fun w hw => ?_)
    (fun w hw => (hasDerivAt_primitive q hw).const_add _) (by simp [primitive_I]) hz
  refine ((hasDerivAt_primitive q (moebius_mem (ι γ) hw)).comp w
    (hasDerivAt_moebius (ι γ) hw)).congr_deriv ?_
  show q.1 (moebius (ι γ) w) * (automorphyFactor (ι γ) w ^ 2)⁻¹ = _
  rw [q.2.2.1 γ w hw, mul_right_comm,
    mul_inv_cancel₀ (pow_ne_zero 2 (automorphyFactor_ne_zero _ hw)), one_mul]

/-! ### The dimension -/

/-- The differential of the real part of the primitive. -/
theorem hasFDerivAt_re_primitive (q : differentials ι) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    HasFDerivAt (fun w => (primitive q w).re)
      (reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ (q.1 z)).restrictScalars ℝ)) z :=
  reCLM.hasFDerivAt.comp z ((hasDerivAt_primitive q hz).hasFDerivAt.restrictScalars ℝ)

/-- The primitive of a sum. -/
theorem primitive_add (p q : differentials ι) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    primitive (p + q) z = primitive p z + primitive q z :=
  eqOn_of_hasDerivAt (fun _ hz => hasDerivAt_primitive (p + q) hz)
    (fun _ hz => (hasDerivAt_primitive p hz).add (hasDerivAt_primitive q hz))
    (by simp [primitive_I]) hz

/-- The primitive of a multiple. -/
theorem primitive_smul (a : ℂ) (q : differentials ι) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    primitive (a • q) z = a * primitive q z :=
  eqOn_of_hasDerivAt (fun _ hz => hasDerivAt_primitive (a • q) hz)
    (fun _ hz => (hasDerivAt_primitive q hz).const_mul a) (by simp [primitive_I]) hz

/-- A holomorphic differential whose periods have no real parts is zero. -/
theorem eq_zero_of_re_periods (h : IsProperCocompact ι) {q : differentials ι}
    (hq : ∀ γ, (primitive q (moebius (ι γ) I)).re = 0) : q = 0 := by
  refine Subtype.ext (funext fun z => ?_)
  by_cases hz : z ∈ upperHalfPlaneSet
  swap
  · exact q.2.2.2 z hz
  have hinv : ∀ γ, ∀ w ∈ upperHalfPlaneSet, (primitive q (moebius (ι γ) w)).re =
      (primitive q w).re := fun γ w hw => by
    rw [primitive_moebius q γ hw, add_re, hq γ, zero_add]
  have hd : ∀ w ∈ upperHalfPlaneSet, dz (fun w => ((primitive q w).re : ℂ)) w = 2⁻¹ * q.1 w ∧
      dzbar (fun w => ((primitive q w).re : ℂ)) w = 2⁻¹ * conj (q.1 w) := fun w hw =>
    dz_eq_of_hasFDerivAt (ofRealCLM.hasFDerivAt.comp w (hasFDerivAt_re_primitive q hw)) fun v => by
      show ((v * q.1 w).re : ℂ) = v * (2⁻¹ * q.1 w) + conj v * (2⁻¹ * conj (q.1 w))
      rw [re_eq_add_conj, map_mul]
      ring
  have hF : DifferentiableOn ℂ (primitive q) upperHalfPlaneSet := fun w hw =>
    (hasDerivAt_primitive q hw).differentiableAt.differentiableWithinAt
  have key := (harmonic_coboundary_eq_zero (R := (1 : Γ →* (ℂ ≃ₗᵢ[ℂ] ℂ))) h (X := 0)
    (P := fun w => ((primitive q w).re : ℂ)) (fun γ w hw => by simp [hinv γ w hw])
    (ofRealCLM.contDiff.comp_contDiffOn (reCLM.contDiff.comp_contDiffOn
      (((hF.analyticOnNhd isOpen_upperHalfPlaneSet).contDiffOn
        isOpen_upperHalfPlaneSet.uniqueDiffOn).restrict_scalars ℝ)))
    ((q.2.1.const_mul _).congr fun w hw => (hd w hw).1)
    (fun v => ((q.2.1.const_mul 2⁻¹).const_mul v).congr fun w hw => by
      rw [(hd w hw).2]
      simp [Complex.conj_ofNat]) hz).1
  rw [(hd z hz).1] at key
  simpa using key

/-- **The Hodge theorem for real characters**: every real character consists of the real parts of
the periods of a holomorphic differential. -/
theorem exists_re_periods (h : IsProperCocompact ι) (α : Γ →* Multiplicative ℝ) :
    ∃ q : differentials ι, ∀ γ, (primitive q (moebius (ι γ) I)).re = (α γ).toAdd := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨P, hP, hPs, hPz, hPb⟩ := exists_harmonic_equivariant h
    (R := (1 : Γ →* (ℂ ≃ₗᵢ[ℂ] ℂ))) (c := fun γ => ((α γ).toAdd : ℂ))
    fun γ δ => by simp
  have hP1 : ContDiffOn ℝ 1 P upperHalfPlaneSet := hPs.of_le (by norm_num)
  have hinv := fun γ z (hz : z ∈ upperHalfPlaneSet) => hP.dz_moebius hP1 γ hz
  set q : ℂ → ℂ := upperHalfPlaneSet.indicator fun z => dz P z + conj (dzbar P z) with hq
  have hqz : ∀ z ∈ upperHalfPlaneSet, q z = dz P z + conj (dzbar P z) := fun z hz =>
    indicator_of_mem hz _
  have hqm : q ∈ differentials ι := by
    refine ⟨(hPz.add (by simpa using hPb 1)).congr hqz, fun γ z hz => ?_, fun z hz =>
      indicator_of_notMem hz _⟩
    obtain ⟨h1, h2⟩ := hinv γ z hz
    have h0 := pow_ne_zero 2 (automorphyFactor_ne_zero (ι γ) hz)
    rw [hqz _ (moebius_mem _ hz), hqz z hz]
    rw [deriv_moebius_eq _ hz] at h1 h2
    have h3 := congrArg conj h2
    simp only [MonoidHom.one_apply, LinearIsometryEquiv.coe_one, id_eq, smul_eq_mul, map_mul,
      conj_conj] at h1 h3
    rw [← h1, ← h3, ← mul_add, mul_inv_cancel_left₀ h0]
  refine ⟨⟨q, hqm⟩, fun γ => ?_⟩
  have hre : ∀ z ∈ upperHalfPlaneSet, HasFDerivAt (fun w => (P w).re)
      (reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ (q z)).restrictScalars ℝ)) z :=
    fun z hz => by
      refine (reCLM.hasFDerivAt.comp z ((hP1.differentiableOn one_ne_zero).differentiableAt
        (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasFDerivAt).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      show (fderiv ℝ P z v).re = (v * q z).re
      rw [fderiv_apply_eq_dz, hqz z hz, mul_add, add_re, add_re, smul_eq_mul, smul_eq_mul,
        ← conj_re (conj v * dzbar P z), map_mul, conj_conj]
  have heq := isOpen_upperHalfPlaneSet.eqOn_of_fderiv_eq convex_upperHalfPlaneSet.isPreconnected
    (f := fun w => (primitive ⟨q, hqm⟩ w).re + (P I).re) (g := fun w => (P w).re) (𝕜 := ℝ)
    (fun w hw => ((hasFDerivAt_re_primitive ⟨q, hqm⟩ hw).add_const
      _).differentiableAt.differentiableWithinAt)
    (fun w hw => (hre w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => ((hasFDerivAt_re_primitive ⟨q, hqm⟩ hw).add_const _).fderiv.trans
      (hre w hw).fderiv.symm) hI (by simp [primitive_I]) (moebius_mem (ι γ) hI)
  have h1 := congrArg re (hP γ I hI)
  simp only [h1] at heq
  simpa using heq

variable {g : ℕ}

/-- A real character of the surface group with given values at the generators. -/
theorem exists_realCharacter (f : Fin g × Fin 2 → ℝ) :
    ∃ α : RelatorGroup g →* Multiplicative ℝ, ∀ x, (α (PresentedGroup.of x)).toAdd = f x := by
  refine ⟨PresentedGroup.toGroup (f := fun x => Multiplicative.ofAdd (f x)) ?_, fun x => ?_⟩
  · rintro r rfl
    rw [FreeGroup.lift_mk, FlatConnection.surfaceWord]
    induction List.finRange g with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih, mul_one]
      simp [mul_comm]
  · rw [PresentedGroup.toGroup.of, toAdd_ofAdd]

/-- The real parts of the periods along the generators. -/
def realPeriods (ι : RelatorGroup g →* SL(2, ℝ)) :
    differentials ι →ₗ[ℝ] (Fin g × Fin 2 → ℝ) where
  toFun q x := (primitive q (moebius (ι (PresentedGroup.of x)) I)).re
  map_add' p q := funext fun x => by
    rw [primitive_add p q (moebius_mem _ (by simp [upperHalfPlaneSet])), add_re, Pi.add_apply]
  map_smul' a q := funext fun x => by
    rw [← Complex.coe_smul, primitive_smul _ q (moebius_mem _ (by simp [upperHalfPlaneSet])),
      re_ofReal_mul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]

variable {ι : RelatorGroup g →* SL(2, ℝ)}

/-- A holomorphic differential whose periods have no real parts is zero. -/
theorem injective_realPeriods (h : IsProperCocompact ι) : Function.Injective (realPeriods ι) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq => eq_zero_of_re_periods h fun γ => ?_
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  set φ : RelatorGroup g →* Multiplicative ℝ := MonoidHom.mk'
    (fun γ => Multiplicative.ofAdd (primitive q (moebius (ι γ) I)).re) (fun γ δ => by
      rw [map_mul, moebius_mul _ _ hI, primitive_moebius q γ (moebius_mem _ hI), add_re, ofAdd_add])
  have hφ : φ = 1 := PresentedGroup.ext fun x => congrFun hq x
  exact DFunLike.congr_fun hφ γ

/-- The real parts of the periods along the generators are arbitrary. -/
theorem surjective_realPeriods (h : IsProperCocompact ι) :
    Function.Surjective (realPeriods ι) := fun f => by
  obtain ⟨α, hα⟩ := exists_realCharacter f
  obtain ⟨q, hq⟩ := exists_re_periods h α
  exact ⟨q, funext fun x => (hq _).trans (hα x)⟩

/-- **The holomorphic differentials of a surface of genus `g` form a space of dimension `g`.** -/
theorem finrank_differentials (h : IsProperCocompact ι) :
    Module.finrank ℂ (differentials ι) = g := by
  have e := (LinearEquiv.ofBijective (realPeriods ι)
    ⟨injective_realPeriods h, surjective_realPeriods h⟩).finrank_eq
  rw [finrank_real_of_complex, Module.finrank_pi] at e
  simp at e
  omega

end FurtherTheory.Faithful
