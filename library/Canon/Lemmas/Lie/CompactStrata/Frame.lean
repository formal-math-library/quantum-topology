/-
The maximal torus of a simply connected compact form in coordinates.
-/
import Canon.Lemmas.Lie.CompactReal.Positivity
import Canon.Lemmas.Lie.HighestWeightCharacter.MatrixForm
import Canon.Lemmas.Lie.HighestWeightCharacter.SimpleCoroots
import Canon.Lemmas.Lie.MatrixGroup.CompactForm
import Canon.Lemmas.Lie.MatrixGroup.OneParameterLoop

/-!
# The maximal torus of a simply connected compact form

A frame of a simply connected compact form `G` of a complex Lie algebra consists of Chevalley
generators and the compact conjugation whose fixed points map onto the Lie algebra of `G`.  The
maximal torus is then the image of `x ↦ exp (2 π i ∑ x j h j)`; the kernel is the coroot lattice
`ι → ℤ` because the fundamental representations integrate to `G`.  For every root a rotation in
its `sl₂` gives an element of `G` that induces the reflection of the root on the torus.

## Main definitions

* `LieStrata.IsCompactFrame G φ b τ`: the frame.
* `LieStrata.cartanVec`, `LieStrata.torusDir`, `LieStrata.torusPoint`: the coordinates.
* `LieStrata.rootForm b β`: the root with coefficients `β` as a functional of the coordinates.

## Main results

* `LieStrata.IsCompactFrame.torusPoint_eq_one_iff`: the kernel.
* `LieStrata.IsCompactFrame.exists_coroot`: coroots with their triples and rotations.
-/

open NormedSpace Module LieAlgebra
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  (b : LieAlgebra.Basis ι H) {n : Type*} [Fintype n] [DecidableEq n]

/-- The element `∑ x j h j` of the real Cartan subalgebra. -/
def cartanVec : (ι → ℝ) →ₗ[ℝ] L where
  toFun x := ∑ j, (x j : ℂ) • b.h j
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply, Finset.smul_sum,
      mul_smul]
    rfl

/-- The direction `2 π i φ (∑ x j h j)` of the maximal torus. -/
def torusDir (φ : L →ₗ[ℂ] Matrix n n ℂ) (x : ι → ℝ) : Matrix n n ℂ :=
  φ ((2 * Real.pi * Complex.I : ℂ) • cartanVec b x)

/-- The point `exp (2 π i φ (∑ x j h j))` of the maximal torus. -/
def torusPoint (φ : L →ₗ[ℂ] Matrix n n ℂ) (x : ι → ℝ) : Matrix n n ℂ :=
  exp (torusDir b φ x)

/-- The root with coefficients `β` in the simple roots, on the coordinates of the torus. -/
def rootForm (β : ι → ℤ) : Dual ℝ (ι → ℝ) where
  toFun x := ∑ j, x j * ((∑ i, β i * b.A i j : ℤ) : ℝ)
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_assoc]

/-- The value of a root. -/
theorem rootForm_apply (β : ι → ℤ) (x : ι → ℝ) :
    rootForm b β x = ∑ j, x j * ((∑ i, β i * b.A i j : ℤ) : ℝ) := rfl

/-- A weight vector is an eigenvector of the real Cartan subalgebra. -/
theorem lie_cartanVec {β : ι → ℤ} {y : L} (hy : y ∈ b.weightSpace β) (x : ι → ℝ) :
    ⁅cartanVec b x, y⁆ = (rootForm b β x : ℂ) • y := by
  simp only [cartanVec, LinearMap.coe_mk, AddHom.coe_mk, sum_lie, smul_lie,
    b.mem_weightSpace_iff.1 hy, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, ← Finset.sum_smul,
    rootForm_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]

/-- The frame of a simply connected compact form: Chevalley generators and the compact
conjugation whose fixed points are the Lie algebra of the group. -/
structure IsCompactFrame (G : Submonoid (Matrix n n ℂ)) (φ : L →ₗ[ℂ] Matrix n n ℂ)
    (b : LieAlgebra.Basis ι H) (τ : L →ₛₗ[starRingEnd ℂ] L) : Prop where
  /-- The group is a simply connected compact form. -/
  isCompactForm : IsKilling.IsSimplyConnectedCompactForm G φ
  /-- The conjugation respects brackets. -/
  conj_lie : ∀ x y, τ ⁅x, y⁆ = ⁅τ x, τ y⁆
  /-- The conjugation is an involution. -/
  conj_conj : ∀ x, τ (τ x) = x
  /-- It negates the `h i`. -/
  conj_h : ∀ i, τ (b.h i) = -b.h i
  /-- It takes `e i` to `-f i`. -/
  conj_e : ∀ i, τ (b.e i) = -b.f i
  /-- It takes `f i` to `-e i`. -/
  conj_f : ∀ i, τ (b.f i) = -b.e i
  /-- The image of its fixed points is the Lie algebra of the group. -/
  mem_lieAlgebra : ∀ X, X ∈ Gauge.lieAlgebra G ↔ ∃ x, τ x = x ∧ φ x = X

/-- Rotations: if `W J - J W = U` and `W U - U W = -J` then conjugation by `exp (s W)` takes `J`
to `cos s J + sin s U`. -/
theorem exp_mul_mul_exp_of_rotation {J U W : Matrix n n ℂ} (h1 : W * J - J * W = U)
    (h2 : W * U - U * W = -J) (s : ℝ) :
    exp (s • W) * J * exp ((-s) • W) = Real.cos s • J + Real.sin s • U := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  let Js : ℝ → Matrix n n ℂ := fun θ => Real.cos θ • J + Real.sin θ • U
  set f : ℝ → Matrix n n ℂ := fun u => exp ((-u) • W) * Js u * exp (u • W) with hf
  have hfd : ∀ u, HasDerivAt f 0 u := fun u => by
    have d1 : HasDerivAt (fun u : ℝ => exp ((-u) • W)) (exp (u • -W) * -W) u := by
      simpa [neg_smul, smul_neg] using hasDerivAt_exp_smul_const (-W) u
    have d2 : HasDerivAt Js ((-Real.sin u) • J + Real.cos u • U) u :=
      ((Real.hasDerivAt_cos u).smul_const J).add ((Real.hasDerivAt_sin u).smul_const U)
    refine ((d1.mul d2).mul (hasDerivAt_exp_smul_const' W u)).congr_deriv ?_
    have h3 : W * Js u - Js u * W = (-Real.sin u) • J + Real.cos u • U := by
      simp only [Js, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      rw [show Real.cos u • (W * J) + Real.sin u • (W * U) -
        (Real.cos u • (J * W) + Real.sin u • (U * W)) =
        Real.cos u • (W * J - J * W) + Real.sin u • (W * U - U * W) by module, h1, h2]
      module
    rw [← h3]
    simp only [Pi.mul_apply, smul_neg, neg_smul]
    noncomm_ring
  have h := is_const_of_deriv_eq_zero (fun u => (hfd u).differentiableAt)
    (fun u => (hfd u).deriv) s 0
  simp only [hf, zero_smul, neg_zero, exp_zero, one_mul, mul_one] at h
  rw [show Js 0 = J by simp [Js]] at h
  conv_lhs => rw [← h]
  rw [neg_smul, ← mul_assoc, ← mul_assoc, exp_mul_exp_neg, one_mul, mul_assoc, exp_mul_exp_neg,
    mul_one]

namespace IsCompactFrame

variable {b} {φ : L →ₗ[ℂ] Matrix n n ℂ} {G : Submonoid (Matrix n n ℂ)}
  {τ : L →ₛₗ[starRingEnd ℂ] L} (hF : IsCompactFrame G φ b τ)
include hF

/-- The exponential of a fixed point of the conjugation lies in the group. -/
theorem exp_mem {x : L} (hx : τ x = x) : exp (φ x) ∈ G := by
  simpa using ((hF.mem_lieAlgebra _).2 ⟨x, hx, rfl⟩) 1

/-- The conjugation negates the real Cartan subalgebra. -/
theorem conj_cartanVec (x : ι → ℝ) : τ (cartanVec b x) = -cartanVec b x := by
  simp only [cartanVec, LinearMap.coe_mk, AddHom.coe_mk, map_sum, LinearMap.map_smulₛₗ,
    hF.conj_h, Complex.conj_ofReal, smul_neg, Finset.sum_neg_distrib]

/-- The conjugation fixes the torus directions. -/
theorem conj_smul_cartanVec (c : ℝ) (x : ι → ℝ) :
    τ (((c : ℂ) * Complex.I) • cartanVec b x) = ((c : ℂ) * Complex.I) • cartanVec b x := by
  rw [LinearMap.map_smulₛₗ, hF.conj_cartanVec, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, neg_smul, smul_neg, neg_neg]

omit hF [Fintype n] [DecidableEq n] in
/-- A torus direction as a multiple. -/
theorem torusDir_eq (x : ι → ℝ) :
    torusDir b φ x = φ ((((2 * Real.pi : ℝ) : ℂ) * Complex.I) • cartanVec b x) := by
  simp [torusDir]

/-- The torus directions lie in the Lie algebra. -/
theorem torusDir_mem (x : ι → ℝ) : torusDir b φ x ∈ Gauge.lieAlgebra G :=
  (hF.mem_lieAlgebra _).2 ⟨_, hF.conj_smul_cartanVec _ x, (torusDir_eq x).symm⟩

/-- The torus points lie in the group. -/
theorem torusPoint_mem (x : ι → ℝ) : torusPoint b φ x ∈ G := by
  simpa [torusPoint] using hF.torusDir_mem x 1

/-- Torus directions commute. -/
theorem commute_torusDir (x y : ι → ℝ) : Commute (torusDir b φ x) (torusDir b φ y) := by
  refine sub_eq_zero.1 ?_
  rw [torusDir, torusDir, ← hF.isCompactForm.map_lie, smul_lie, lie_smul]
  rw [show ⁅cartanVec b x, cartanVec b y⁆ = 0 by
    simp only [cartanVec, LinearMap.coe_mk, AddHom.coe_mk, sum_lie, lie_sum, smul_lie, lie_smul,
      b.lie_h_h, smul_zero, Finset.sum_const_zero], smul_zero, smul_zero, map_zero]

/-- The torus is the image of a homomorphism. -/
theorem torusPoint_add (x y : ι → ℝ) :
    torusPoint b φ (x + y) = torusPoint b φ x * torusPoint b φ y := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  rw [torusPoint, torusPoint, torusPoint, ← exp_add_of_commute (hF.commute_torusDir x y)]
  simp [torusDir]

omit hF in
/-- The origin gives the identity. -/
@[simp]
theorem torusPoint_zero : torusPoint b φ 0 = 1 := by
  simp [torusPoint, torusDir]

omit hF in
/-- The torus map is continuous. -/
theorem continuous_torusPoint : Continuous (torusPoint b φ) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  let T : (ι → ℝ) →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := torusDir b φ
      map_add' := fun x y => by simp [torusDir]
      map_smul' := fun c x => by
        simp only [torusDir, map_smul, RingHom.id_apply]
        rw [← Complex.coe_smul, map_smul, smul_comm, Complex.coe_smul] }
  exact exp_continuous.comp T.continuous_of_finiteDimensional

/-- Conjugation by a torus point multiplies a weight vector by the character of its root. -/
theorem torusPoint_mul_map {β : ι → ℤ} {y : L} (hy : y ∈ b.weightSpace β) (x : ι → ℝ) :
    torusPoint b φ x * φ y = Complex.exp (2 * Real.pi * Complex.I * rootForm b β x) •
      (φ y * torusPoint b φ x) := by
  refine Gauge.exp_mul_of_mul_eq ?_
  have h := hF.isCompactForm.map_lie ((2 * Real.pi * Complex.I : ℂ) • cartanVec b x) y
  rw [smul_lie, lie_cartanVec b hy, smul_smul, map_smul] at h
  rw [mul_add, mul_smul_comm, mul_one, torusDir, h, add_sub_cancel]

/-- A torus point commutes with a weight vector whose root is integral at it. -/
theorem commute_torusPoint_map {β : ι → ℤ} {y : L} (hy : y ∈ b.weightSpace β) {x : ι → ℝ}
    (hx : ∃ k : ℤ, rootForm b β x = k) : Commute (torusPoint b φ x) (φ y) := by
  obtain ⟨k, hk⟩ := hx
  have h := hF.torusPoint_mul_map hy x
  rwa [hk, Complex.ofReal_intCast, mul_comm _ (k : ℂ), Complex.exp_int_mul_two_pi_mul_I,
    one_smul] at h

omit hF [Fintype ι] [LieRing L] [LieAlgebra ℂ L] in
/-- The inverse of an exponential conjugates exponentials. -/
theorem exp_conj (X Y : Matrix n n ℂ) :
    exp X * exp Y * exp (-X) = exp (exp X * Y * exp (-X)) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  let u : (Matrix n n ℂ)ˣ := ⟨exp X, exp (-X), exp_mul_exp_neg X, exp_neg_mul_exp X⟩
  exact (exp_units_conj u Y).symm

variable [IsKilling ℂ L] [FiniteDimensional ℂ L]

/-- The Killing form is negative on a nonzero vector and its conjugate. -/
theorem killingForm_conj_eq_neg {x : L} (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ killingForm ℂ L x (τ x) = -(r : ℂ) :=
  b.killingForm_conjugation_eq_neg τ hF.conj_lie hF.conj_h hF.conj_e hF.conj_f hF.conj_conj hx

omit hF [Fintype n] [DecidableEq n] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The coordinates are injective. -/
theorem cartanVec_injective : Function.Injective (cartanVec b) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => funext fun j => ?_
  have h := Fintype.linearIndependent_iff.1 b.linInd (fun j => (x j : ℂ)) hx j
  exact_mod_cast h

/-- **Coroots.**  For a root there are a point `γ` of value `2` and a root vector `e` such that
`∑ γ j h j`, `e`, `-τ e` is an `sl₂`-triple. -/
theorem exists_coroot {β : ι → ℤ} (hβ : β ≠ 0) (hne : b.weightSpace β ≠ ⊥) :
    ∃ (γ : ι → ℝ) (e : L), e ∈ b.weightSpace β ∧ rootForm b β γ = 2 ∧
      IsSl2Triple (cartanVec b γ) e (-τ e) := by
  obtain ⟨e, he, he0⟩ := (Submodule.ne_bot_iff _).1 hne
  obtain ⟨r, hr, hrB⟩ := hF.killingForm_conj_eq_neg he0
  have hτe : τ e ∈ b.weightSpace (-β) :=
    b.conjugation_mem_weightSpace τ hF.conj_lie hF.conj_h he
  set h₀ := ⁅e, -τ e⁆ with hh₀
  have hh₀mem : h₀ ∈ H := by
    have h1 := b.lie_mem_weightSpace he (neg_mem hτe)
    rwa [add_neg_cancel, b.weightSpace_zero] at h1
  have hτh₀ : τ h₀ = -h₀ := by
    rw [hh₀, hF.conj_lie, map_neg, hF.conj_conj, lie_neg, lie_neg, neg_neg, ← lie_skew, neg_neg]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (show h₀ ∈ Submodule.span ℂ (Set.range b.h) by
      rwa [← b.coe_cartan_eq_span, LieSubalgebra.mem_toSubmodule])
  have hcreal : ∀ j, ((c j).re : ℂ) = c j := fun j => by
    refine Complex.conj_eq_iff_re.1 ?_
    have h1 : ∑ j, (starRingEnd ℂ (c j) - c j) • b.h j = 0 := by
      rw [← hc, map_sum] at hτh₀
      simp only [LinearMap.map_smulₛₗ, hF.conj_h, smul_neg, Finset.sum_neg_distrib,
        neg_inj] at hτh₀
      simp [sub_smul, Finset.sum_sub_distrib, hτh₀]
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 b.linInd _ h1 j)
  set γ₀ : ι → ℝ := fun j => (c j).re with hγ₀
  have hvec : cartanVec b γ₀ = h₀ := by
    rw [← hc]
    simp only [cartanVec, LinearMap.coe_mk, AddHom.coe_mk, hγ₀, hcreal]
  set s := rootForm b β γ₀ with hs
  have hse : ⁅h₀, e⁆ = (s : ℂ) • e := by rw [← hvec, lie_cartanVec b he]
  -- `⁅h₀, e⁆ = s e` with `s > 0`
  have hB : ∀ x : ι → ℝ, killingForm ℂ L (cartanVec b x) h₀ = (rootForm b β x : ℂ) * r := fun x => by
    rw [hh₀, ← LieModule.traceForm_apply_lie_apply, lie_cartanVec b he, map_smul,
      LinearMap.smul_apply, map_neg]
    change (rootForm b β x : ℂ) * -(killingForm ℂ L e (τ e)) = _
    rw [hrB, neg_neg]
  have hh₀0 : h₀ ≠ 0 := fun h => hβ (b.eq_of_forall_sum_mul_eq fun j => by
    classical
    have h1 := hB (Pi.single j 1)
    rw [h, map_zero, eq_comm, mul_eq_zero, Complex.ofReal_eq_zero, Complex.ofReal_eq_zero] at h1
    have h2 := h1.resolve_right hr.ne'
    simp [rootForm_apply, Pi.single_apply] at h2
    have h3 : ((∑ i, β i * b.A i j : ℤ) : ℝ) = 0 := by push_cast; exact h2
    simpa using Int.cast_eq_zero.1 h3)
  have hspos : 0 < s := by
    obtain ⟨r', hr', hr'B⟩ := hF.killingForm_conj_eq_neg hh₀0
    rw [hτh₀, map_neg, neg_inj] at hr'B
    have h1 := hB γ₀
    rw [hvec, hr'B, ← Complex.ofReal_mul, Complex.ofReal_inj] at h1
    exact (mul_pos_iff_of_pos_right hr).1 (h1 ▸ hr')
  set a : ℝ := Real.sqrt (2 / s) with ha
  have ha2 : a * a = 2 / s := Real.mul_self_sqrt (by positivity)
  refine ⟨(2 / s) • γ₀, (a : ℂ) • e, Submodule.smul_mem _ _ he,
    by rw [map_smul, smul_eq_mul, ← hs, div_mul_cancel₀ _ hspos.ne'], ?_⟩
  have hvec' : cartanVec b ((2 / s) • γ₀) = ((2 / s : ℝ) : ℂ) • h₀ := by
    rw [map_smul, hvec, Complex.coe_smul]
  have hea : ⁅cartanVec b ((2 / s) • γ₀), (a : ℂ) • e⁆ = (2 : ℂ) • (a : ℂ) • e := by
    rw [lie_smul, lie_cartanVec b he, map_smul, ← hs, smul_eq_mul, div_mul_cancel₀ _ hspos.ne',
      smul_comm]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hvec']
    exact smul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) hh₀0
  · rw [LinearMap.map_smulₛₗ, Complex.conj_ofReal, ← smul_neg, smul_lie, lie_smul, smul_smul,
      ← Complex.ofReal_mul, ha2, hvec']
  · rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat]
    exact hea
  · rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat]
    have h1 := congrArg τ hea
    rw [hF.conj_lie, hF.conj_cartanVec, neg_lie, LinearMap.map_smulₛₗ _ (2 : ℂ), map_ofNat] at h1
    rw [lie_neg, h1, smul_neg, neg_neg]

omit hF [Fintype n] [DecidableEq n] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The form of a coroot with the coordinates. -/
theorem killingForm_cartanVec_coroot {β : ι → ℤ} {γ : ι → ℝ} {e f : L}
    (he : e ∈ b.weightSpace β) (ht : IsSl2Triple (cartanVec b γ) e f) (x : ι → ℝ) :
    killingForm ℂ L (cartanVec b x) (cartanVec b γ) =
      (rootForm b β x : ℂ) * killingForm ℂ L e f := by
  rw [← ht.lie_e_f, ← LieModule.traceForm_apply_lie_apply, lie_cartanVec b he, map_smul,
    LinearMap.smul_apply, smul_eq_mul]

section Rotation

variable {β : ι → ℤ} {γ : ι → ℝ} {e : L} (he : e ∈ b.weightSpace β)
  (ht : IsSl2Triple (cartanVec b γ) e (-τ e))

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The generator `i (e - τ e) / 2` of the rotation is fixed by the conjugation. -/
theorem conj_rotationDir (e : L) :
    τ ((Complex.I / 2) • (e + -τ e)) = (Complex.I / 2) • (e + -τ e) := by
  rw [LinearMap.map_smulₛₗ, map_add, map_neg, hF.conj_conj, map_div₀, Complex.conj_I, map_ofNat]
  module

include he ht

omit ht [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The rotation commutes with the torus points at which the root is integral. -/
theorem commute_torusPoint_rotation {x : ι → ℝ} (hx : ∃ k : ℤ, rootForm b β x = k) :
    Commute (torusPoint b φ x)
      (exp (Real.pi • φ ((Complex.I / 2) • (e + -τ e)))) := by
  have hf : -τ e ∈ b.weightSpace (-β) :=
    neg_mem (b.conjugation_mem_weightSpace τ hF.conj_lie hF.conj_h he)
  have hx' : ∃ k : ℤ, rootForm b (-β) x = k := by
    obtain ⟨k, hk⟩ := hx
    refine ⟨-k, ?_⟩
    rw [Int.cast_neg, ← hk]
    simp [rootForm_apply]
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  refine (Commute.smul_right ?_ Real.pi).exp_right
  rw [map_smul, map_add]
  exact ((hF.commute_torusPoint_map he hx).add_right
    (hF.commute_torusPoint_map hf hx')).smul_right _

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The rotation by `π` reflects the torus directions. -/
theorem rotation_torusDir (x : ι → ℝ) :
    exp (Real.pi • φ ((Complex.I / 2) • (e + -τ e))) * torusDir b φ x *
        exp ((-Real.pi) • φ ((Complex.I / 2) • (e + -τ e))) =
      torusDir b φ (x - rootForm b β x • γ) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  set f := -τ e with hfdef
  set W := φ ((Complex.I / 2) • (e + f)) with hW
  set J := φ (Complex.I • cartanVec b γ) with hJ
  have h₁ : ⁅cartanVec b γ, e⁆ = (2 : ℂ) • e := by
    rw [ht.lie_h_e_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat]
  have h₂ : ⁅cartanVec b γ, f⁆ = -((2 : ℂ) • f) := by
    rw [ht.lie_h_f_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat]
  have e₁ : W * J - J * W = φ (e - f) := by
    rw [hW, hJ, ← hF.isCompactForm.map_lie]
    congr 1
    rw [smul_lie, lie_smul, smul_smul, add_lie, ← lie_skew e, ← lie_skew f, h₁, h₂,
      show (Complex.I / 2) * Complex.I = -(1 / 2 : ℂ) by
        rw [div_mul_eq_mul_div, Complex.I_mul_I, neg_div]]
    module
  have e₂ : W * φ (e - f) - φ (e - f) * W = -J := by
    rw [hW, hJ, ← hF.isCompactForm.map_lie, ← map_neg]
    congr 1
    rw [smul_lie, add_lie, lie_sub, lie_sub, lie_self, lie_self, ← lie_skew f e, ht.lie_e_f]
    module
  have hJπ : exp (Real.pi • W) * J * exp ((-Real.pi) • W) = -J := by
    rw [exp_mul_mul_exp_of_rotation e₁ e₂]
    simp
  set x₀ := x - (rootForm b β x / 2) • γ with hx₀
  have hγ2 : rootForm b β γ = 2 := by
    have h := lie_cartanVec b he γ
    rw [h₁] at h
    have h3 := smul_left_injective ℂ ht.e_ne_zero h
    exact_mod_cast h3.symm
  have hzero : rootForm b β x₀ = 0 := by
    rw [hx₀, map_sub, map_smul, hγ2, smul_eq_mul]
    ring
  have hfβ : f ∈ b.weightSpace (-β) :=
    neg_mem (b.conjugation_mem_weightSpace τ hF.conj_lie hF.conj_h he)
  have hcomm : Commute (exp (Real.pi • W)) (torusDir b φ x₀) := by
    refine ((Commute.smul_left ?_ Real.pi).exp_left)
    refine sub_eq_zero.1 ?_
    rw [hW, torusDir, ← hF.isCompactForm.map_lie, smul_lie, lie_smul, ← lie_skew, lie_add,
      lie_cartanVec b he, lie_cartanVec b hfβ]
    have hzero' : rootForm b (-β) x₀ = 0 := by
      rw [show rootForm b (-β) x₀ = -rootForm b β x₀ by simp [rootForm_apply], hzero, neg_zero]
    simp [hzero, hzero']
  have hdec : ∀ t : ℝ, torusDir b φ (x₀ + t • γ) =
      torusDir b φ x₀ + (2 * Real.pi * t : ℂ) • J := fun t => by
    rw [hJ, torusDir, torusDir, ← map_smul φ, ← map_add φ, map_add (cartanVec b),
      map_smul (cartanVec b), smul_add, smul_smul, ← Complex.coe_smul, smul_smul]
    congr 3
    ring
  have hxdec : x = x₀ + (rootForm b β x / 2) • γ := by rw [hx₀]; abel
  have hsx : x - rootForm b β x • γ = x₀ + (-(rootForm b β x / 2)) • γ := by
    rw [hx₀]; module
  rw [hsx, hdec]
  conv_lhs => rw [hxdec, hdec]
  rw [mul_add, add_mul, hcomm.eq, mul_assoc, neg_smul, exp_mul_exp_neg, mul_one, mul_smul_comm,
    smul_mul_assoc, ← neg_smul, hJπ, Complex.ofReal_neg, mul_neg, neg_smul, smul_neg]

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The torus point of a coroot is the identity. -/
theorem torusPoint_coroot : torusPoint b φ γ = 1 := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  set x : ι → ℝ := (2 : ℝ)⁻¹ • γ with hx
  have hγ2 : rootForm b β γ = 2 := by
    have h := lie_cartanVec b he γ
    have h₁ : ⁅cartanVec b γ, e⁆ = (2 : ℂ) • e := by
      rw [ht.lie_h_e_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat]
    rw [h₁] at h
    have h3 := smul_left_injective ℂ ht.e_ne_zero h
    exact_mod_cast h3.symm
  have hβx : rootForm b β x = 1 := by rw [hx, map_smul, hγ2, smul_eq_mul]; norm_num
  have hc := hF.commute_torusPoint_rotation he (x := x) ⟨1, by simp [hβx]⟩
  have hR := hF.rotation_torusDir he ht x
  rw [hβx, one_smul] at hR
  set P := exp (Real.pi • φ ((Complex.I / 2) • (e + -τ e))) with hP
  have h1 : P * torusPoint b φ x * exp (-(Real.pi • φ ((Complex.I / 2) • (e + -τ e)))) =
      torusPoint b φ (x - γ) := by
    rw [torusPoint, hP, exp_conj, ← neg_smul, hR]
    rfl
  rw [← hc.eq, mul_assoc, hP, exp_mul_exp_neg, mul_one] at h1
  have h2 : torusPoint b φ x * torusPoint b φ (γ - x) = 1 := by
    conv_lhs => arg 1; rw [h1]
    rw [← hF.torusPoint_add, show x - γ + (γ - x) = 0 by abel, torusPoint_zero]
  rwa [← hF.torusPoint_add, show x + (γ - x) = γ by abel] at h2

end Rotation

/-- The characters of the fundamental weights. -/
theorem exists_character (i : ι) :
    ∃ (k : ℕ) (π : G →* Matrix (Fin k) (Fin k) ℂ) (v : Fin k → ℂ), v ≠ 0 ∧ Continuous π ∧
      ∀ x, (π ⟨torusPoint b φ x, hF.torusPoint_mem x⟩).mulVec v =
        Complex.exp (2 * Real.pi * Complex.I * x i) • v := by
  classical
  obtain ⟨k, ρ, v, hρ⟩ := b.exists_fundamental_representations
  obtain ⟨hv, hbr, -, hwt⟩ := hρ i
  have hG := hF.isCompactForm
  have := hG.simplyConnectedSpace
  obtain ⟨ψ, hψ⟩ := hG.exists_clm (ρ i)
  obtain ⟨π, hπ, hexp⟩ := Gauge.exists_monoidHom_forall_exp hG.isCompact.isClosed hG.exists_inv ψ
    fun X hX Y hY => by
      obtain ⟨x, -, rfl⟩ := (hF.mem_lieAlgebra X).1 hX
      obtain ⟨y, -, rfl⟩ := (hF.mem_lieAlgebra Y).1 hY
      rw [← hG.map_lie, hψ, hψ, hψ, hbr]
  refine ⟨k i, π, v i, hv, hπ, fun x => ?_⟩
  have h := hexp _ (hF.torusDir_mem x) 1
  simp only [one_smul] at h
  rw [show π ⟨torusPoint b φ x, hF.torusPoint_mem x⟩ = exp (ψ (torusDir b φ x)) from h,
    torusDir, hψ]
  refine Matrix.exp_mulVec_of_mulVec_eq_smul ?_
  simp only [cartanVec, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum, map_sum, map_smul,
    Matrix.sum_mulVec, Matrix.smul_mulVec, hwt, smul_smul, ← Finset.sum_smul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The simple coroots with the simple root vectors. -/
theorem isSl2Triple_simple [DecidableEq ι] (i : ι) :
    IsSl2Triple (cartanVec b (Pi.single i 1)) (b.e i) (-τ (b.e i)) := by
  have h : cartanVec b (Pi.single i 1) = b.h i := by
    simp [cartanVec, Pi.single_apply]
  rw [h, hF.conj_e, neg_neg]
  exact b.sl2 i

/-- **The kernel of the torus map is the coroot lattice.** -/
theorem torusPoint_eq_one_iff (x : ι → ℝ) :
    torusPoint b φ x = 1 ↔ ∀ j, ∃ k : ℤ, x j = k := by
  classical
  constructor
  · intro h i
    obtain ⟨k, π, v, hv, -, hπ⟩ := hF.exists_character i
    have h1 := hπ x
    rw [show (⟨torusPoint b φ x, hF.torusPoint_mem x⟩ : G) = 1 from Subtype.ext h, map_one,
      Matrix.one_mulVec] at h1
    obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1
      (smul_left_injective ℂ hv (h1.symm.trans (one_smul ℂ v).symm))
    refine ⟨z, ?_⟩
    have h2 : (x i : ℂ) = z := mul_left_cancel₀ Complex.two_pi_I_ne_zero (by rw [hz]; ring)
    exact_mod_cast h2
  · intro h
    choose k hk using h
    let K : AddSubgroup (ι → ℝ) :=
      { carrier := {y | torusPoint b φ y = 1}
        zero_mem' := torusPoint_zero
        add_mem' := fun {y z} (hy : torusPoint b φ y = 1) (hz : torusPoint b φ z = 1) => by
          show torusPoint b φ (y + z) = 1
          rw [hF.torusPoint_add, hy, hz, one_mul]
        neg_mem' := fun {y} (hy : torusPoint b φ y = 1) => by
          show torusPoint b φ (-y) = 1
          have h1 := hF.torusPoint_add y (-y)
          rwa [add_neg_cancel, torusPoint_zero, hy, one_mul, eq_comm] at h1 }
    have hi : ∀ i, (Pi.single i 1 : ι → ℝ) ∈ K := fun i =>
      hF.torusPoint_coroot (b.e_mem_weightSpace i) (hF.isSl2Triple_simple i)
    have hx : x = ∑ i, k i • (Pi.single i 1 : ι → ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, hk]
    show x ∈ K
    rw [hx]
    exact K.sum_mem fun i _ => K.zsmul_mem (hi i) _

end IsCompactFrame

end LieStrata
