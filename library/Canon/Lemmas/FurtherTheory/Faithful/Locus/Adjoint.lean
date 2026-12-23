/-
The adjoint representation of SU(n) and infinitesimal centralisers of irreducible families.
-/
import Canon.Geometry.Manifold.FlatConnection.Toeplitz
import Canon.Lemmas.FurtherTheory.Faithful.Locus.SmoothLog
import Canon.Lemmas.Goldman.Symplectic.RelatorDifferential
import Canon.Lemmas.QuantumRep.SUnCentraliser
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The adjoint representation of `SU(n)`

The group acts on its Lie algebra by conjugation and preserves the form `-tr(XY)`.  A family in
`SU(n)` is irreducible exactly when it fixes no vector of the Lie algebra but zero, which is an
open condition.

## Main definitions and results

* `FurtherTheory.Faithful.suAd`: the adjoint representation.
* `FurtherTheory.Faithful.suForm`: the invariant form.
* `FurtherTheory.Faithful.exists_eq_smul_one`: Schur's lemma.
* `FurtherTheory.Faithful.isIrreducible_iff`: irreducibility by the fixed vectors.
* `FurtherTheory.Faithful.eventually_isIrreducible`: irreducibility is an open condition.
-/

open Filter Topology Matrix FlatConnection
open scoped ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {n : ℕ}

/-- A matrix of `SU(n)` times its adjoint. -/
theorem su_mul_star (A : specialUnitaryGroup (Fin n) ℂ) : A.1 * star A.1 = 1 :=
  congrArg Subtype.val (mul_inv_cancel A)

/-- The adjoint of a matrix of `SU(n)` times the matrix. -/
theorem su_star_mul (A : specialUnitaryGroup (Fin n) ℂ) : star A.1 * A.1 = 1 :=
  congrArg Subtype.val (inv_mul_cancel A)

/-- Conjugation by a matrix of `SU(n)` preserves its Lie algebra. -/
theorem conj_mem_suAlgebra (A : specialUnitaryGroup (Fin n) ℂ) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ suAlgebra n) : A.1 * X * star A.1 ∈ suAlgebra n := by
  refine ⟨?_, ?_⟩
  · rw [StarMul.star_mul, StarMul.star_mul, star_star, hX.1, neg_mul, mul_neg, mul_assoc]
  · rw [trace_mul_comm, ← mul_assoc, su_star_mul, one_mul, hX.2]

variable (n) in
/-- The adjoint representation of `SU(n)` on its Lie algebra. -/
def suAd : Representation ℝ (specialUnitaryGroup (Fin n) ℂ) (suAlgebra n) where
  toFun A :=
    { toFun := fun X => ⟨A.1 * X.1 * star A.1, conj_mem_suAlgebra A X.2⟩
      map_add' := fun X Y => Subtype.ext (by simp [mul_add, add_mul])
      map_smul' := fun c X => Subtype.ext (by simp) }
  map_one' := LinearMap.ext fun X => Subtype.ext (by simp)
  map_mul' A B := LinearMap.ext fun X => Subtype.ext (by
    simp [mul_assoc])

/-- The adjoint representation as a conjugation of matrices. -/
theorem coe_suAd (A : specialUnitaryGroup (Fin n) ℂ) (X : suAlgebra n) :
    (suAd n A X : Matrix (Fin n) (Fin n) ℂ) = A.1 * X.1 * star A.1 := rfl

variable (n) in
/-- The form `-tr(XY)` on the Lie algebra of `SU(n)`. -/
def suForm : LinearMap.BilinForm ℝ (suAlgebra n) :=
  LinearMap.mk₂ ℝ (fun X Y => -(Matrix.trace (X.1 * Y.1)).re)
    (fun X X' Y => by simp [add_mul]; ring) (fun c X Y => by simp)
    (fun X Y Y' => by simp [mul_add]; ring) (fun c X Y => by simp)

/-- The form `-tr(XY)`. -/
theorem suForm_apply (X Y : suAlgebra n) : suForm n X Y = -(Matrix.trace (X.1 * Y.1)).re := rfl

/-- The form is invariant. -/
theorem suForm_suAd (A : specialUnitaryGroup (Fin n) ℂ) (X Y : suAlgebra n) :
    suForm n (suAd n A X) (suAd n A Y) = suForm n X Y := by
  rw [suForm_apply, suForm_apply, coe_suAd, coe_suAd]
  have h : A.1 * X.1 * star A.1 * (A.1 * Y.1 * star A.1) = A.1 * (X.1 * Y.1) * star A.1 := by
    calc _ = A.1 * X.1 * (star A.1 * A.1) * Y.1 * star A.1 := by simp only [mul_assoc]
      _ = _ := by rw [su_star_mul, mul_one]; simp only [mul_assoc]
  rw [h, trace_mul_comm, ← mul_assoc, su_star_mul, one_mul]

/-- The form is symmetric. -/
theorem suForm_comm (X Y : suAlgebra n) : suForm n X Y = suForm n Y X := by
  rw [suForm_apply, suForm_apply, trace_mul_comm]

open scoped ComplexOrder in
/-- The form is definite. -/
theorem eq_zero_of_suForm_self {X : suAlgebra n} (h : suForm n X X = 0) : X = 0 := by
  refine Subtype.ext ?_
  have h1 : Matrix.trace (X.1ᴴ * X.1) = 0 := by
    have h2 : X.1ᴴ = -X.1 := X.2.1
    have h3 : (Matrix.trace (X.1ᴴ * X.1)).re = 0 := by
      rw [h2, neg_mul, trace_neg, Complex.neg_re]
      exact h
    refine Complex.ext h3 ?_
    have h4 : star (Matrix.trace (X.1ᴴ * X.1)) = Matrix.trace (X.1ᴴ * X.1) := by
      rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    have h5 := congrArg Complex.im h4
    simp only [Complex.star_def, Complex.conj_im] at h5
    simp only [Complex.zero_im]
    linarith
  exact trace_conjTranspose_mul_self_eq_zero_iff.1 h1

/-- The form is nondegenerate. -/
theorem suForm_nondegenerate : (suForm n).Nondegenerate :=
  ⟨fun X hX => eq_zero_of_suForm_self (hX X), fun X hX => eq_zero_of_suForm_self (hX X)⟩

/-- **Schur's lemma**: what commutes with an irreducible family in `SU(n)` is a scalar. -/
theorem exists_eq_smul_one {ι : Type*} {a : ι → specialUnitaryGroup (Fin n) ℂ}
    (ha : IsIrreducible a) {Y : Matrix (Fin n) (Fin n) ℂ} (hY : ∀ x, (a x).1 * Y = Y * (a x).1) :
    ∃ μ : ℂ, Y = μ • 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, ha.1⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' Y)
  rcases ha.2 (Module.End.eigenspace (Matrix.toLin' Y) μ) (by
    intro x v hv
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← hY, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]) with h0 | h0
  · exact absurd h0 hμ
  · exact ⟨μ, Matrix.toLin'.injective (LinearMap.ext fun v => by
      have hv : v ∈ Module.End.eigenspace (Matrix.toLin' Y) μ := h0 ▸ Submodule.mem_top
      simpa [Module.End.mem_eigenspace_iff] using hv)⟩

/-- **A family in `SU(n)` is irreducible exactly when it fixes no vector of the Lie algebra but
zero.** -/
theorem isIrreducible_iff {ι : Type*} (hn : 0 < n) (a : ι → specialUnitaryGroup (Fin n) ℂ) :
    IsIrreducible a ↔ ∀ X : suAlgebra n, (∀ x, suAd n (a x) X = X) → X = 0 := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  constructor
  · intro ha X hX
    obtain ⟨μ, hμ⟩ := exists_eq_smul_one ha (Y := X.1) fun x => by
      have h := congrArg (fun Y : suAlgebra n => Y.1 * (a x).1) (hX x)
      simpa [coe_suAd, mul_assoc, su_star_mul] using h
    have ht := X.2.2
    rw [hμ, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, mul_eq_zero] at ht
    exact Subtype.ext (by rw [hμ, ht.resolve_right hn', zero_smul]; rfl)
  · intro h
    refine ⟨hn, QuantumRep.SUn.eq_bot_or_eq_top_of_centraliser hn a fun k hk => ?_⟩
    -- the skew-Hermitian parts of `k` and `ik`, made traceless, are fixed, so `k` is scalar
    have hfix : ∀ Y : Matrix (Fin n) (Fin n) ℂ, star Y = -Y → (∀ x, (a x).1 * Y = Y * (a x).1) →
        ∃ c : ℂ, Y = c • 1 := by
      intro Y hY hc
      set c : ℂ := Y.trace / n with hcdef
      have hcs : star c = -c := by
        rw [hcdef, star_div₀, ← trace_conjTranspose, ← star_eq_conjTranspose, hY, trace_neg]
        simp [neg_div]
      refine ⟨c, ?_⟩
      have hmem : Y - c • 1 ∈ suAlgebra n := ⟨by
        rw [star_sub, star_smul, star_one, hY, hcs, neg_smul, sub_neg_eq_add, neg_sub]
        abel, by
        rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, hcdef,
          div_mul_cancel₀ _ hn', sub_self]⟩
      have h0 := h ⟨_, hmem⟩ fun x => Subtype.ext (by
        rw [coe_suAd]
        show (a x).1 * (Y - c • 1) * star (a x).1 = Y - c • 1
        rw [mul_sub, hc x, sub_mul, mul_assoc, su_mul_star, mul_one, mul_smul_comm, mul_one,
          smul_mul_assoc, su_mul_star])
      exact sub_eq_zero.1 (congrArg Subtype.val h0)
    have hk' : ∀ x, (a x).1 * k.1 = k.1 * (a x).1 := fun x =>
      (congrArg Subtype.val (hk x)).symm
    have hks : ∀ x, (a x).1 * star k.1 = star k.1 * (a x).1 := fun x => by
      have h1 : k⁻¹ * a x = a x * k⁻¹ := by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hk x,
        mul_assoc, mul_inv_cancel, mul_one]
      exact (congrArg Subtype.val h1).symm
    obtain ⟨c₁, h₁⟩ := hfix (k.1 - star k.1) (by rw [star_sub, star_star, neg_sub])
      fun x => by rw [mul_sub, sub_mul, hk', hks]
    obtain ⟨c₂, h₂⟩ := hfix (Complex.I • (k.1 + star k.1))
      (by rw [star_smul, star_add, star_star, Complex.star_def, Complex.conj_I, neg_smul,
        add_comm])
      fun x => by rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hk', hks]
    have hsc : k.1 = ((c₁ - Complex.I * c₂) / 2) • 1 := by
      have h3 : k.1 + star k.1 = (-Complex.I * c₂) • 1 := by
        rw [mul_smul, ← h₂, smul_smul]
        simp
      have h4 : (2 : ℂ) • k.1 = (c₁ - Complex.I * c₂) • 1 := by
        rw [sub_eq_add_neg, add_smul, ← neg_mul, ← h₁, ← h3, two_smul]
        abel
      rw [div_eq_inv_mul, mul_smul, ← h4, smul_smul]
      norm_num
    refine Subgroup.mem_center_iff.2 fun b => Subtype.ext ?_
    simp only [Submonoid.coe_mul, hsc, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]

/-- Irreducibility is an open condition. -/
theorem eventually_isIrreducible {ι : Type*} {a : ι → specialUnitaryGroup (Fin n) ℂ}
    (ha : IsIrreducible a) : ∀ᶠ b in 𝓝 a, IsIrreducible b := by
  have h : ∀ᶠ b in 𝓝 a, ∀ X ∈ Metric.sphere (0 : suAlgebra n) 1, ∃ x, suAd n (b x) X ≠ X := by
    refine (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun X hX => ?_
    obtain ⟨x, hx⟩ : ∃ x, suAd n (a x) X ≠ X := by
      by_contra! h
      simp [(isIrreducible_iff ha.1 a).1 ha X h] at hX
    have h1 : Continuous fun p : (ι → specialUnitaryGroup (Fin n) ℂ) × suAlgebra n => (p.1 x).1 :=
      continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst)
    have h2 : Continuous fun p : (ι → specialUnitaryGroup (Fin n) ℂ) × suAlgebra n => p.2.1 :=
      continuous_subtype_val.comp continuous_snd
    filter_upwards [(isOpen_ne_fun ((h1.mul h2).mul h1.star) h2).mem_nhds
      (fun h => hx (Subtype.ext h) : (a, X) ∈ {p : (ι → specialUnitaryGroup (Fin n) ℂ) ×
        suAlgebra n | (p.1 x).1 * p.2.1 * star (p.1 x).1 ≠ p.2.1})] with p hp
    exact ⟨x, fun h => hp (congrArg Subtype.val h)⟩
  filter_upwards [h] with b hb
  refine (isIrreducible_iff ha.1 b).2 fun X hX => by_contra fun h0 => ?_
  obtain ⟨x, hx⟩ := hb ((‖X‖⁻¹ : ℝ) • X) (by simp [norm_smul, h0])
  exact hx (by rw [map_smul, hX])

end FurtherTheory.Faithful
