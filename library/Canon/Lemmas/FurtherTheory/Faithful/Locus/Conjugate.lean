import Canon.Lemmas.FurtherTheory.Faithful.Locus.Basic
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Pairing

/-!
# Conjugate representations

Two irreducible representations give one point of the moduli space exactly when they are conjugate.
Conjugation by a fixed element takes smooth curves to smooth curves and preserves the pairing of
Atiyah and Bott of their velocities.

## Main definitions and results

* `FurtherTheory.Faithful.conjugate`: the conjugate of an irreducible representation.
* `FurtherTheory.Faithful.toModuli_eq_iff`: the fibres of the projection to the moduli space.
* `FurtherTheory.Faithful.conjugateCocycle`: the conjugate of a cocycle.
* `FurtherTheory.Faithful.atiyahBottPairing_conjugate`: conjugation preserves the pairing.
-/

open FlatConnection QuantumRep.SUn Matrix
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- A conjugate of an irreducible tuple of matrices is irreducible. -/
theorem isIrreducible_conj_smul {X : Type*} {ρ : X → specialUnitaryGroup (Fin n) ℂ}
    (h : IsIrreducible ρ) (k : ConjAct (specialUnitaryGroup (Fin n) ℂ)) :
    IsIrreducible (k • ρ) := by
  set a : Matrix (Fin n) (Fin n) ℂ := (ConjAct.ofConjAct k).1 with ha
  set b : Matrix (Fin n) (Fin n) ℂ := (ConjAct.ofConjAct k)⁻¹.1 with hb
  have hab : a * b = 1 := congrArg Subtype.val (mul_inv_cancel (ConjAct.ofConjAct k))
  have hba : b * a = 1 := congrArg Subtype.val (inv_mul_cancel (ConjAct.ofConjAct k))
  have hx : ∀ x, ((k • ρ) x).1 = a * (ρ x).1 * b := fun x => rfl
  refine ⟨h.1, fun W hW => ?_⟩
  rcases h.2 (W.map (Matrix.toLin' b)) (by
    rintro x v ⟨w, hw, rfl⟩
    refine ⟨((k • ρ) x).1 *ᵥ w, hW x w hw, ?_⟩
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    rw [hx, mul_assoc, ← mul_assoc b, hba, one_mul]) with h0 | h0
  · refine Or.inl (eq_bot_iff.2 fun w hw => ?_)
    have h1 : b *ᵥ w ∈ W.map (Matrix.toLin' b) := ⟨w, hw, Matrix.toLin'_apply b w⟩
    rw [h0, Submodule.mem_bot] at h1
    rw [Submodule.mem_bot, ← Matrix.one_mulVec w, ← hab, ← Matrix.mulVec_mulVec, h1,
      Matrix.mulVec_zero]
  · refine Or.inr (eq_top_iff.2 fun w _ => ?_)
    have h1 : b *ᵥ w ∈ W.map (Matrix.toLin' b) := h0 ▸ Submodule.mem_top
    obtain ⟨v, hv, hvw⟩ := h1
    have e : v = w := by
      have := congrArg (a *ᵥ ·) (Matrix.toLin'_apply b v ▸ hvw)
      simpa [Matrix.mulVec_mulVec, hab] using this
    exact e ▸ hv

/-- The conjugate of an irreducible representation. -/
def conjugate (k : specialUnitaryGroup (Fin n) ℂ) (ρ : IrreducibleRep g n d) :
    IrreducibleRep g n d :=
  ⟨ConjAct.toConjAct k • ρ.1, isIrreducible_conj_smul ρ.2 _⟩

/-- The values of a conjugate representation. -/
theorem holonomy_conjugate (k : specialUnitaryGroup (Fin n) ℂ) (ρ : IrreducibleRep g n d)
    (w : FreeGroup (Fin g × Fin 2)) :
    (conjugate k ρ).holonomy w = k.1 * ρ.holonomy w * star k.1 := by
  have h : FreeGroup.lift (fun x => (conjugate k ρ).1.1 (some x)) =
      (MulAut.conj k).toMonoidHom.comp (FreeGroup.lift fun x => ρ.1.1 (some x)) :=
    FreeGroup.ext_hom _ _ fun x => by simp; rfl
  exact congrArg Subtype.val (DFunLike.congr_fun h w)

/-- A conjugate representation gives the same point of the moduli space. -/
theorem toModuli_conjugate (k : specialUnitaryGroup (Fin n) ℂ) (ρ : IrreducibleRep g n d) :
    (conjugate k ρ).toModuli = ρ.toModuli :=
  Subtype.ext (Quotient.sound' ⟨ConjAct.toConjAct k, rfl⟩)

/-- Two irreducible representations give one point of the moduli space exactly when they are
conjugate. -/
theorem toModuli_eq_iff {ρ ρ' : IrreducibleRep g n d} :
    ρ.toModuli = ρ'.toModuli ↔ ∃ k, conjugate k ρ = ρ' := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := Quotient.exact' (congrArg Subtype.val h.symm)
    exact ⟨ConjAct.ofConjAct k, Subtype.ext hk⟩
  · rintro ⟨k, rfl⟩
    exact (toModuli_conjugate k ρ).symm

/-- A representation is determined by its values at the generators. -/
theorem irreducibleRep_ext {ρ ρ' : IrreducibleRep g n d}
    (h : ∀ x, ρ.holonomy (FreeGroup.of x) = ρ'.holonomy (FreeGroup.of x)) : ρ = ρ' := by
  refine Subtype.ext (Subtype.ext (funext fun x => ?_))
  cases x with
  | none => rw [ρ.1.2.2, ρ'.1.2.2]
  | some x => exact Subtype.ext (by simpa [IrreducibleRep.holonomy] using h x)

/-- A conjugate of a smooth family is smooth. -/
theorem IsSmoothFamilyAt.conjugate {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {F : M → IrreducibleRep g n d} {p : M} (hF : IsSmoothFamilyAt I F p)
    (k : specialUnitaryGroup (Fin n) ℂ) :
    IsSmoothFamilyAt I (fun q => Faithful.conjugate k (F q)) p := fun x i j => by
  simp only [holonomy_conjugate, Matrix.mul_apply]
  exact ContMDiffAt.sum fun l _ =>
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt.comp p
      ((ContMDiffAt.sum fun m _ => (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt.comp p
        (contMDiffAt_const.prodMk_space (hF x m l))).prodMk_space contMDiffAt_const)

/-- The adjoint of a special unitary matrix is its inverse. -/
theorem star_mul_self_special (k : specialUnitaryGroup (Fin n) ℂ) : star k.1 * k.1 = 1 :=
  congrArg Subtype.val (inv_mul_cancel k)

/-- The conjugate of a cocycle, at the conjugate representation. -/
def conjugateCocycle (k : specialUnitaryGroup (Fin n) ℂ) {ρ : IrreducibleRep g n d}
    (c : ρ.tangentCocycles) : (conjugate k ρ).tangentCocycles :=
  ⟨fun w => k.1 * c.1 w * star k.1, fun w => ⟨by
      rw [StarMul.star_mul, StarMul.star_mul, star_star, (c.2.1 w).1]
      simp [mul_assoc], by
      rw [trace_mul_cycle, star_mul_self_special, one_mul, (c.2.1 w).2]⟩, fun v w => by
      dsimp only
      rw [c.2.2.1, holonomy_conjugate, mul_add, add_mul]
      congr 1
      simp only [StarMul.star_mul, star_star, mul_assoc]
      rw [← mul_assoc (star k.1) k.1, ← mul_assoc (star k.1) k.1, star_mul_self_special, one_mul,
        one_mul], by
      dsimp only
      rw [c.2.2.2, mul_zero, zero_mul]⟩

/-- The pairing of Atiyah and Bott is invariant under conjugation. -/
theorem atiyahBottPairing_conjugate (k : specialUnitaryGroup (Fin n) ℂ) {ρ : IrreducibleRep g n d}
    (c c' : ρ.tangentCocycles) :
    atiyahBottPairing (conjugateCocycle k c) (conjugateCocycle k c') = atiyahBottPairing c c' := by
  have h : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      Matrix.trace (k.1 * X * star k.1 * (k.1 * Y * star k.1)) =
        Matrix.trace (X * Y) := fun X Y => by
    rw [show k.1 * X * star k.1 * (k.1 * Y * star k.1) = k.1 * (X * Y) * star k.1 by
      simp only [mul_assoc]
      rw [← mul_assoc (star k.1) k.1, star_mul_self_special, one_mul], trace_mul_cycle,
      star_mul_self_special, one_mul]
  simp only [atiyahBottPairing, conjugateCocycle, trace_sub, h]

/-- A conjugate of a smooth curve is smooth. -/
theorem isSmoothRepCurve_conjugate {γ : ℝ → IrreducibleRep g n d} (hγ : IsSmoothRepCurve γ)
    (k : specialUnitaryGroup (Fin n) ℂ) : IsSmoothRepCurve fun t => conjugate k (γ t) :=
  isSmoothRepCurve_iff.2 fun t => (isSmoothRepCurve_iff.1 hγ t).conjugate k

/-- The velocity of a conjugate curve. -/
theorem velocity_conjugate {γ : ℝ → IrreducibleRep g n d} (hγ : IsSmoothRepCurve γ)
    (k : specialUnitaryGroup (Fin n) ℂ) (w : FreeGroup (Fin g × Fin 2)) :
    velocity (fun t => conjugate k (γ t)) w = k.1 * velocity γ w * star k.1 := by
  have hd := fun i j => ((hγ.contDiff_holonomy w i j).differentiable (by simp) 0).hasDerivAt
  have h : (Matrix.of fun i j => deriv (fun t => (conjugate k (γ t)).holonomy w i j) 0) =
      k.1 * (Matrix.of fun i j => deriv (fun t => (γ t).holonomy w i j) 0) * star k.1 := by
    refine Matrix.ext fun i j => ?_
    simp only [holonomy_conjugate, Matrix.mul_apply, Matrix.of_apply]
    exact (HasDerivAt.fun_sum fun l _ =>
      (HasDerivAt.fun_sum fun m _ => (hd m l).const_mul _).mul_const _).deriv
  rw [velocity, h, holonomy_conjugate, velocity]
  simp only [StarMul.star_mul, star_star, mul_assoc]
  rw [← mul_assoc (star k.1) k.1, star_mul_self_special, one_mul]

end FurtherTheory.Faithful
