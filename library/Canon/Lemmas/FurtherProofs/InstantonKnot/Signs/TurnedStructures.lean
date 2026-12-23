/-
Signs over a cylinder while the complex structure turns.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingGiven
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Complex structures which turn

The signs over a cylinder are in normal form with respect to a complex structure.  A complex
structure `J'` near `J` is `U J U⁻¹` for `U = (1 - J' J) / 2`, and `U` is near one.  The path from
one to `U` turns `J` to `J'`, and it carries the complex linear operators and their signs along.

## Main definitions

* `FurtherProofs.InstantonKnot.IsTermModel`: operators over a line with terms of order zero.
* `FurtherProofs.InstantonKnot.IsLineModel`: the same with a group and with cuts of the line.
* `FurtherProofs.InstantonKnot.IsStructure`: a complex structure of the operators.
* `FurtherProofs.InstantonKnot.IsLabelling`: the limits of the complex linear operators.

## Main result

* `FurtherProofs.InstantonKnot.IsLineModel.exists_isNormalLine`: **signs in normal form** for
  another complex structure nearby.
-/

open scoped BoundedContinuousFunction Topology
open Set Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

section Turn

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {P P' : R}

/-- The isomorphisms which turn the complex structure `P` to the complex structure `P'` nearby. -/
private def turn (P P' : R) (z : ℝ) : R := 1 - (z / 2) • (1 + P' * P)

private theorem turn_zero : turn P P' 0 = 1 := by simp [turn]

private theorem continuous_turn : Continuous (turn P P') := by
  unfold turn
  fun_prop

private theorem mul_turn (h : P * P = -1) (h' : P' * P' = -1) :
    P' * turn P P' 1 = turn P P' 1 * P := by
  simp only [turn, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one,
    one_mul]
  rw [← mul_assoc P' P', h', mul_assoc P' P P, h]
  simp only [neg_mul, one_mul, mul_neg, mul_one]
  module

variable [CompleteSpace R] (hP : ‖1 + P' * P‖ < 2)

include hP

private theorem isUnit_turn (z : Icc (0 : ℝ) 1) : IsUnit (turn P P' z) := by
  refine isUnit_one_sub_of_norm_lt_one ?_
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg z.2.1 zero_le_two)]
  have h1 : (z / 2 : ℝ) * ‖1 + P' * P‖ ≤ 1 / 2 * ‖1 + P' * P‖ :=
    mul_le_mul_of_nonneg_right (by linarith [z.2.2]) (norm_nonneg _)
  linarith

private theorem continuous_inv_turn :
    Continuous fun z : Icc (0 : ℝ) 1 => ((isUnit_turn hP z).unit⁻¹ : Rˣ).val := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  have h1 := (NormedRing.inverse_continuousAt (isUnit_turn hP z).unit).comp
    ((continuous_turn (P := P) (P' := P')).comp continuous_subtype_val).continuousAt (x := z)
  exact h1.congr (.of_forall fun z => Ring.inverse_unit (isUnit_turn hP z).unit)

end Turn

variable {R E F : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedAlgebra ℝ R] in
private theorem continuous_const_path : Continuous fun β : R => (.const ℝ β : ℝ →ᵇ R) :=
  (Isometry.of_dist_eq fun β γ => by
    rw [dist_eq_norm, dist_eq_norm]
    exact BoundedContinuousFunction.norm_const_eq (β - γ)).continuous

/-- The operators `L b` have terms `b` which act by `φ b` on the values `V`. -/
structure IsTermModel (V : E →L[ℝ] F) (φ : (ℝ →ᵇ R) → F →L[ℝ] F)
    (L : (ℝ →ᵇ R) → E →L[ℝ] F) : Prop where
  map_one : φ 1 = .id ℝ F
  map_mul (b b' : ℝ →ᵇ R) : φ (b * b') = φ b ∘L φ b'
  map_add (b b' : ℝ →ᵇ R) : φ (b + b') = φ b + φ b'
  map_smul (c : ℝ) (b : ℝ →ᵇ R) : φ (c • b) = c • φ b
  continuous : Continuous φ
  line_add (b b' : ℝ →ᵇ R) : L (b + b') = L b + φ b' ∘L V

/-- The complex structure `J` of the unknowns belongs to the term `P`, and its commutator with the
operators is the term `Q`. -/
structure IsStructure (V : E →L[ℝ] F) (φ : (ℝ →ᵇ R) → F →L[ℝ] F) (L : (ℝ →ᵇ R) → E →L[ℝ] F)
    (P Q : R) (J : E →L[ℝ] E) : Prop where
  mul_self : P * P = -1
  comp_self : J * J = -1
  value (x : E) : V (J x) = φ (.const ℝ P) (V x)
  line (x : E) : L 0 (J x) = φ (.const ℝ P) (L 0 x) + φ (.const ℝ Q) (V x)

variable {V : E →L[ℝ] F} {φ : (ℝ →ᵇ R) → F →L[ℝ] F} {L : (ℝ →ᵇ R) → E →L[ℝ] F}
  {P Q P' Q' : R} {J J' : E →L[ℝ] E}

section Carried

variable (h : IsTermModel V φ L) (s : IsStructure V φ L P Q J) (s' : IsStructure V φ L P' Q' J')

include h

private theorem line_apply (b : ℝ →ᵇ R) (x : E) : L b x = L 0 x + φ b (V x) := by
  conv_lhs => rw [← zero_add b, h.line_add]
  rfl

private theorem turn_apply (z : ℝ) (y : F) :
    φ (.const ℝ (turn P P' z)) y = y - (z / 2) • (y + φ (.const ℝ P') (φ (.const ℝ P) y)) := by
  have h1 : (.const ℝ (turn P P' z) : ℝ →ᵇ R) =
      1 + (-(z / 2)) • (1 + .const ℝ P' * .const ℝ P) := by
    ext t
    simp [turn, sub_eq_add_neg, add_comm]
  rw [h1, h.map_add, h.map_smul, h.map_add, h.map_mul, h.map_one]
  simp [sub_eq_add_neg, add_comm]

include s s'

/-- **The operators are carried along.** -/
private theorem line_turn (z : ℝ) {b b' : ℝ →ᵇ R} (hb : b' * .const ℝ (turn P P' z) =
    .const ℝ (turn P P' z) * b + .const ℝ ((z / 2) • (P' * Q + Q' * P))) (x : E) :
    L b' (turn J J' z x) = φ (.const ℝ (turn P P' z)) (L b x) := by
  have h1 : turn J J' z x = x - (z / 2) • (x + J' (J x)) := rfl
  have h2 : V (turn J J' z x) = φ (.const ℝ (turn P P' z)) (V x) := by
    rw [turn_apply h, h1, map_sub, map_smul, map_add, s'.value, s.value]
  have h3 : φ b' (φ (.const ℝ (turn P P' z)) (V x)) = φ (.const ℝ (turn P P' z)) (φ b (V x)) +
      (z / 2) • (φ (.const ℝ P') (φ (.const ℝ Q) (V x)) +
        φ (.const ℝ Q') (φ (.const ℝ P) (V x))) := by
    have h3 : (.const ℝ ((z / 2) • (P' * Q + Q' * P)) : ℝ →ᵇ R) =
        (z / 2) • (.const ℝ P' * .const ℝ Q + .const ℝ Q' * .const ℝ P) := rfl
    have h4 := congrArg (fun b => φ b (V x)) hb
    simp only [h3, h.map_add, h.map_mul, h.map_smul] at h4
    exact h4
  rw [line_apply h, h2, h3, line_apply h b, map_add, h1, map_sub, map_smul, map_add,
    s'.line, s.line, s.value, turn_apply h z (L 0 x), map_add]
  module

end Carried

section Terms

variable [CompleteSpace R] (hP : ‖1 + P' * P‖ < 2) (z : Icc (0 : ℝ) 1)

/-- The terms are carried along. -/
private def turnTerm (Q Q' : R) : R ≃ R where
  toFun β := (turn P P' z * β + (z / 2 : ℝ) • (P' * Q + Q' * P)) * ↑(isUnit_turn hP z).unit⁻¹
  invFun β := ↑(isUnit_turn hP z).unit⁻¹ * (β * turn P P' z - (z / 2 : ℝ) • (P' * Q + Q' * P))
  left_inv β := by
    dsimp only
    rw [mul_assoc, (isUnit_turn hP z).val_inv_mul, mul_one, add_sub_cancel_right, ← mul_assoc,
      (isUnit_turn hP z).val_inv_mul, one_mul]
  right_inv β := by
    dsimp only
    rw [← mul_assoc, (isUnit_turn hP z).mul_val_inv, one_mul, sub_add_cancel, mul_assoc,
      (isUnit_turn hP z).mul_val_inv, mul_one]

private theorem turnTerm_mul (β : R) : turnTerm hP z Q Q' β * turn P P' z =
    turn P P' z * β + (z / 2 : ℝ) • (P' * Q + Q' * P) := by
  change (turn P P' z * β + (z / 2 : ℝ) • (P' * Q + Q' * P)) * ↑(isUnit_turn hP z).unit⁻¹ *
    turn P P' z = _
  rw [mul_assoc, (isUnit_turn hP z).val_inv_mul, mul_one]

private theorem turnTerm_zero (β : R) : turnTerm hP ⟨0, by simp⟩ Q Q' β = β := by
  have h1 := turnTerm_mul (Q := Q) (Q' := Q') hP ⟨0, by simp⟩ β
  simpa [turn_zero] using h1

private theorem continuous_turnTerm (β : R) : Continuous fun z => turnTerm hP z Q Q' β :=
  (((continuous_turn.comp continuous_subtype_val).mul continuous_const).add
    ((continuous_subtype_val.div_const 2).smul continuous_const)).mul (continuous_inv_turn hP)

private theorem continuous_symm_turnTerm : Continuous (turnTerm hP z Q Q').symm :=
  continuous_const.mul ((continuous_id.mul continuous_const).sub continuous_const)

/-- The path of terms which is carried to the path `b`. -/
private theorem exists_turnTerm_eq (b : ℝ →ᵇ R) :
    ∃ b₀ : ℝ →ᵇ R, ∀ t, b₀ t = (turnTerm hP z Q Q').symm (b t) :=
  ⟨.const ℝ ↑(isUnit_turn hP z).unit⁻¹ * (b * .const ℝ (turn P P' z) -
    .const ℝ ((z / 2 : ℝ) • (P' * Q + Q' * P))), fun _ => rfl⟩

/-- The isomorphisms of the values. -/
private def turnValue (h : IsTermModel V φ L) : F ≃L[ℝ] F :=
  .equivOfInverse (φ (.const ℝ (turn P P' z))) (φ (.const ℝ ↑(isUnit_turn hP z).unit⁻¹))
    (fun y => by
      have h1 := h.map_mul (.const ℝ ↑(isUnit_turn hP z).unit⁻¹) (.const ℝ (turn P P' z))
      have h2 : (.const ℝ (↑(isUnit_turn hP z).unit⁻¹ : R) * .const ℝ (turn P P' z) : ℝ →ᵇ R) = 1 :=
        BoundedContinuousFunction.ext fun _ => (isUnit_turn hP z).val_inv_mul
      rw [h2, h.map_one] at h1
      exact (congrArg (· y) h1).symm)
    (fun y => by
      have h1 := h.map_mul (.const ℝ (turn P P' z)) (.const ℝ ↑(isUnit_turn hP z).unit⁻¹)
      have h2 : (.const ℝ (turn P P' z) * .const ℝ (↑(isUnit_turn hP z).unit⁻¹ : R) : ℝ →ᵇ R) = 1 :=
        BoundedContinuousFunction.ext fun _ => (isUnit_turn hP z).mul_val_inv
      rw [h2, h.map_one] at h1
      exact (congrArg (· y) h1).symm)

private theorem turnValue_one (h : IsTermModel V φ L) (hs : P * P = -1) (hs' : P' * P' = -1)
    (y : F) : turnValue hP ⟨1, by simp⟩ h (φ (.const ℝ P) y) =
      φ (.const ℝ P') (turnValue hP ⟨1, by simp⟩ h y) := by
  have h1 := congrArg (fun a => φ (.const ℝ a) y) (mul_turn hs hs')
  have h2 := congrArg (· y) (h.map_mul (.const ℝ P') (.const ℝ (turn P P' 1)))
  have h3 := congrArg (· y) (h.map_mul (.const ℝ (turn P P' 1)) (.const ℝ P))
  exact h3.symm.trans (h1.symm.trans h2)

end Terms

variable {ι : Type*} {l : Filter ι} {Y : ι → ι → Pieces E F (E × E) (F × F)} {Γ : Type*} [Group Γ]
  {a : Γ →* E ≃L[ℝ] E} {b : Γ →* F ≃L[ℝ] F} {c : Γ → R → R} {ε : ℝ} {𝒟 : R → R → Set (E →L[ℝ] F)}

/-- A group acts on the operators `L b` and on their terms, and it respects the cuts of the line.
The operators in `𝒟 β γ` have the limits `β` and `γ`. -/
structure IsLineModel (l : Filter ι) (Y : ι → ι → Pieces E F (E × E) (F × F))
    (a : Γ →* E ≃L[ℝ] E) (b : Γ →* F ≃L[ℝ] F) (c : Γ → R → R) (V : E →L[ℝ] F)
    (φ : (ℝ →ᵇ R) → F →L[ℝ] F) (L : (ℝ →ᵇ R) → E →L[ℝ] F) (ε : ℝ)
    (𝒟 : R → R → Set (E →L[ℝ] F)) : Prop extends IsTermModel V φ L where
  mem_iff {β γ : R} {T : E →L[ℝ] F} : T ∈ 𝒟 β γ ↔ ∃ p : ℝ →ᵇ R,
    Tendsto (fun t => p (ε * t)) atBot (𝓝 β) ∧ Tendsto (fun t => p (ε * t)) atTop (𝓝 γ) ∧ T = L p
  injective : Function.Injective fun β => L (.const ℝ β)
  line_conj (g : Γ) (β : R) (x : E) : L (.const ℝ (c g β)) (a g x) = b g (L (.const ℝ β) x)
  conj_mem (g : Γ) {β γ : R} {T : E →L[ℝ] F} : T ∈ 𝒟 β γ → (b g).toContinuousLinearMap ∘L T ∘L
    (a g).symm.toContinuousLinearMap ∈ 𝒟 (c g β) (c g γ)
  isCarried (g : Γ) : ∀ᶠ i in l, ∀ᶠ j in l, (Y i j).IsCarried (Y i j) (a g) (b g)
    ((a g).prodCongr (a g)) ((b g).prodCongr (b g))
  isBoundedBy : ∃ c, ∀ᶠ i in l, ∀ᶠ j in l, (Y i j).IsBoundedBy c
  isGlueing {β γ δ : R} : (L (.const ℝ β)).IsInvertible → (L (.const ℝ γ)).IsInvertible →
    (L (.const ℝ δ)).IsInvertible → ∀ᶠ i in l, IsGlueing l (Y i) (𝒟 β δ) (𝒟 β γ) (𝒟 γ δ)
  exists_isMoving {β γ : Icc (0 : ℝ) 1 → R} : Continuous β → Continuous γ →
    (∀ z, IsOperatorClass (𝒟 (β z) (γ z))) → ∃ D, IsMoving D fun z => 𝒟 (β z) (γ z)

variable {𝓒 𝓣 𝓣' : Type*} [MulAction Γ 𝓒] [MulAction Γ 𝓣] [MulAction Γ 𝓣'] {m : 𝓒 ⊕ 𝓣 → R}
  {m' : 𝓒 ⊕ 𝓣' → R}

/-- The terms `m` of the limits.  The limits in `𝓣` are those of all complex linear operators. -/
structure IsLabelling (a : Γ →* E ≃L[ℝ] E) (b : Γ →* F ≃L[ℝ] F) (c : Γ → R → R) (V : E →L[ℝ] F)
    (φ : (ℝ →ᵇ R) → F →L[ℝ] F) (L : (ℝ →ᵇ R) → E →L[ℝ] F) (𝒟 : R → R → Set (E →L[ℝ] F)) (P Q : R)
    (J : E →L[ℝ] E) (m : 𝓒 ⊕ 𝓣 → R) : Prop extends IsStructure V φ L P Q J where
  comm (g : Γ) (x : E) : a g (J x) = J (a g x)
  comm' (g : Γ) (y : F) : b g (φ (.const ℝ P) y) = φ (.const ℝ P) (b g y)
  smul (g : Γ) (s : 𝓒 ⊕ 𝓣) : m (g • s) = c g (m s)
  isInvertible (s : 𝓒 ⊕ 𝓣) : (L (.const ℝ (m s))).IsInvertible
  injective : Function.Injective fun t => m (.inr t)
  line_comp (t : 𝓣) : L (.const ℝ (m (.inr t))) ∘L J =
    φ (.const ℝ P) ∘L L (.const ℝ (m (.inr t)))
  exists_eq {β : R} : (L (.const ℝ β)).IsInvertible →
    L (.const ℝ β) ∘L J = φ (.const ℝ P) ∘L L (.const ℝ β) → ∃ t, m (.inr t) = β
  isAlmostComplex {t t' : 𝓣} {T : E →L[ℝ] F} : T ∈ 𝒟 (m (.inr t)) (m (.inr t')) →
    IsAlmostComplex J (φ (.const ℝ P)) T

variable [CompleteSpace E]

/-- The isomorphisms of the unknowns. -/
private def turnEquiv (hJ : ‖1 + J' * J‖ < 2) (z : Icc (0 : ℝ) 1) : E ≃L[ℝ] E :=
  .ofUnit (isUnit_turn hJ z).unit

private theorem turnEquiv_one (hJ : ‖1 + J' * J‖ < 2) (hs : J * J = -1) (hs' : J' * J' = -1)
    (x : E) : turnEquiv hJ ⟨1, by simp⟩ (J x) = J' (turnEquiv hJ ⟨1, by simp⟩ x) :=
  (congrArg (· x) (mul_turn hs hs')).symm

variable [CompleteSpace R] (hP : ‖1 + P' * P‖ < 2) (hJ : ‖1 + J' * J‖ < 2) (z : Icc (0 : ℝ) 1)
  (h : IsLineModel l Y a b c V φ L ε 𝒟)

section Group

variable (s : IsStructure V φ L P Q J) (s' : IsStructure V φ L P' Q' J')

include h s s'

private theorem line_turnTerm (β : R) (x : E) :
    L (.const ℝ (turnTerm hP z Q Q' β)) (turnEquiv hJ z x) =
      turnValue hP z h.toIsTermModel (L (.const ℝ β) x) :=
  line_turn h.toIsTermModel s s' z
    (congrArg (BoundedContinuousFunction.const ℝ) (turnTerm_mul hP z β)) x

private theorem mem_turn {β γ : R} {T : E →L[ℝ] F}
    (hT : T ∈ 𝒟 (turnTerm hP z Q Q' β) (turnTerm hP z Q Q' γ)) :
    (turnValue hP z h.toIsTermModel).symm.toContinuousLinearMap ∘L T ∘L
      (turnEquiv hJ z).toContinuousLinearMap ∈ 𝒟 β γ := by
  obtain ⟨p, h0, h1, rfl⟩ := h.mem_iff.1 hT
  obtain ⟨q, hq⟩ := exists_turnTerm_eq (Q := Q) (Q' := Q') hP z p
  have h2 (β : R) := (continuous_symm_turnTerm (Q := Q) (Q' := Q') hP z).tendsto
    (turnTerm hP z Q Q' β)
  simp only [Equiv.symm_apply_apply] at h2
  refine h.mem_iff.2 ⟨q, ?_, ?_, ?_⟩
  · simp only [hq]
    exact (h2 β).comp h0
  · simp only [hq]
    exact (h2 γ).comp h1
  · refine ContinuousLinearMap.ext fun x => (turnValue hP z h.toIsTermModel).injective ?_
    refine ((turnValue hP z h.toIsTermModel).apply_symm_apply _).trans ?_
    refine line_turn h.toIsTermModel s s' z (BoundedContinuousFunction.ext fun t => ?_) x
    have h3 := turnTerm_mul (Q := Q) (Q' := Q') hP z (q t)
    rwa [hq, Equiv.apply_symm_apply, ← hq] at h3

include hJ

private theorem isInvertible_turnTerm {β : R} :
    (L (.const ℝ (turnTerm hP z Q Q' β))).IsInvertible ↔ (L (.const ℝ β)).IsInvertible := by
  have h1 : L (.const ℝ (turnTerm hP z Q Q' β)) ∘L (turnEquiv hJ z).toContinuousLinearMap =
      (turnValue hP z h.toIsTermModel).toContinuousLinearMap ∘L L (.const ℝ β) :=
    ContinuousLinearMap.ext fun x => line_turnTerm hP hJ z h s s' β x
  rw [← ContinuousLinearMap.isInvertible_comp_equiv (e := turnEquiv hJ z), h1,
    ContinuousLinearMap.isInvertible_equiv_comp]

/-- Complex linear operators are carried to complex linear ones. -/
private theorem line_comp_of_turnTerm {β : R}
    (hβ : L (.const ℝ (turnTerm hP ⟨1, by simp⟩ Q Q' β)) ∘L J' =
      φ (.const ℝ P') ∘L L (.const ℝ (turnTerm hP ⟨1, by simp⟩ Q Q' β))) :
    L (.const ℝ β) ∘L J = φ (.const ℝ P) ∘L L (.const ℝ β) := by
  refine ContinuousLinearMap.ext fun x =>
    (turnValue hP ⟨1, by simp⟩ h.toIsTermModel).injective ?_
  have h1 (x : E) := line_turnTerm hP hJ ⟨1, by simp⟩ h s s' β x
  have h2 := congrArg (· (turnEquiv hJ ⟨1, by simp⟩ x)) hβ
  dsimp only [ContinuousLinearMap.comp_apply] at h2 ⊢
  rw [← h1, turnEquiv_one hJ s.comp_self s'.comp_self, h2, h1,
    turnValue_one hP h.toIsTermModel s.mul_self s'.mul_self]

end Group

section Signs

variable (hm : IsLabelling a b c V φ L 𝒟 P Q J m) (hm' : IsLabelling a b c V φ L 𝒟 P' Q' J' m')

include hJ h hm hm'

private theorem turnTerm_conj (g : Γ) (β : R) :
    turnTerm hP z Q Q' (c g β) = c g (turnTerm hP z Q Q' β) := by
  refine h.injective (ContinuousLinearMap.ext fun x => ?_)
  obtain ⟨y, rfl⟩ := (turnEquiv hJ z).surjective x
  obtain ⟨x, rfl⟩ := (a g).surjective y
  have h1 : turnEquiv hJ z (a g x) = a g (turnEquiv hJ z x) := by
    change a g x - (z / 2 : ℝ) • (a g x + J' (J (a g x))) = a g (x - (z / 2 : ℝ) • (x + J' (J x)))
    rw [map_sub, map_smul, map_add, hm'.comm, hm.comm]
  have h2 (y : F) : φ (.const ℝ (turn P P' z)) (b g y) = b g (φ (.const ℝ (turn P P' z)) y) := by
    rw [turn_apply h.toIsTermModel, turn_apply h.toIsTermModel, map_sub, map_smul, map_add,
      hm'.comm', hm.comm']
  have h3 (β : R) := line_turnTerm hP hJ z h hm.toIsStructure hm'.toIsStructure β
  dsimp only
  rw [h3, h.line_conj, h1, h.line_conj, h3]
  exact h2 _

/-- The terms of the limits while the complex structure turns. -/
private def turnLimits (Q Q' : R) (m : 𝓒 ⊕ 𝓣 → R) : 𝓒 ⊕ 𝓣 → R :=
  Sum.elim (fun B => m (.inl B)) fun t => turnTerm hP z Q Q' (m (.inr t))

variable [CompleteSpace F] [l.NeBot]

/-- The signs are continued while the complex structure turns. -/
private theorem exists_isNormalLine_turn {σ : 𝓒 ⊕ 𝓣 → 𝓒 ⊕ 𝓣 → BorderFunction E F}
    (hσ : IsNormalLine l Y (fun s t => 𝒟 (m s) (m t)) a b (range .inr)
      (fun _ _ => complexSigns J (φ (.const ℝ P))) σ) :
    ∃ ς : 𝓒 ⊕ 𝓣 → 𝓒 ⊕ 𝓣 → BorderFunction E F,
      IsNormalLine l Y (fun s t => 𝒟 (turnLimits hP z Q Q' m s) (turnLimits hP z Q Q' m t)) a b
        (range .inr) (fun _ _ => (complexSigns J (φ (.const ℝ P))).carried (turnEquiv hJ z)
          (turnValue hP z h.toIsTermModel)) ς ∧
      ∀ B B' : 𝓒, IsMultiple 1 (𝒟 (m (.inl B)) (m (.inl B'))) (σ (.inl B) (.inl B'))
        (ς (.inl B) (.inl B')) := by
  have : SimplyConnectedSpace (Icc (0 : ℝ) 1) :=
    haveI := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    inferInstance
  have : LocallyPathConnectedSpace (Icc (0 : ℝ) 1) := (convex_Icc 0 1).locallyPathConnectedSpace
  have h0 (s : 𝓒 ⊕ 𝓣) : turnLimits hP ⟨0, by simp⟩ Q Q' m s = m s := by
    rcases s with B | t
    exacts [rfl, turnTerm_zero hP _]
  have hi (z) (s : 𝓒 ⊕ 𝓣) : (L (.const ℝ (turnLimits hP z Q Q' m s))).IsInvertible := by
    rcases s with B | t
    exacts [hm.isInvertible _, (isInvertible_turnTerm hP hJ z h hm.toIsStructure
      hm'.toIsStructure).2 (hm.isInvertible _)]
  have hg (z) (g : Γ) (s : 𝓒 ⊕ 𝓣) :
      turnLimits hP z Q Q' m (g • s) = c g (turnLimits hP z Q Q' m s) := by
    rcases s with B | t
    · exact hm.smul g (.inl B)
    · exact (congrArg (turnTerm hP z Q Q') (hm.smul g (.inr t))).trans
        (turnTerm_conj hP hJ z h hm hm' g _)
  have hc (s : 𝓒 ⊕ 𝓣) : Continuous fun z => turnLimits hP z Q Q' m s := by
    rcases s with B | t
    exacts [continuous_const, continuous_turnTerm hP _]
  have h1 (z) (r s t : 𝓒 ⊕ 𝓣) := h.isGlueing (hi z r) (hi z s) (hi z t)
  have h2 (s t : 𝓒 ⊕ 𝓣) := h.exists_isMoving (hc s) (hc t) fun z =>
    (h1 z s s t).exists.choose_spec.whole
  have h3 : IsNormalLine l Y (fun s t => 𝒟 (turnLimits hP ⟨0, by simp⟩ Q Q' m s)
      (turnLimits hP ⟨0, by simp⟩ Q Q' m t)) a b (range .inr) (fun _ _ =>
        (complexSigns J (φ (.const ℝ P))).carried (turnEquiv hJ ⟨0, by simp⟩)
          (turnValue hP ⟨0, by simp⟩ h.toIsTermModel)) σ := by
    have e1 : turnEquiv hJ ⟨0, by simp⟩ = .refl ℝ E := ContinuousLinearEquiv.ext <| funext fun x =>
      congrArg (fun T : E →L[ℝ] E => T x) (turn_zero (P := J) (P' := J'))
    have e2 : turnValue hP ⟨0, by simp⟩ h.toIsTermModel = .refl ℝ F :=
      ContinuousLinearEquiv.ext <| funext fun y =>
        (congrArg (fun a => φ (.const ℝ a) y) (turn_zero (P := P) (P' := P'))).trans
          (congrArg (· y) h.map_one)
    simp only [h0, e1, e2]
    exact { hσ with eq_given := fun hs ht p q S hS i => hσ.eq_given hs ht S hS i }
  have h4 (z : Icc (0 : ℝ) 1) : IsLineAction l Y (fun s t => 𝒟 (turnLimits hP z Q Q' m s)
      (turnLimits hP z Q Q' m t)) a b := by
    refine ⟨h.isCarried, fun g s t T hT => ?_⟩
    simp only [hg]
    exact h.conj_mem g hT
  obtain ⟨ς, hς, h5⟩ := h3.exists_isNormalLine_moving (z₀ := ⟨0, by simp⟩)
    (𝒟 := fun z s t => 𝒟 (turnLimits hP z Q Q' m s) (turnLimits hP z Q Q' m t))
    (τ := fun z _ _ => (complexSigns J (φ (.const ℝ P))).carried (turnEquiv hJ z)
      (turnValue hP z h.toIsTermModel)) h4 h1 h.isBoundedBy h2 (by
        rintro _ ⟨t, rfl⟩ _ ⟨t', rfl⟩
        obtain ⟨D, hD⟩ := h2 (.inr t) (.inr t')
        have h5 := (h.isGlueing (hm.isInvertible (.inr t)) (hm.isInvertible (.inr t))
          (hm.isInvertible (.inr t'))).exists.choose_spec.whole
        exact ⟨D, ((hσ.orients _ _).of_isMultiple (hσ.eq_given ⟨t, rfl⟩ ⟨t', rfl⟩)
          (one_mul 1)).orientsMoving_carried h5 hD (continuous_turn.comp continuous_subtype_val)
            (h.continuous.comp (continuous_const_path.comp (continuous_inv_turn hP)))
              fun z T hT => mem_turn hP hJ z h hm.toIsStructure hm'.toIsStructure hT⟩) (by
        rintro z (B | t) hs (B' | t') ht
        · rfl
        · exact absurd ⟨t', rfl⟩ ht
        · exact absurd ⟨t, rfl⟩ hs
        · exact absurd ⟨t, rfl⟩ hs) z
  exact ⟨ς, hς, fun B B' => h5 (.inl B) (by simp) (.inl B') (by simp)⟩

include hP in
/-- Signs in normal form for another complex structure nearby. -/
private theorem exists_isNormalLine_near (e : ∀ B, m' (.inl B) = m (.inl B))
    {σ : 𝓒 ⊕ 𝓣 → 𝓒 ⊕ 𝓣 → BorderFunction E F}
    (hσ : IsNormalLine l Y (fun s t => 𝒟 (m s) (m t)) a b (range .inr)
      (fun _ _ => complexSigns J (φ (.const ℝ P))) σ) :
    ∃ σ' : 𝓒 ⊕ 𝓣' → 𝓒 ⊕ 𝓣' → BorderFunction E F,
      IsNormalLine l Y (fun s t => 𝒟 (m' s) (m' t)) a b (range .inr)
        (fun _ _ => complexSigns J' (φ (.const ℝ P'))) σ' ∧
      ∀ B B' : 𝓒, IsMultiple 1 (𝒟 (m (.inl B)) (m (.inl B'))) (σ (.inl B) (.inl B'))
        (σ' (.inl B) (.inl B')) := by
  have s := hm.toIsStructure
  have s' := hm'.toIsStructure
  obtain ⟨ς, hς, h1⟩ := exists_isNormalLine_turn hP hJ ⟨1, by simp⟩ h hm hm' hσ
  have h2 (t' : 𝓣') : ∃ t, turnTerm hP ⟨1, by simp⟩ Q Q' (m (.inr t)) = m' (.inr t') := by
    obtain ⟨β, hβ⟩ := (turnTerm hP ⟨1, by simp⟩ Q Q').surjective (m' (.inr t'))
    have h2 := hm'.isInvertible (.inr t')
    have h3 := hm'.line_comp t'
    rw [← hβ] at h2 h3
    obtain ⟨t, rfl⟩ := hm.exists_eq ((isInvertible_turnTerm hP hJ _ h s s').1 h2)
      (line_comp_of_turnTerm hP hJ h s s' h3)
    exact ⟨t, hβ⟩
  choose k hk using h2
  have h3 (s : 𝓒 ⊕ 𝓣') : turnLimits hP ⟨1, by simp⟩ Q Q' m (Sum.map id k s) = m' s := by
    rcases s with B | t'
    exacts [(e B).symm, hk t']
  have h4 (g : Γ) (s : 𝓒 ⊕ 𝓣') : Sum.map id k (g • s) = g • Sum.map id k s := by
    rcases s with B | t'
    · rfl
    · refine congrArg Sum.inr (hm.injective ((turnTerm hP ⟨1, by simp⟩ Q Q').injective ?_))
      have h4 := turnTerm_conj hP hJ ⟨1, by simp⟩ h hm hm' g (m (.inr (k t')))
      rw [hk] at h4
      exact (hk _).trans ((hm'.smul g (.inr t')).trans (h4.symm.trans
        (congrArg (turnTerm hP ⟨1, by simp⟩ Q Q') (hm.smul g (.inr (k t'))).symm)))
  have h5 := hς.comap (m := Sum.map id k) (C' := range .inr) h4 (by
    rintro _ ⟨t, rfl⟩
    exact ⟨k t, rfl⟩)
  simp only [h3] at h5
  refine ⟨_, { h5 with eq_given := ?_ }, h1⟩
  rintro _ _ ⟨t, rfl⟩ ⟨t', rfl⟩ p q S hS i
  have h6 : IsMultiple 1 (𝒟 (m' (.inr t)) (m' (.inr t'))) ((complexSigns J (φ (.const ℝ P))).carried
      (turnEquiv hJ ⟨1, by simp⟩) (turnValue hP ⟨1, by simp⟩ h.toIsTermModel))
        (complexSigns J' (φ (.const ℝ P'))) := by
    have h6 : (turnEquiv hJ ⟨1, by simp⟩).toContinuousLinearMap ∘L J ∘L
        (turnEquiv hJ ⟨1, by simp⟩).symm.toContinuousLinearMap = J' :=
      ContinuousLinearMap.ext fun x => (turnEquiv_one hJ s.comp_self s'.comp_self _).trans
        (congrArg J' ((turnEquiv hJ ⟨1, by simp⟩).apply_symm_apply x))
    have h7 : (turnValue hP ⟨1, by simp⟩ h.toIsTermModel).toContinuousLinearMap ∘L
        φ (.const ℝ P) ∘L (turnValue hP ⟨1, by simp⟩ h.toIsTermModel).symm.toContinuousLinearMap =
          φ (.const ℝ P') :=
      ContinuousLinearMap.ext fun y =>
        (turnValue_one hP h.toIsTermModel s.mul_self s'.mul_self _).trans (congrArg
          (φ (.const ℝ P')) ((turnValue hP ⟨1, by simp⟩ h.toIsTermModel).apply_symm_apply y))
    have h8 : φ (.const ℝ P) ∘L φ (.const ℝ P) = -.id ℝ F := by
      have h8 : (.const ℝ P * .const ℝ P : ℝ →ᵇ R) = (-1 : ℝ) • 1 :=
        BoundedContinuousFunction.ext fun _ => s.mul_self.trans (neg_one_smul ℝ 1).symm
      rw [← h.map_mul, h8, h.map_smul, h.map_one, neg_one_smul]
    have h9 := complexSigns_carried (turnEquiv hJ ⟨1, by simp⟩)
      (turnValue hP ⟨1, by simp⟩ h.toIsTermModel) (𝒟 := 𝒟 (m' (.inr t)) (m' (.inr t')))
        s.comp_self h8 fun T hT => hm.isAlmostComplex (t := k t) (t' := k t')
          (mem_turn hP hJ ⟨1, by simp⟩ h s s' (by rwa [hk, hk]))
    rwa [h6, h7] at h9
  rw [h6 S hS i, one_mul, h5.eq_given ⟨t, rfl⟩ ⟨t', rfl⟩ S hS i]

end Signs

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
private theorem eventually_norm_lt {X : Type*} [TopologicalSpace X] {P : X → R} (hP : Continuous P)
    {x : X} (h : P x * P x = -1) :
    ∀ᶠ y in 𝓝 x, ‖1 + P y * P x‖ < 2 ∧ ‖1 + P x * P y‖ < 2 := by
  have h1 : ‖1 + P x * P x‖ < 2 := by simp [h]
  have h2 : Continuous fun y => ‖1 + P y * P x‖ := by fun_prop
  have h3 : Continuous fun y => ‖1 + P x * P y‖ := by fun_prop
  exact (h2.continuousAt.eventually_lt continuousAt_const h1).and
    (h3.continuousAt.eventually_lt continuousAt_const h1)

include h in
/-- **Signs in normal form** are carried along if the complex structure moves.  The signs for the
limits in `𝓒` stay the same. -/
theorem IsLineModel.exists_isNormalLine [CompleteSpace F] [l.NeBot] {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {P Q : X → R} {J : X → E →L[ℝ] E} {𝓣 : X → Type*}
    [∀ x, MulAction Γ (𝓣 x)] {m : ∀ x, 𝓒 ⊕ 𝓣 x → R}
    (hm : ∀ x, IsLabelling a b c V φ L 𝒟 (P x) (Q x) (J x) (m x)) (hP : Continuous P)
    (hJ : Continuous J) (e : ∀ x y B, m y (.inl B) = m x (.inl B)) {x : X}
    {σ : 𝓒 ⊕ 𝓣 x → 𝓒 ⊕ 𝓣 x → BorderFunction E F}
    (hσ : IsNormalLine l Y (fun s t => 𝒟 (m x s) (m x t)) a b (range .inr)
      (fun _ _ => complexSigns (J x) (φ (.const ℝ (P x)))) σ) (y : X) :
    ∃ σ' : 𝓒 ⊕ 𝓣 y → 𝓒 ⊕ 𝓣 y → BorderFunction E F,
      IsNormalLine l Y (fun s t => 𝒟 (m y s) (m y t)) a b (range .inr)
        (fun _ _ => complexSigns (J y) (φ (.const ℝ (P y)))) σ' ∧
      ∀ B B' : 𝓒, IsMultiple 1 (𝒟 (m x (.inl B)) (m x (.inl B'))) (σ (.inl B) (.inl B'))
        (σ' (.inl B) (.inl B')) := by
  revert σ
  refine PreconnectedSpace.induction₂' (fun x y => ∀ {σ}, IsNormalLine l Y
    (fun s t => 𝒟 (m x s) (m x t)) a b (range .inr)
      (fun _ _ => complexSigns (J x) (φ (.const ℝ (P x)))) σ →
    ∃ σ' : 𝓒 ⊕ 𝓣 y → 𝓒 ⊕ 𝓣 y → BorderFunction E F,
      IsNormalLine l Y (fun s t => 𝒟 (m y s) (m y t)) a b (range .inr)
        (fun _ _ => complexSigns (J y) (φ (.const ℝ (P y)))) σ' ∧
      ∀ B B' : 𝓒, IsMultiple 1 (𝒟 (m x (.inl B)) (m x (.inl B'))) (σ (.inl B) (.inl B'))
        (σ' (.inl B) (.inl B'))) (fun x => ?_) ?_ x y
  · filter_upwards [eventually_norm_lt hP (hm x).mul_self,
      eventually_norm_lt hJ (hm x).comp_self] with y h1 h2
    exact ⟨exists_isNormalLine_near h1.1 h2.1 h (hm x) (hm y) (e x y),
      exists_isNormalLine_near h1.2 h2.2 h (hm y) (hm x) (e y x)⟩
  · refine ⟨fun x y z h1 h2 σ hσ => ?_⟩
    obtain ⟨σ', hσ', h3⟩ := h1 hσ
    obtain ⟨σ'', hσ'', h4⟩ := h2 hσ'
    refine ⟨σ'', hσ'', fun B B' p q S hS i => ?_⟩
    rw [h4 B B' S (by rwa [e x y, e x y]) i, h3 B B' S hS i, one_mul]

end FurtherProofs.InstantonKnot
