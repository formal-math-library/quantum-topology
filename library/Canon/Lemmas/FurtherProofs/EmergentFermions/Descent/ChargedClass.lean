import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.Charge
import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.Class
import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.DoubleGenerator
import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.GaugeSum

/-!
# Fermion layers that differ by a coboundary over the supergroup

Two cocycles of a supergroup whose fermion layers and phases differ by coboundaries of cochains on
the supergroup itself may have different classes.  The classes agree modulo those of the point if
fermion parity passes the cochains.

## Main definitions

* `FurtherProofs.EmergentFermions.KeepsClass`: changes of the fermion layer that keep the class
  modulo the point.

## Main statements

* `FurtherProofs.EmergentFermions.mk_cls_eq_of_gauge`: the classes agree modulo the point.
-/

open HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

/-- The sign of a bit. -/
noncomputable def bitSign : ZMod 2 →+ Additive ℂˣ :=
  .mk' (fun z => .ofMul ((-1) ^ z.val)) fun z w => by
    rw [neg_one_pow_val, neg_one_pow_val, neg_one_pow_val, ← ofMul_mul, ← root_add]
    congr 2
    revert z w
    unfold lift
    decide

variable {S : FiniteSupergroup.{0}} {γ : S.carrier → S.carrier → ZMod 2}
  {q q' : S.carrier → S.carrier → ZMod 2}

/-- A cochain of degree three on a group as a function of the vertices of a simplex. -/
def onVertices {G : Type*} [Group G] (f : G → G → G → Additive ℂˣ) (p q r s : G) : ℂˣ :=
  (f (p * q⁻¹) (q * r⁻¹) (r * s⁻¹)).toMul

/-- A cochain of degree two as a change of the fermion layer. -/
noncomputable def charge (q : S.carrier → S.carrier → ZMod 2) :
    Supersimplex S.carrier → Supersimplex S.carrier :=
  Supersimplex.gauge (fun a b c => q (a * b⁻¹) (b * c⁻¹)) 0

/-- A change of the fermion layer keeps the class modulo the point, up to the coboundary of a
cochain that fermion parity passes. -/
def KeepsClass (γ : S.carrier → S.carrier → ZMod 2) (q : S.carrier → S.carrier → ZMod 2) : Prop :=
  ∀ y : GroupCocycle S γ, ∃ (z : GroupCocycle S γ) (f : S.carrier → S.carrier → S.carrier →
    Additive ℂˣ) (κ : S.carrier → Additive ℂˣ), IsCentralTriple (superInvolution S) f κ ∧
      charge q y.val = rephase (onVertices f) z.val ∧
      (QuotientAddGroup.mk z.cls : SupercohomologyModPoint S) = QuotientAddGroup.mk y.cls

/-- The change by a sum. -/
theorem charge_add (q q' : S.carrier → S.carrier → ZMod 2) (x : Supersimplex S.carrier) :
    charge (q + q') x = rephase (onVertices fun g h k => bitSign (q g h * q' (g * h) k +
      q h k * q' g (h * k) + (q g (h * k) + q h k) * pairCoboundary q' g h k))
      (charge q (charge q' x)) := by
  refine (gauge_add (fun a b c => q (a * b⁻¹) (b * c⁻¹))
    (fun a b c => q' (a * b⁻¹) (b * c⁻¹)) x).trans ?_
  refine congrArg (rephase · _) ?_
  funext a b c d
  simp only [onVertices, mul_assoc, inv_mul_cancel_left, pairCoboundary, coboundaryTwo,
    CharTwo.sub_eq_add]
  rfl

/-- Sums of changes that keep the class. -/
theorem KeepsClass.add (hq : ∀ g, q S.parity g = q g S.parity)
    (hq' : IsCharge (superInvolution S) q') (h : KeepsClass γ q) (h' : KeepsClass γ q') :
    KeepsClass γ (q + q') := fun y => by
  obtain ⟨z', f', κ', h1', h2', h3'⟩ := h' y
  obtain ⟨z, f, κ, h1, h2, h3⟩ := h z'
  refine ⟨z, _, _, ((isCentralTriple_sum (c := superInvolution S) hq hq').map bitSign).add
    (h1'.add h1), ?_, h3.trans h3'⟩
  rw [charge_add, h2', charge, gauge_rephase]
  change rephase _ (rephase _ (charge q z'.val)) = _
  rw [h2, rephase_rephase, rephase_rephase, mul_assoc]
  rfl

/-- A change of the fermion layer by a cochain of the quotient keeps the class. -/
theorem keepsClass_of_basic
    (hq : ∀ e e' g h, q ((superInvolution S).shift e g) ((superInvolution S).shift e' h) = q g h)
    (hq' : ∀ g, q 1 g = 0 ∧ q g 1 = 0) : KeepsClass γ q := fun y => by
  have hk (p r t : ZMod 2) (g a b d : S.carrier) : q (move S p g a * (move S r g b)⁻¹)
      (move S r g b * (move S t g d)⁻¹) = q (a * b⁻¹) (b * d⁻¹) := by
    simp only [move_eq, IsDatum.shift_mul_inv_shift, hq]
  have hk' (a b : S.carrier) : q (a * a⁻¹) (a * b⁻¹) = 0 ∧ q (a * b⁻¹) (b * b⁻¹) = 0 := by
    simp only [mul_inv_cancel, hq', and_self]
  let z : GroupCocycle S γ :=
    { val := charge q y.val
      parity_eq := y.parity_eq
      pullback_shift := (y.isInvariant.gauge hk).pullback_act
      isNormalised := y.isNormalised.gauge hk' }
  refine ⟨z, 0, 0, fun g h => ?_, ?_, congrArg _ (y.isInvariant.cls_gauge hk)⟩
  · simp
  · exact (rephase_one _).symm

section Bits

variable {b : S.carrier → ZMod 2} (hb : ∀ e g, b ((superInvolution S).shift e g) = b g + e)
  (hb' : b 1 = 0) (hγ : γ = fun g h => b (g * h⁻¹))

include hb hb' hγ

/-- A coboundary over the supergroup as a change of the fermion layer. -/
theorem keepsClass_bitTwist (p : S.carrier → ZMod 2) : KeepsClass γ (bitTwist p) := fun y => by
  refine ⟨y, _, _, (isCentralTriple_bitTwist hb hb' p).map bitSign, ?_, rfl⟩
  let k (a b d : S.carrier) : ZMod 2 := bitTwist p (a * b⁻¹) (b * d⁻¹)
  have hk : coboundaryTwo k = 0 := by
    funext a b d e
    have h := pairCoboundary_bitTwist p (a * b⁻¹) (b * d⁻¹) (d * e⁻¹)
    simp only [pairCoboundary, CharTwo.sub_eq_add, mul_assoc, inv_mul_cancel_left] at h
    exact h
  obtain ⟨h1, h2⟩ := gauge_of_closed hk y.val
  refine Supersimplex.ext rfl rfl h1 ?_
  funext a₀ a₁ a₂ a₃ a₄
  have ht : twist y.val.parity a₀ a₁ a₂ = bitTwist b (a₀ * a₁⁻¹) (a₁ * a₂⁻¹) := by
    rw [y.parity_eq, hγ]
    simp only [twist, bitTwist, mul_assoc, inv_mul_cancel_left]
    ring
  have h3 := congrArg bitSign (tripleCoboundary_bitTwist b p (a₀ * a₁⁻¹) (a₁ * a₂⁻¹) (a₂ * a₃⁻¹)
    (a₃ * a₄⁻¹))
  rw [← ht] at h3
  refine (h2 _ _ _ _ _).trans (congrArg (y.val.phase a₀ a₁ a₂ a₃ a₄ * ·) ?_)
  refine Additive.ofMul.injective (h3.symm.trans ?_)
  simp only [tripleCoboundary, map_add, map_sub, onVertices, mul_assoc, inv_mul_cancel_left]
  rfl

/-- Twice the class of the point as a change of the fermion layer. -/
theorem keepsClass_doublePair : KeepsClass γ (doublePair b) := fun y => by
  obtain ⟨f, κ, hf, h⟩ := exists_double_generator hb hb'
  let Φ := NaturalCocycle.generator.add NaturalCocycle.generator
  have hΦ : (Φ.val γ).parity = y.val.parity := (Φ.parity_eq γ).trans y.parity_eq.symm
  have hi := Φ.isInvariant y.parity_move
  let z : GroupCocycle S γ :=
    { val := stack y.val (Φ.val γ) hΦ
      parity_eq := y.parity_eq
      pullback_shift := (y.isInvariant.stack hi hΦ).pullback_act
      isNormalised := y.isNormalised.stack
        (.stack (.ofTwist y.parity_self) (.ofTwist y.parity_self) rfl) hΦ }
  refine ⟨z, _, _, hf.map negAddMonoidHom, ?_, ?_⟩
  · subst hγ
    have h1 : z.val = rephase (onVertices f) (charge (doublePair b) y.val) := by
      refine (stack_congr h y.parity_eq.symm).trans ((stack_rephase _ _ _ _).trans
        (congrArg (rephase _) ((stack_gauge_zeroWith _ _ y.parity_eq.symm).trans ?_)))
      refine congrArg (Supersimplex.gauge · 0 y.val)
        (funext fun p => funext fun q => funext fun r => ?_)
      simp only [doublePair, twist, bitTwist, mul_assoc, inv_mul_cancel_left]
      ring
    have h2 : (onVertices fun g h k => negAddMonoidHom (f g h k)) * onVertices f = 1 :=
      funext fun p => funext fun q => funext fun r => funext fun s => inv_mul_cancel _
    rw [h1, rephase_rephase, h2, rephase_one]
  · refine (congrArg _ (y.isInvariant.cls_stack hi hΦ)).trans ?_
    rw [QuotientAddGroup.mk_add, Φ.mk_cls_eq_zero y.parity_move, add_zero]
    rfl

end Bits

/-- **Two cocycles that differ by cochains on the supergroup which fermion parity passes have the
same class modulo the point.** -/
theorem mk_cls_eq_of_gauge {x y : GroupCocycle S γ} {q : S.carrier → S.carrier → ZMod 2}
    (hq : ∀ g, q S.parity g = q g S.parity)
    {f : S.carrier → S.carrier → S.carrier → Additive ℂˣ} {κ : S.carrier → Additive ℂˣ}
    (hf : IsCentralTriple (superInvolution S) f κ)
    (h : x.val = rephase (fun a b c d => (f (a * b⁻¹) (b * c⁻¹) (c * d⁻¹)).toMul)
      (Supersimplex.gauge (fun a b c => q (a * b⁻¹) (b * c⁻¹)) 0 y.val)) :
    (QuotientAddGroup.mk x.cls : SupercohomologyModPoint S) = QuotientAddGroup.mk y.cls := by
  let b (g : S.carrier) : ZMod 2 := γ g 1
  have hb : ∀ e g, b ((superInvolution S).shift e g) = b g + e := fun e g => by
    have h := x.parity_move e 0 1 g 1
    simpa [move_eq] using h
  have hb' : b 1 = 0 := x.parity_self 1
  have hγ : γ = fun a a' => b (a * a'⁻¹) := by
    funext a a'
    have h := x.parity_move 0 0 a'⁻¹ a a'
    simpa [move_eq] using h.symm
  have hd (g h' k : S.carrier) : pairCoboundary q g h' k =
      x.val.fermion (g * h' * k) (h' * k) k 1 - y.val.fermion (g * h' * k) (h' * k) k 1 := by
    rw [h]
    change _ = _ + coboundaryTwo _ _ _ _ _ - _
    rw [add_sub_cancel_left]
    simp [pairCoboundary, coboundaryTwo, mul_assoc, CharTwo.sub_eq_add]
  have hs (z : GroupCocycle S γ) (e₁ e₂ e₃ e₄ g h k l) :=
    z.isInvariant.fermion e₁ e₂ e₃ e₄ 1 g h k l
  simp only [move_eq, mul_one] at hs
  have hq' : IsCharge (superInvolution S) q := by
    refine ⟨hq, fun g k => ?_, fun g k => ?_, fun g k => ?_⟩
    · have h1 (z : GroupCocycle S γ) := hs z 1 0 0 0 (g * k) (g * k) k 1
      simp only [CentralInvolution.shift_one, CentralInvolution.shift_zero] at h1
      rw [hd, mul_assoc, h1, h1, (x.isNormalised.fermion _ _ _).1, (y.isNormalised.fermion _ _ _).1,
        sub_zero]
    · have h1 (z : GroupCocycle S γ) := hs z 1 1 0 0 (g * k) k k 1
      simp only [CentralInvolution.shift_one, CentralInvolution.shift_zero] at h1
      rw [hd, CentralInvolution.comm, mul_assoc, h1, h1, (x.isNormalised.fermion _ _ _).2.1,
        (y.isNormalised.fermion _ _ _).2.1, sub_zero]
    · have h1 (z : GroupCocycle S γ) := hs z 1 1 1 0 (g * k) k 1 1
      simp only [CentralInvolution.shift_one, CentralInvolution.shift_zero, mul_one] at h1
      rw [hd, CentralInvolution.comm, CentralInvolution.comm, h1, h1,
        (x.isNormalised.fermion _ _ _).2.2, (y.isNormalised.fermion _ _ _).2.2, sub_zero]
  have key : KeepsClass γ q := by
    obtain ⟨q₀, p, h0, h0', h1⟩ := hq'.exists_eq hb hb'
    have h2 (g : S.carrier) : q₀ S.parity g = q₀ g S.parity := by
      have h3 := (h0 1 0 1 g).trans ((h0' g).1.trans ((h0' g).2.symm.trans (h0 0 1 g 1).symm))
      simp only [CentralInvolution.shift_one, CentralInvolution.shift_zero, mul_one] at h3
      exact h3
    have h3 := (keepsClass_of_basic (γ := γ) h0 h0').add h2 (isCharge_bitTwist p)
      (keepsClass_bitTwist hb hb' hγ p)
    obtain rfl | rfl := h1
    · exact h3
    · exact h3.add (fun g => congrArg₂ (· + ·) (h2 g)
        ((isCharge_bitTwist (c := superInvolution S) p).comm g)) (isCharge_doublePair hb hb')
        (keepsClass_doublePair hb hb' hγ)
  obtain ⟨z, f', κ', h1, h2, h3⟩ := key y
  refine (mk_cls_eq_of_isCentralTriple (hf.add h1) (h.trans ?_)).trans h3
  refine (congrArg (rephase _) h2).trans ?_
  rw [rephase_rephase]
  rfl

end FurtherProofs.EmergentFermions
