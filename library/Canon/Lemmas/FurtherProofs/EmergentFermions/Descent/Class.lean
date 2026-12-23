/-
Two cocycles of a supergroup whose phases differ by the coboundary of a cochain that fermion parity
passes have the same class modulo the point.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Classes
import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.Gauge
import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.Natural
import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.Square
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Basic

/-!
# Phases that differ by a coboundary over the supergroup

The layers of a cocycle of a supergroup are functions of the cosets of fermion parity. If the phases
of two cocycles differ by the coboundary of a cochain on the supergroup itself, they may have
different classes. The classes agree modulo those of the point if fermion parity passes the cochain.

## Main statements

* `FurtherProofs.EmergentFermions.mk_cls_eq_of_isCentralTriple`: the classes agree modulo the
  point.
-/

open HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

/-- A closed cochain changes the phases of a cocycle alone. -/
theorem gauge_of_closed {ι : Type} {k : ι → ι → ι → ZMod 2} (h : coboundaryTwo k = 0)
    (x : Supersimplex ι) : (Supersimplex.gauge k 0 x).fermion = x.fermion ∧ ∀ a b c d e,
      (Supersimplex.gauge k 0 x).phase a b c d e =
        x.phase a b c d e * (-1) ^ ((twist x.parity a b c + k a b c) * k c d e).val := by
  refine ⟨?_, fun a b c d e => ?_⟩
  · funext a b c d
    simp [Supersimplex.gauge, change, h]
  · rw [neg_one_pow_val]
    simp [Supersimplex.gauge, change, gaugeSign, cross, h]

/-- A cocycle with phases alone changes the phases of a stack alone. -/
theorem stack_of_phases {ι : Type} {x y : Supersimplex ι} (h : y.parity = x.parity)
    (hm : y.majorana = 0) (hf : y.fermion = 0) : (stack x y h).majorana = x.majorana ∧
      (stack x y h).fermion = x.fermion ∧ (stack x y h).phase = x.phase * y.phase := by
  refine ⟨?_, ?_, ?_⟩
  · funext a b c
    simp [stack, hm]
  · funext a b c d
    simp [stack, hm, hf, cupOne]
  · funext a b c d e
    simp [stack, hm, hf, cupOne, stackRoot, stackExponent, stackSign, cross, lift, root]

variable {S : FiniteSupergroup.{0}} {γ : S.carrier → S.carrier → ZMod 2}

/-- Two cocycles whose phases differ by the coboundary of a cochain that fermion parity passes have
the same class modulo the point. -/
theorem mk_cls_eq_of_isCentralTriple {x y : GroupCocycle S γ}
    {f : S.carrier → S.carrier → S.carrier → Additive ℂˣ} {κ : S.carrier → Additive ℂˣ}
    (hf : IsCentralTriple (superInvolution S) f κ)
    (h : x.val = rephase (fun a b c d => (f (a * b⁻¹) (b * c⁻¹) (c * d⁻¹)).toMul) y.val) :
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
  have hph (a b c d e) : Additive.ofMul (x.val.phase a b c d e) =
      Additive.ofMul (y.val.phase a b c d e) +
        tripleCoboundary f (a * b⁻¹) (b * c⁻¹) (c * d⁻¹) (d * e⁻¹) := by
    rw [h]
    simp [rephase, tripleCoboundary, mul_assoc]
  have hd (g h k l) : tripleCoboundary f g h k l =
      Additive.ofMul (x.val.phase (g * h * k * l) (h * k * l) (k * l) l 1) -
        Additive.ofMul (y.val.phase (g * h * k * l) (h * k * l) (k * l) l 1) := by
    rw [hph]
    simp [mul_assoc]
  have hB : HasBasicCoboundary (superInvolution S) f := fun e₁ e₂ e₃ e₄ g h k l => by
    have h1 (z : GroupCocycle S γ) (e₁ e₂ e₃ e₄ g h k l) :=
      z.isInvariant.phase e₁ e₂ e₃ e₄ 0 1 g h k l 1
    simp only [move_eq, mul_one, CentralInvolution.shift_zero] at h1
    simp only [hd, CentralInvolution.shift_mul_shift, h1]
  obtain ⟨F, χ, v, hF, hχ, hχ', hv, hd'⟩ := hf.exists_eq hB
    (fun g h k => by
      rw [hd, one_mul, (x.isNormalised.phase _ _ _ _).1, (y.isNormalised.phase _ _ _ _).1]
      exact sub_self _)
    (fun g h k => by
      rw [hd, one_mul, mul_one, (x.isNormalised.phase _ _ _ _).2.1,
        (y.isNormalised.phase _ _ _ _).2.1]
      exact sub_self _)
    (fun g h k => by
      rw [hd, (x.isNormalised.phase _ _ _ _).2.2.2, (y.isNormalised.phase _ _ _ _).2.2.2]
      exact sub_self _) hb hb'
  obtain ⟨w, F', hw, hw', hF', hd₁⟩ := exists_pair_of_character hb hχ hχ'
  obtain ⟨Φ, hΦ⟩ := exists_naturalCocycle_square hv
  obtain ⟨hm, hf₀, hp⟩ := hΦ b
  rw [← hγ] at hm hf₀ hp
  let k (a b c : S.carrier) : ZMod 2 := w (a * b⁻¹) (b * c⁻¹)
  have hk : coboundaryTwo k = 0 := by
    funext a b c d
    have h1 := hw' (a * b⁻¹) (b * c⁻¹) (c * d⁻¹)
    simp only [mul_assoc, inv_mul_cancel_left] at h1
    exact h1
  have hm' (p q g a b) : move S p g a * (move S q g b)⁻¹ =
      (superInvolution S).shift (p + q) (a * b⁻¹) := by
    rw [move_eq, move_eq, IsDatum.shift_mul_inv_shift]
  have hk' (p q r g a b c) : k (move S p g a) (move S q g b) (move S r g c) = k a b c := by
    simp only [k, hm', hw]
  let G (a b c d : S.carrier) : ℂˣ := (F (a * b⁻¹) (b * c⁻¹) (c * d⁻¹) +
    F' (a * b⁻¹) (b * c⁻¹) (c * d⁻¹)).toMul
  have hG (p q r s g a b c d) :
      G (move S p g a) (move S q g b) (move S r g c) (move S s g d) = G a b c d := by
    simp only [G, hm', hF _ _ _ _ _ _, hF' _ _ _ _ _ _]
  have hpar : (Φ.val γ).parity = (Supersimplex.gauge k 0 y.val).parity :=
    (Φ.parity_eq γ).trans y.parity_eq.symm
  have h1 := (y.isInvariant.gauge hk').stack (Φ.isInvariant x.parity_move) hpar
  have h2 : x.val = rephase G (stack (Supersimplex.gauge k 0 y.val) (Φ.val γ) hpar) := by
    obtain ⟨s₁, s₂, s₃⟩ := stack_of_phases hpar hm hf₀
    obtain ⟨g₁, g₂⟩ := gauge_of_closed hk y.val
    refine Supersimplex.ext (congrArg Supersimplex.parity h :)
      ((congrArg (·.majorana) h :).trans s₁.symm)
      ((congrArg (·.fermion) h :).trans (s₂.trans g₁).symm) ?_
    funext a₀ a₁ a₂ a₃ a₄
    refine Additive.ofMul.injective ?_
    rw [hph, hd', sub_eq_add_neg, ← neg_smul, hd₁]
    change _ = Additive.ofMul (_ * _)
    rw [s₃, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, g₂]
    have ht : twist y.val.parity a₀ a₁ a₂ = bitTwist b (a₀ * a₁⁻¹) (a₁ * a₂⁻¹) := by
      rw [y.parity_eq, hγ]
      simp only [twist, bitTwist, mul_assoc, inv_mul_cancel_left]
      ring
    simp only [ofMul_mul, ofMul_div, hp, ht, k, G, tripleCoboundary, ofMul_toMul, mul_assoc,
      inv_mul_cancel_left]
    abel
  have h3 : x.cls = (h1.rephase hG).cls := by
    unfold GroupCocycle.cls
    congr 1
  rw [h3, h1.cls_rephase hG, (y.isInvariant.gauge hk').cls_stack (Φ.isInvariant x.parity_move) hpar,
    y.isInvariant.cls_gauge hk', QuotientAddGroup.mk_add, Φ.mk_cls_eq_zero x.parity_move, add_zero]
  rfl

end FurtherProofs.EmergentFermions
