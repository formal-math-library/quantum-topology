/-
Perturbations on a twisted space on which the group acts through an automorphism.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Relabel.Forms

/-!
# Perturbations with other labels

If the group acts on a twisted space through an automorphism, then conjugation by a constant unit
quaternion carries the perturbations of the equation of anti-self-duality to each other.

## Main definitions

* `FurtherProofs.PropertyP.Perturbation.relabel P h`: the conjugated perturbation.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace} {σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ)} {w : ℍ[ℝ]} {ε : (Fin 2 → ℤˣ) → ℝ}

/-- Connections come from connections. -/
theorem IsLabelTurn.isConnection_inv (h : IsLabelTurn σ w ε) {ι : Type*}
    {B : ι → X.relabel σ → ℍ[ℝ]} (hB : IsConnection (𝓡 4) pairTwist B) :
    IsConnection (M := X) (𝓡 4) pairTwist (turned w⁻¹ B) :=
  h.isConnection_iff.1 ((turned_turned_inv h.ne_zero B).symm ▸ hB)

/-- The conjugated perturbation. -/
def Perturbation.relabel (P : Perturbation (I := 𝓡 4) X.frame pairTwist) (h : IsLabelTurn σ w ε) :
    Perturbation (I := 𝓡 4) (X.relabel σ).frame pairTwist :=
  have hw := h.ne_zero
  have hw' := inv_ne_zero hw
  have hf : ∀ v : X → ℍ[ℝ], ∃ v' : X → ℍ[ℝ], (fun x => w * v' x * w⁻¹) = v := fun v =>
    ⟨fun x => w⁻¹ * v x * w, funext fun x => by simp [mul_assoc, hw]⟩
  have hs : ∀ A : Fin 4 → X → ℍ[ℝ], formSize (turned w⁻¹ A) = formSize A := formSize_turned hw'
  have hc := fun {A : Fin 4 → X.relabel σ → ℍ[ℝ]} (hA : IsConnection (𝓡 4) pairTwist A) =>
    h.isConnection_inv hA
  have ho : ∀ m, ∀ {A : Fin 4 → X → ℍ[ℝ]}, IsConnection (M := X.relabel σ) (𝓡 4) pairTwist A →
      orderSize X.frame m (turned w⁻¹ A) = orderSize X.frame m A := fun m A hA =>
    orderSize_turned (e := X.frame) hw' X.isLocalFrameOn m fun i => (hA i).1
  have hd : ∀ {b : Fin 3 → X → ℍ[ℝ]} (k : Fin 4), (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ (b i)) →
      formSize (fun i => frameDeriv X.frame k (turned w b i)) =
        formSize (fun i => frameDeriv X.frame k (b i)) := fun k hb =>
    (congrArg formSize (funext fun i => funext fun x =>
      frameDeriv_turned ((hb i).mdifferentiable (by simp) x) k)).trans (formSize_turned hw _)
  @Perturbation.mk _ _ _ _ _ (𝓡 4) X _ _ _ _ _ _ _ _ X.frame _ _ (X.relabel σ).mulAction pairTwist
    (fun A => turned w (P.toFun (turned w⁻¹ A)))
    (fun A a => turned w (P.deriv (turned w⁻¹ A) (turned w⁻¹ a)))
    P.majorant
    P.bound
    P.support
    (fun i hA => (contMDiff_conj_iff hw).2 (P.contMDiff i (hc hA)))
    (fun i x hA => by
      rw [turned, re_mul_comm, inv_mul_cancel_left₀ hw]
      exact P.re_eq_zero i x (hc hA))
    (fun i hA => h.isTwisted_iff.2 (P.isTwisted i (hc hA)))
    (fun {A} i x hx => by rw [turned, P.eq_zero i hx, mul_zero, zero_mul])
    (fun {A v} i x hA hv => by
      obtain ⟨A, rfl⟩ : ∃ A' : Fin 4 → X → ℍ[ℝ], turned w A' = A := ⟨_, turned_turned_inv hw A⟩
      obtain ⟨v, rfl⟩ := hf v
      have h1 := h.mem_gaugeGroup_iff.1 hv
      rw [gaugeTransform_turned hw h1.1, turned_inv_turned hw, turned_inv_turned hw, turned,
        P.gaugeTransform i x (h.isConnection_iff.1 hA) h1, turned]
      simp [mul_assoc, hw])
    (fun {A B f} x hA hB hfc hfG => by
      obtain ⟨A, rfl⟩ : ∃ A' : Fin 4 → X → ℍ[ℝ], turned w A' = A := ⟨_, turned_turned_inv hw A⟩
      obtain ⟨B, rfl⟩ : ∃ B' : Fin 4 → X → ℍ[ℝ], turned w B' = B := ⟨_, turned_turned_inv hw B⟩
      obtain ⟨f, rfl⟩ := hf f
      have h1 := (contMDiff_conj_iff hw).1 hfc
      have h2 := P.formSize_mul_sub_le x (h.isConnection_iff.1 hA) (h.isConnection_iff.1 hB) h1
        (h.isTwisted_iff.1 hfG)
      rw [← formSize_turned hw, ← formSize_turned hw fun i y => _ + A i y * f y - _] at h2
      convert h2 using 3 with i
      · funext y
        simp [turned, turned_inv_turned hw, mul_sub, sub_mul, mul_assoc, hw]
      · funext i y
        have h3 : frameDeriv X.frame i (fun x => w * f x * w⁻¹) y = _ :=
          frameDeriv_turned (A := fun _ : Unit => f) (i := ()) (h1.mdifferentiable (by simp) y) i
        rw [h3]
        simp [turned, mul_sub, sub_mul, mul_add, add_mul, mul_assoc, hw])
    (fun x hA => by
      rw [formSize_turned hw]
      exact P.formSize_le x (hc hA))
    (fun x hA => by
      simp only [hd _ fun i => P.contMDiff i (hc hA)]
      exact (P.jetSize_le x (hc hA)).trans_eq
        (congrArg (fun u => _ + P.majorant.toFun u x) (ho 1 hA)))
    (fun i hA ha => (contMDiff_conj_iff hw).2 (P.contMDiff_deriv i (hc hA) (hc ha)))
    (fun hA ha hb => by
      rw [turned_add, P.deriv_add (hc hA) (hc ha) (hc hb), turned_add])
    (fun c hA ha => by
      rw [turned_smul, P.deriv_smul c (hc hA) (hc ha), turned_smul])
    (fun {A a} x hA ha => by
      rw [formSize_turned hw, ← hs a]
      exact P.formSize_deriv_le x (hc hA) (hc ha))
    (fun {A a} x hA ha => by
      rw [← turned_sub, ← turned_sub, formSize_turned hw, turned_add, ← hs a]
      exact P.formSize_sub_le x (hc hA) (hc ha))
    (fun {A a b} x hA ha hb => by
      rw [← turned_sub, formSize_turned hw, turned_add, ← hs a, ← hs b]
      exact P.formSize_deriv_sub_le x (hc hA) (hc ha) (hc hb))
    (fun {A a} x hA ha => by
      simp only [hd _ fun i => P.contMDiff_deriv i (hc hA) (hc ha)]
      rw [← hs a]
      exact (P.jetSize_deriv_le x (hc hA) (hc ha)).trans_eq (congrArg₂ (fun u v =>
        P.majorant.toFun u x + P.majorant.toFun v x * _) (ho 1 ha) (ho 1 hA)))
    (fun {A a b c} x hA ha hb hc' => by
      rw [← turned_sub, ← turned_sub, ← turned_add, formSize_turned hw, turned_add, turned_add,
        turned_add, ← hs a, ← hs b, ← hs c]
      exact P.formSize_secondDifference_le x (hc hA) (hc ha) (hc hb) (hc hc'))
    P.exists_isCompact
    (fun {a} ha => by
      rw [← hs a]
      exact (P.eLpNorm_six_le (hc ha)).trans_eq
        (congrArg (fun u => P.bound * eLpNorm u 2 (frameVolume X.frame)) (ho 1 ha)))
    (fun m he => by
      obtain ⟨C, hC⟩ := P.orderSize_le m he
      refine ⟨C, fun A x R hA hR h1 => ?_⟩
      rw [orderSize_turned hw he m fun i => P.contMDiff i (hc hA)]
      exact hC _ x R (hc hA) hR fun i h2 h3 => by
        rw [ho i hA]
        exact h1 i h2 h3)
    (fun m he => by
      obtain ⟨C, hC⟩ := P.orderSize_deriv_le m he
      refine ⟨C, fun A a x R B hA ha hR h1 h1' => ?_⟩
      rw [orderSize_turned hw he m fun i => P.contMDiff_deriv i (hc hA) (hc ha)]
      refine hC _ _ x R B (hc hA) (hc ha) hR (fun i h2 h3 => ?_) fun i h2 => ?_
      · rw [ho i hA]
        exact h1 i h2 h3
      · rw [ho i ha]
        exact h1' i h2)

variable (P : Perturbation (I := 𝓡 4) X.frame pairTwist) (h : IsLabelTurn σ w ε)
  (A a : Fin 4 → X → ℍ[ℝ]) (i : Fin 3) (x : X)

theorem Perturbation.relabel_toFun :
    (P.relabel h).toFun (turned w A) i x = w * P.toFun A i x * w⁻¹ := by
  show turned w (P.toFun (turned w⁻¹ (turned w A))) i x = _
  rw [turned_inv_turned h.ne_zero, turned]

theorem Perturbation.relabel_deriv :
    (P.relabel h).deriv (turned w A) (turned w a) i x = w * P.deriv A a i x * w⁻¹ := by
  show turned w (P.deriv (turned w⁻¹ (turned w A)) (turned w⁻¹ (turned w a))) i x = _
  rw [turned_inv_turned h.ne_zero, turned_inv_turned h.ne_zero, turned]

end FurtherProofs.PropertyP
