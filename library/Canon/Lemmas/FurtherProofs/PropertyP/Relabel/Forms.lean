/-
Connections on a twisted space on which the group acts through an automorphism.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Relabel
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution
import Canon.Lemmas.FurtherProofs.PropertyP.Relabel.Turn

/-!
# Connections with other labels

If the group acts on a twisted space through an automorphism, then conjugation by a constant unit
quaternion carries connections and gauge transformations to each other.

## Main definitions

* `FurtherProofs.PropertyP.turned w A`: the form `A`, conjugated by `w`.

## Main results

* `FurtherProofs.PropertyP.IsLabelTurn.isConnection_iff`,
  `FurtherProofs.PropertyP.IsLabelTurn.isGaugeEquivalent_iff`: connections correspond.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

section Turned

variable {M ι : Type*} {w : ℍ[ℝ]}

/-- The form with the values of `A`, conjugated by the quaternion `w`. -/
def turned (w : ℍ[ℝ]) (A : ι → M → ℍ[ℝ]) (i : ι) (x : M) : ℍ[ℝ] := w * A i x * w⁻¹

theorem turned_turned_inv (hw : w ≠ 0) (A : ι → M → ℍ[ℝ]) : turned w (turned w⁻¹ A) = A := by
  funext i x
  simp [turned, mul_assoc, hw]

theorem turned_inv_turned (hw : w ≠ 0) (A : ι → M → ℍ[ℝ]) : turned w⁻¹ (turned w A) = A := by
  simpa using turned_turned_inv (inv_ne_zero hw) A

theorem turned_injective (hw : w ≠ 0) : Function.Injective (turned (M := M) (ι := ι) w) :=
  Function.LeftInverse.injective (turned_inv_turned hw)

theorem turned_add (w : ℍ[ℝ]) (A B : ι → M → ℍ[ℝ]) :
    turned w (A + B) = turned w A + turned w B := by
  funext i x
  simp [turned, mul_add, add_mul]

theorem turned_sub (w : ℍ[ℝ]) (A B : ι → M → ℍ[ℝ]) :
    turned w (A - B) = turned w A - turned w B := by
  funext i x
  simp [turned, mul_sub, sub_mul]

theorem turned_smul (w : ℍ[ℝ]) (c : ℝ) (A : ι → M → ℍ[ℝ]) :
    turned w (c • A) = c • turned w A := by
  funext i x
  simp [turned]

theorem norm_turned (hw : w ≠ 0) (A : ι → M → ℍ[ℝ]) (i : ι) (x : M) :
    ‖turned w A i x‖ = ‖A i x‖ := by
  rw [turned, norm_mul, norm_mul, norm_inv, mul_right_comm, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw),
    one_mul]

theorem formSize_turned [Fintype ι] (hw : w ≠ 0) (A : ι → M → ℍ[ℝ]) :
    formSize (turned w A) = formSize A :=
  funext fun x => Finset.sum_congr rfl fun i _ => by
    rw [← ofReal_norm, ← ofReal_norm, norm_turned hw]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {κ : Type*} {e : κ → (x : M) → TangentSpace I x}

theorem contMDiff_conj_iff (hw : w ≠ 0) {f : M → ℍ[ℝ]} :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => w * f x * w⁻¹) ↔ ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f := by
  refine ⟨fun hf => ?_, fun hf =>
    (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] w w⁻¹).contDiff.comp_contMDiff hf⟩
  refine ((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] w⁻¹ w).contDiff.comp_contMDiff hf).congr
    fun x => ?_
  simp [mul_assoc, hw]

theorem frameDeriv_turned {A : ι → M → ℍ[ℝ]} {i : ι} {x : M}
    (hA : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A i) x) (k : κ) :
    frameDeriv e k (turned w A i) x = turned w (fun i => frameDeriv e k (A i)) i x :=
  frameDeriv_clm_apply e k (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] w w⁻¹) hA

theorem orderSize_turned [IsManifold I ∞ M] [Fintype ι] [Fintype κ] (hw : w ≠ 0)
    (he : IsLocalFrameOn I E ∞ e univ) (m : ℕ) {A : ι → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) :
    orderSize e m (turned w A) = orderSize e m A := by
  induction m generalizing A with
  | zero => exact formSize_turned hw A
  | succ m ih =>
    funext x
    simp only [orderSize, ih hA]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ih fun i => contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k)) (hA i)]
    exact congrFun (congrArg (orderSize e m) (funext fun i => funext fun x =>
      frameDeriv_turned ((hA i).mdifferentiable (by simp) x) k)) x

/-- The transform by a constant function. -/
theorem gaugeTransform_const (A : κ → M → ℍ[ℝ]) :
    gaugeTransform e (fun _ => w⁻¹) A = turned w A := by
  funext i x
  simp [gaugeTransform, turned, frameDeriv_fun_const]

/-- The transforms of conjugated forms. -/
theorem gaugeTransform_turned_apply (hw : w ≠ 0) {v : M → ℍ[ℝ]} {x : M}
    (hv : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) v x) (A : κ → M → ℍ[ℝ]) (i : κ) :
    gaugeTransform e (fun x => w * v x * w⁻¹) (turned w A) i x =
      turned w (gaugeTransform e v A) i x := by
  have h1 : frameDeriv e i (fun x => w * v x * w⁻¹) x = w * frameDeriv e i v x * w⁻¹ :=
    frameDeriv_turned (A := fun _ : Unit => v) (i := ()) hv i
  rw [gaugeTransform, h1]
  simp only [gaugeTransform, turned, mul_inv_rev, inv_inv, mul_add, add_mul, mul_assoc,
    inv_mul_cancel_left₀ hw]

theorem gaugeTransform_turned (hw : w ≠ 0) {v : M → ℍ[ℝ]} (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v)
    (A : κ → M → ℍ[ℝ]) : gaugeTransform e (fun x => w * v x * w⁻¹) (turned w A) =
      turned w (gaugeTransform e v A) :=
  funext fun i => funext fun x =>
    gaugeTransform_turned_apply hw (hv.mdifferentiable (by simp) x) A i

end Turned

variable {X : TwistedSpace} {σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ)} {w : ℍ[ℝ]} {ε : (Fin 2 → ℤˣ) → ℝ}

namespace IsLabelTurn

variable (h : IsLabelTurn σ w ε)

include h

theorem ne_zero : w ≠ 0 := norm_ne_zero_iff.1 (by simp [h.norm_eq_one])

/-- Conjugations with the quaternions of the twist. -/
theorem conj_eq (g : Fin 2 → ℤˣ) (v : ℍ[ℝ]) :
    w * (pairTwist (σ g) * v * (pairTwist (σ g))⁻¹) * w⁻¹ =
      pairTwist g * (w * v * w⁻¹) * (pairTwist g)⁻¹ := by
  have hw := h.ne_zero
  have hε : ε g ≠ 0 := left_ne_zero_of_mul (h.mul_self g ▸ one_ne_zero)
  have h1 : pairTwist g = ε g • (w * pairTwist (σ g) * w⁻¹) := by
    rw [← smul_mul_assoc, ← h.mul_eq, mul_inv_cancel_right₀ hw]
  have h2 : (pairTwist g)⁻¹ = (ε g)⁻¹ • (w * (pairTwist (σ g))⁻¹ * w⁻¹) := by
    rw [h1, smul_inv₀]
    simp [mul_assoc]
  rw [h2, mul_smul_comm, h1]
  simp only [smul_mul_assoc, smul_smul, inv_mul_cancel₀ hε, one_smul, mul_assoc,
    inv_mul_cancel_left₀ hw]

/-- **Twisted functions** correspond. -/
theorem isTwisted_iff {f : X → ℍ[ℝ]} :
    IsTwisted (M := X.relabel σ) pairTwist (fun x => w * f x * w⁻¹) ↔ IsTwisted pairTwist f := by
  have hw := h.ne_zero
  have h1 : ∀ {a b : ℍ[ℝ]}, w * a * w⁻¹ = w * b * w⁻¹ ↔ a = b := by simp [hw]
  constructor
  · intro h2 g x
    have h3 : w * f (σ (σ.symm g) • x) * w⁻¹ = _ := h2 (σ.symm g) x
    rwa [← h.conj_eq, h1, σ.apply_symm_apply] at h3
  · intro h2 g x
    exact (h1.2 (h2 (σ g) x)).trans (h.conj_eq g _)

/-- **Connections** correspond. -/
theorem isConnection_iff {ι : Type*} {A : ι → X → ℍ[ℝ]} :
    IsConnection (M := X.relabel σ) (𝓡 4) pairTwist (turned w A) ↔
      IsConnection (𝓡 4) pairTwist A := by
  have hw := h.ne_zero
  refine forall_congr' fun i => and_congr (contMDiff_conj_iff hw)
    (and_congr (forall_congr' fun x => ?_) h.isTwisted_iff)
  show (w * A i x * w⁻¹).re = 0 ↔ _
  rw [re_mul_comm, inv_mul_cancel_left₀ hw]

/-- **Gauge transformations** correspond. -/
theorem mem_gaugeGroup_iff {v : X → ℍ[ℝ]} :
    (fun x => w * v x * w⁻¹) ∈ gaugeGroup (M := X.relabel σ) (𝓡 4) pairTwist ↔
      v ∈ gaugeGroup (𝓡 4) pairTwist := by
  have h1 : ∀ {Y : TwistedSpace} {v : Y → ℍ[ℝ]}, v ∈ gaugeGroup (𝓡 4) pairTwist ↔
      ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ v ∧ (∀ x, ‖v x‖ = 1) ∧ IsTwisted pairTwist v := fun {Y v} =>
    and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun g => forall_congr' fun x =>
      (eq_mul_inv_iff_mul_eq₀ (Y.isTwist.ne_zero g)).symm
  refine h1.trans (Iff.trans (and_congr (contMDiff_conj_iff h.ne_zero)
    (and_congr (forall_congr' fun x => ?_) h.isTwisted_iff)) h1.symm)
  rw [norm_mul, norm_mul, norm_inv, h.norm_eq_one, one_mul, inv_one, mul_one]

/-- **Gauge equivalent connections** correspond. -/
theorem isGaugeEquivalent_iff {A B : Fin 4 → X → ℍ[ℝ]} :
    IsGaugeEquivalent (X.relabel σ).frame pairTwist (turned w A) (turned w B) ↔
      IsGaugeEquivalent X.frame pairTwist A B := by
  have hw := h.ne_zero
  constructor
  · rintro ⟨v, hv, h1⟩
    obtain ⟨v, rfl⟩ : ∃ v' : X → ℍ[ℝ], (fun x => w * v' x * w⁻¹) = v :=
      ⟨fun x => w⁻¹ * v x * w, funext fun x => by simp [mul_assoc, hw]⟩
    have h2 := h.mem_gaugeGroup_iff.1 hv
    exact ⟨v, h2,
      turned_injective hw ((gaugeTransform_turned (e := X.frame) hw h2.1 A).symm.trans h1)⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, h.mem_gaugeGroup_iff.2 hv, gaugeTransform_turned (e := X.frame) hw hv.1 A⟩

end IsLabelTurn

end FurtherProofs.PropertyP
