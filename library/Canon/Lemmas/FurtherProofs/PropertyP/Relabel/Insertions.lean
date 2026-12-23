/-
Insertions on a twisted space on which the group acts through an automorphism.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Gauge
import Canon.Lemmas.FurtherProofs.PropertyP.Relabel.Perturbation

/-!
# Insertions with other labels

If the group acts on a twisted space through an automorphism, then conjugation by a constant unit
quaternion carries the values of insertions and their derivatives to each other.

## Main definitions

* `FurtherProofs.PropertyP.Insertions.relabel C h`: the insertions.

## Main results

* `FurtherProofs.PropertyP.Insertions.value_relabel`,
  `FurtherProofs.PropertyP.Insertions.derivForm_relabel`,
  `FurtherProofs.PropertyP.Insertions.derivPoints_relabel`: the values and the derivatives.
* `FurtherProofs.PropertyP.Insertions.IsAdmissible.relabel`: admissible insertions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace} {σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ)} {w : ℍ[ℝ]} {ε : (Fin 2 → ℤˣ) → ℝ}

/-- The paths on the space on which the group acts through an automorphism. -/
def PathSystem.relabel {x₀ : X} (γ : PathSystem X.frame (Fin 2 → ℤˣ) x₀)
    (σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ)) : PathSystem (X.relabel σ).frame (Fin 2 → ℤˣ) x₀ :=
  { γ with
    element := σ.symm γ.element
    point_one := fun {x : X} hx => (γ.point_one hx).trans
      (congrArg (· • x) (σ.apply_symm_apply γ.element).symm) }

namespace IsLabelTurn

variable (h : IsLabelTurn σ w ε)

include h

/-- The holonomy. -/
theorem holonomy_relabel {x₀ x : X} {γ : PathSystem X.frame (Fin 2 → ℤˣ) x₀} {A : Fin 4 → X → ℍ[ℝ]}
    (hA : IsConnection (𝓡 4) pairTwist A) (hx : x ∈ γ.source) :
    (γ.relabel σ).holonomy pairTwist (turned w A) x =
      ε (σ.symm γ.element) • (w * γ.holonomy pairTwist A x * w⁻¹) ∧ ∀ a : Fin 4 → X → ℍ[ℝ],
        (γ.relabel σ).holonomyDeriv pairTwist (turned w A) (turned w a) x =
          ε (σ.symm γ.element) • (w * γ.holonomyDeriv pairTwist A a x * w⁻¹) := by
  have hw := h.ne_zero
  have key : ∀ v v' : ℍ[ℝ], w⁻¹ * v = v' * w⁻¹ → (pairTwist (σ.symm γ.element))⁻¹ * v =
      ε (σ.symm γ.element) • (w * ((pairTwist γ.element)⁻¹ * v') * w⁻¹) := fun v v' hv => by
    have h1 := h.mul_eq (σ.symm γ.element)
    rw [σ.apply_symm_apply] at h1
    rw [inv_mul_eq_iff_eq_mul₀ (X.isTwist.ne_zero _), mul_smul_comm, ← mul_assoc, ← mul_assoc, h1,
      smul_mul_assoc, smul_mul_assoc, smul_smul, h.mul_self, one_smul, mul_assoc w,
      mul_inv_cancel_left₀ (X.isTwist.ne_zero _), mul_assoc, ← hv, mul_inv_cancel_left₀ hw]
  have ha := PathSystem.isImaginaryPath_along (fun i => (hA i).1.continuous) (fun i => (hA i).2.1)
    hx
  have hb := PathSystem.isImaginaryPath_along (γ := γ.relabel σ)
    (fun i => (h.isConnection_iff.2 hA i).1.continuous)
    (fun i => (h.isConnection_iff.2 hA i).2.1) hx
  have h1 : ∀ a : Fin 4 → X → ℍ[ℝ], (γ.relabel σ).along (turned w a) x =
      fun s => w * γ.along a x s * w⁻¹ := fun a => funext fun s => by
    simp only [PathSystem.along, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    rfl
  have h2 : ∀ s, 0 + γ.along A x s * w⁻¹ = w⁻¹ * (γ.relabel σ).along (turned w A) x s := fun s => by
    simp [h1, mul_assoc, hw]
  refine ⟨key _ _ (ha.mul_transport_eq hb (fun s => hasDerivAt_const s _) h2 1), fun a =>
    key _ _ ?_⟩
  have h3 := ha.mul_transportDeriv_eq hb (c := γ.along a x) (fun s => hasDerivAt_const s _) h2
    fun _ => by rw [norm_inv, h.norm_eq_one, inv_one]
  simp only [inv_inv] at h3
  rwa [h1 a]

end IsLabelTurn

namespace Insertions

variable {ι κ Φ : Type*} (C : Insertions X.frame (Fin 2 → ℤˣ) ι κ Φ)

/-- The insertions on the space on which the group acts through an automorphism. -/
def relabel (_ : IsLabelTurn σ w ε) : Insertions (X.relabel σ).frame (Fin 2 → ℤˣ) ι κ Φ where
  base := C.base
  path i k := (C.path i k).relabel σ
  region := C.region
  domain := C.domain
  weight i k x := ε (σ.symm (C.path i k).element) * C.weight i k x
  place := C.place

variable {C} [Fintype κ] (h : IsLabelTurn σ w ε) {i : ι}
  (hw : IsTransportWeight (C.path i) (C.weight i)) {A : Fin 4 → X → ℍ[ℝ]}
  (hA : IsConnection (𝓡 4) pairTwist A)

include h hw hA

/-- The sums of the transports. -/
theorem transportSum_relabel (x : X) :
    transportSum pairTwist ((C.relabel h).path i) ((C.relabel h).weight i) (turned w A) x =
      w * transportSum pairTwist (C.path i) (C.weight i) A x * w⁻¹ ∧ ∀ a : Fin 4 → X → ℍ[ℝ],
        transportSumDeriv pairTwist ((C.relabel h).path i) ((C.relabel h).weight i) (turned w A)
          (turned w a) x = w * transportSumDeriv pairTwist (C.path i) (C.weight i) A a x * w⁻¹ := by
  have h1 : ∀ k v v', (x ∈ (C.path i k).source →
      v = ε (σ.symm (C.path i k).element) • (w * v' * w⁻¹)) →
        (C.relabel h).weight i k x • v = w * (C.weight i k x • v') * w⁻¹ := fun k v v' hv => by
    show (ε _ * C.weight i k x) • v = _
    by_cases hx : x ∈ (C.path i k).source
    · rw [hv hx, smul_smul, mul_right_comm, h.mul_self, one_mul, mul_smul_comm, smul_mul_assoc]
    · rw [hw.eq_zero hx, mul_zero, zero_smul, zero_smul, mul_zero, zero_mul]
  simp only [transportSum, transportSumDeriv, Finset.mul_sum, Finset.sum_mul]
  exact ⟨Finset.sum_congr rfl fun k _ => h1 k _ _ fun hx => (h.holonomy_relabel hA hx).1,
    fun a => Finset.sum_congr rfl fun k _ => h1 k _ _ fun hx => (h.holonomy_relabel hA hx).2 a⟩

omit hw

variable [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Perturbation (I := 𝓡 4) X.frame pairTwist}
  (hC : C.IsAdmissible P) (x : ι → X)

include hC

/-- **The values of the conditions.** -/
theorem value_relabel : (C.relabel h).value pairTwist (turned w A) x =
    conditionTurn Φ (fun _ => w) (fun _ => w⁻¹) (C.value pairTwist A x) :=
  funext fun i => Prod.ext (transportSum_relabel h (hC.isTransportWeight i) hA (x i)).1 rfl

/-- **The derivatives of the conditions in the connection.** -/
theorem derivForm_relabel (a : Fin 4 → X → ℍ[ℝ]) :
    (C.relabel h).derivForm pairTwist (turned w A) (turned w a) x =
      conditionTurn Φ (fun _ => w) (fun _ => w⁻¹) (C.derivForm pairTwist A a x) :=
  funext fun i => Prod.ext ((transportSum_relabel h (hC.isTransportWeight i) hA (x i)).2 a) rfl

/-- **The derivatives of the conditions in the points.** -/
theorem derivPoints_relabel : (C.relabel h).derivPoints pairTwist (turned w A) x =
    conditionTurn Φ (fun _ => w) (fun _ => w⁻¹) ∘L C.derivPoints pairTwist A x := by
  refine ContinuousLinearMap.ext fun ξ => funext fun i => Prod.ext ?_ rfl
  set f := transportSum pairTwist (C.path i) (C.weight i) A
  have h1 : transportSum pairTwist ((C.relabel h).path i) ((C.relabel h).weight i) (turned w A) =
      turned w (fun _ => f) () :=
    funext fun x => (transportSum_relabel h (hC.isTransportWeight i) hA x).1
  have h2 : ∀ j, frameDeriv X.frame j (turned w (fun _ => f) ()) (x i) =
      w * frameDeriv X.frame j f (x i) * w⁻¹ := frameDeriv_turned (A := fun _ : Unit => f)
    (((hC.isTransportWeight i).contMDiff_transportSum hA).mdifferentiable (by simp) _)
  refine (congrArg (fun f => frameDifferential X.frame f (x i) (ξ i)) h1).trans ?_
  show _ = w * frameDifferential X.frame f (x i) (ξ i) * w⁻¹
  simp only [frameDifferential_apply, h2, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc]

omit hA [Fintype κ] in
/-- **Admissible insertions.** -/
theorem IsAdmissible.relabel : (C.relabel h).IsAdmissible (P.relabel h) where
  isOpen_region := hC.isOpen_region
  isOpen_domain := hC.isOpen_domain
  domain_subset := hC.domain_subset
  disjoint_support := hC.disjoint_support
  isTransportWeight i := ⟨fun k => contMDiff_const.mul ((hC.isTransportWeight i).contMDiff k),
    fun k => (tsupport_mul_subset_right (f := fun _ : X => _)).trans
      ((hC.isTransportWeight i).tsupport_subset k)⟩
  point_mem i k _ hx hk := hC.point_mem i k hx (tsupport_mul_subset_right (f := fun _ : X => _) hk)
  contMDiff_place := hC.contMDiff_place

end Insertions

end FurtherProofs.PropertyP
