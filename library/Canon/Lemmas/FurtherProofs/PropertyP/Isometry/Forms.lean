/-
Isometries of framed four-manifolds and the equation of anti-self-duality.
-/
import Canon.Lemmas.Manifold.FrameIdentification.Diffeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Approximate

/-!
# Isometries of framed four-manifolds

A diffeomorphism which carries a frame to a frame that differs from the given one by rotations is an
isometry.  It carries connections, gauge transformations and curvatures to each other.

## Main definitions

* `FurtherProofs.PropertyP.IsFrameDiffeo G e' f φ`: the diffeomorphism `φ` carries the frame `e'`
  to the frame `f`.
* `FurtherProofs.PropertyP.IsIsometry G he e' f φ`: moreover `e'` differs from the frame `e` by
  rotations.
* `FurtherProofs.PropertyP.pushForm he e' φ A`: the form `A` on the second manifold.

## Main results

* `FurtherProofs.PropertyP.IsFrameDiffeo.isConnection_pushForm`: connections.
* `FurtherProofs.PropertyP.IsFrameDiffeo.gaugeTransform_pushForm`: gauge transformations.
* `FurtherProofs.PropertyP.IsIsometry.selfDualCurvature_pushForm`: curvatures.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {e e' : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 4 → (y : N) → TangentSpace I y}

/-- The diffeomorphism `φ` commutes with the group and carries the frame `e'` to the frame `f`. -/
structure IsFrameDiffeo (G : Type*) [Group G] [MulAction G M] [MulAction G N]
    (e' : Fin 4 → (x : M) → TangentSpace I x) (f : Fin 4 → (y : N) → TangentSpace I y)
    (φ : M ≃ₘ^∞⟮I, I⟯ N) : Prop where
  map_smul (g : G) (x : M) : φ (g • x) = g • φ x
  mfderiv_eq (x : M) (i : Fin 4) : mfderiv I I φ x (e' i x) = f i (φ x)

/-- The diffeomorphism `φ` commutes with the group and carries the frame `e'` to the frame `f`, and
`e'` differs from the frame `e` by a rotation at each point. -/
structure IsIsometry (G : Type*) [Group G] [MulAction G M] [MulAction G N]
    (he : IsLocalFrameOn I E ∞ e univ) (e' : Fin 4 → (x : M) → TangentSpace I x)
    (f : Fin 4 → (y : N) → TangentSpace I y) (φ : M ≃ₘ^∞⟮I, I⟯ N) : Prop
    extends IsFrameDiffeo G e' f φ where
  mem (x : M) : frameMatrix he e' x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ

/-- The components in the frame `f` of the image of a one-form. -/
def pushForm (he : IsLocalFrameOn I E ∞ e univ) (e' : Fin 4 → (x : M) → TangentSpace I x)
    (φ : M ≃ₘ^∞⟮I, I⟯ N) (A : Fin 4 → M → ℍ[ℝ]) (i : Fin 4) (y : N) : ℍ[ℝ] :=
  formIn he e' A i (φ.symm y)

variable {he : IsLocalFrameOn I E ∞ e univ} {φ : M ≃ₘ^∞⟮I, I⟯ N}

theorem pushForm_apply (A : Fin 4 → M → ℍ[ℝ]) (i : Fin 4) (x : M) :
    pushForm he e' φ A i (φ x) = formIn he e' A i x := by
  rw [pushForm, φ.symm_apply_apply]

theorem toForm_pushForm (A : Fin 4 → M → ℍ[ℝ]) (x : M) :
    toForm (pushForm he e' φ A) (φ x) = formTurn (frameMatrix he e' x) (toForm A x) := by
  ext i : 1
  exact pushForm_apply A i x

/-- A form is determined by its image. -/
theorem injective_pushForm (he' : IsLocalFrameOn I E ∞ e' univ) :
    Function.Injective (pushForm he e' φ) := fun A B hAB => by
  have h1 : ∀ A : Fin 4 → M → ℍ[ℝ], formIn he' e (fun i x => pushForm he e' φ A i (φ x)) = A :=
    fun A => by
      simp only [pushForm_apply]
      exact formIn_formIn he' he A
  rw [← h1 A, hAB, h1]

theorem pushForm_sub (A B : Fin 4 → M → ℍ[ℝ]) :
    pushForm he e' φ (A - B) = pushForm he e' φ A - pushForm he e' φ B := by
  funext i y
  simp only [pushForm, formIn_sub, Pi.sub_apply]

variable {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {A : Fin 4 → M → ℍ[ℝ]}

namespace IsFrameDiffeo

variable (h : IsFrameDiffeo G e' f φ)

include h

omit [IsManifold I ∞ M] in
theorem symm_smul (g : G) (y : N) : φ.symm (g • y) = g • φ.symm y := by
  have h1 := h.map_smul g (φ.symm y)
  rw [φ.apply_symm_apply] at h1
  rw [← h1, φ.symm_apply_apply]

omit [IsManifold I ∞ M] in
theorem isFrameIdentification :
    IsFrameIdentification e' f φ.toHomeomorph.toOpenPartialHomeomorph :=
  isFrameIdentification_of_diffeomorph h.mfderiv_eq

/-- **Connections are carried to connections.** -/
theorem isConnection_pushForm (ht : IsTwist e q) (ht' : IsTwist e' q)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hA : IsConnection I q A) :
    IsConnection I q (pushForm he e' φ A) := fun i => by
  have h1 := hA.formIn ht ht' he he' i
  refine ⟨h1.1.comp φ.symm.contMDiff, fun y => h1.2.1 _, fun g y => ?_⟩
  rw [pushForm, h.symm_smul, h1.2.2]
  rfl

/-- **Every connection is carried from one.** -/
theorem exists_pushForm_eq (ht : IsTwist e q) (ht' : IsTwist e' q)
    (he' : IsLocalFrameOn I E ∞ e' univ) {B : Fin 4 → N → ℍ[ℝ]} (hB : IsConnection I q B) :
    ∃ A, IsConnection I q A ∧ pushForm he e' φ A = B := by
  have h1 : IsConnection I q fun i x => B i (φ x) := fun i =>
    ⟨(hB i).1.comp φ.contMDiff, fun x => (hB i).2.1 _, fun g x =>
      (congrArg (B i) (h.map_smul g x)).trans ((hB i).2.2 g _)⟩
  refine ⟨_, h1.formIn ht' ht he' he, ?_⟩
  funext i y
  rw [pushForm, formIn_formIn he he', φ.apply_symm_apply]

omit [IsManifold I ∞ M] in
/-- **Gauge transformations are carried to gauge transformations.** -/
theorem mem_gaugeGroup {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup I q) :
    (fun y => u (φ.symm y)) ∈ gaugeGroup I q :=
  ⟨hu.1.comp φ.symm.contMDiff, fun _ => hu.2.1 _, fun g y =>
    (congrArg (fun x => u x * q g) (h.symm_smul g y)).trans (hu.2.2 g _)⟩

theorem gaugeTransform_pushForm {u : M → ℍ[ℝ]} (hu : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u) :
    gaugeTransform f (fun y => u (φ.symm y)) (pushForm he e' φ A) =
      pushForm he e' φ (gaugeTransform e u A) := by
  funext i y
  obtain ⟨x, rfl⟩ : ∃ x, φ x = y := ⟨_, φ.apply_symm_apply y⟩
  have h1 : frameDeriv f i (fun y => u (φ.symm y)) (φ x) = frameDeriv e' i u x := by
    have h2 := h.isFrameIdentification.frameDeriv_comp (x := x) (mem_univ x) i
      (f := fun y => u (φ.symm y)) ((hu.comp φ.symm.contMDiff).mdifferentiableAt (by simp))
    refine h2.symm.trans ?_
    congr 1
    funext z
    exact congrArg u (φ.symm_apply_apply z)
  rw [pushForm_apply, ← gaugeTransform_formIn, gaugeTransform, gaugeTransform, pushForm_apply, h1,
    φ.symm_apply_apply]

variable [IsManifold I ∞ N] [CompleteSpace E] {hf : IsLocalFrameOn I E ∞ f univ}
  (he' : IsLocalFrameOn I E ∞ e' univ) (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))

include he' hA

/-- The curvature of the image. -/
theorem curvature_pushForm (i j : Fin 4) (x : M) : curvature hf (pushForm he e' φ A) i j (φ x) =
    rotated (frameMatrix he e' x) (fun k l => curvature he A k l x) i j := by
  have h1 : ∀ l, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (formIn he e' A l) := fun l =>
    contMDiff_finsetSum fun j _ => (contMDiff_frameMatrix he he' l j).smul (hA j)
  have h2 : ∀ n l, frameDeriv f n (pushForm he e' φ A l) (φ x) =
      frameDeriv e' n (formIn he e' A l) x := fun n l =>
    (frameDeriv_eq_of_identification h.isFrameIdentification isOpen_univ (subset_univ _)
      ((h1 l).comp φ.symm.contMDiff) (fun z _ => (pushForm_apply A l z).symm) (mem_univ x) n).symm
  rw [← curvature_formIn (hf := he') fun i => (hA i).mdifferentiableAt (by simp)]
  simp only [curvature, extDeriv, h2, pushForm_apply,
    h.isFrameIdentification.structureFunction_eq (he := hf) (he' := he') (mem_univ x)]
  rfl

end IsFrameDiffeo

namespace IsIsometry

variable (h : IsIsometry G he e' f φ) [IsManifold I ∞ N] [CompleteSpace E]
  {hf : IsLocalFrameOn I E ∞ f univ} (he' : IsLocalFrameOn I E ∞ e' univ)
  (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))

include h he' hA

/-- **The self-dual curvature of the image.** -/
theorem selfDualCurvature_pushForm (i : Fin 3) (x : M) :
    selfDualCurvature hf (pushForm he e' φ A) i (φ x) =
      ∑ j, selfDualTurn (frameMatrix he e' x) i j • selfDualCurvature he A j x := by
  simp only [selfDualCurvature, h.curvature_pushForm he' hA]
  exact selfDual_rotated_eq (h.mem x) (fun j k => curvature_swap he A j k x) i

/-- **The energy of the image.** -/
theorem energyDensity_pushForm (x : M) :
    energyDensity hf (pushForm he e' φ A) (φ x) = energyDensity he A x := by
  have h1 := sum_norm_rotated_sq (Matrix.mem_specialOrthogonalGroup_iff.1 (h.mem x)).1
    fun k l => curvature he A k l x
  simp only [← h.curvature_pushForm (hf := hf) he' hA, ← two_mul_energyDensity] at h1
  linarith

end IsIsometry

end FurtherProofs.PropertyP
