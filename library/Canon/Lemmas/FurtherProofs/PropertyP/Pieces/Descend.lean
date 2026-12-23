/-
Functions and vector fields on the image of a local diffeomorphism.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Functions and fields on the image of a local diffeomorphism

Let `Φ` be a local diffeomorphism on an open set `S`, not necessarily injective.  A smooth map on
`S` which is constant on the fibres of `Φ` is a smooth map on the image, and so is a vector field.

## Main results

* `FurtherProofs.PropertyP.exists_descend`: maps.
* `FurtherProofs.PropertyP.exists_descend_field`: fields.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H'' Q] {Φ : P → M} {S : Set P}

/-- A local diffeomorphism is open. -/
theorem image_mem_nhds (hS : IsOpen S) (hΦ : ∀ p ∈ S, IsLocalDiffeomorphAt J I ∞ Φ p) {p : P}
    (hp : p ∈ S) : Φ '' S ∈ 𝓝 (Φ p) := by
  filter_upwards [(hΦ p hp).localInverse_eventuallyEq_right,
    (hΦ p hp).localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
      (hS.mem_nhds (by rwa [(hΦ p hp).localInverse_left_inv (hΦ p hp).localInverse_mem_target]))]
    with x hx hxS
  exact ⟨_, hxS, hx⟩

/-- A smooth map which is constant on the fibres of a local diffeomorphism descends to its image. -/
theorem exists_descend (hS : IsOpen S) (hΦ : ∀ p ∈ S, IsLocalDiffeomorphAt J I ∞ Φ p) {F : P → Q}
    (hF : ContMDiffOn J K ∞ F S) (hFΦ : ∀ p ∈ S, ∀ p' ∈ S, Φ p = Φ p' → F p = F p') (h₀ : M → Q) :
    ∃ h : M → Q, (∀ p ∈ S, h (Φ p) = F p) ∧ (∀ x, x ∉ Φ '' S → h x = h₀ x) ∧
      ∀ p ∈ S, ContMDiffAt I K ∞ h (Φ p) := by
  classical
  let h : M → Q := fun x => if hx : ∃ p ∈ S, Φ p = x then F hx.choose else h₀ x
  have h1 : ∀ p ∈ S, h (Φ p) = F p := fun p hp => by
    have hx : ∃ p' ∈ S, Φ p' = Φ p := ⟨p, hp, rfl⟩
    simp only [h, dif_pos hx]
    exact hFΦ _ hx.choose_spec.1 p hp hx.choose_spec.2
  refine ⟨h, h1, fun x hx => dif_neg hx, fun p hp => ?_⟩
  have hl := hΦ p hp
  have hσ : hl.localInverse (Φ p) = p := hl.localInverse_left_inv hl.localInverse_mem_target
  have h2 : ContMDiffAt I K ∞ (F ∘ hl.localInverse) (Φ p) :=
    ContMDiffAt.comp (Φ p) (by rw [hσ]; exact hF.contMDiffAt (hS.mem_nhds hp))
      hl.localInverse_contMDiffAt
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hl.localInverse_eventuallyEq_right,
    hl.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
      (hS.mem_nhds (by rwa [hσ]))] with x hx hxS
  have h3 := h1 _ hxS
  have h4 : Φ (hl.localInverse x) = x := hx
  rwa [h4] at h3

variable [IsManifold I ∞ M] [IsManifold J ∞ P]

/-- A field descends along a local diffeomorphism if its images at the points of a fibre agree. -/
theorem exists_descend_field (hS : IsOpen S) (hΦ : ∀ p ∈ S, IsLocalDiffeomorphAt J I ∞ Φ p)
    {v : (p : P) → TangentSpace J p}
    (hv : ContMDiff J (J.prod 𝓘(ℝ, E')) ∞ (fun p => (⟨p, v p⟩ : TangentBundle J P)))
    (hvΦ : ∀ p ∈ S, ∀ p' ∈ S, Φ p = Φ p' →
      (mfderiv J I Φ p (v p) : E) = mfderiv J I Φ p' (v p')) :
    ∃ f : (x : M) → TangentSpace I x, (∀ p ∈ S, f (Φ p) = mfderiv J I Φ p (v p)) ∧
      ∀ p ∈ S,
        ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, f x⟩ : TangentBundle I M)) (Φ p) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 P := IsManifold.of_le (n := ∞) (by simp)
  let F : P → TangentBundle I M := fun p => ⟨Φ p, mfderiv J I Φ p (v p)⟩
  have hΦS : ContMDiffOn J I ∞ Φ S := fun p hp => (hΦ p hp).contMDiffAt.contMDiffWithinAt
  have hF : ContMDiffOn J (I.prod 𝓘(ℝ, E)) ∞ F S := by
    have h1 := hΦS.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hS.uniqueMDiffOn
    refine (h1.comp hv.contMDiffOn fun p hp => hp).congr fun p hp => ?_
    show F p = ⟨Φ p, mfderivWithin J I Φ S p (v p)⟩
    rw [mfderivWithin_of_isOpen hS hp]
  obtain ⟨h, h1, h2, h3⟩ := exists_descend hS hΦ hF (fun p hp p' hp' hpp' => by
    show (⟨Φ p, mfderiv J I Φ p (v p)⟩ : TangentBundle I M) = ⟨Φ p', mfderiv J I Φ p' (v p')⟩
    have h4 := hvΦ p hp p' hp' hpp'
    generalize (mfderiv J I Φ p (v p) : E) = a at h4
    generalize (mfderiv J I Φ p' (v p') : E) = b at h4
    subst h4
    exact congrArg (fun x => (⟨x, (a : E)⟩ : TangentBundle I M)) hpp') fun x => ⟨x, 0⟩
  have h4 : ∀ p ∈ S, ((h (Φ p)).2 : E) = mfderiv J I Φ p (v p) := fun p hp => by
    rw [h1 p hp]
  refine ⟨fun x => ((h x).2 : E), h4, fun p hp => (h3 p hp).congr_of_eventuallyEq ?_⟩
  filter_upwards [image_mem_nhds hS hΦ hp]
  rintro _ ⟨p', hp', rfl⟩
  rw [h1 p' hp']

end FurtherProofs.PropertyP
