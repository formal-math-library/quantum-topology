/-
Carrying compactly supported diffeomorphisms along an injective local diffeomorphism.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Transplanting diffeomorphisms with compact support

Let `a` be a map which is injective and a local diffeomorphism on an open set `U`. A
diffeomorphism of the source which is the identity off a compact subset of `U` corresponds to a
diffeomorphism of the target which is the identity off the image of that compact set, and
conversely.

## Main results

* `HandleCalculus.exists_transplant`: the forward direction.
* `HandleCalculus.exists_transplant_symm`: the backward direction.
-/

open Set Filter Function Topology
open scoped ContDiff Manifold

noncomputable section

namespace HandleCalculus

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
  {a : X → Y} {U : Set X}

/-- The inverse on the image of an injective local diffeomorphism is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_invFunOn [Nonempty X] (hU : IsOpen U) (hinj : InjOn a U) {x : X}
    (hx : x ∈ U) (hloc : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ a x) :
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (invFunOn a U) (a x) := by
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    hloc.localInverse_isLocalDiffeomorphAt ?_
  have h1 : hloc.localInverse (a x) = x := hloc.localInverse_left_inv hloc.localInverse_mem_target
  have h2 : ∀ᶠ y in 𝓝 (a x), hloc.localInverse y ∈ U :=
    hloc.localInverse_contMDiffAt.continuousAt.eventually_mem (hU.mem_nhds (h1.symm ▸ hx))
  filter_upwards [h2, hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source]
    with y hy hy'
  have h3 : a (hloc.localInverse y) = y := hloc.localInverse_right_inv hy'
  conv_rhs => rw [← h3]
  exact (hinj.leftInvOn_invFunOn hy).symm

/-- The image of an open set under a map which is a local diffeomorphism on it is open. -/
theorem isOpen_image_of_isLocalDiffeomorphAt (hU : IsOpen U)
    (hloc : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ a x) : IsOpen (a '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro y ⟨x, hx, rfl⟩
  have hl := hloc x hx
  have h1 : hl.localInverse (a x) = x := hl.localInverse_left_inv hl.localInverse_mem_target
  filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source,
    hl.localInverse_contMDiffAt.continuousAt.eventually_mem (hU.mem_nhds (h1.symm ▸ hx))]
    with z hz hzU
  exact ⟨_, hzU, hl.localInverse_right_inv hz⟩

/-- **Transplanting a diffeomorphism with compact support** forwards. -/
theorem exists_transplant [T2Space Y] (hU : IsOpen U) (hinj : InjOn a U)
    (hloc : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ a x) {K : Set X} (hK : IsCompact K)
    (hKU : K ⊆ U) (ψ : X ≃ₘ⟮𝓡 n, 𝓡 n⟯ X) (hψ : ∀ x, x ∉ K → ψ x = x) :
    ∃ φ : Y ≃ₘ⟮𝓡 n, 𝓡 n⟯ Y, (∀ x ∈ U, φ (a x) = a (ψ x)) ∧ ∀ y, y ∉ a '' K → φ y = y := by
  classical
  by_cases hX : Nonempty X
  swap
  · rw [not_nonempty_iff] at hX
    exact ⟨Diffeomorph.refl _ _ _, fun x => isEmptyElim x, fun _ _ => rfl⟩
  have hmaps : ∀ e : X → X, Injective e → (∀ x, x ∉ K → e x = x) → ∀ x ∈ U, e x ∈ U := by
    intro e he h x hx
    by_contra hn
    have h1 : e x ∉ K := fun h' => hn (hKU h')
    exact hn ((he (h _ h1)).symm ▸ hx)
  let T : (X → X) → Y → Y := fun e y => if y ∈ a '' U then a (e (invFunOn a U y)) else y
  have hTa : ∀ e : X → X, ∀ x ∈ U, T e (a x) = a (e x) := fun e x hx => by
    simp only [T, if_pos (mem_image_of_mem a hx)]
    rw [hinj.leftInvOn_invFunOn hx]
  have hT2 : ∀ e e' : X → X, (∀ x, e (e' x) = x) → (∀ x ∈ U, e' x ∈ U) → ∀ y,
      T e (T e' y) = y := by
    intro e e' h hU' y
    by_cases hy : y ∈ a '' U
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [hTa e' x hx, hTa e _ (hU' x hx), h]
    · simp only [T, if_neg hy]
  have hTK : ∀ e : X → X, (∀ x, x ∉ K → e x = x) → ∀ y, y ∉ a '' K → T e y = y := by
    intro e he y hy
    by_cases hy' : y ∈ a '' U
    · obtain ⟨x, hx, rfl⟩ := hy'
      rw [hTa e x hx, he x fun h => hy (mem_image_of_mem a h)]
    · simp only [T, if_neg hy']
  have haK : IsClosed (a '' K) := (hK.image_of_continuousOn fun x hx =>
    (hloc x (hKU hx)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hsm : ∀ e : X → X, ContMDiff (𝓡 n) (𝓡 n) ∞ e → Injective e →
      (∀ x, x ∉ K → e x = x) → ContMDiff (𝓡 n) (𝓡 n) ∞ (T e) := by
    intro e he hei heK y
    by_cases hy : y ∈ a '' U
    · obtain ⟨x, hx, rfl⟩ := hy
      have hb : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (e ∘ invFunOn a U) (a x) :=
        he.contMDiffAt.comp (a x) (isLocalDiffeomorphAt_invFunOn hU hinj hx (hloc x hx)).contMDiffAt
      have hex : (e ∘ invFunOn a U) (a x) = e x := congrArg e (hinj.leftInvOn_invFunOn hx)
      have h : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (a ∘ e ∘ invFunOn a U) (a x) := by
        refine ContMDiffAt.comp (a x) ?_ hb
        rw [hex]
        exact (hloc _ (hmaps e hei heK x hx)).contMDiffAt
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_image_of_isLocalDiffeomorphAt hU hloc).mem_nhds
        (mem_image_of_mem a hx)] with z hz
      simp only [T, if_pos hz, comp_apply]
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [haK.isOpen_compl.mem_nhds fun h => hy (image_mono hKU h)] with z hz
      exact hTK e heK z hz
  have hψ' : ∀ x, x ∉ K → ψ.symm x = x := fun x hx => by
    conv_lhs => rw [← hψ x hx]
    exact ψ.symm_apply_apply x
  exact ⟨⟨⟨T ψ, T ψ.symm, hT2 _ _ ψ.symm_apply_apply (hmaps _ ψ.injective hψ),
    hT2 _ _ ψ.apply_symm_apply (hmaps _ ψ.symm.injective hψ')⟩,
    hsm _ ψ.contMDiff ψ.injective hψ, hsm _ ψ.symm.contMDiff ψ.symm.injective hψ'⟩,
    hTa ψ, hTK ψ hψ⟩

/-- **Transplanting a diffeomorphism with compact support** backwards. -/
theorem exists_transplant_symm [T2Space X] (hU : IsOpen U) (hinj : InjOn a U)
    (hloc : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ a x) {L : Set Y} (hL : IsCompact L)
    (hLU : L ⊆ a '' U) (φ : Y ≃ₘ⟮𝓡 n, 𝓡 n⟯ Y) (hφ : ∀ y, y ∉ L → φ y = y) :
    ∃ (ψ : X ≃ₘ⟮𝓡 n, 𝓡 n⟯ X) (K : Set X), IsCompact K ∧ K ⊆ U ∧ a '' K = L ∧
      (∀ x, x ∉ K → ψ x = x) ∧ ∀ x ∈ U, φ (a x) = a (ψ x) := by
  by_cases hX : Nonempty X
  swap
  · rw [not_nonempty_iff] at hX
    refine ⟨Diffeomorph.refl _ _ _, ∅, isCompact_empty, empty_subset _, ?_, fun _ _ => rfl,
      fun x => isEmptyElim x⟩
    rw [image_empty]
    exact (eq_empty_of_subset_empty fun y hy => by
      obtain ⟨x, -⟩ := hLU hy
      exact isEmptyElim x).symm
  have hbl : ∀ y ∈ a '' U, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (invFunOn a U) y := by
    rintro y ⟨x, hx, rfl⟩
    exact isLocalDiffeomorphAt_invFunOn hU hinj hx (hloc x hx)
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_transplant (isOpen_image_of_isLocalDiffeomorphAt hU hloc)
    (invFunOn_injOn_image a U) hbl hL hLU φ hφ
  have hφU : ∀ x ∈ U, φ (a x) ∈ a '' U := by
    intro x hx
    by_contra hn
    have h1 : φ (a x) ∉ L := fun h => hn (hLU h)
    exact hn ((φ.injective (hφ _ h1)).symm ▸ mem_image_of_mem a hx)
  refine ⟨ψ, invFunOn a U '' L, hL.image_of_continuousOn fun y hy =>
    (hbl y (hLU hy)).contMDiffAt.continuousAt.continuousWithinAt, ?_, ?_, hψ2, fun x hx => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact invFunOn_mem (hLU hy)
  · rw [image_image]
    refine Subset.antisymm ?_ fun y hy => ⟨y, hy, invFunOn_eq (hLU hy)⟩
    rintro _ ⟨y, hy, rfl⟩
    change a (invFunOn a U y) ∈ L
    rwa [invFunOn_eq (hLU hy)]
  · have h1 : ψ x = invFunOn a U (φ (a x)) := by
      rw [← hψ1 _ (mem_image_of_mem a hx), hinj.leftInvOn_invFunOn hx]
    rw [h1, invFunOn_eq (hφU x hx)]

end HandleCalculus
