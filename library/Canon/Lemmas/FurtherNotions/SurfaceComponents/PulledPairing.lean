/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PointScalarClasses
import Canon.Lemmas.FurtherNotions.SurfaceComponents.Automorphisms
import Canon.Lemmas.FurtherNotions.SurfaceComponents.Regroup
import Canon.Lemmas.FurtherProofs.PushForward.Localise.Basic
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.StablePull

/-!
# Products of classes pulled back from circles

Twistings with maps to the exterior powers of a twisting have a product, for which classes pulled
back from two sets of circles have as product the class pulled back from all of them.

## Main results

* `FurtherNotions.SurfaceComponents.exists_pairing_of_maps`: products of twistings with maps to others.
* `FurtherNotions.SurfaceComponents.exists_pulledRegroup`: products of classes pulled back from circles.
* `FurtherNotions.SurfaceComponents.exists_tensorPairing`: the same for tensors of classes.
-/

noncomputable section

open KTheory KTheory.CompactOperatorBundle KTheory.ConjugationTwisting Topology
open scoped TensorProduct

namespace FurtherNotions.SurfaceComponents

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section maps

variable {Γ Y₁ Y₂ Y Z₁ Z₂ Z H A₁ A₂ A B₁ B₂ B : Type} [Group Γ] [TopologicalSpace Γ]
  [TopologicalSpace Y₁] [MulAction Γ Y₁] [ContinuousSMul Γ Y₁]
  [TopologicalSpace Y₂] [MulAction Γ Y₂] [ContinuousSMul Γ Y₂]
  [TopologicalSpace Y] [MulAction Γ Y] [ContinuousSMul Γ Y]
  [TopologicalSpace Z₁] [MulAction Γ Z₁] [ContinuousSMul Γ Z₁]
  [TopologicalSpace Z₂] [MulAction Γ Z₂] [ContinuousSMul Γ Z₂]
  [TopologicalSpace Z] [MulAction Γ Z] [ContinuousSMul Γ Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace A₁] [MulAction Γ A₁] [TopologicalSpace A₂] [MulAction Γ A₂]
  [TopologicalSpace A] [MulAction Γ A] [TopologicalSpace B₁] [MulAction Γ B₁]
  [TopologicalSpace B₂] [MulAction Γ B₂] [TopologicalSpace B] [MulAction Γ B]
  {α₁ : CompactOperatorBundle Γ Y₁ H A₁} {α₂ : CompactOperatorBundle Γ Y₂ H A₂}
  {α : CompactOperatorBundle Γ Y H A} {β₁ : CompactOperatorBundle Γ Z₁ H B₁}
  {β₂ : CompactOperatorBundle Γ Z₂ H B₂} {β : CompactOperatorBundle Γ Z H B}
  {g₀ : EquivariantMap Γ (Z₁ × Z₂) Z} {g₁ : Y₁ → Z₁} {F₁ : A₁ → B₁} {g₂ : Y₂ → Z₂} {F₂ : A₂ → B₂}
  {g : Y → Z} {F : A → B}

/-- **A product of twistings** from that of others to which they map. -/
theorem exists_pairing_of_maps (μ₀ : Pairing β₁ β₂ β g₀)
    (h₁ : IsBundleMapAlong (MonoidHom.id Γ) α₁ β₁ g₁ F₁)
    (h₂ : IsBundleMapAlong (MonoidHom.id Γ) α₂ β₂ g₂ F₂)
    (h : IsBundleMapAlong (MonoidHom.id Γ) α β g F) (hg : Continuous g)
    {f : EquivariantMap Γ (Y₁ × Y₂) Y} (hf : ∀ q, g (f.1 q) = g₀.1 (g₁ q.1, g₂ q.2)) :
    ∃ μ : Pairing α₁ α₂ α f, μ.left = μ₀.left ∧ μ.right = μ₀.right ∧
      ∀ p q, F (μ.frame p q) = μ₀.frame (F₁ p) (F₂ q) := by
  have hgs : ∀ (u : Γ) (y : Y), g (u • y) = u • g y := fun u y => by
    obtain ⟨p, rfl⟩ := α.surjective_proj y
    rw [← α.proj_smul, ← h.proj_map, h.map_smul, β.proj_smul, h.proj_map]
    rfl
  let i : Γ →ₜ* Γ := ContinuousMonoidHom.id Γ
  let e : EquivariantMap Γ Y (Along i Z) := ⟨⟨fun y => Along.mk i (g y), hg⟩, hgs⟩
  let μ₁ : Pairing α₁ α₂ ((β.along i).pullback e) f := μ₀.pullAlong (φ := i) h₁ h₂ hf
  have hD : IsBundleMap α ((β.along i).pullback e) id
      fun p => ⟨(α.proj p, Along.mk i (F p)), (h.proj_map p).symm⟩ :=
    { continuous_map := (α.continuous_proj.prodMk h.continuous_map).subtype_mk _
      proj_map := fun _ => rfl
      map_act := fun p u => Subtype.ext (Prod.ext (α.proj_act p u) (h.map_act p u))
      map_smul := fun u p => Subtype.ext (Prod.ext (α.proj_smul u p) (h.map_smul u p)) }
  obtain ⟨E, hE, hDE⟩ := exists_inverse hD IsHomeomorph.id
  refine ⟨μ₁.mapTarget hE fun q => ?_, rfl, rfl, fun p q => ?_⟩
  · exact ((IsHomeomorph.id.homeomorph (id : Y → Y)).symm_apply_apply (f.1 q)).symm
  · exact (congrArg (fun r : (β.along i).PullbackFrames e => r.1.2.out) (hDE (μ₁.frame p q)) :)

end maps

section tensor

variable (A : Type*) [AddCommGroup A] {a b k : ℕ}

/-- The **tensor of the classes of two sets of circles** as one of those of all circles. -/
def joinTensor (e : Fin a ⊕ Fin b ≃ Fin k) :
    (⨂[ℤ]^a A) →ₗ[ℤ] (⨂[ℤ]^b A) →ₗ[ℤ] ⨂[ℤ]^k A :=
  (TensorProduct.mk ℤ (⨂[ℤ]^a A) (⨂[ℤ]^b A)).compr₂
    ((PiTensorProduct.tmulEquiv ℤ A).trans (PiTensorProduct.reindex ℤ (fun _ => A) e)).toLinearMap

/-- Tensors of products of classes. -/
theorem joinTensor_tprod (e : Fin a ⊕ Fin b ≃ Fin k) (x : Fin a → A) (y : Fin b → A) :
    joinTensor A e (PiTensorProduct.tprod ℤ x) (PiTensorProduct.tprod ℤ y) =
      PiTensorProduct.tprod ℤ fun c => Sum.elim x y (e.symm c) :=
  (congrArg (PiTensorProduct.reindex ℤ (fun _ => A) e)
    (PiTensorProduct.tmulEquiv_apply ℤ A x y)).trans (PiTensorProduct.reindex_tprod e _)

end tensor

section circles

variable {G Γ Y₁ Y₂ Y K P A₁ A₂ A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group Γ] [TopologicalSpace Γ]
  [TopologicalSpace Y₁] [MulAction Γ Y₁] [ContinuousSMul Γ Y₁]
  [TopologicalSpace Y₂] [MulAction Γ Y₂] [ContinuousSMul Γ Y₂]
  [TopologicalSpace Y] [MulAction Γ Y] [ContinuousSMul Γ Y]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace A₁] [MulAction Γ A₁]
  [TopologicalSpace A₂] [MulAction Γ A₂] [TopologicalSpace A] [MulAction Γ A]
  {τ : CompactOperatorBundle G (Conjugation G) K P} {d a b k : ℕ}
  {α₁ : CompactOperatorBundle Γ Y₁ K A₁} {α₂ : CompactOperatorBundle Γ Y₂ K A₂}
  {α : CompactOperatorBundle Γ Y K A}

/-- **Products of classes pulled back from circles.** -/
theorem exists_pulledRegroup {M : K →ₗ[ℂ] K →ₗ[ℂ] K}
    (hM : ∀ v v' w w', inner ℂ (M v w) (M v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (Set.range fun q : K × K => M q.1 q.2)).topologicalClosure = ⊤)
    (T : PowerSystem τ d) {φ₁ : Γ →ₜ* (Fin a → G)} {φ₂ : Γ →ₜ* (Fin b → G)}
    {φ : Γ →ₜ* (Fin k → G)} (e : Fin a ⊕ Fin b ≃ Fin k)
    (he₁ : ∀ γ i, φ γ (e (.inl i)) = φ₁ γ i) (he₂ : ∀ γ i, φ γ (e (.inr i)) = φ₂ γ i)
    {g₁ : Y₁ → CirclePower G d a} {F₁ : A₁ → T.Frames a}
    (h₁ : IsBundleMapAlong φ₁.toMonoidHom α₁ (T.twisting a) g₁ F₁) (hg₁ : IsProperMap g₁)
    {g₂ : Y₂ → CirclePower G d b} {F₂ : A₂ → T.Frames b}
    (h₂ : IsBundleMapAlong φ₂.toMonoidHom α₂ (T.twisting b) g₂ F₂) (hg₂ : IsProperMap g₂)
    {g : Y → CirclePower G d k} {F : A → T.Frames k}
    (h : IsBundleMapAlong φ.toMonoidHom α (T.twisting k) g F) (hg : IsProperMap g)
    {f : EquivariantMap Γ (Y₁ × Y₂) Y} (hf : IsHomeomorph f.1)
    (hgf : ∀ q c, g (f.1 q) c = Sum.elim (g₁ q.1) (g₂ q.2) (e.symm c)) :
    ∃ μ : Pairing α₁ α₂ α f, ∀ {x y z u v w}, T.IsPowerClass a x u → T.IsPowerClass b y v →
      T.IsPowerClass k z w → (∀ i, z (e (.inl i)) = x i) → (∀ i, z (e (.inr i)) = y i) →
        μ.IsProduct (h₁.pullClass hg₁ (map_continuous φ₁) u.val)
          (h₂.pullClass hg₂ (map_continuous φ₂) v.val)
          (h.pullClass hg (map_continuous φ) w.val) := by
  obtain ⟨μ₀, hμ₀⟩ := exists_regroup T hM hd φ₁ φ₂ φ e he₁ he₂
  have key : ∀ {j : ℕ} {χ : Γ →ₜ* (Fin j → G)} {Z B : Type} [TopologicalSpace Z] [MulAction Γ Z]
      [ContinuousSMul Γ Z] [TopologicalSpace B] [MulAction Γ B] {β : CompactOperatorBundle Γ Z K B}
      {r : Z → CirclePower G d j} {R : B → T.Frames j}
      (hβ : IsBundleMapAlong χ.toMonoidHom β (T.twisting j) r R) (hr : IsProperMap r),
      ∃ hβ' : IsBundleMapAlong (MonoidHom.id Γ) β ((T.twisting j).along χ)
        (fun z => Along.mk χ (r z)) (fun q => Along.mk χ (R q)),
        ∀ z : equivariantK0 (T.twisting j).action,
          hβ'.pullClass hr continuous_id ((T.twisting j).alongK0 χ z) =
            hβ.pullClass hr (map_continuous χ) z := by
    intro j χ Z B _ _ _ _ _ β r R hβ hr
    have hβ' : IsBundleMapAlong (MonoidHom.id Γ) β ((T.twisting j).along χ)
        (fun z => Along.mk χ (r z)) (fun q => Along.mk χ (R q)) :=
      ⟨hβ.continuous_map, hβ.proj_map, hβ.map_act, hβ.map_smul⟩
    refine ⟨hβ', fun z => ?_⟩
    rw [← pullClass_along]
    exact ((T.twisting j).isBundleMapAlong_along χ).pullClass_pullClass isProperMap_id
      (map_continuous χ) hβ' hr continuous_id hβ hr (map_continuous χ) (fun _ => rfl)
        (fun _ => rfl) z
  obtain ⟨h₁', hh₁⟩ := key h₁ hg₁
  obtain ⟨h₂', hh₂⟩ := key h₂ hg₂
  obtain ⟨h', hh⟩ := key h hg
  obtain ⟨μ, hl, hr, hμ⟩ := exists_pairing_of_maps μ₀ h₁' h₂' h' hg.continuous (f := f)
    fun q => funext (hgf q)
  refine ⟨μ, fun {x y z u v w} hu hv hw hx hy => ?_⟩
  exact (hμ₀ hu hv hw hx hy).pullClass_eq hf hl hr hμ (hh₁ _) (hh₂ _) (hh _)

/-- **Products of tensors of classes** pulled back from circles. -/
theorem exists_tensorPairing {M : K →ₗ[ℂ] K →ₗ[ℂ] K}
    (hM : ∀ v v' w w', inner ℂ (M v w) (M v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (Set.range fun q : K × K => M q.1 q.2)).topologicalClosure = ⊤)
    (T : PowerSystem τ d) (Ψ : ∀ k, (⨂[ℤ]^k (τ.TwistedKDegree d)) ≃+ T.CirclesK k)
    (hΨ : ∀ k x, T.IsPowerClass k x (Ψ k (PiTensorProduct.tprod ℤ x)))
    {φ₁ : Γ →ₜ* (Fin a → G)} {φ₂ : Γ →ₜ* (Fin b → G)} {φ : Γ →ₜ* (Fin k → G)}
    (e : Fin a ⊕ Fin b ≃ Fin k)
    (he₁ : ∀ γ i, φ γ (e (.inl i)) = φ₁ γ i) (he₂ : ∀ γ i, φ γ (e (.inr i)) = φ₂ γ i)
    {g₁ : Y₁ → CirclePower G d a} {F₁ : A₁ → T.Frames a}
    (h₁ : IsBundleMapAlong φ₁.toMonoidHom α₁ (T.twisting a) g₁ F₁) (hg₁ : IsProperMap g₁)
    {g₂ : Y₂ → CirclePower G d b} {F₂ : A₂ → T.Frames b}
    (h₂ : IsBundleMapAlong φ₂.toMonoidHom α₂ (T.twisting b) g₂ F₂) (hg₂ : IsProperMap g₂)
    {g : Y → CirclePower G d k} {F : A → T.Frames k}
    (h : IsBundleMapAlong φ.toMonoidHom α (T.twisting k) g F) (hg : IsProperMap g)
    {f : EquivariantMap Γ (Y₁ × Y₂) Y} (hf : IsHomeomorph f.1)
    (hgf : ∀ q c, g (f.1 q) c = Sum.elim (g₁ q.1) (g₂ q.2) (e.symm c)) :
    ∃ μ : Pairing α₁ α₂ α f, ∀ t₁ t₂,
      μ.IsProduct (h₁.pullClass hg₁ (map_continuous φ₁) (Ψ a t₁).val)
        (h₂.pullClass hg₂ (map_continuous φ₂) (Ψ b t₂).val)
        (h.pullClass hg (map_continuous φ)
          (Ψ k (joinTensor (τ.TwistedKDegree d) e t₁ t₂)).val) := by
  obtain ⟨μ, hμ⟩ := exists_pulledRegroup hM hd T e he₁ he₂ h₁ hg₁ h₂ hg₂ h hg hf hgf
  let V : ∀ j, T.CirclesK j →+ equivariantK0 (T.twisting j).action := fun j =>
    { toFun := PowerSystem.CirclesK.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let E₁ := (h₁.pullClass hg₁ (map_continuous φ₁)).comp ((V a).comp (Ψ a).toAddMonoidHom)
  let E₂ := (h₂.pullClass hg₂ (map_continuous φ₂)).comp ((V b).comp (Ψ b).toAddMonoidHom)
  let E := (h.pullClass hg (map_continuous φ)).comp ((V k).comp (Ψ k).toAddMonoidHom)
  change ∃ μ : Pairing α₁ α₂ α f, ∀ t₁ t₂,
    μ.IsProduct (E₁ t₁) (E₂ t₂) (E (joinTensor (τ.TwistedKDegree d) e t₁ t₂))
  refine ⟨μ, fun t₁ t₂ => ?_⟩
  induction t₁ using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    rw [map_zsmul, map_zsmul, LinearMap.smul_apply, map_zsmul]
    refine Pairing.IsProduct.zsmul_fst ?_ r
    induction t₂ using PiTensorProduct.induction_on with
    | smul_tprod r y =>
      rw [map_zsmul, map_zsmul, map_zsmul, joinTensor_tprod]
      exact Pairing.IsProduct.zsmul_snd (hμ (hΨ a x) (hΨ b y) (hΨ k _)
        (fun i => by rw [e.symm_apply_apply]; rfl) fun i => by rw [e.symm_apply_apply]; rfl) r
    | add s t hs ht =>
      rw [map_add, map_add, map_add]
      exact hs.add_right ht
  | add s t hs ht =>
    rw [map_add, map_add, LinearMap.add_apply, map_add]
    exact hs.add_left ht

end circles

end FurtherNotions.SurfaceComponents
