/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.ClassPullback
import Canon.Lemmas.FurtherNotions.SurfaceComponents.FirstComponent
import Canon.Lemmas.FurtherNotions.SurfaceComponents.PulledPairing
import Canon.Lemmas.FurtherProofs.PushForward.Localise.Basic
import Canon.Lemmas.FurtherProofs.PushPull.Theory.Components

/-!
# Exterior products over the first component of a surface

Products of classes pulled back to the first component of a surface and to the others are pulled
back from the incoming circles.

## Main results

* `FurtherNotions.SurfaceComponents.exists_targetPairing`, `exists_sourcePairing`: the products.
-/

noncomputable section

open KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle Topology
open scoped TensorProduct

namespace FurtherNotions.SurfaceComponents

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section pulled

variable {G Γ Λ Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [Group Λ]
  [TopologicalSpace Λ] [TopologicalSpace Y] [CompactSpace Y] [MulAction Γ Y] [ContinuousSMul Γ Y]
  {a d : ℕ} {φ : Γ →ₜ* (Fin a → G)}
  (h : EquivariantMap Γ Y (Along φ (Fin a → Conjugation G))) {K P : Type} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P} (T : PowerSystem τ d)

/-- Classes pulled back from the circles and restricted to another group. -/
theorem exists_pulledClass_along (ψ : Λ →ₜ* Γ) :
    ∃ (F : Along ψ (((T.twisting a).along φ).PullbackFrames (suspendedMap h d)) → T.Frames a)
      (hF : IsBundleMapAlong (φ.comp ψ).toMonoidHom ((pulledTwisting h T).along ψ) (T.twisting a)
        (fun y => ((suspendedMap h d).1 y.out).out) F)
      (hp : IsProperMap fun y : Along ψ (Y × WithTrivialAction Γ (Fin a → EuclideanSpace ℝ (Fin d)))
        => ((suspendedMap h d).1 y.out).out),
      ∀ z, hF.pullClass hp (map_continuous (φ.comp ψ)) z =
        (pulledTwisting h T).alongK0 ψ (pulledClass h T z) := by
  have h₁ := (T.twisting a).isBundleMapAlong_pullback φ (suspendedMap h d)
  have h₂ := (pulledTwisting h T).isBundleMapAlong_along ψ
  have hF : IsBundleMapAlong (φ.comp ψ).toMonoidHom ((pulledTwisting h T).along ψ) (T.twisting a)
    (fun y => ((suspendedMap h d).1 y.out).out) _ := h₁.comp h₂
  have hp := isProperMap_suspendedMap h (d := d)
  exact ⟨_, hF, hp, fun z => (h₁.pullClass_pullClass hp (map_continuous φ) h₂ isProperMap_id
    (map_continuous ψ) hF hp (map_continuous (φ.comp ψ)) (fun _ => rfl) (fun _ => rfl) z).symm.trans
      ((congrArg _ ((T.twisting a).pullClass_eq_pullbackK0 φ (suspendedMap h d) hp z)).trans
        ((pulledTwisting h T).pullClass_along ψ _))⟩

end pulled

variable {N p q : ℕ} {g a b : Fin (N + 1) → ℕ} (e : (Σ i, Fin (a i)) ≃ Fin p)
  (o : (Σ i, Fin (b i + 1)) ≃ Fin q)

/-- **The product of tensors of the components** is that of the first with the product of those of
the others. -/
theorem join_eq_joinTensor (A : Type*) [AddCommGroup A] (w : ∀ i, ⨂[ℤ]^(b i + 1) A) :
    (⟨N + 1, g, a, b, e, o⟩ : SurfaceType p q).join ℤ A w =
      joinTensor A (splitCircles (c := fun i => b i + 1) o) (w 0)
        ((rest g a b).join ℤ A fun i => w i.succ) := by
  let f : (⨂[ℤ]^(b 0 + 1) A) →ₗ[ℤ]
      MultilinearMap ℤ (fun i : Fin N => ⨂[ℤ]^(b i.succ + 1) A) (⨂[ℤ]^q A) :=
    { toFun := fun x => (joinTensor A (splitCircles (c := fun i => b i + 1) o) x).compMultilinearMap
        ((rest g a b).join ℤ A)
      map_add' := fun x y => by ext; simp
      map_smul' := fun r x => by ext; simp }
  refine DFunLike.congr_fun (PiTensorProduct.multilinearMap_ext
    (f := (⟨N + 1, g, a, b, e, o⟩ : SurfaceType p q).join ℤ A)
    (g := LinearMap.uncurryLeft (M := fun i => ⨂[ℤ]^(b i + 1) A) f) fun x => ?_) w
  change SurfaceType.join _ ℤ A _ = joinTensor A (splitCircles (c := fun i => b i + 1) o)
    (PiTensorProduct.tprod ℤ (x 0))
      ((rest g a b).join ℤ A fun i => PiTensorProduct.tprod ℤ (x i.succ))
  rw [SurfaceType.join_tprod, SurfaceType.join_tprod, joinTensor_tprod]
  refine congrArg _ (funext fun c => ?_)
  obtain ⟨c | c, rfl⟩ := (splitCircles (c := fun i => b i + 1) o).surjective c
  · rw [Equiv.symm_apply_apply]
    exact congrArg (fun s : Σ i, Fin (b i + 1) => x s.1 s.2)
      (symm_splitCircles_inl (c := fun i => b i + 1) o c)
  · rw [Equiv.symm_apply_apply]
    exact congrArg (fun s : Σ i, Fin (b i + 1) => x s.1 s.2)
      (symm_splitCircles_inr (c := fun i => b i + 1) o c)

variable (G : Type) [Group G] [TopologicalSpace G]

section targets

variable (d : ℕ)

/-- Flat connections on the outgoing circles of the first component and on those of the others are
those on the outgoing circles of the surface. -/
def joinTargets : EquivariantMap (Fin q → G)
    (Along (firstHom o G) (CirclePower G d (b 0 + 1)) ×
      Along (restHom o G) (CirclePower G d (∑ i : Fin N, (b i.succ + 1)))) (CirclePower G d q) :=
  ⟨(joinCircles (firstHom o G) (restHom o G) (ContinuousMonoidHom.id (Fin q → G))
    (splitCircles (c := fun i => b i + 1) o) (fun _ _ => rfl) fun _ _ => rfl).1,
      (joinCircles (firstHom o G) (restHom o G) (ContinuousMonoidHom.id (Fin q → G))
        (splitCircles (c := fun i => b i + 1) o) (fun _ _ => rfl) fun _ _ => rfl).2⟩

/-- Every family of connections on the outgoing circles is given by them. -/
theorem isHomeomorph_joinTargets : IsHomeomorph (joinTargets o G d).1 :=
  isHomeomorph_joinCircles (firstHom o G) (restHom o G) (ContinuousMonoidHom.id (Fin q → G))
    (splitCircles (c := fun i => b i + 1) o) (fun _ _ => rfl) fun _ _ => rfl

end targets

variable {G} [IsTopologicalGroup G] [CompactSpace G] {K P : Type}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P} {d : ℕ}
  {M : K →ₗ[ℂ] K →ₗ[ℂ] K}

/-- **Products of classes on the outgoing circles** of the first component and the others. -/
theorem exists_targetPairing
    (hM : ∀ v v' w w', inner ℂ (M v w) (M v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (Set.range fun q : K × K => M q.1 q.2)).topologicalClosure = ⊤)
    (T : PowerSystem τ d) (Ψ : ∀ k, (⨂[ℤ]^k (τ.TwistedKDegree d)) ≃+ T.CirclesK k)
    (hΨ : ∀ k x, T.IsPowerClass k x (Ψ k (PiTensorProduct.tprod ℤ x))) :
    ∃ ν : Pairing ((T.twisting (b 0 + 1)).along (firstHom o G))
        ((T.twisting (∑ i : Fin N, (b i.succ + 1))).along (restHom o G)) (T.twisting q)
        (joinTargets o G d),
      ∀ t₁ t₂, ν.IsProduct ((T.twisting (b 0 + 1)).alongK0 (firstHom o G) (Ψ _ t₁).val)
        ((T.twisting (∑ i : Fin N, (b i.succ + 1))).alongK0 (restHom o G) (Ψ _ t₂).val)
        (Ψ q (joinTensor (τ.TwistedKDegree d)
          (splitCircles (c := fun i => b i + 1) o) t₁ t₂)).val := by
  have hF : IsBundleMapAlong (ContinuousMonoidHom.id (Fin q → G)).toMonoidHom (T.twisting q)
    (T.twisting q) id id := ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have key := exists_tensorPairing hM hd T Ψ hΨ (splitCircles (c := fun i => b i + 1) o)
    (fun _ _ => rfl) (fun _ _ => rfl)
    ((T.twisting (b 0 + 1)).isBundleMapAlong_along (firstHom o G)) isProperMap_id
    ((T.twisting (∑ i : Fin N, (b i.succ + 1))).isBundleMapAlong_along (restHom o G)) isProperMap_id
    hF isProperMap_id (isHomeomorph_joinTargets o G d) fun _ _ => rfl
  obtain ⟨ν, hν⟩ := key
  exact ⟨ν, fun t₁ t₂ => (congr (congrArg₂ ν.IsProduct (pullClass_along _ _ _)
    (pullClass_along _ _ _)) (pullClass_self hF _)).mp (hν t₁ t₂)⟩

variable [T2Space G]

/-- **Products of pulled back classes** of the first component and the others. -/
theorem exists_sourcePairing
    (hM : ∀ v v' w w', inner ℂ (M v w) (M v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (Set.range fun q : K × K => M q.1 q.2)).topologicalClosure = ⊤)
    (T : PowerSystem τ d) (Ψ : ∀ k, (⨂[ℤ]^k (τ.TwistedKDegree d)) ≃+ T.CirclesK k)
    (hΨ : ∀ k x, T.IsPowerClass k x (Ψ k (PiTensorProduct.tprod ℤ x))) :
    ∃ μ : Pairing ((pulledTwisting (SurfaceConnection.inMap G (g 0) (a 0) (b 0)) T).along
        (firstHom o G)) ((pulledTwisting ((rest g a b).inMap G) T).along (restHom o G))
        (pulledTwisting ((⟨N + 1, g, a, b, e, o⟩ : SurfaceType p q).inMap G) T)
        (joinConnections g e o G d),
      ∀ t₁ t₂, μ.IsProduct
        ((pulledTwisting (SurfaceConnection.inMap G (g 0) (a 0) (b 0)) T).alongK0 (firstHom o G)
          (pulledClass (SurfaceConnection.inMap G (g 0) (a 0) (b 0)) T (Ψ _ t₁).val))
        ((pulledTwisting ((rest g a b).inMap G) T).alongK0 (restHom o G)
          (pulledClass ((rest g a b).inMap G) T (Ψ _ t₂).val))
        (pulledClass ((⟨N + 1, g, a, b, e, o⟩ : SurfaceType p q).inMap G) T
          (Ψ p (joinTensor (τ.TwistedKDegree d) (splitCircles e) t₁ t₂)).val) := by
  have h₁ := exists_pulledClass_along (SurfaceConnection.inMap G (g 0) (a 0) (b 0)) T (firstHom o G)
  obtain ⟨F₁, hF₁, hp₁, h₁⟩ := h₁
  have h₂ := exists_pulledClass_along ((rest g a b).inMap G) T (restHom o G)
  obtain ⟨F₂, hF₂, hp₂, h₂⟩ := h₂
  have hF := (T.twisting p).isBundleMapAlong_pullback _
    (suspendedMap ((⟨N + 1, g, a, b, e, o⟩ : SurfaceType p q).inMap G) d)
  have hp := isProperMap_suspendedMap (d := d) ((⟨N + 1, g, a, b, e, o⟩ : SurfaceType p q).inMap G)
  have key := exists_tensorPairing hM hd T Ψ hΨ (splitCircles e)
    (fun γ i => congrArg (fun s : Σ i, Fin (a i) => γ (o ⟨s.1, 0⟩)) (symm_splitCircles_inl e i))
    (fun γ i => (congrArg (fun s : Σ i, Fin (a i) => γ (o ⟨s.1, 0⟩))
      (symm_splitCircles_inr e i)).trans (congrArg γ
        (splitCircles_inr (c := fun i => b i + 1) o (finSigmaFinEquiv.symm i).1 0).symm))
    hF₁ hp₁ hF₂ hp₂ hF hp (isHomeomorph_joinConnections e o G d)
    (suspendedMap_joinConnections e o G d)
  obtain ⟨μ, hμ⟩ := key
  exact ⟨μ, fun t₁ t₂ => (congr (congrArg₂ μ.IsProduct (h₁ (Ψ _ t₁).val) (h₂ (Ψ _ t₂).val))
    ((T.twisting p).pullClass_eq_pullbackK0 _ _ hp _)).mp (hμ t₁ t₂)⟩

end FurtherNotions.SurfaceComponents
