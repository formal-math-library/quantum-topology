/-
Free actions of the circle on parts of a manifold.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.CircleClosure

/-!
# Free actions of the circle on parts of a 3-manifold

Free actions are carried along embeddings, restricted to invariant parts and put together.

## Main results

* `FurtherProofs.InstantonKnot.exists_isFreeCircleAction_image`: the action carried along a map.
* `FurtherProofs.InstantonKnot.IsFreeCircleAction.mono`: the action on an invariant part.
* `FurtherProofs.InstantonKnot.IsFreeCircleAction.union`: two actions which agree.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- A free action of the circle is carried along an injective local diffeomorphism. -/
theorem exists_isFreeCircleAction_image {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    {φ : Circle → X → X} {U : Set X} (hU : IsOpen U) (hne : U.Nonempty)
    (hmaps : ∀ c, MapsTo (φ c) U U) (hone : ∀ x ∈ U, φ 1 x = x)
    (hmul : ∀ b c, ∀ x ∈ U, φ (b * c) x = φ b (φ c x)) (hfree : ∀ c, ∀ x ∈ U, φ c x = x → c = 1)
    (hφ : ContMDiffOn ((𝓡 1).prod J) J ∞ (fun p : Circle × X => φ p.1 p.2) (univ ×ˢ U)) {f : X → Y}
    (hf : ∀ x ∈ U, IsLocalDiffeomorphAt J (𝓡 3) ∞ f x) (hinj : InjOn f U) :
    ∃ rot : Circle → Y → Y, IsFreeCircleAction rot (f '' U) ∧
      ∀ c, ∀ x ∈ U, rot c (f x) = f (φ c x) := by
  have : Nonempty X := hne.to_subtype.map Subtype.val
  have hinv : ∀ x ∈ U, invFunOn f U (f x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  have hrot : ∀ c : Circle, ∀ x ∈ U, f (φ c (invFunOn f U (f x))) = f (φ c x) := fun c x hx => by
    rw [hinv x hx]
  refine ⟨fun c y => f (φ c (invFunOn f U y)), ⟨?_, ?_, ?_, ?_, ?_⟩, hrot⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, hmaps c hx, (hrot c x hx).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hrot 1 x hx, hone x hx]
  · rintro b c _ ⟨x, hx, rfl⟩
    rw [hrot c x hx, hrot b _ (hmaps c hx), hinv x hx, hmul b c x hx]
  · rintro c _ ⟨x, hx, rfl⟩ h
    rw [hrot c x hx] at h
    exact hfree c x hx (hinj (hmaps c hx) hx h)
  · rintro ⟨c, _⟩ ⟨-, x, hx, rfl⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h1 : ContMDiffAt (𝓡 3) J ∞ (invFunOn f U) (f x) :=
      (Manifold.isLocalDiffeomorphAt_invFunOn hU hinj hx (hf x hx)).contMDiffAt
    have h2 : ContMDiffAt ((𝓡 1).prod (𝓡 3)) J ∞ (fun q : Circle × Y => invFunOn f U q.2)
        (c, f x) :=
      ContMDiffAt.comp (c, f x) (g := invFunOn f U) h1 contMDiffAt_snd
    have h3 : ContMDiffAt ((𝓡 1).prod (𝓡 3)) J ∞
        (fun q : Circle × Y => φ q.1 (invFunOn f U q.2)) (c, f x) :=
      ContMDiffAt.comp (c, f x) (g := fun q : Circle × X => φ q.1 q.2)
        (by
          rw [show invFunOn f U (c, f x).2 = x from hinv x hx]
          exact hφ.contMDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ c, hx⟩))
        (contMDiffAt_fst.prodMk h2)
    exact ContMDiffAt.comp (c, f x) (g := f)
      (by simpa only [hinv x hx] using (hf _ (hmaps c hx)).contMDiffAt) h3

variable {act act₁ act₂ : Circle → Y → Y} {U U₁ U₂ : Set Y}

/-- A free action on an invariant part. -/
theorem IsFreeCircleAction.mono (h : IsFreeCircleAction act U₁) (hU : U ⊆ U₁)
    (hmaps : ∀ c, MapsTo (act c) U U) : IsFreeCircleAction act U where
  mapsTo := hmaps
  one y hy := h.one y (hU hy)
  mul b c y hy := h.mul b c y (hU hy)
  free c y hy := h.free c y (hU hy)
  contMDiffOn := h.contMDiffOn.mono (prod_mono_right hU)

/-- An action which on two open parts is a free action is one on their union. -/
theorem IsFreeCircleAction.union (h₁ : IsFreeCircleAction act₁ U₁)
    (h₂ : IsFreeCircleAction act₂ U₂) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (e₁ : ∀ c, ∀ y ∈ U₁, act c y = act₁ c y) (e₂ : ∀ c, ∀ y ∈ U₂, act c y = act₂ c y) :
    IsFreeCircleAction act (U₁ ∪ U₂) where
  mapsTo c y hy := hy.imp (fun h => e₁ c y h ▸ h₁.mapsTo c h) fun h => e₂ c y h ▸ h₂.mapsTo c h
  one y hy := hy.elim (fun h => (e₁ 1 y h).trans (h₁.one y h)) fun h =>
    (e₂ 1 y h).trans (h₂.one y h)
  mul b c y hy := by
    rcases hy with h | h
    · rw [e₁ _ y h, e₁ _ y h, e₁ _ _ (h₁.mapsTo c h), h₁.mul b c y h]
    · rw [e₂ _ y h, e₂ _ y h, e₂ _ _ (h₂.mapsTo c h), h₂.mul b c y h]
  free c y hy e := hy.elim (fun h => h₁.free c y h ((e₁ c y h).symm.trans e)) fun h =>
    h₂.free c y h ((e₂ c y h).symm.trans e)
  contMDiffOn := by
    rw [prod_union]
    exact (h₁.contMDiffOn.congr fun p hp => e₁ p.1 p.2 hp.2).union_of_isOpen
      (h₂.contMDiffOn.congr fun p hp => e₂ p.1 p.2 hp.2) (isOpen_univ.prod hU₁)
      (isOpen_univ.prod hU₂)

end FurtherProofs.InstantonKnot
