/-
Chain maps with a left inverse up to homotopy whose image complements an endomorphism.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.Cancellation

/-!
# Maps whose image complements an endomorphism

A chain map complements an endomorphism of its target when it has a left inverse up to homotopy, the
identity of the target is the sum of the composite in the other order and a map after the
endomorphism, and the left inverse after the endomorphism has a right inverse.  Chain maps that the
endomorphism kills then factor through the map.  This is so for maps to a split extension that are
equivalences to the quotient, when the endomorphism takes the subcomplex to the quotient.

## Main definitions

* `FurtherProofs.FloerNaturality.IsComplement`: the property.

## Main results

* `FurtherProofs.FloerNaturality.IsSplitExtension.homotopic_of_comp`: maps from an extension are
  compared on the subcomplex and after a map that has a homotopy inverse in the quotient.
* `FurtherProofs.FloerNaturality.IsSplitExtension.isComplement`: extensions.
* `FurtherProofs.FloerNaturality.IsComplement.of_square`: equivalent complexes.
* `FurtherProofs.FloerNaturality.IsComplement.exists_factor`: the factorisation.
* `FurtherProofs.FloerNaturality.IsComplement.exists_comp_id`: a left inverse after the
  endomorphism has a right inverse.
-/

open FloerAnalysis

namespace FurtherProofs.FloerNaturality

variable {R M N M' N' L : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N'] [AddCommGroup L]
  [Module R L] {U δ a : Module.End R M} {V ε : Module.End R N} {U' δ' a' : Module.End R M'}
  {V' ε' : Module.End R N'} {W η : Module.End R L} {f : N →ₗ[R] M} {f' : N' →ₗ[R] M'}

/-- **Maps from an extension** are homotopic when they are so on the subcomplex and after a map that
has a homotopy inverse in the quotient. -/
theorem IsSplitExtension.homotopic_of_comp {C Q X : Type*} [AddCommGroup C] [Module R C]
    [AddCommGroup Q] [Module R Q] [AddCommGroup X] [Module R X] {UC δC : Module.End R C}
    {UQ δQ : Module.End R Q} {UX δX : Module.End R X} {ι : C →ₗ[R] M} {π : M →ₗ[R] Q}
    (h : IsSplitExtension UC δC U δ UQ δQ ι π) (hf : IsEquivariantChainMap V ε U δ f)
    {g : Q →ₗ[R] N} (hg : IsEquivariantChainMap UQ δQ V ε g)
    (hfg : AreEquivariantlyHomotopic UQ δQ UQ δQ (π ∘ₗ (f ∘ₗ g)) LinearMap.id)
    (hδ : δ ∘ₗ δ = 0) (hU : δ ∘ₗ U = U ∘ₗ δ) (hδX : δX ∘ₗ δX = 0) (hUX : δX ∘ₗ UX = UX ∘ₗ δX)
    {φ ψ : M →ₗ[R] X} (hφ : IsEquivariantChainMap U δ UX δX φ)
    (hψ : IsEquivariantChainMap U δ UX δX ψ)
    (hι : AreEquivariantlyHomotopic UC δC UX δX (φ ∘ₗ ι) (ψ ∘ₗ ι))
    (hφf : AreEquivariantlyHomotopic V ε UX δX (φ ∘ₗ f) (ψ ∘ₗ f)) :
    AreEquivariantlyHomotopic U δ UX δX φ ψ := by
  obtain ⟨r, j, hrU, hjU, hr, hj, hs⟩ := h.exists_splitting
  obtain ⟨-, -, P, hPU, hP⟩ := hι
  obtain ⟨-, -, F, hFU, hF⟩ := hφf
  obtain ⟨-, -, G, hGU, hG⟩ := hfg
  refine ⟨hφ, hψ, ?_⟩
  have hi := h.inclusion
  have hpi := h.projection
  simp only [IsEquivariantChainMap, LinearMap.ext_iff, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply] at *
  -- the part of the difference on the quotient
  set D : M →ₗ[R] X := φ - ψ - (δX ∘ₗ P ∘ₗ r + P ∘ₗ r ∘ₗ δ)
  have hD : ∀ x, D x = φ x - ψ x - (δX (P (r x)) + P (r (δ x))) := fun x => rfl
  have hDι : ∀ x, D (ι x) = 0 := fun x => by rw [hD, hP, ← hi.2, hr, hr, sub_self]
  have hDj : ∀ x, D (j (π x)) = D x := fun x => by
    conv_rhs => rw [← hs x, map_add, hDι, zero_add]
  have hDδ : ∀ x, D (δ x) = δX (D x) := fun x => by
    simp only [hD, map_sub, map_add, hφ.2, hψ.2, hδ, hδX, map_zero, zero_add, add_zero]
  have hDU : ∀ x, D (U x) = UX (D x) := fun x => by
    simp only [hD, map_sub, map_add, hφ.1, hψ.1, hPU, hrU, hU, hUX]
  have hDjδ : ∀ q, D (j (δQ q)) = δX (D (j q)) := fun q => by
    rw [← hDδ, ← hDj (δ (j q)), hpi.2, hj]
  have hDf : ∀ n, D (f n) = δX (F n - P (r (f n))) + (F (ε n) - P (r (f (ε n)))) := fun n => by
    rw [hD, hF, map_sub, hf.2]
    abel
  refine ⟨P ∘ₗ r + (F - P ∘ₗ r ∘ₗ f) ∘ₗ g ∘ₗ π - D ∘ₗ j ∘ₗ G ∘ₗ π, fun x => ?_, fun x => ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, map_add, map_sub,
      hPU, hrU, hjU, hFU, hf.1, hg.1, hDU, hGU, hpi.1]
  · have h1 := congrArg (fun q => D (j q)) (hG (π x))
    have h2 := hD x
    simp only [map_sub, map_add, hDj, hDf, hDjδ] at h1
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, map_add, map_sub,
      hpi.2, hg.2] at h1 ⊢
    rw [← eq_sub_iff_add_eq.1 h2, ← sub_sub_cancel _ (D x), h1]
    abel

/-- The chain map `f` has a left inverse up to homotopy, the identity is the sum of the composite in
the other order and a map after `a`, and the left inverse after `a` has a right inverse. -/
def IsComplement (V ε : Module.End R N) (U δ a : Module.End R M) (f : N →ₗ[R] M) : Prop :=
  IsEquivariantChainMap V ε U δ f ∧ ∃ (p : M →ₗ[R] N) (s : Module.End R M) (e : N →ₗ[R] M),
    IsEquivariantChainMap U δ V ε p ∧ IsEquivariantChainMap U δ U δ s ∧
    IsEquivariantChainMap V ε U δ e ∧ AreEquivariantlyHomotopic V ε V ε (p ∘ₗ f) LinearMap.id ∧
    AreEquivariantlyHomotopic V ε V ε (p ∘ₗ (a ∘ₗ e)) LinearMap.id ∧
    AreEquivariantlyHomotopic U δ U δ LinearMap.id (f ∘ₗ p + s ∘ₗ a)

/-- **A map to an extension** that is an equivalence to the quotient complements an endomorphism
that takes the subcomplex to the quotient and that makes it null homotopic. -/
theorem IsSplitExtension.isComplement {ι : L →ₗ[R] M} {π : M →ₗ[R] L}
    (h : IsSplitExtension W η U δ W η ι π) (hδ : δ ∘ₗ δ = 0) (hU : δ ∘ₗ U = U ∘ₗ δ)
    (hf : IsEquivariantChainMap V ε U δ f) (hπf : HasHomotopyInverse V ε W η (π ∘ₗ f))
    (ha : IsEquivariantChainMap U δ U δ a) (hπ : π ∘ₗ (a ∘ₗ ι) = LinearMap.id)
    {b : Module.End R N} (hb : AreEquivariantlyHomotopic V ε V ε b 0)
    (hab : AreEquivariantlyHomotopic V ε U δ (a ∘ₗ f) (f ∘ₗ b)) : IsComplement V ε U δ a f := by
  obtain ⟨g, -, hg, h₁, h₂⟩ := hπf
  have hs := h.inclusion.comp h.projection
  refine ⟨hf, g ∘ₗ π, ι ∘ₗ π, (ι ∘ₗ π) ∘ₗ f, hg.comp h.projection, hs, hs.comp hf, h₁, ?_, ?_⟩
  · have e : (g ∘ₗ π) ∘ₗ (a ∘ₗ ((ι ∘ₗ π) ∘ₗ f)) = g ∘ₗ (π ∘ₗ (a ∘ₗ ι)) ∘ₗ (π ∘ₗ f) := rfl
    rw [e, hπ, LinearMap.id_comp]
    exact h₁
  refine h.homotopic_of_comp hf hg h₂ hδ hU hδ hU .id
    ((hf.comp (hg.comp h.projection)).add (hs.comp ha)) ?_ ?_
  · have e : (f ∘ₗ g ∘ₗ π + (ι ∘ₗ π) ∘ₗ a) ∘ₗ ι = ι := by
      rw [LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc, LinearMap.comp_assoc,
        LinearMap.comp_assoc, h.projection_comp_inclusion, hπ]
      simp
    rw [e, LinearMap.id_comp]
    exact h.inclusion.homotopic
  · have h₃ := h₁.comp_left hf
    have h₄ := (hab.trans (hb.comp_left hf)).comp_left hs
    have h₅ := h₃.add h₄
    simp only [LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_id, LinearMap.comp_zero,
      add_zero, LinearMap.id_comp] at h₅ ⊢
    exact h₅.symm

namespace IsComplement

/-- **Equivalent complexes**: a map with a square of equivalences complements as well. -/
theorem of_square (h : IsComplement V ε U δ a f) {j : M →ₗ[R] M'} {k : N →ₗ[R] N'}
    (hj : HasHomotopyInverse U δ U' δ' j) (hk : HasHomotopyInverse V ε V' ε' k)
    (hf' : IsEquivariantChainMap V' ε' U' δ' f')
    (hkf : AreEquivariantlyHomotopic V ε U' δ' (f' ∘ₗ k) (j ∘ₗ f))
    (ha₀ : IsEquivariantChainMap U δ U δ a) (ha' : IsEquivariantChainMap U' δ' U' δ' a')
    (ha : AreEquivariantlyHomotopic U δ U' δ' (a' ∘ₗ j) (j ∘ₗ a)) :
    IsComplement V' ε' U' δ' a' f' := by
  obtain ⟨hf, p, s, e, hp, hs, he, h₁, h₀, h₂⟩ := h
  obtain ⟨j', hj, hj', i₁, i₂⟩ := hj
  obtain ⟨k', hk, hk', l₁, l₂⟩ := hk
  have hkp := hk.comp (hp.comp hj')
  refine ⟨hf', k ∘ₗ p ∘ₗ j', j ∘ₗ s ∘ₗ j', j ∘ₗ e ∘ₗ k', hkp, hj.comp (hs.comp hj'),
    hj.comp (he.comp hk'), ?_, ?_, ?_⟩
  · have e₁ := (l₂.symm.comp_left hf').comp_left hkp
    have e₂ := (hkf.comp_right hk').comp_left hkp
    have e₃ := (i₁.comp_right (hf.comp hk')).comp_left (hk.comp hp)
    have e₄ := (h₁.comp_right hk').comp_left hk
    simp only [LinearMap.comp_assoc, LinearMap.id_comp, LinearMap.comp_id] at e₁ e₂ e₃ e₄ ⊢
    exact e₁.trans (e₂.trans (e₃.trans (e₄.trans l₂)))
  · have e₁ := (ha.comp_right (he.comp hk')).comp_left hkp
    have e₂ := (i₁.comp_right (ha₀.comp (he.comp hk'))).comp_left (hk.comp hp)
    have e₃ := (h₀.comp_right hk').comp_left hk
    simp only [LinearMap.comp_assoc, LinearMap.id_comp] at e₁ e₂ e₃ ⊢
    exact e₁.trans (e₂.trans (e₃.trans l₂))
  · have e₁ : AreEquivariantlyHomotopic U' δ' U δ (a ∘ₗ j') (j' ∘ₗ a') := by
      have h₃ := i₁.symm.comp_right (ha₀.comp hj')
      have h₄ := (ha.symm.comp_right hj').comp_left hj'
      have h₅ := i₂.comp_left (hj'.comp ha')
      simp only [LinearMap.comp_assoc, LinearMap.id_comp, LinearMap.comp_id] at h₃ h₄ h₅
      exact h₃.trans (h₄.trans h₅)
    have e₂ := (h₂.comp_right hj').comp_left hj
    have e₃ := (hkf.symm.comp_right (hp.comp hj')).add (e₁.comp_left (hj.comp hs))
    simp only [LinearMap.comp_assoc, LinearMap.id_comp, LinearMap.add_comp,
      LinearMap.comp_add] at e₂ e₃ ⊢
    exact i₂.symm.trans (e₂.trans e₃)

/-- **The factorisation**: chain maps that the endomorphism kills on the other side factor through a
map that complements it. -/
theorem exists_factor (h : IsComplement V ε U δ a f) {g : L →ₗ[R] M}
    (hg : IsEquivariantChainMap W η U δ g)
    (hga : AreEquivariantlyHomotopic W η U δ (a ∘ₗ g) 0) :
    ∃ p : M →ₗ[R] N, IsEquivariantChainMap U δ V ε p ∧
      AreEquivariantlyHomotopic V ε V ε (p ∘ₗ f) LinearMap.id ∧
      AreEquivariantlyHomotopic W η U δ g (f ∘ₗ (p ∘ₗ g)) := by
  obtain ⟨hf, p, s, -, hp, hs, -, h₁, -, h₂⟩ := h
  refine ⟨p, hp, h₁, ?_⟩
  have e₁ := h₂.comp_right hg
  have e₂ := (hf.comp (hp.comp hg)).homotopic.add (hga.comp_left hs)
  simp only [LinearMap.id_comp, LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_zero,
    add_zero] at e₁ e₂ ⊢
  exact e₁.trans e₂

/-- **A left inverse after the endomorphism** has a right inverse, when the square of the
endomorphism vanishes. -/
theorem exists_comp_id (h : IsComplement V ε U δ a f) (ha : IsEquivariantChainMap U δ U δ a)
    (haa : AreEquivariantlyHomotopic U δ U δ (a ∘ₗ a) 0) {p : M →ₗ[R] N}
    (hp : IsEquivariantChainMap U δ V ε p)
    (hpf : AreEquivariantlyHomotopic V ε V ε (p ∘ₗ f) LinearMap.id) :
    ∃ e : N →ₗ[R] M, IsEquivariantChainMap V ε U δ e ∧
      AreEquivariantlyHomotopic V ε V ε (p ∘ₗ (a ∘ₗ e)) LinearMap.id := by
  obtain ⟨-, p', s, e, hp', hs, he, -, h₀, h₂⟩ := h
  refine ⟨e, he, ?_⟩
  have e₁ := (h₂.comp_right (ha.comp he)).comp_left hp
  have e₂ := (hpf.comp_right (hp'.comp (ha.comp he))).add
    ((haa.comp_right he).comp_left (hp.comp hs))
  simp only [LinearMap.id_comp, LinearMap.comp_add, LinearMap.add_comp,
    LinearMap.comp_assoc, LinearMap.zero_comp, LinearMap.comp_zero, add_zero] at e₁ e₂ ⊢
  exact e₁.trans (e₂.trans h₀)

end IsComplement

end FurtherProofs.FloerNaturality
