/-
Chain maps with a right inverse up to homotopy whose kernel lies behind an endomorphism.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.HomotopyInverses
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Extension

/-!
# Maps that split off an endomorphism

A chain map splits off an endomorphism when it has a right inverse up to homotopy, the identity is
the sum of the composite in the other order and a map through the endomorphism, and the endomorphism
after the right inverse can be undone.  Chain maps that the endomorphism kills then factor through
the map.  This is so for maps of a split extension that are equivalences on the subcomplex, when the
endomorphism takes the subcomplex to the quotient.

## Main definitions

* `FurtherProofs.FloerNaturality.SplitsOff`: the property.

## Main results

* `FurtherProofs.FloerNaturality.IsSplitExtension.splitsOff`: extensions.
* `FurtherProofs.FloerNaturality.SplitsOff.of_square`: equivalent complexes.
* `FurtherProofs.FloerNaturality.SplitsOff.exists_factor`: the factorisation.
* `FurtherProofs.FloerNaturality.SplitsOff.exists_comp_id`: the endomorphism after a right inverse
  can be undone.
-/

open FloerAnalysis

namespace FurtherProofs.FloerNaturality

variable {R M N M' N' L : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N'] [AddCommGroup L]
  [Module R L] {U δ a : Module.End R M} {V ε : Module.End R N} {U' δ' a' : Module.End R M'}
  {V' ε' : Module.End R N'} {W η : Module.End R L} {f : M →ₗ[R] N} {f' : M' →ₗ[R] N'}

/-- The chain map `f` has a right inverse up to homotopy, the identity is the sum of the composite
in the other order and a map through `a`, and `a` after the right inverse has a left inverse. -/
def SplitsOff (U δ a : Module.End R M) (V ε : Module.End R N) (f : M →ₗ[R] N) : Prop :=
  IsEquivariantChainMap U δ V ε f ∧ ∃ (e : N →ₗ[R] M) (s : Module.End R M) (p : M →ₗ[R] N),
    IsEquivariantChainMap V ε U δ e ∧ IsEquivariantChainMap U δ U δ s ∧
    IsEquivariantChainMap U δ V ε p ∧ AreEquivariantlyHomotopic V ε V ε (f ∘ₗ e) LinearMap.id ∧
    AreEquivariantlyHomotopic V ε V ε (p ∘ₗ (a ∘ₗ e)) LinearMap.id ∧
    AreEquivariantlyHomotopic U δ U δ LinearMap.id (e ∘ₗ f + a ∘ₗ s)

/-- **A map of an extension** that is an equivalence on the subcomplex splits off an endomorphism
that takes the subcomplex to the quotient and that it makes null homotopic. -/
theorem IsSplitExtension.splitsOff {ι : L →ₗ[R] M} {π : M →ₗ[R] L}
    (h : IsSplitExtension W η U δ W η ι π) (hδ : δ ∘ₗ δ = 0) (hU : δ ∘ₗ U = U ∘ₗ δ)
    (hf : IsEquivariantChainMap U δ V ε f) (hι : HasHomotopyInverse W η V ε (f ∘ₗ ι))
    (ha : IsEquivariantChainMap U δ U δ a) (hπ : π ∘ₗ (a ∘ₗ ι) = LinearMap.id)
    {b : Module.End R N} (hb : AreEquivariantlyHomotopic V ε V ε b 0)
    (hab : AreEquivariantlyHomotopic U δ V ε (b ∘ₗ f) (f ∘ₗ a)) : SplitsOff U δ a V ε f := by
  obtain ⟨g, -, hg, h₁, h₂⟩ := hι
  have hs := h.inclusion.comp h.projection
  refine ⟨hf, ι ∘ₗ g, ι ∘ₗ π, f ∘ₗ ι ∘ₗ π, h.inclusion.comp hg, hs, hf.comp hs, h₂, ?_, ?_⟩
  · have e : (f ∘ₗ ι ∘ₗ π) ∘ₗ (a ∘ₗ ι ∘ₗ g) = f ∘ₗ ι ∘ₗ (π ∘ₗ (a ∘ₗ ι)) ∘ₗ g := rfl
    rw [e, hπ, LinearMap.id_comp]
    exact h₂
  refine h.id_areEquivariantlyHomotopic hf hg h₁ hδ hU h₂ ha (b := LinearMap.id) .id ?_ ?_
  · rw [LinearMap.comp_id, hπ]
    exact IsEquivariantChainMap.id.homotopic
  · rw [← LinearMap.comp_assoc]
    refine (hab.symm.comp_right h.inclusion).trans ?_
    simpa using (hb.comp_right hf).comp_right h.inclusion

namespace SplitsOff

/-- **Equivalent complexes**: a map with a square of equivalences splits off as well. -/
theorem of_square (h : SplitsOff U δ a V ε f) {j : M →ₗ[R] M'} {k : N →ₗ[R] N'}
    (hj : HasHomotopyInverse U δ U' δ' j) (hk : HasHomotopyInverse V ε V' ε' k)
    (hf' : IsEquivariantChainMap U' δ' V' ε' f')
    (hkf : AreEquivariantlyHomotopic U δ V' ε' (k ∘ₗ f) (f' ∘ₗ j))
    (ha₀ : IsEquivariantChainMap U δ U δ a)
    (ha : AreEquivariantlyHomotopic U δ U' δ' (a' ∘ₗ j) (j ∘ₗ a)) :
    SplitsOff U' δ' a' V' ε' f' := by
  obtain ⟨hf, e, s, p, he, hs, hp, h₁, h₀, h₂⟩ := h
  obtain ⟨j', hj, hj', i₁, i₂⟩ := hj
  obtain ⟨k', hk, hk', l₁, l₂⟩ := hk
  refine ⟨hf', j ∘ₗ e ∘ₗ k', j ∘ₗ s ∘ₗ j', k ∘ₗ p ∘ₗ j', hj.comp (he.comp hk'),
    hj.comp (hs.comp hj'), hk.comp (hp.comp hj'), ?_, ?_, ?_⟩
  · have e₁ := hkf.symm.comp_right (he.comp hk')
    have e₂ := (h₁.comp_right hk').comp_left hk
    simp only [LinearMap.comp_assoc, LinearMap.id_comp] at e₁ e₂ ⊢
    exact e₁.trans (e₂.trans l₂)
  · have e₁ := (ha.comp_right (he.comp hk')).comp_left (hk.comp (hp.comp hj'))
    have e₂ := (i₁.comp_right (ha₀.comp (he.comp hk'))).comp_left (hk.comp hp)
    have e₃ := (h₀.comp_right hk').comp_left hk
    simp only [LinearMap.comp_assoc, LinearMap.id_comp] at e₁ e₂ e₃ ⊢
    exact e₁.trans (e₂.trans (e₃.trans l₂))
  · -- the first summand
    have e₁ : AreEquivariantlyHomotopic U' δ' V ε (f ∘ₗ j') (k' ∘ₗ f') := by
      have h₃ := l₁.symm.comp_right (hf.comp hj')
      have h₄ := (hkf.comp_right hj').comp_left hk'
      have h₅ := i₂.comp_left (hk'.comp hf')
      simp only [LinearMap.comp_assoc, LinearMap.id_comp, LinearMap.comp_id] at h₃ h₄ h₅
      exact h₃.trans (h₄.trans h₅)
    have e₂ := (h₂.comp_right hj').comp_left hj
    have e₃ := (e₁.comp_left (hj.comp he)).add (ha.symm.comp_right (hs.comp hj'))
    simp only [LinearMap.comp_assoc, LinearMap.id_comp, LinearMap.add_comp,
      LinearMap.comp_add] at e₂ e₃ ⊢
    exact i₂.symm.trans (e₂.trans e₃)

/-- **The factorisation**: chain maps that the endomorphism kills on one side factor through a map
that splits it off. -/
theorem exists_factor (h : SplitsOff U δ a V ε f) {g : M →ₗ[R] L}
    (hg : IsEquivariantChainMap U δ W η g)
    (hga : AreEquivariantlyHomotopic U δ W η (g ∘ₗ a) 0) :
    ∃ e : N →ₗ[R] M, IsEquivariantChainMap V ε U δ e ∧
      AreEquivariantlyHomotopic V ε V ε (f ∘ₗ e) LinearMap.id ∧
      AreEquivariantlyHomotopic U δ W η g ((g ∘ₗ e) ∘ₗ f) := by
  obtain ⟨hf, e, s, -, he, hs, -, h₁, -, h₂⟩ := h
  refine ⟨e, he, h₁, ?_⟩
  have e₁ := h₂.comp_left hg
  have e₂ := ((hg.comp he).comp hf).homotopic.add (hga.comp_right hs)
  simp only [LinearMap.comp_id, LinearMap.comp_add, LinearMap.comp_assoc, LinearMap.zero_comp,
    add_zero] at e₁ e₂ ⊢
  exact e₁.trans e₂

/-- **The endomorphism after a right inverse** has a left inverse, when its square vanishes. -/
theorem exists_comp_id (h : SplitsOff U δ a V ε f) (ha : IsEquivariantChainMap U δ U δ a)
    (haa : AreEquivariantlyHomotopic U δ U δ (a ∘ₗ a) 0) {e : N →ₗ[R] M}
    (he : IsEquivariantChainMap V ε U δ e)
    (hfe : AreEquivariantlyHomotopic V ε V ε (f ∘ₗ e) LinearMap.id) :
    ∃ p : M →ₗ[R] N, IsEquivariantChainMap U δ V ε p ∧
      AreEquivariantlyHomotopic V ε V ε (p ∘ₗ (a ∘ₗ e)) LinearMap.id := by
  obtain ⟨-, e', s, p, he', hs, hp, -, h₀, h₂⟩ := h
  refine ⟨p, hp, ?_⟩
  have e₁ := (h₂.comp_right he).comp_left (hp.comp ha)
  have e₂ := (hfe.comp_left (hp.comp (ha.comp he'))).add
    ((haa.comp_right (hs.comp he)).comp_left hp)
  simp only [LinearMap.comp_id, LinearMap.id_comp, LinearMap.comp_add, LinearMap.add_comp,
    LinearMap.comp_assoc, LinearMap.zero_comp, LinearMap.comp_zero, add_zero] at e₁ e₂ ⊢
  exact e₁.trans (e₂.trans h₀)

end SplitsOff

end FurtherProofs.FloerNaturality
