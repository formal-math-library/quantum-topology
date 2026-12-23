import Canon.Lemmas.FurtherTheory.StolzTeichner.FibreTransport

/-!
# Maps of the components of fibres

A space that is covered by the images of two maps has the components that result from those of their
domains.

## Main results

* `FurtherTheory.exists_mapFibre_eq`: functions on the components of a fibre are compatible pairs of
  functions on those of two fibres whose images cover it.
* `FurtherTheory.bijective_mapFibre`, `FurtherTheory.bijective_sumElim_mapFibre`
-/

open TopologicalSpace Set Filter Topology

namespace FurtherTheory

/-- Functions on the components of a space that is covered by the images of two maps are the
compatible pairs of functions on the components of their domains. -/
theorem exists_connectedComponentsMap_eq {K₁ K₂ X T : Type*} [TopologicalSpace K₁]
    [TopologicalSpace K₂] [TopologicalSpace X] [CompactSpace K₁] [CompactSpace K₂]
    [LocallyConnectedSpace K₁] [LocallyConnectedSpace K₂] [T2Space X] {q₁ : K₁ → X} {q₂ : K₂ → X}
    (h₁ : Continuous q₁) (h₂ : Continuous q₂) (hs : Function.Surjective (Sum.elim q₁ q₂))
    (g₁ : ConnectedComponents K₁ → T) (g₂ : ConnectedComponents K₂ → T)
    (hg₁ : ∀ a b, q₁ a = q₁ b → g₁ a = g₁ b) (hg₂ : ∀ a b, q₂ a = q₂ b → g₂ a = g₂ b)
    (hg : ∀ a b, q₁ a = q₂ b → g₁ a = g₂ b) : ∃ u : ConnectedComponents X → T,
      (∀ c, u (h₁.connectedComponentsMap c) = g₁ c) ∧
        ∀ c, u (h₂.connectedComponentsMap c) = g₂ c := by
  have hq := IsQuotientMap.of_surjective_continuous hs (h₁.sumElim h₂)
  let g : K₁ ⊕ K₂ → T := Sum.elim (fun a => g₁ a) fun a => g₂ a
  have hg' (a b) (e : Sum.elim q₁ q₂ a = Sum.elim q₁ q₂ b) : g a = g b := by
    obtain a | a := a <;> obtain b | b := b
    exacts [hg₁ a b e, hg a b e, (hg b a e.symm).symm, hg₂ a b e]
  choose r hr using hs
  have hF (a) : g (r (Sum.elim q₁ q₂ a)) = g a := hg' _ _ (hr _)
  let _ : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  have hc : Continuous (g ∘ r) := hq.continuous_iff.2 ((congrArg Continuous (funext hF)).mpr
    (((continuous_of_discreteTopology (f := g₁)).comp ConnectedComponents.continuous_coe).sumElim
      ((continuous_of_discreteTopology (f := g₂)).comp ConnectedComponents.continuous_coe)))
  refine ⟨hc.connectedComponentsLift, fun c => ?_, fun c => ?_⟩
  · obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
    exact hF (.inl a)
  · obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
    exact hF (.inr a)

variable {X₁ X₂ X S' S : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace X]
  [TopologicalSpace S'] {p₁ : X₁ → S'} {p₂ : X₂ → S'} {p : X → S} [T2Space X]
  {F₁ : X₁ → X} {F₂ : X₂ → X} {f : S' → S}

/-- Functions on the components of a fibre are the compatible pairs of functions on those of two
fibres whose images cover it. -/
theorem exists_mapFibre_eq [T1Space S'] (c₁ : IsFibrewiseConnected p₁) (k₁ : IsProperMap p₁)
    (c₂ : IsFibrewiseConnected p₂) (k₂ : IsProperMap p₂) (h₁ : Continuous F₁) (h₂ : Continuous F₂)
    (e₁ : ∀ x, p (F₁ x) = f (p₁ x)) (e₂ : ∀ x, p (F₂ x) = f (p₂ x)) (t : S')
    (hs : ∀ x, p x = f t → (∃ a, p₁ a = t ∧ F₁ a = x) ∨ ∃ a, p₂ a = t ∧ F₂ a = x) {T : Type*}
    (g₁ : FibreComponents p₁ t → T) (g₂ : FibreComponents p₂ t → T)
    (hg₁ : ∀ a b (ha : p₁ a = t) (hb : p₁ b = t), F₁ a = F₁ b →
      g₁ (fibreComponent a ha) = g₁ (fibreComponent b hb))
    (hg₂ : ∀ a b (ha : p₂ a = t) (hb : p₂ b = t), F₂ a = F₂ b →
      g₂ (fibreComponent a ha) = g₂ (fibreComponent b hb))
    (hg : ∀ a b (ha : p₁ a = t) (hb : p₂ b = t), F₁ a = F₂ b →
      g₁ (fibreComponent a ha) = g₂ (fibreComponent b hb)) :
    ∃ u : FibreComponents p (f t) → T, (∀ c, u (mapFibre h₁ e₁ t c) = g₁ c) ∧
      ∀ c, u (mapFibre h₂ e₂ t c) = g₂ c := by
  have := c₁.locallyConnectedSpace t
  have := c₂.locallyConnectedSpace t
  have := isCompact_iff_compactSpace.1 (k₁.isCompact_preimage (isCompact_singleton (x := t)))
  have := isCompact_iff_compactSpace.1 (k₂.isCompact_preimage (isCompact_singleton (x := t)))
  refine exists_connectedComponentsMap_eq _ _ ?_ g₁ g₂
    (fun a b e => hg₁ a b a.2 b.2 (congrArg Subtype.val e))
    (fun a b e => hg₂ a b a.2 b.2 (congrArg Subtype.val e))
    fun a b e => hg a b a.2 b.2 (congrArg Subtype.val e)
  rintro ⟨x, hx⟩
  rcases hs x hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  exacts [⟨.inl ⟨a, ha⟩, rfl⟩, ⟨.inr ⟨a, ha⟩, rfl⟩]

theorem bijective_sumElim_mapFibre [T1Space S'] (c₁ : IsFibrewiseConnected p₁)
    (k₁ : IsProperMap p₁) (c₂ : IsFibrewiseConnected p₂) (k₂ : IsProperMap p₂) (h₁ : Continuous F₁)
    (h₂ : Continuous F₂) (e₁ : ∀ x, p (F₁ x) = f (p₁ x)) (e₂ : ∀ x, p (F₂ x) = f (p₂ x)) (t : S')
    (hs : ∀ x, p x = f t → (∃ a, p₁ a = t ∧ F₁ a = x) ∨ ∃ a, p₂ a = t ∧ F₂ a = x)
    (hi : Function.Injective (Sum.elim F₁ F₂)) :
    Function.Bijective (Sum.elim (mapFibre h₁ e₁ t) (mapFibre h₂ e₂ t)) := by
  constructor
  · obtain ⟨u, hu₁, hu₂⟩ := exists_mapFibre_eq c₁ k₁ c₂ k₂ h₁ h₂ e₁ e₂ t hs Sum.inl Sum.inr
      (fun a b ha hb e => by
        obtain rfl := Sum.inl_injective (hi (a₁ := .inl a) (a₂ := .inl b) e)
        rfl)
      (fun a b ha hb e => by
        obtain rfl := Sum.inr_injective (hi (a₁ := .inr a) (a₂ := .inr b) e)
        rfl) fun a b _ _ e => (Sum.inl_ne_inr (hi (a₁ := .inl a) (a₂ := .inr b) e)).elim
    refine Function.LeftInverse.injective (g := u) ?_
    rintro (c | c)
    exacts [hu₁ c, hu₂ c]
  · intro c
    obtain ⟨x, hx, rfl⟩ := exists_fibreComponent_eq c
    rcases hs x hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    exacts [⟨.inl (fibreComponent a ha), rfl⟩, ⟨.inr (fibreComponent a ha), rfl⟩]

theorem bijective_mapFibre [T1Space S'] (c₁ : IsFibrewiseConnected p₁) (k₁ : IsProperMap p₁)
    (h₁ : Continuous F₁) (e₁ : ∀ x, p (F₁ x) = f (p₁ x)) (t : S')
    (hs : ∀ x, p x = f t → ∃ a, p₁ a = t ∧ F₁ a = x)
    (hi : ∀ a b, p₁ a = t → p₁ b = t → F₁ a = F₁ b → a = b) :
    Function.Bijective (mapFibre h₁ e₁ t) := by
  have hg (a b) (ha : p₁ a = t) (hb : p₁ b = t) (e : F₁ a = F₁ b) :
      fibreComponent a ha = fibreComponent b hb := by
    obtain rfl := hi a b ha hb e
    rfl
  constructor
  · obtain ⟨u, hu, -⟩ := exists_mapFibre_eq c₁ k₁ c₁ k₁ h₁ h₁ e₁ e₁ t (fun x hx => .inl (hs x hx))
      id id hg hg hg
    exact Function.LeftInverse.injective hu
  · intro c
    obtain ⟨x, hx, rfl⟩ := exists_fibreComponent_eq c
    obtain ⟨a, ha, rfl⟩ := hs x hx
    exact ⟨fibreComponent a ha, rfl⟩

end FurtherTheory
