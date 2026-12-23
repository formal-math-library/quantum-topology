import Canon.FurtherTheory.StolzTeichner.Bordism

/-!
# The identity bordism is the unit of gluing

A bordism is glued from the identity bordism of a collar and a bordism `B`, on either side, exactly
when it is isometric to `B` by an isometry that is the identity on the collars.

## Main results

* `FurtherTheory.Bordism.exists_isGluing_refl_left_iff`: the identity of the incoming collar;
* `FurtherTheory.Bordism.exists_isGluing_refl_right_iff`: the identity of the outgoing collar.
-/

universe u

open Set Function

namespace FurtherTheory

open CSManifold

namespace Bordism

variable {S : CSManifold.{u}} {Y₀ Y₁ : Collar S}

/-- If the outgoing boundary is everything, only the second piece is left. -/
private theorem bijective_sumElim_iff_of_surjective {A C R T : Type*} {out : A → C}
    (hout : Surjective out) (g₁ : C → T) (g₂ : R → T) :
    Bijective (Sum.elim (fun x : ((range out)ᶜ : Set C) => g₁ x.1) g₂) ↔ Bijective g₂ := by
  have : IsEmpty ((range out)ᶜ : Set C) := ⟨fun x => x.2 (hout x.1)⟩
  exact ((Equiv.emptySum _ R).symm.bijective.of_comp_iff _).symm

/-- If the second piece is the outgoing boundary, only the first piece is left. -/
private theorem bijective_sumElim_iff_of_bijective {A C R T : Type*} {out : A → C}
    (hout : Injective out) {s : A → R} (hs : Bijective s) {g₁ : C → T} {g₂ : R → T}
    (h : ∀ a, g₁ (out a) = g₂ (s a)) :
    Bijective (Sum.elim (fun x : ((range out)ᶜ : Set C) => g₁ x.1) g₂) ↔ Bijective g₁ := by
  classical
  let e : ((range out)ᶜ : Set C) ⊕ R ≃ C :=
    (Equiv.sumCongr (.refl _)
      ((Equiv.ofBijective s hs).symm.trans (Equiv.ofInjective out hout))).trans
        ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl (range out)))
  have he : Sum.elim (fun x : ((range out)ᶜ : Set C) => g₁ x.1) g₂ = g₁ ∘ e := by
    funext x
    obtain x | y := x
    · rfl
    · obtain ⟨a, rfl⟩ := hs.2 y
      exact (h a).symm.trans (congrArg (fun b => g₁ (out b))
        ((Equiv.ofBijective s hs).symm_apply_apply a).symm)
  rw [he]
  exact e.bijective.of_comp_iff g₁

/-- **The identity bordism is a left unit.**  A bordism `B'` is glued from the identity bordism of
the incoming collar of `B` and `B` exactly when `B'` is isometric to `B` by an isometry that is the
identity on the collars. -/
theorem exists_isGluing_refl_left_iff (B B' : Bordism Y₀ Y₁) :
    (∃ g₁ g₂, @IsGluing S Y₀ Y₀ Y₁ (Bordism.refl Y₀) B B' g₁ g₂) ↔
      ∃ φ : Map (.id S) B B', φ.onSource = .id Y₀ ∧ φ.onTarget = .id Y₁ ∧
        Bijective φ.onSurface.toFun := by
  constructor
  · rintro ⟨g₁, g₂, ⟨h₁, h₂⟩, ⟨e₀, e₁, e⟩, hb⟩
    exact ⟨⟨g₂, h₂, .id Y₀, .id Y₁, (Germ.comp_id _).trans (e₀.symm.trans e),
      (Germ.comp_id _).trans e₁.symm⟩, rfl, rfl,
      (bijective_sumElim_iff_of_surjective (surjective_outgoing_refl Y₀) _ _).1 hb⟩
  · rintro ⟨⟨g, hg, _, _, e₀, e₁⟩, rfl, rfl, hb⟩
    have h := isGluing_reflLeft B'
    exact ⟨_, g, ⟨h.1.1, hg⟩, ⟨h.2.1.1, e₁.symm.trans (Germ.comp_id _),
      (h.2.1.1.trans (Germ.comp_id _).symm).trans e₀⟩,
      (bijective_sumElim_iff_of_surjective (surjective_outgoing_refl Y₀) _ _).2 hb⟩

/-- **The identity bordism is a right unit.**  A bordism `B'` is glued from `B` and the identity
bordism of the outgoing collar of `B` exactly when `B'` is isometric to `B` by an isometry that is
the identity on the collars. -/
theorem exists_isGluing_refl_right_iff (B B' : Bordism Y₀ Y₁) :
    (∃ g₁ g₂, @IsGluing S Y₀ Y₁ Y₁ B (Bordism.refl Y₁) B' g₁ g₂) ↔
      ∃ φ : Map (.id S) B B', φ.onSource = .id Y₀ ∧ φ.onTarget = .id Y₁ ∧
        Bijective φ.onSurface.toFun := by
  have hs : Bijective (Bordism.refl Y₁).incoming.toFun :=
    ⟨fun x y e => Subtype.ext (congrArg (fun z => z.1) e), surjective_outgoing_refl Y₁⟩
  constructor
  · rintro ⟨g₁, g₂, ⟨h₁, h₂⟩, ⟨e₀, e₁, e⟩, hb⟩
    exact ⟨⟨g₁, h₁, .id Y₀, .id Y₁, (Germ.comp_id _).trans e₀.symm,
      (Germ.comp_id _).trans (e₁.symm.trans e.symm)⟩, rfl, rfl,
      (bijective_sumElim_iff_of_bijective B.injective_outgoing hs fun a => by
        rw [← Germ.toFun_comp, ← Germ.toFun_comp, e]).1 hb⟩
  · rintro ⟨⟨g, hg, _, _, e₀, e₁⟩, rfl, rfl, hb⟩
    have h := isGluing_reflRight B'
    have e := (e₁.symm.trans (Germ.comp_id _)).trans h.2.1.2.1.symm
    exact ⟨g, _, ⟨hg, h.1.2⟩, ⟨e₀.symm.trans (Germ.comp_id _), h.2.1.2.1, e⟩,
      (bijective_sumElim_iff_of_bijective B.injective_outgoing hs fun a => by
        rw [← Germ.toFun_comp, ← Germ.toFun_comp]
        exact congrArg (fun f => Germ.toFun f a) e).2 hb⟩

end Bordism

end FurtherTheory
