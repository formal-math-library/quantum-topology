/-
Mates of an isomorphism between left adjoints and the cells it carries to one another.
-/
import Canon.Lemmas.FusionFieldTheory.Powers.CyclicFixed

/-!
# Transposition along two adjunctions with isomorphic left adjoints

An isomorphism between two left adjoints has a mate between the right adjoints. Transposition
along the two adjunctions carries the cells between an identity and composites which correspond
under isomorphisms of the factors to the morphisms which commute with these isomorphisms.

## Main results

* `FusionFieldTheory.exists_mate_transpose`: the mate, with both transpositions.
-/

open CategoryTheory Bicategory

namespace FusionFieldTheory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {d d' : a ⟶ b} {e e' : b ⟶ a}
  (adj : d ⊣ e) (adj' : d' ⊣ e')

/-- A cell between left adjoints at the units is its transpose between the right adjoints. -/
theorem unit_whiskerLeft_transpose (x : d' ⟶ d) :
    adj.unit ≫ d ◁ Extension.compHomIdEquiv adj' e (e ◁ x ≫ adj.counit) =
      adj'.unit ≫ x ▷ e' := by
  have h : Extension.compHomIdEquiv adj' e (e ◁ x ≫ adj.counit) =
      𝟙 _ ⊗≫ e ◁ adj'.unit ⊗≫ e ◁ x ▷ e' ⊗≫ adj.counit ▷ e' ⊗≫ 𝟙 _ := by
    simp [Extension.compHomIdEquiv, Adjunction.homEquiv₂_apply, Iso.refl]
    bicategory
  rw [h]
  calc
    _ = 𝟙 _ ⊗≫ (adj.unit ▷ 𝟙 a ≫ (d ≫ e) ◁ adj'.unit) ⊗≫ d ◁ e ◁ x ▷ e' ⊗≫
        d ◁ adj.counit ▷ e' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ adj'.unit ⊗≫ (adj.unit ▷ d' ≫ (d ≫ e) ◁ x) ▷ e' ⊗≫
        d ◁ adj.counit ▷ e' ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ adj'.unit ⊗≫ x ▷ e' ⊗≫ leftZigzag adj.unit adj.counit ▷ e' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [adj.left_triangle]; bicategory

/-- **The mate.** An isomorphism of left adjoints has a mate between the right adjoints, and cells
which correspond under isomorphisms of the factors transpose to commuting morphisms. -/
theorem exists_mate_transpose (c : d ≅ d') :
    ∃ c' : e ≅ e', ∀ {h h' : b ⟶ a} (ν : h ≅ h'),
      (∀ (θ : 𝟙 a ⟶ d ≫ h) (θ' : 𝟙 a ⟶ d' ≫ h'), θ ≫ c.hom ▷ h ≫ d' ◁ ν.hom = θ' ↔
        Extension.idHomCompEquiv adj h θ ≫ ν.hom =
          c'.hom ≫ Extension.idHomCompEquiv adj' h' θ') ∧
      ∀ (θ : h ≫ d ⟶ 𝟙 b) (θ' : h' ≫ d' ⟶ 𝟙 b), ν.hom ▷ d ≫ h' ◁ c.hom ≫ θ' = θ ↔
        Extension.compHomIdEquiv adj h θ ≫ c'.hom =
          ν.hom ≫ Extension.compHomIdEquiv adj' h' θ' := by
  let m := Extension.compHomIdEquiv adj' e (e ◁ c.inv ≫ adj.counit)
  let m' := Extension.compHomIdEquiv adj e' (e' ◁ c.hom ≫ adj'.counit)
  have hm : m ▷ d' ≫ adj'.counit = e ◁ c.inv ≫ adj.counit :=
    (compHomIdEquiv_symm_eq adj' _).symm.trans ((Extension.compHomIdEquiv adj' e).symm_apply_apply _)
  have hm' : m' ▷ d ≫ adj.counit = e' ◁ c.hom ≫ adj'.counit :=
    (compHomIdEquiv_symm_eq adj _).symm.trans ((Extension.compHomIdEquiv adj e').symm_apply_apply _)
  have h₁ : m ≫ m' = 𝟙 e := (Extension.compHomIdEquiv adj e).symm.injective <| by
    rw [compHomIdEquiv_symm_eq, compHomIdEquiv_symm_eq, comp_whiskerRight, Category.assoc, hm',
      ← whisker_exchange_assoc, hm, ← whiskerLeft_comp_assoc, c.hom_inv_id]
    simp
  have h₂ : m' ≫ m = 𝟙 e' := (Extension.compHomIdEquiv adj' e').symm.injective <| by
    rw [compHomIdEquiv_symm_eq, compHomIdEquiv_symm_eq, comp_whiskerRight, Category.assoc, hm,
      ← whisker_exchange_assoc, hm', ← whiskerLeft_comp_assoc, c.inv_hom_id]
    simp
  have hu : adj.unit ≫ c.hom ▷ e = adj'.unit ≫ d' ◁ m' := by
    rw [unit_whiskerLeft_transpose adj' adj c.hom]
  refine ⟨⟨m, m', h₁, h₂⟩, fun {h h'} ν => ⟨fun θ θ' => ?_, fun θ θ' => ?_⟩⟩
  · obtain ⟨γ, rfl⟩ := (Extension.idHomCompEquiv adj h).symm.surjective θ
    obtain ⟨γ', rfl⟩ := (Extension.idHomCompEquiv adj' h').symm.surjective θ'
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, idHomCompEquiv_symm_eq, Category.assoc,
      whisker_exchange_assoc, reassoc_of% hu, ← whiskerLeft_comp, ← whiskerLeft_comp,
      ← idHomCompEquiv_symm_eq, EmbeddingLike.apply_eq_iff_eq]
    exact ⟨fun e' => by rw [← e', reassoc_of% h₁],
      fun e' => by rw [e', reassoc_of% h₂]⟩
  · obtain ⟨γ, rfl⟩ := (Extension.compHomIdEquiv adj h).symm.surjective θ
    obtain ⟨γ', rfl⟩ := (Extension.compHomIdEquiv adj' h').symm.surjective θ'
    have e₀ : γ ▷ d ≫ adj.counit = h ◁ c.hom ≫ (γ ≫ m) ▷ d' ≫ adj'.counit := by
      rw [comp_whiskerRight, Category.assoc, hm, whisker_exchange_assoc, ← whiskerLeft_comp_assoc,
        c.hom_inv_id]
      simp
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, compHomIdEquiv_symm_eq,
      compHomIdEquiv_symm_eq, e₀, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc,
      cancel_epi, ← compHomIdEquiv_symm_eq, ← compHomIdEquiv_symm_eq, EmbeddingLike.apply_eq_iff_eq]
    exact eq_comm

end FusionFieldTheory
