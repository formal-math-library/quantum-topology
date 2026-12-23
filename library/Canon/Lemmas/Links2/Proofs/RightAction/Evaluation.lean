/-
Algebras with an evaluation on an object of a module category, in the proofs and officially.
-/
import Canon.CategoryTheory.Monoidal.Module.InternalEnd

/-!
# Evaluations of an algebra of internal endomorphisms

Let a monoidal category `A` act from the right on `M`, and let `m` be an object of `M` on which
acting has a right adjoint. The official algebra of internal endomorphisms of `m` is made from this
adjoint. The proofs on factorization homology describe the same algebra by an evaluation `m B ⟶ m`
with a universal property.

## Main definitions and results

* `Published2.Links.InternalEnd.IsEvaluation`: the universal property.
* `Published2.Links.InternalEnd.isEvaluation_iff`: it holds exactly for the official algebra with
  its evaluation, up to isomorphism.
-/

universe v u u'

noncomputable section

open CategoryTheory MonoidalCategory MonoidalRightAction MonObj

namespace Published2.Links.InternalEnd

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {M : Type u'} [Category.{v} M]
  [MonoidalRightAction A M] {m : M}

/-- The algebra `B` with the map `ev` represents the maps from an object acting on `m` to `m`, its
unit is evaluated as the identity, and its product as one evaluation after the other. -/
structure IsEvaluation (B : Mon A) (ev : m ⊙ᵣ B.X ⟶ m) : Prop where
  bijective (c : A) : Function.Bijective fun g : c ⟶ B.X => m ⊴ᵣ g ≫ ev
  one_ev : m ⊴ᵣ η[B.X] ≫ ev = (ρᵣ m).hom
  mul_ev : m ⊴ᵣ μ[B.X] ≫ ev = (αᵣ m B.X B.X).hom ≫ ev ⊵ᵣ B.X ≫ ev

/-- Two maps acting one after the other. -/
theorem action_tensorHom {c c' : A} (g : c ⟶ c') (e : m ⊙ᵣ c' ⟶ m) :
    m ⊴ᵣ (g ⊗ₘ g) ≫ (αᵣ m c' c').hom ≫ e ⊵ᵣ c' ≫ e =
      (αᵣ m c c).hom ≫ (m ⊴ᵣ g ≫ e) ⊵ᵣ c ≫ m ⊴ᵣ g ≫ e := by
  have h := actionAssocIso_hom_naturality (𝟙 m) g g
  rw [id_actionHom, id_actionHom] at h
  rw [reassoc_of% h, actionHom_def, comp_actionHomLeft, Category.assoc, Category.assoc,
    action_exchange_assoc]

namespace IsEvaluation

variable {B B' : Mon A} {ev : m ⊙ᵣ B.X ⟶ m} {ev' : m ⊙ᵣ B'.X ⟶ m}

/-- An isomorphism carries an evaluation to an evaluation. -/
theorem of_iso (h : IsEvaluation B' ev') (φ : B ≅ B') : IsEvaluation B (m ⊴ᵣ φ.hom.hom ≫ ev') where
  bijective c := by
    refine (congrArg Function.Bijective (funext fun g => ?_)).mp
      ((h.bijective c).comp ((Mon.forget A).mapIso φ).homToEquiv.bijective)
    show m ⊴ᵣ (g ≫ φ.hom.hom) ≫ ev' = _
    rw [actionHomRight_comp, Category.assoc]
  one_ev := by
    rw [← actionHomRight_comp_assoc, IsMonHom.one_hom, h.one_ev]
  mul_ev := by
    rw [← actionHomRight_comp_assoc, IsMonHom.mul_hom, actionHomRight_comp_assoc, h.mul_ev,
      action_tensorHom]

/-- Two algebras with evaluations are isomorphic. -/
theorem exists_iso (h : IsEvaluation B ev) (h' : IsEvaluation B' ev') :
    ∃ φ : B ≅ B', m ⊴ᵣ φ.hom.hom ≫ ev' = ev := by
  obtain ⟨g, hg⟩ := (h'.bijective B.X).2 ev
  obtain ⟨f, hf⟩ := (h.bijective B'.X).2 ev'
  simp only at hf hg
  have hgf : g ≫ f = 𝟙 _ := (h.bijective _).1 (by simp [hf, hg])
  have hfg : f ≫ g = 𝟙 _ := (h'.bijective _).1 (by simp [hf, hg])
  have hη : η[B.X] ≫ g = η[B'.X] := (h'.bijective _).1 (by simp [hg, h.one_ev, h'.one_ev])
  have hμ : μ[B.X] ≫ g = (g ⊗ₘ g) ≫ μ[B'.X] := (h'.bijective _).1 (by
    simp only [actionHomRight_comp, Category.assoc, hg, h.mul_ev, h'.mul_ev, action_tensorHom])
  have : IsMonHom g := ⟨hη, hμ⟩
  exact ⟨Mon.mkIso' ⟨g, f, hgf, hfg⟩, hg⟩

end IsEvaluation

variable (m) [(actionLeft A m).IsLeftAdjoint]

/-- The official algebra of internal endomorphisms with its evaluation. -/
theorem isEvaluation_internalEnd :
    IsEvaluation (internalEnd (A := A) m) (internalHomEv (A := A) m m) where
  bijective c := by
    have h := ((Adjunction.ofIsLeftAdjoint (actionLeft A m)).homEquiv c m).symm.bijective
    rwa [show ⇑((Adjunction.ofIsLeftAdjoint (actionLeft A m)).homEquiv c m).symm = _ from
      funext fun f => Adjunction.homEquiv_counit _ c m f] at h
  one_ev := (Adjunction.homEquiv_counit _ _ _ _).symm.trans
    (((Adjunction.ofIsLeftAdjoint (actionLeft A m)).homEquiv (𝟙_ A) m).symm_apply_apply _)
  mul_ev := (Adjunction.homEquiv_counit _ _ _ _).symm.trans
    (((Adjunction.ofIsLeftAdjoint (actionLeft A m)).homEquiv _ m).symm_apply_apply _)

variable {m} in
/-- **The universal property gives the official algebra**: a map `ev` is an evaluation of the
algebra `B` on `m` exactly when an isomorphism from `B` to the official algebra of internal
endomorphisms of `m` carries `ev` to the official evaluation. -/
theorem isEvaluation_iff {B : Mon A} {ev : m ⊙ᵣ B.X ⟶ m} :
    IsEvaluation B ev ↔
      ∃ φ : B ≅ internalEnd (A := A) m, m ⊴ᵣ φ.hom.hom ≫ internalHomEv (A := A) m m = ev := by
  constructor
  · exact fun h => h.exists_iso (isEvaluation_internalEnd m)
  · rintro ⟨φ, rfl⟩
    exact (isEvaluation_internalEnd m).of_iso φ

end Published2.Links.InternalEnd

end
