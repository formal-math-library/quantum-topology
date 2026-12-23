/-
Morita contexts on a fixed finite set are a fibre of the category of all contexts.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BimoduleContexts

/-!
# Contexts on a fixed finite set

* `FurtherProofs.MultifusionClassification.NumberedBimodules.ofFibre`: the contexts on a fixed
  finite set, as contexts with a numbering of their objects; it is an equivalence.
-/

universe u

open CategoryTheory HigherFusion

namespace FurtherProofs.MultifusionClassification.NumberedBimodules

variable {k : Type u} [Field k]

/-- Morphisms of contexts are equal if their renumberings and their functors are. -/
theorem hom_ext {X Y : NumberedBimodules k} {f g : X ⟶ Y} (h₁ : f.1 = g.1)
    (h₂ : f.2 ≫ eqToHom (congrArg (fun σ : X.objects ⟶ Y.objects =>
      (BimoduleContext.reindex σ.toFun).obj Y.context) h₁) = g.2) : f = g := by
  obtain ⟨σ, Φ⟩ := f
  obtain ⟨σ', Ψ⟩ := g
  obtain rfl : σ = σ' := h₁
  exact congrArg (Sigma.mk σ) ((Category.comp_id Φ).symm.trans h₂)

/-- The contexts on a fixed set, as contexts with a numbering. -/
def ofFibre (n : ℕ) :
    BimoduleContext k n ⥤ CostructuredArrow (NumberedBimodules.numbers (k := k)) ⟨n⟩ where
  obj D := CostructuredArrow.mk (Y := (⟨⟨n⟩, D⟩ : NumberedBimodules k)) (𝟙 (⟨n⟩ : Numbers))
  map {D D'} Φ := CostructuredArrow.homMk
    (show (⟨⟨n⟩, D⟩ : NumberedBimodules k) ⟶ ⟨⟨n⟩, D'⟩ from ⟨𝟙 (⟨n⟩ : Numbers), Φ⟩)
    (Category.id_comp _)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Renumbering there and back does not change a context. -/
theorem reindex_reindex_symm {m n : ℕ} (D : BimoduleContext k m)
    (τ : Fin (m + 1) ≃ Fin (n + 1)) :
    D = (BimoduleContext.reindex τ).obj ((BimoduleContext.reindex τ.symm).obj D) :=
  congrArg (fun f => (BimoduleContext.reindex f).obj D)
    (funext fun i => (τ.symm_apply_apply i).symm : id = τ.symm ∘ τ)

/-- A context is isomorphic to its renumberings. -/
def renumberIso (X : NumberedBimodules k) {n : ℕ} (τ : Fin (X.objects.last + 1) ≃ Fin (n + 1)) :
    (⟨⟨n⟩, (BimoduleContext.reindex τ.symm).obj X.context⟩ : NumberedBimodules k) ≅ X where
  hom := ⟨τ.symm, 𝟙 _⟩
  inv := ⟨τ, eqToHom (reindex_reindex_symm X.context τ)⟩
  hom_inv_id := hom_ext τ.symm_trans_self (by
    have h := eqToHom_map (BimoduleContext.reindex τ.symm) (reindex_reindex_symm X.context τ)
    refine (congrArg (· ≫ _) ((Category.id_comp _).trans h)).trans ?_
    exact eqToHom_trans _ _)
  inv_hom_id := hom_ext τ.self_trans_symm ((congrArg (· ≫ _) (Category.comp_id (eqToHom
    (reindex_reindex_symm X.context τ)))).trans (eqToHom_trans _ _))

instance (n : ℕ) : (ofFibre (k := k) n).Faithful where
  map_injective h := by
    have h' := congrArg CommaMorphism.left h
    exact eq_of_heq (Sigma.mk.inj h').2

instance (n : ℕ) : (ofFibre (k := k) n).Full where
  map_surjective {D D'} f := by
    have h : f.left.1 = 𝟙 (⟨n⟩ : Numbers) :=
      (Category.comp_id _).symm.trans (CostructuredArrow.w f)
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : D ⟶ D', ((ofFibre n).map Φ).left = f.left := by
      generalize f.left = g at h
      obtain ⟨σ, Φ⟩ := g
      obtain rfl : σ = 𝟙 (⟨n⟩ : Numbers) := h
      exact ⟨Φ, rfl⟩
    exact ⟨Φ, CostructuredArrow.hom_ext _ _ hΦ⟩

instance (n : ℕ) : (ofFibre (k := k) n).IsEquivalence where
  essSurj := ⟨fun Y => ⟨(BimoduleContext.reindex (Equiv.symm Y.hom)).obj Y.left.context,
    ⟨CostructuredArrow.isoMk (renumberIso Y.left Y.hom) (Equiv.symm_trans_self _)⟩⟩⟩

end FurtherProofs.MultifusionClassification.NumberedBimodules
