/-
Bimodule functors out of the regular boundary of a finite tensor category.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.PureTensors
import Canon.Lemmas.FusionFieldTheory.Labels.VectObjects
import Canon.Lemmas.TensorCat.CentreFunctor.BimoduleEnd

/-!
# Translations of the regular boundary

A bimodule functor out of a finite tensor category `E`, as a bimodule category from `Vect` to
`E`, is determined up to isomorphism by the image `b` of the unit object: it is `e ↦ b ⊙ᵣ e`. So
the endofunctors of this boundary are the translations by the objects of `E`, and composition is
the tensor product in the opposite order.

* `FusionFieldTheory.Boundary.existsUnique_hom_of_obj_unit`: transformations and morphisms at
  the unit.
* `FusionFieldTheory.Boundary.nonempty_iso_iff_obj_unit`: functors and values at the unit.
* `FusionFieldTheory.Boundary.exists_obj_unit`: every value occurs.
* `FusionFieldTheory.Boundary.nonempty_comp_obj_unit_iso`: composition.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxRightLinear Functor.OplaxRightLinear

namespace FusionFieldTheory.Boundary

universe w

section Regular

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalRightAction C D] (F G : C ⥤ D) [F.RightLinear C] [G.RightLinear C]

/-- Compatible transformations of right linear functors out of a monoidal category are determined
by their values at the unit. -/
theorem natTrans_eq_of_obj_unit {θ θ' : F ⟶ G}
    (hθ : ∀ x d : C, δᵣ F x d ≫ θ.app x ⊵ᵣ d = θ.app (x ⊗ d) ≫ δᵣ G x d)
    (hθ' : ∀ x d : C, δᵣ F x d ≫ θ'.app x ⊵ᵣ d = θ'.app (x ⊗ d) ≫ δᵣ G x d)
    (h : θ.app (𝟙_ C) = θ'.app (𝟙_ C)) : θ = θ' := by
  ext x
  have hn : ∀ {σ : F ⟶ G}, (∀ x d : C, δᵣ F x d ≫ σ.app x ⊵ᵣ d = σ.app (x ⊗ d) ≫ δᵣ G x d) →
      σ.app x = F.map (λ_ x).inv ≫ (δᵣ F (𝟙_ C) x ≫ σ.app (𝟙_ C) ⊵ᵣ x) ≫ μᵣ G (𝟙_ C) x ≫
        G.map (λ_ x).hom := fun {σ} hσ => by
    rw [hσ, Category.assoc, Functor.RightLinear.δᵣ_comp_μᵣ_assoc, ← σ.naturality,
      ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
  rw [hn hθ, hn hθ', h]

/-- A morphism between the values at the unit of right linear functors out of a monoidal category
extends to a compatible transformation. -/
theorem exists_natTrans_of_obj_unit (φ : F.obj (𝟙_ C) ⟶ G.obj (𝟙_ C)) :
    ∃ θ : F ⟶ G, (∀ x d : C, δᵣ F x d ≫ θ.app x ⊵ᵣ d = θ.app (x ⊗ d) ≫ δᵣ G x d) ∧
      θ.app (𝟙_ C) = φ := by
  let t : ∀ x : C, F.obj x ⟶ G.obj x := fun x =>
    F.map (λ_ x).inv ≫ δᵣ F (𝟙_ C) x ≫ φ ⊵ᵣ x ≫ μᵣ G (𝟙_ C) x ≫ G.map (λ_ x).hom
  have ht : ∀ x, t x = F.map (λ_ x).inv ≫ δᵣ F (𝟙_ C) x ≫ φ ⊵ᵣ x ≫
      μᵣ G (𝟙_ C) x ≫ G.map (λ_ x).hom := fun x => rfl
  clear_value t
  refine ⟨{ app := t, naturality := fun x x' h => ?_ }, fun x d => ?_, ?_⟩
  · have hF : F.map (𝟙_ C ◁ h) ≫ δᵣ F (𝟙_ C) x' = δᵣ F (𝟙_ C) x ≫ F.obj (𝟙_ C) ⊴ᵣ h :=
      δᵣ_naturality_right F (𝟙_ C) h
    have hG : G.obj (𝟙_ C) ⊴ᵣ h ≫ μᵣ G (𝟙_ C) x' = μᵣ G (𝟙_ C) x ≫ G.map (𝟙_ C ◁ h) :=
      μᵣ_naturality_right G (𝟙_ C) h
    rw [ht, ht, ← F.map_comp_assoc, leftUnitor_inv_naturality, F.map_comp_assoc,
      reassoc_of% hF, MonoidalRightAction.action_exchange_assoc, reassoc_of% hG, ← G.map_comp,
      leftUnitor_naturality, G.map_comp]
    simp only [Category.assoc]
  · have hl : (λ_ (x ⊗ d)).hom = (α_ (𝟙_ C) x d).inv ≫ (λ_ x).hom ▷ d := by monoidal
    have hl' : (λ_ (x ⊗ d)).inv = (λ_ x).inv ▷ d ≫ (α_ (𝟙_ C) x d).hom := by monoidal
    have hF₁ : F.map ((λ_ x).inv ▷ d) ≫ δᵣ F (𝟙_ C ⊗ x) d =
        δᵣ F x d ≫ F.map (λ_ x).inv ⊵ᵣ d := δᵣ_naturality_left F (λ_ x).inv d
    have hF₂ : δᵣ F (𝟙_ C ⊗ x) d ≫ δᵣ F (𝟙_ C) x ⊵ᵣ d ≫ (αᵣ _ _ _).inv =
        F.map (α_ (𝟙_ C) x d).hom ≫ δᵣ F (𝟙_ C) (x ⊗ d) :=
      δᵣ_associativity_inv F (𝟙_ C) x d
    have hG₁ : (αᵣ (G.obj (𝟙_ C)) x d).inv ≫ μᵣ G (𝟙_ C) (x ⊗ d) =
        μᵣ G (𝟙_ C) x ⊵ᵣ d ≫ μᵣ G (𝟙_ C ⊗ x) d ≫ G.map (α_ (𝟙_ C) x d).hom :=
      (μᵣ_associativity_inv G (𝟙_ C) x d).symm
    have hG₂ : G.map ((λ_ x).hom ▷ d) ≫ δᵣ G x d =
        δᵣ G (𝟙_ C ⊗ x) d ≫ G.map (λ_ x).hom ⊵ᵣ d := δᵣ_naturality_left G (λ_ x).hom d
    simp only [ht]
    rw [hl, hl', F.map_comp]
    simp only [Category.assoc]
    rw [← reassoc_of% hF₂, reassoc_of% hF₁]
    simp only [MonoidalRightAction.comp_actionHomLeft]
    have hφ : (αᵣ (F.obj (𝟙_ C)) x d).inv ≫ φ ⊵ᵣ (x ⊗ d) =
        (φ ⊵ᵣ x) ⊵ᵣ d ≫ (αᵣ (G.obj (𝟙_ C)) x d).inv := by simp
    rw [reassoc_of% hφ, reassoc_of% hG₁,
      ← G.map_comp_assoc, Iso.hom_inv_id_assoc, hG₂, Functor.RightLinear.μᵣ_comp_δᵣ_assoc]
  · show t (𝟙_ C) = φ
    have hu : δᵣ F (𝟙_ C) (𝟙_ C) = F.map (ρ_ (𝟙_ C)).hom ≫ (ρᵣ (F.obj (𝟙_ C))).inv :=
      (Iso.eq_comp_inv _).2 (δᵣ_unitality_hom F (𝟙_ C))
    have hu' : μᵣ G (𝟙_ C) (𝟙_ C) ≫ G.map (ρ_ (𝟙_ C)).hom = (ρᵣ (G.obj (𝟙_ C))).hom :=
      (μᵣ_unitality G (𝟙_ C)).symm
    rw [ht, hu, unitors_equal, unitors_inv_equal, hu']
    simp [← F.map_comp_assoc]

end Regular

variable {k : Type w} [Field k] {E : FinTensorCat.{w, w, w + 1} k}
  {N : FinBimodCat k (FinTensorCat.vect k) E}

/-- Transformations of bimodule functors out of the regular boundary are the morphisms between
their values at the unit. -/
theorem existsUnique_hom_of_obj_unit {f g : vectRegular E ⟶ N}
    (φ : f.toFunctor.obj (𝟙_ E.carrier) ⟶ g.toFunctor.obj (𝟙_ E.carrier)) :
    ∃! σ : f ⟶ g, σ.1.app (𝟙_ E.carrier) = φ := by
  let F : E.carrier ⥤ N.carrier := f.toFunctor
  let G : E.carrier ⥤ N.carrier := g.toFunctor
  let _ : F.RightLinear E.carrier := f.rightLinear
  let _ : G.RightLinear E.carrier := g.rightLinear
  obtain ⟨θ, hθ, hφ⟩ := exists_natTrans_of_obj_unit F G φ
  exact ⟨⟨θ, fun c m => δₗ_natTrans_vect θ c m, hθ⟩, hφ, fun σ hσ => BimoduleFunctor.hom_ext
    (natTrans_eq_of_obj_unit F G (θ := σ.1) (fun x d => σ.2.2 x d) hθ (hσ.trans hφ.symm))⟩

/-- Bimodule functors out of the regular boundary are isomorphic exactly when their values at
the unit are. -/
theorem nonempty_iso_iff_obj_unit {f g : vectRegular E ⟶ N} :
    Nonempty (f ≅ g) ↔
      Nonempty (f.toFunctor.obj (𝟙_ E.carrier) ≅ g.toFunctor.obj (𝟙_ E.carrier)) := by
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨φ⟩ => ?_⟩
  · exact ⟨{ hom := e.hom.1.app _
             inv := e.inv.1.app _
             hom_inv_id := congrArg (fun a => a.1.app (𝟙_ E.carrier)) e.hom_inv_id
             inv_hom_id := congrArg (fun a => a.1.app (𝟙_ E.carrier)) e.inv_hom_id }⟩
  · obtain ⟨σ, hσ, -⟩ := existsUnique_hom_of_obj_unit (f := f) (g := g) φ.hom
    obtain ⟨τ, hτ, -⟩ := existsUnique_hom_of_obj_unit (f := g) (g := f) φ.inv
    refine ⟨⟨σ, τ, (existsUnique_hom_of_obj_unit (𝟙 _)).unique ?_ rfl,
      (existsUnique_hom_of_obj_unit (𝟙 _)).unique ?_ rfl⟩⟩
    · show σ.1.app _ ≫ τ.1.app _ = _
      rw [hσ, hτ, φ.hom_inv_id]
    · show τ.1.app _ ≫ σ.1.app _ = _
      rw [hσ, hτ, φ.inv_hom_id]

/-- Every object is the value at the unit of a bimodule functor out of the regular boundary. -/
theorem exists_obj_unit (b : N.carrier) :
    ∃ f : vectRegular E ⟶ N, Nonempty (f.toFunctor.obj (𝟙_ E.carrier) ≅ b) := by
  obtain ⟨f, hf⟩ := Dualizable.exists_vectRegular_hom b
  exact ⟨f, ⟨(hf _).some ≪≫ ρᵣ b⟩⟩

/-- The value at the unit of a composite out of the regular boundary is the value of the second
functor, moved by that of the first. -/
theorem nonempty_comp_obj_unit_iso (f : vectRegular E ⟶ vectRegular E) (g : vectRegular E ⟶ N) :
    Nonempty ((f ≫ g).toFunctor.obj (𝟙_ E.carrier) ≅
      g.toFunctor.obj (𝟙_ E.carrier) ⊙ᵣ
        (show E.carrier from f.toFunctor.obj (𝟙_ E.carrier))) := by
  let b : E.carrier := f.toFunctor.obj (𝟙_ E.carrier)
  let G : E.carrier ⥤ N.carrier := g.toFunctor
  let _ : G.RightLinear E.carrier := g.rightLinear
  exact ⟨G.mapIso (λ_ b).symm ≪≫ (Functor.RightLinear.μᵣIso G (𝟙_ E.carrier) b).symm⟩

end FusionFieldTheory.Boundary
