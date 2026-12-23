/-
Equivalent extensions have equivalent bimodule categories.
-/
import Canon.TensorCat.BimoduleBalanced
import Canon.TensorCat.BimoduleEquivalent
import Canon.TensorCat.GradedExtension

/-!
# The bimodule category of an extension up to equivalence

An equivalence of extensions, with its isomorphism of the two identifications with `C`, is a
bimodule equivalence of the two bimodule categories.

* `FurtherTheory.GradedExtension.isEquivalent_toBimod`: equivalent extensions have equivalent
  bimodule categories.
-/

noncomputable section

namespace FurtherTheory.GradedExtension

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  {E E' : TensorCat.GradedExtension C G}
  (F : E.total.carrier ⥤ E'.total.carrier) [F.Monoidal] (α : E.incl ⋙ F ≅ E'.incl)
  [NatTrans.IsMonoidal α.hom]

/-- The comparison `α` commutes with the oplax structure maps of the two inclusions. -/
theorem δ_app_tensor (c c' : C.carrier) :
    F.map (δ E.incl c c') ≫ δ F _ _ ≫ (α.hom.app c ⊗ₘ α.hom.app c') =
      α.hom.app (c ⊗ c') ≫ δ E'.incl c c' := by
  have h := NatTrans.IsMonoidal.tensor (τ := α.hom) c c'
  simp only [Functor.LaxMonoidal.comp_μ] at h
  rw [← cancel_epi (μ F (E.incl.obj c) (E.incl.obj c') ≫ F.map (μ E.incl c c'))]
  have : (μ F (E.incl.obj c) (E.incl.obj c') ≫ F.map (μ E.incl c c')) ≫ α.hom.app (c ⊗ c') =
      (α.hom.app c ⊗ₘ α.hom.app c') ≫ μ E'.incl c c' := h
  rw [← Category.assoc _ (α.hom.app _), this, Category.assoc, Category.assoc,
    Functor.Monoidal.μ_δ, Category.comp_id, ← F.map_comp_assoc, Functor.Monoidal.μ_δ, F.map_id,
    Category.id_comp, Functor.Monoidal.μ_δ_assoc]

/-- The comparison `α` commutes with the counit maps of the two inclusions. -/
theorem η_app :
    F.map (η E.incl) ≫ η F = α.hom.app (𝟙_ C.carrier) ≫ η E'.incl := by
  have h := NatTrans.IsMonoidal.unit (τ := α.hom)
  simp only [Functor.LaxMonoidal.comp_ε] at h
  rw [← cancel_epi (ε F ≫ F.map (ε E.incl))]
  have : (ε F ≫ F.map (ε E.incl)) ≫ α.hom.app (𝟙_ C.carrier) = ε E'.incl := h
  rw [← Category.assoc _ (α.hom.app _), this, Category.assoc,
    Functor.Monoidal.ε_η, ← F.map_comp_assoc, Functor.Monoidal.ε_η, F.map_id,
    Category.id_comp, Functor.Monoidal.ε_η]

/-- A monoidal functor of extensions over the identifications commutes with the left actions. -/
@[instance_reducible]
def leftLinear :
    letI := E.leftAction; letI := E'.leftAction
    F.LeftLinear C.carrier :=
  letI := E.leftAction
  letI := E'.leftAction
  leftLinearOfLineator F
    (fun c x => (Functor.Monoidal.μIso F (E.incl.obj c) x).symm ≪≫
      whiskerRightIso (α.app c) (F.obj x))
    (fun {c c'} f x => by
      change F.map (E.incl.map f ▷ x) ≫ δ F _ _ ≫ α.hom.app c' ▷ F.obj x =
        (δ F _ _ ≫ α.hom.app c ▷ F.obj x) ≫ E'.incl.map f ▷ F.obj x
      rw [← δ_natural_left_assoc, ← comp_whiskerRight, Category.assoc, ← comp_whiskerRight]
      exact congrArg (fun e => δ F _ _ ≫ e ▷ F.obj x) (α.hom.naturality f))
    (fun c {x x'} f => by
      change F.map (E.incl.obj c ◁ f) ≫ δ F _ _ ≫ α.hom.app c ▷ F.obj x' =
        (δ F _ _ ≫ α.hom.app c ▷ F.obj x) ≫ E'.incl.obj c ◁ F.map f
      rw [← δ_natural_right_assoc, Category.assoc, whisker_exchange])
    (fun c c' x => by
      change (δ F _ _ ≫ α.hom.app (c ⊗ c') ▷ F.obj x) ≫
          δ E'.incl c c' ▷ F.obj x ≫ (α_ _ _ (F.obj x)).hom =
        F.map (δ E.incl c c' ▷ x ≫ (α_ _ _ x).hom) ≫
          (δ F _ _ ≫ α.hom.app c ▷ F.obj (E.incl.obj c' ⊗ x)) ≫
            E'.incl.obj c ◁ (δ F _ _ ≫ α.hom.app c' ▷ F.obj x)
      rw [Category.assoc, ← comp_whiskerRight_assoc, ← δ_app_tensor F α, F.map_comp]
      simp only [Category.assoc, whiskerLeft_comp]
      rw [← whisker_exchange_assoc (α.hom.app c)]
      simp only [Functor.comp_obj]
      rw [← Functor.OplaxMonoidal.associativity_assoc, ← δ_natural_left_assoc]
      simp [tensorHom_def])
    (fun x => by
      change (δ F _ _ ≫ α.hom.app (𝟙_ _) ▷ F.obj x) ≫ η E'.incl ▷ F.obj x ≫ (λ_ _).hom =
        F.map (η E.incl ▷ x ≫ (λ_ x).hom)
      rw [Category.assoc, ← comp_whiskerRight_assoc, ← η_app F α, F.map_comp, comp_whiskerRight,
        Category.assoc, δ_natural_left_assoc, ← Functor.OplaxMonoidal.left_unitality_hom F x])

/-- A monoidal functor of extensions over the identifications commutes with the right actions. -/
@[instance_reducible]
def rightLinear :
    letI := E.rightAction; letI := E'.rightAction
    F.RightLinear C.carrier :=
  letI := E.rightAction
  letI := E'.rightAction
  rightLinearOfLineator F
    (fun x c => (Functor.Monoidal.μIso F x (E.incl.obj c)).symm ≪≫
      whiskerLeftIso (F.obj x) (α.app c))
    (fun x {c c'} f => by
      change F.map (x ◁ E.incl.map f) ≫ δ F _ _ ≫ F.obj x ◁ α.hom.app c' =
        (δ F _ _ ≫ F.obj x ◁ α.hom.app c) ≫ F.obj x ◁ E'.incl.map f
      rw [← δ_natural_right_assoc, ← whiskerLeft_comp, Category.assoc, ← whiskerLeft_comp]
      exact congrArg (fun e => δ F _ _ ≫ F.obj x ◁ e) (α.hom.naturality f))
    (fun {x x'} f c => by
      change F.map (f ▷ E.incl.obj c) ≫ δ F _ _ ≫ F.obj x' ◁ α.hom.app c =
        (δ F _ _ ≫ F.obj x ◁ α.hom.app c) ≫ F.map f ▷ E'.incl.obj c
      rw [← δ_natural_left_assoc, Category.assoc, whisker_exchange])
    (fun x c c' => by
      change (δ F _ _ ≫ F.obj x ◁ α.hom.app (c ⊗ c')) ≫
          F.obj x ◁ δ E'.incl c c' ≫ (α_ (F.obj x) _ _).inv =
        F.map (x ◁ δ E.incl c c' ≫ (α_ x _ _).inv) ≫
          (δ F _ _ ≫ F.obj (x ⊗ E.incl.obj c) ◁ α.hom.app c') ≫
            (δ F _ _ ≫ F.obj x ◁ α.hom.app c) ▷ E'.incl.obj c'
      rw [Category.assoc, ← whiskerLeft_comp_assoc, ← δ_app_tensor F α, F.map_comp]
      simp only [Category.assoc, comp_whiskerRight]
      rw [whisker_exchange_assoc, ← Functor.OplaxMonoidal.associativity_inv_assoc,
        ← δ_natural_right_assoc]
      simp [tensorHom_def'])
    (fun x => by
      change (δ F _ _ ≫ F.obj x ◁ α.hom.app (𝟙_ _)) ≫ F.obj x ◁ η E'.incl ≫ (ρ_ _).hom =
        F.map (x ◁ η E.incl ≫ (ρ_ x).hom)
      rw [Category.assoc, ← whiskerLeft_comp_assoc, ← η_app F α, F.map_comp, whiskerLeft_comp,
        Category.assoc, δ_natural_right_assoc, ← Functor.OplaxMonoidal.right_unitality_hom F x])

omit [NatTrans.IsMonoidal α.hom] in
/-- The two ways of moving the degree zero objects on either side of an object through `F` agree. -/
theorem middle (c : C.carrier) (x : E.total.carrier) (d : C.carrier) :
    F.map (α_ (E.incl.obj c) x (E.incl.obj d)).hom ≫
        (δ F _ _ ≫ α.hom.app c ▷ F.obj (x ⊗ E.incl.obj d)) ≫
          E'.incl.obj c ◁ (δ F _ _ ≫ F.obj x ◁ α.hom.app d) =
      (δ F _ _ ≫ F.obj (E.incl.obj c ⊗ x) ◁ α.hom.app d) ≫
        (δ F _ _ ≫ α.hom.app c ▷ F.obj x) ▷ E'.incl.obj d ≫
          (α_ (E'.incl.obj c) (F.obj x) (E'.incl.obj d)).hom := by
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [← whisker_exchange_assoc (α.hom.app c)]
  simp only [Functor.comp_obj]
  rw [← Functor.OplaxMonoidal.associativity_assoc, whisker_exchange_assoc]
  rw [whisker_exchange_assoc, associator_naturality_right, associator_naturality_left_assoc]

/-- Equivalent extensions have equivalent bimodule categories. -/
theorem isEquivalent_toBimod (h : E.IsEquivalent E') :
    FinBimodCat.IsEquivalent E.toBimod E'.toBimod := by
  obtain ⟨F, hFm, hT, hF, -, α, hα⟩ := h
  obtain ⟨hadd, hlin, -, -, hcol⟩ := hT
  let _ := E.leftAction
  let _ := E'.leftAction
  let _ := E.rightAction
  let _ := E'.rightAction
  refine ⟨{ toFunctor := F
            leftLinear := leftLinear F α
            rightLinear := rightLinear F α
            isRightExactLinear := ⟨hadd, hlin, hcol⟩
            middle := fun c x d => middle F α c x d }, hF⟩

end FurtherTheory.GradedExtension

end
