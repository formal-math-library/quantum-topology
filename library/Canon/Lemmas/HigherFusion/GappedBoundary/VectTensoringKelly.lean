/-
A tensoring by vector spaces exhibits a category as its own Deligne–Kelly product with them.
-/
import Canon.Lemmas.TensorCat.Dual.UnitProduct
import Canon.Lemmas.TensorCat.Dual.VectTensoring
import Canon.TensorCat.DeligneKelly

/-!
# Tensorings by vector spaces are Deligne–Kelly products

* `HigherFusion.isDeligneKellyProduct_of_unitIso`: a tensoring by vector spaces of a linear
  category with finite colimits is a Deligne–Kelly product, by the argument of
  `TensorCat.isDeligneTensorProduct_of_unitIso`, which uses nothing of the target.
* `HigherFusion.isDeligneKellyProduct_tensor`: in particular the tensor product of vector spaces.
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w

variable {k : Type w} [Field k]
variable {C : Type (w + 1)} [Category.{w} C] [Preadditive C] [Linear k C]
variable {T : C ⥤ FGModuleCat.{w} k ⥤ C}

/-- A tensoring by vector spaces of a linear category with finite colimits is a Deligne–Kelly
product. -/
theorem isDeligneKellyProduct_of_unitIso [HasFiniteColimits C]
    (ψ : T.flip.obj (𝟙_ (FGModuleCat.{w} k)) ≅ 𝟭 C) (hT : IsRightExactBilinear k T) :
    IsDeligneKellyProduct k T where
  hasFiniteColimits := inferInstance
  rexBifunctor := hT
  isEquivalence L _ _ _ _ := by
    have : (restrictRex k L T hT).IsEquivalence :=
    { faithful := ⟨fun {G G'} θ θ' h => by
        apply ObjectProperty.hom_ext
        ext c
        have h1 : ∀ t : G ⟶ G', t.hom.app c = G.obj.map (ψ.inv.app c) ≫
            t.hom.app ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k))) ≫ G'.obj.map (ψ.hom.app c) := by
          intro t
          have h2 : G.obj.map (ψ.hom.app c) ≫ t.hom.app c =
              t.hom.app ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k))) ≫ G'.obj.map (ψ.hom.app c) :=
            t.hom.naturality (ψ.hom.app c)
          have h3 : ψ.inv.app c ≫ ψ.hom.app c = 𝟙 c := by
            rw [← NatTrans.comp_app, ψ.inv_hom_id]
            rfl
          rw [← h2, ← Category.assoc, ← G.obj.map_comp, h3]
          exact ((congrArg (fun s => s ≫ t.hom.app c) (G.obj.map_id c)).trans
            (Category.id_comp _)).symm
        rw [h1 θ, h1 θ']
        have h4 : θ.hom.app ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k))) =
            θ'.hom.app ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k))) :=
          congrArg (fun t => (t.hom.app c).app (𝟙_ (FGModuleCat.{w} k))) h
        rw [h4]⟩
      full := ⟨fun {G G'} τ => by
        have hinv : ∀ c : C, ψ.inv.app c ≫ ψ.hom.app c = 𝟙 c := fun c => by
          rw [← NatTrans.comp_app, ψ.inv_hom_id]
          rfl
        let t : ∀ (c : C) (V : FGModuleCat.{w} k),
            G.obj.obj ((T.obj c).obj V) ⟶ G'.obj.obj ((T.obj c).obj V) :=
          fun c V => (τ.hom.app c).app V
        have ht₁ : ∀ {c c' : C} (f : c ⟶ c') (V : FGModuleCat.{w} k),
            G.obj.map ((T.map f).app V) ≫ t c' V = t c V ≫ G'.obj.map ((T.map f).app V) :=
          fun f V => congrArg (fun s => s.app V) (τ.hom.naturality f)
        have ht₂ : ∀ (c : C) {V V' : FGModuleCat.{w} k} (g : V ⟶ V'),
            G.obj.map ((T.obj c).map g) ≫ t c V' = t c V ≫ G'.obj.map ((T.obj c).map g) :=
          fun c _ _ g => (τ.hom.app c).naturality g
        let θ : G.obj ⟶ G'.obj :=
          { app := fun c => G.obj.map (ψ.inv.app c) ≫
              t c (𝟙_ (FGModuleCat.{w} k)) ≫ G'.obj.map (ψ.hom.app c)
            naturality := fun {c c'} f => by
              have h1 : f ≫ ψ.inv.app c' =
                  ψ.inv.app c ≫ (T.map f).app (𝟙_ (FGModuleCat.{w} k)) :=
                ψ.inv.naturality f
              have h2 : (T.map f).app (𝟙_ (FGModuleCat.{w} k)) ≫ ψ.hom.app c' =
                  ψ.hom.app c ≫ f := ψ.hom.naturality f
              rw [← Category.assoc, ← G.obj.map_comp, h1, G.obj.map_comp, Category.assoc,
                ← Category.assoc (G.obj.map ((T.map f).app _)), ht₁ f, Category.assoc,
                Category.assoc, Category.assoc, ← G'.obj.map_comp, ← G'.obj.map_comp, h2] }
        refine ⟨ObjectProperty.homMk θ, ?_⟩
        apply ObjectProperty.hom_ext
        ext c V
        have h1 : IsRightExactLinear k (T.obj c ⋙ G.obj) := (hT.1 c).comp G.property
        refine FiniteModules.eq_of_naturality_of_unit h1 (G' := T.obj c ⋙ G'.obj)
          (a := fun V => θ.app ((T.obj c).obj V)) (b := fun V => t c V) ?_ ?_ ?_ V
        · intro V V' g
          exact θ.naturality ((T.obj c).map g)
        · intro V V' g
          exact ht₂ c g
        · have h2 : G.obj.map (ψ.hom.app ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k)))) ≫
                t c (𝟙_ (FGModuleCat.{w} k)) =
              t ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k))) (𝟙_ (FGModuleCat.{w} k)) ≫
                G'.obj.map (ψ.hom.app ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k)))) := by
            have h := ht₁ (ψ.hom.app c) (𝟙_ (FGModuleCat.{w} k))
            rw [flip_map_unitIso_hom_app] at h
            exact h
          change G.obj.map (ψ.inv.app ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k)))) ≫
              t ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k))) (𝟙_ (FGModuleCat.{w} k)) ≫
                G'.obj.map (ψ.hom.app ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k)))) =
            t c (𝟙_ (FGModuleCat.{w} k))
          rw [← h2, ← Category.assoc, ← G.obj.map_comp, hinv]
          exact (congrArg (fun s => s ≫ t c (𝟙_ (FGModuleCat.{w} k))) (G.obj.map_id _)).trans
            (Category.id_comp _)⟩
      essSurj := ⟨fun F =>
        ⟨⟨F.obj.flip.obj (𝟙_ (FGModuleCat.{w} k)), F.property.2 _⟩,
          ⟨ObjectProperty.isoMk _ (NatIso.ofComponents
            (fun c => unitEvalIso ψ hT F.property c) (fun {c c'} f => by
              ext V
              exact unitEvalIso_naturality ψ hT F.property f V))⟩⟩⟩ }

    exact inferInstanceAs (restrictRex k L T hT).asEquivalence.core.functor.IsEquivalence

variable (k) in
/-- The tensor product of vector spaces is a Deligne–Kelly product. -/
theorem isDeligneKellyProduct_tensor :
    IsDeligneKellyProduct k (Functor.curry.obj (tensor (FGModuleCat.{w} k))) := by
  refine isDeligneKellyProduct_of_unitIso (NatIso.ofComponents (fun c => ρ_ c) fun {c c'} f => ?_)
    ?_
  · change (f ⊗ₘ 𝟙 _) ≫ (ρ_ c').hom = (ρ_ c).hom ≫ f
    rw [tensorHom_id, rightUnitor_naturality]
  · have h : Functor.curry.obj (tensor (FGModuleCat.{w} k)) =
        curriedTensor (FGModuleCat.{w} k) := by
      refine CategoryTheory.Functor.ext (fun c => CategoryTheory.Functor.ext (fun _ => rfl)
        fun d d' g => ?_) fun c c' f => ?_
      · simp
      · ext d
        simp
    rw [h]
    exact isRightExactBilinear_curriedTensor_fgModuleCat k

end HigherFusion
