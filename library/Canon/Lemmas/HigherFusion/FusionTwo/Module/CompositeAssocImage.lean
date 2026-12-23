import Canon.Lemmas.HigherFusion.FusionTwo.Module.CompositeAssocCells

/-!
# The image of the associativity equation of a module 2-functor

A pseudofunctor carries an equation between pastings shaped like the associativity equation of a
module 2-functor to the equation between the pastings of the images. The proof follows each cell
through decompositions of the images of composites into composites of images.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory SymBicatComp

namespace HigherFusion.CompositeAssoc

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (K : B ⥤ᵖ C)

/-- The image of a composite of two cells in decomposed form. -/
theorem image_comp {a b : B} {f g h : a ⟶ b} {F' G' H' : K.obj a ⟶ K.obj b} {η : f ⟶ g}
    {θ : g ⟶ h} {η' : F' ⟶ G'} {θ' : G' ⟶ H'} {Df : K.map f ≅ F'} {Dg : K.map g ≅ G'}
    {Dh : K.map h ≅ H'} (hη : K.map₂ η ≫ Dg.hom = Df.hom ≫ η')
    (hθ : K.map₂ θ ≫ Dh.hom = Dg.hom ≫ θ') :
    K.map₂ (η ≫ θ) ≫ Dh.hom = Df.hom ≫ η' ≫ θ' := by
  rw [PrelaxFunctor.map₂_comp, Category.assoc, hθ, reassoc_of% hη]

/-- The image of a cell whiskered on the left in decomposed form. -/
theorem image_whiskerLeft {a b c : B} (x : a ⟶ b) {f g : b ⟶ c}
    {F' G' : K.obj b ⟶ K.obj c} {η : f ⟶ g} {η' : F' ⟶ G'} {Df : K.map f ≅ F'}
    {Dg : K.map g ≅ G'} (hη : K.map₂ η ≫ Dg.hom = Df.hom ≫ η') :
    K.map₂ (x ◁ η) ≫ (K.mapComp x g ≪≫ whiskerLeftIso (K.map x) Dg).hom =
      (K.mapComp x f ≪≫ whiskerLeftIso (K.map x) Df).hom ≫ K.map x ◁ η' := by
  simp [← whiskerLeft_comp, hη]

/-- The image of a cell between two and two 1-cells with a tail. -/
theorem image_head₂₂ {a b b' c d : B} {f₁ : a ⟶ b} {f₂ : b ⟶ c} {g₁ : a ⟶ b'} {g₂ : b' ⟶ c}
    (η : f₁ ≫ f₂ ⟶ g₁ ≫ g₂) (z : c ⟶ d) {Z' : K.obj c ⟶ K.obj d} (Z : K.map z ≅ Z') :
    K.map₂ ((α_ f₁ f₂ z).inv ≫ η ▷ z ≫ (α_ g₁ g₂ z).hom) ≫
        (K.mapComp g₁ (g₂ ≫ z) ≪≫
          whiskerLeftIso _ (K.mapComp g₂ z ≪≫ whiskerLeftIso _ Z)).hom =
      (K.mapComp f₁ (f₂ ≫ z) ≪≫ whiskerLeftIso _ (K.mapComp f₂ z ≪≫ whiskerLeftIso _ Z)).hom ≫
        (α_ _ _ _).inv ≫ ((K.mapComp f₁ f₂).inv ≫ K.map₂ η ≫ (K.mapComp g₁ g₂).hom) ▷ Z' ≫
          (α_ _ _ _).hom := by
  simp [core_map₂_associator_inv]
  calc _ = 𝟙 _ ⊗≫ K.map f₁ ◁ (K.mapComp f₂ z).hom ⊗≫
          (((K.mapComp f₁ f₂).inv ≫ K.map₂ η ≫ (K.mapComp g₁ g₂).hom) ▷ K.map z ≫
            (K.map g₁ ≫ K.map g₂) ◁ Z.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
        rw [← whisker_exchange]
        bicategory

/-- The image of a cell between two and three 1-cells with a tail. -/
theorem image_head₂₃ {a b b' b'' c d : B} {f₁ : a ⟶ b} {f₂ : b ⟶ c} {g₁ : a ⟶ b'}
    {g₂ : b' ⟶ b''} {g₃ : b'' ⟶ c}
    (η : f₁ ≫ f₂ ⟶ g₁ ≫ g₂ ≫ g₃) (z : c ⟶ d) {Z' : K.obj c ⟶ K.obj d} (Z : K.map z ≅ Z') :
    K.map₂ ((α_ f₁ f₂ z).inv ≫ η ▷ z ≫ (α_ g₁ (g₂ ≫ g₃) z).hom ≫ g₁ ◁ (α_ g₂ g₃ z).hom) ≫
        (K.mapComp g₁ (g₂ ≫ g₃ ≫ z) ≪≫ whiskerLeftIso _ (K.mapComp g₂ (g₃ ≫ z) ≪≫
          whiskerLeftIso _ (K.mapComp g₃ z ≪≫ whiskerLeftIso _ Z))).hom =
      (K.mapComp f₁ (f₂ ≫ z) ≪≫ whiskerLeftIso _ (K.mapComp f₂ z ≪≫ whiskerLeftIso _ Z)).hom ≫
        (α_ _ _ _).inv ≫ ((K.mapComp f₁ f₂).inv ≫ K.map₂ η ≫ (K.mapComp₃ g₁ g₂ g₃).hom) ▷ Z' ≫
          (α_ _ _ _).hom ≫ K.map g₁ ◁ (α_ _ _ _).hom := by
  simp [core_map₂_associator_inv, Pseudofunctor.mapComp₃]
  calc _ = 𝟙 _ ⊗≫ K.map f₁ ◁ (K.mapComp f₂ z).hom ⊗≫
          (((K.mapComp f₁ f₂).inv ≫ K.map₂ η ≫ (K.mapComp₃ g₁ g₂ g₃).hom) ▷ K.map z ≫
            (K.map g₁ ≫ K.map g₂ ≫ K.map g₃) ◁ Z.hom) ⊗≫ 𝟙 _ := by
        simp [bicategoricalComp, Pseudofunctor.mapComp₃]
    _ = _ := by
        rw [← whisker_exchange]
        simp [bicategoricalComp, Pseudofunctor.mapComp₃]

/-- The image of a cell between three and two 1-cells with a tail. -/
theorem image_head₃₂ {a b b' b'' c d : B} {f₁ : a ⟶ b} {f₂ : b ⟶ b'} {f₃ : b' ⟶ c}
    {g₁ : a ⟶ b''} {g₂ : b'' ⟶ c}
    (η : f₁ ≫ f₂ ≫ f₃ ⟶ g₁ ≫ g₂) (z : c ⟶ d) {Z' : K.obj c ⟶ K.obj d} (Z : K.map z ≅ Z') :
    K.map₂ (f₁ ◁ (α_ f₂ f₃ z).inv ≫ (α_ f₁ (f₂ ≫ f₃) z).inv ≫ η ▷ z ≫ (α_ g₁ g₂ z).hom) ≫
        (K.mapComp g₁ (g₂ ≫ z) ≪≫
          whiskerLeftIso _ (K.mapComp g₂ z ≪≫ whiskerLeftIso _ Z)).hom =
      (K.mapComp f₁ (f₂ ≫ f₃ ≫ z) ≪≫ whiskerLeftIso _ (K.mapComp f₂ (f₃ ≫ z) ≪≫
          whiskerLeftIso _ (K.mapComp f₃ z ≪≫ whiskerLeftIso _ Z))).hom ≫
        K.map f₁ ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
          ((K.mapComp₃ f₁ f₂ f₃).inv ≫ K.map₂ η ≫ (K.mapComp g₁ g₂).hom) ▷ Z' ≫
            (α_ _ _ _).hom := by
  simp [core_map₂_associator_inv, Pseudofunctor.mapComp₃]
  calc _ = 𝟙 _ ⊗≫ K.map f₁ ◁ (K.mapComp f₂ (f₃ ≫ z)).hom ⊗≫
          K.map f₁ ◁ K.map f₂ ◁ (K.mapComp f₃ z).hom ⊗≫
          (((K.mapComp₃ f₁ f₂ f₃).inv ≫ K.map₂ η ≫ (K.mapComp g₁ g₂).hom) ▷ K.map z ≫
            (K.map g₁ ≫ K.map g₂) ◁ Z.hom) ⊗≫ 𝟙 _ := by
        simp [bicategoricalComp, Pseudofunctor.mapComp₃]
    _ = _ := by
        rw [← whisker_exchange]
        simp [bicategoricalComp, Pseudofunctor.mapComp₃]

/-- The image of a cell between two and two 1-cells. -/
theorem image₂₂ {a b b' c : B} {f₁ : a ⟶ b} {f₂ : b ⟶ c} {g₁ : a ⟶ b'} {g₂ : b' ⟶ c}
    (η : f₁ ≫ f₂ ⟶ g₁ ≫ g₂) :
    K.map₂ η ≫ (K.mapComp g₁ g₂ ≪≫ whiskerLeftIso _ (Iso.refl _)).hom =
      (K.mapComp f₁ f₂ ≪≫ whiskerLeftIso _ (Iso.refl _)).hom ≫
        ((K.mapComp f₁ f₂).inv ≫ K.map₂ η ≫ (K.mapComp g₁ g₂).hom) := by
  simp

/-- The image of a cell between two and three 1-cells. -/
theorem image₂₃ {a b b' b'' c : B} {f₁ : a ⟶ b} {f₂ : b ⟶ c} {g₁ : a ⟶ b'} {g₂ : b' ⟶ b''}
    {g₃ : b'' ⟶ c} (η : f₁ ≫ f₂ ⟶ g₁ ≫ g₂ ≫ g₃) :
    K.map₂ η ≫ (K.mapComp g₁ (g₂ ≫ g₃) ≪≫
        whiskerLeftIso _ (K.mapComp g₂ g₃ ≪≫ whiskerLeftIso _ (Iso.refl _))).hom =
      (K.mapComp f₁ f₂ ≪≫ whiskerLeftIso _ (Iso.refl _)).hom ≫
        ((K.mapComp f₁ f₂).inv ≫ K.map₂ η ≫ (K.mapComp₃ g₁ g₂ g₃).hom) := by
  simp [Pseudofunctor.mapComp₃]

/-- The image of a cell between three and two 1-cells. -/
theorem image₃₂ {a b b' b'' c : B} {f₁ : a ⟶ b} {f₂ : b ⟶ b'} {f₃ : b' ⟶ c} {g₁ : a ⟶ b''}
    {g₂ : b'' ⟶ c} (η : f₁ ≫ f₂ ≫ f₃ ⟶ g₁ ≫ g₂) :
    K.map₂ η ≫ (K.mapComp g₁ g₂ ≪≫ whiskerLeftIso _ (Iso.refl _)).hom =
      (K.mapComp f₁ (f₂ ≫ f₃) ≪≫
        whiskerLeftIso _ (K.mapComp f₂ f₃ ≪≫ whiskerLeftIso _ (Iso.refl _))).hom ≫
        ((K.mapComp₃ f₁ f₂ f₃).inv ≫ K.map₂ η ≫ (K.mapComp g₁ g₂).hom) := by
  simp [Pseudofunctor.mapComp₃]

variable {o₀ o₁ o₂ o₃ o₄ o₅ n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ : B}
  {p : o₀ ⟶ o₁} {q₁ : o₁ ⟶ o₂} {q₂ : o₂ ⟶ o₃} {q₃ : o₃ ⟶ o₄}
  {a₁ : o₁ ⟶ o₅} {a₂ : o₅ ⟶ o₄}
  {r₀ : o₀ ⟶ n₁} {y₁ : n₁ ⟶ o₂} {s₁ : n₁ ⟶ n₂} {s₂ : n₂ ⟶ n₃} {y₂ : n₃ ⟶ o₃}
  {s₃ : n₃ ⟶ n₄} {y₃ : n₄ ⟶ o₄} {s₄ : n₂ ⟶ n₅} {s₅ : n₅ ⟶ n₆} {s₆ : n₆ ⟶ n₄}
  {b₁ : o₀ ⟶ n₇} {u₁ : n₇ ⟶ n₈} {y₄ : n₈ ⟶ o₅} {b₂ : n₇ ⟶ n₅} {b₂' : n₈ ⟶ n₆}

/-- A pseudofunctor carries the associativity equation of a module 2-functor to the equation
between the images of its cells. -/
theorem map_assoc (σ₁ : p ≫ q₁ ⟶ r₀ ≫ y₁) (ω₁ : y₁ ≫ q₂ ⟶ s₁ ≫ s₂ ≫ y₂)
    (σ₂ : y₂ ≫ q₃ ⟶ s₃ ≫ y₃) (μ : s₂ ≫ s₃ ⟶ s₄ ≫ s₅ ≫ s₆) (πB : r₀ ≫ s₁ ≫ s₄ ⟶ b₁ ≫ b₂)
    (πA : q₁ ≫ q₂ ≫ q₃ ⟶ a₁ ≫ a₂) (ω₂ : p ≫ a₁ ⟶ b₁ ≫ u₁ ≫ y₄)
    (ω₃ : y₄ ≫ a₂ ⟶ b₂' ≫ s₆ ≫ y₃) (ν : u₁ ≫ b₂' ⟶ b₂ ≫ s₅)
    (h : 𝟙 (p ≫ q₁ ≫ q₂ ≫ q₃) ⊗≫ σ₁ ▷ (q₂ ≫ q₃) ⊗≫ r₀ ◁ ω₁ ▷ q₃ ⊗≫
        (r₀ ≫ s₁ ≫ s₂) ◁ σ₂ ⊗≫ (r₀ ≫ s₁) ◁ μ ▷ y₃ ⊗≫ πB ▷ (s₅ ≫ s₆ ≫ y₃) ⊗≫
        𝟙 (b₁ ≫ b₂ ≫ s₅ ≫ s₆ ≫ y₃) =
      𝟙 _ ⊗≫ p ◁ πA ⊗≫ ω₂ ▷ a₂ ⊗≫ (b₁ ≫ u₁) ◁ ω₃ ⊗≫ b₁ ◁ ν ▷ (s₆ ≫ y₃) ⊗≫ 𝟙 _) :
    𝟙 (K.map p ≫ K.map q₁ ≫ K.map q₂ ≫ K.map q₃) ⊗≫
        ((K.mapComp p q₁).inv ≫ K.map₂ σ₁ ≫ (K.mapComp r₀ y₁).hom) ▷ (K.map q₂ ≫ K.map q₃) ⊗≫
        K.map r₀ ◁ ((K.mapComp y₁ q₂).inv ≫ K.map₂ ω₁ ≫ (K.mapComp₃ s₁ s₂ y₂).hom) ▷
          K.map q₃ ⊗≫
        (K.map r₀ ≫ K.map s₁ ≫ K.map s₂) ◁
          ((K.mapComp y₂ q₃).inv ≫ K.map₂ σ₂ ≫ (K.mapComp s₃ y₃).hom) ⊗≫
        (K.map r₀ ≫ K.map s₁) ◁
          ((K.mapComp s₂ s₃).inv ≫ K.map₂ μ ≫ (K.mapComp₃ s₄ s₅ s₆).hom) ▷ K.map y₃ ⊗≫
        ((K.mapComp₃ r₀ s₁ s₄).inv ≫ K.map₂ πB ≫ (K.mapComp b₁ b₂).hom) ▷
          (K.map s₅ ≫ K.map s₆ ≫ K.map y₃) ⊗≫
        𝟙 (K.map b₁ ≫ K.map b₂ ≫ K.map s₅ ≫ K.map s₆ ≫ K.map y₃) =
      𝟙 _ ⊗≫ K.map p ◁ ((K.mapComp₃ q₁ q₂ q₃).inv ≫ K.map₂ πA ≫ (K.mapComp a₁ a₂).hom) ⊗≫
        ((K.mapComp p a₁).inv ≫ K.map₂ ω₂ ≫ (K.mapComp₃ b₁ u₁ y₄).hom) ▷ K.map a₂ ⊗≫
        (K.map b₁ ≫ K.map u₁) ◁
          ((K.mapComp y₄ a₂).inv ≫ K.map₂ ω₃ ≫ (K.mapComp₃ b₂' s₆ y₃).hom) ⊗≫
        K.map b₁ ◁ ((K.mapComp u₁ b₂').inv ≫ K.map₂ ν ≫ (K.mapComp b₂ s₅).hom) ▷
          (K.map s₆ ≫ K.map y₃) ⊗≫ 𝟙 _ := by
  have left := image_comp K
    (image_head₂₂ K σ₁ (q₂ ≫ q₃) (K.mapComp q₂ q₃ ≪≫ whiskerLeftIso _ (Iso.refl _)))
    (image_comp K (image_whiskerLeft K r₀ (image_head₂₃ K ω₁ q₃ (Iso.refl _)))
      (image_comp K
        (image_whiskerLeft K r₀ (image_whiskerLeft K s₁ (image_whiskerLeft K s₂ (image₂₂ K σ₂))))
        (image_comp K
          (image_whiskerLeft K r₀ (image_whiskerLeft K s₁ (image_head₂₃ K μ y₃ (Iso.refl _))))
          (image_head₃₂ K πB (s₅ ≫ s₆ ≫ y₃) (K.mapComp s₅ (s₆ ≫ y₃) ≪≫
            whiskerLeftIso _ (K.mapComp s₆ y₃ ≪≫ whiskerLeftIso _ (Iso.refl _)))))))
  have right := image_comp K (image_whiskerLeft K p (image₃₂ K πA))
    (image_comp K (image_head₂₃ K ω₂ a₂ (Iso.refl _))
      (image_comp K (image_whiskerLeft K b₁ (image_whiskerLeft K u₁ (image₂₃ K ω₃)))
        (image_whiskerLeft K b₁ (image_head₂₂ K ν (s₆ ≫ y₃)
          (K.mapComp s₆ y₃ ≪≫ whiskerLeftIso _ (Iso.refl _))))))
  have h' : ((α_ p q₁ (q₂ ≫ q₃)).inv ≫ σ₁ ▷ (q₂ ≫ q₃) ≫ (α_ r₀ y₁ (q₂ ≫ q₃)).hom) ≫
      r₀ ◁ ((α_ y₁ q₂ q₃).inv ≫ ω₁ ▷ q₃ ≫ (α_ s₁ (s₂ ≫ y₂) q₃).hom ≫
        s₁ ◁ (α_ s₂ y₂ q₃).hom) ≫
      r₀ ◁ s₁ ◁ s₂ ◁ σ₂ ≫
      r₀ ◁ s₁ ◁ ((α_ s₂ s₃ y₃).inv ≫ μ ▷ y₃ ≫ (α_ s₄ (s₅ ≫ s₆) y₃).hom ≫
        s₄ ◁ (α_ s₅ s₆ y₃).hom) ≫
      (r₀ ◁ (α_ s₁ s₄ _).inv ≫ (α_ r₀ (s₁ ≫ s₄) _).inv ≫ πB ▷ (s₅ ≫ s₆ ≫ y₃) ≫
        (α_ b₁ b₂ _).hom) =
    p ◁ πA ≫ ((α_ p a₁ a₂).inv ≫ ω₂ ▷ a₂ ≫ (α_ b₁ (u₁ ≫ y₄) a₂).hom ≫
        b₁ ◁ (α_ u₁ y₄ a₂).hom) ≫
      b₁ ◁ u₁ ◁ ω₃ ≫
      b₁ ◁ ((α_ u₁ b₂' _).inv ≫ ν ▷ (s₆ ≫ y₃) ≫ (α_ b₂ s₅ _).hom) := by
    refine Eq.trans ?_ (h.trans ?_) <;> bicategory
  rw [h'] at left
  have e := left.symm.trans right
  rw [cancel_epi] at e
  refine Eq.trans ?_ (e.trans ?_) <;> bicategory

end HigherFusion.CompositeAssoc
