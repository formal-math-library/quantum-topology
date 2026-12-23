import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.AdjointableTransfer
import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationFibre
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal

/-!
# Transport along composite maps of operations

For a category cofibred in groupoids over operations and algebras, the chosen images along a
composite are isomorphic to the images of the images, over the identities of the algebras. So
universal left adjointability of the maps of de Rham prestacks passes to composites of maps of
operations. A morphism between prestacks whose groupoids over an algebra are contractible is an
equivalence over it.

## Main results

* `LanglandsTheory.Hecke.transportCompIso`: the comparison.
* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_transport_comp`.
* `LanglandsTheory.Hecke.isEquivalence_fiber_of_unique`.
-/

universe u v

open CategoryTheory SSet Simplicial Opposite DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)

noncomputable section

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k]

/-- Between prestacks with contractible groupoids over an algebra every morphism is an
equivalence over it. -/
theorem isEquivalence_fiber_of_unique {X Y : ClassicalPrestack k}
    (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (R : CommAlgCat.{u} k)
    (hX : Nonempty (X.p.Fiber R)) (hX' : ∀ a b : X.p.Fiber R, Nonempty (Unique (a ⟶ b)))
    (hY' : ∀ a b : Y.p.Fiber R, Nonempty (Unique (a ⟶ b))) :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq F R)).IsEquivalence := by
  let E := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq F R)
  have hs : ∀ a b : Y.p.Fiber R, Subsingleton (a ⟶ b) := fun a b => by
    obtain ⟨h⟩ := hY' a b
    infer_instance
  have : E.Faithful := ⟨fun {a b f g} _ => by
    obtain ⟨h⟩ := hX' a b
    exact Subsingleton.elim f g⟩
  have : E.Full := ⟨fun {a b} f => by
    obtain ⟨h⟩ := hX' a b
    exact ⟨h.default, Subsingleton.elim (h := hs _ _) _ _⟩⟩
  have : E.EssSurj := ⟨fun c => by
    obtain ⟨a⟩ := hX
    obtain ⟨h⟩ := hY' (E.obj a) c
    obtain ⟨h'⟩ := hY' c (E.obj a)
    exact ⟨a, ⟨⟨h.default, h'.default, Subsingleton.elim (h := hs _ _) _ _,
      Subsingleton.elim (h := hs _ _) _ _⟩⟩⟩⟩
  exact { }

variable {B : Type (u + 1)} [Category.{v} B] {C : Type (u + 1)} [Category.{u} C]
  (p : C ⥤ B × CommAlgCat.{u} k)
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)

variable {ρ σ τ : B} (f : ρ ⟶ σ) (g : σ ⟶ τ)

include hfac in
/-- The comparison of an image of an image with the image along the composite is unique. -/
theorem existsUnique_transportCompMap (a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ) :
    ∃! χ : (transportObj p hlift g (transportObj p hlift f a)).1 ⟶
        (transportObj p hlift (f ≫ g) a).1,
      p.map χ = Prod.mkHom
        (eqToHom ((transportObj p hlift g (transportObj p hlift f a)).2.trans
          (transportObj p hlift (f ≫ g) a).2.symm))
        (eqToHom ((transportObj_snd p hlift g _).symm.trans
          ((transportObj_snd p hlift f a).symm.trans (transportObj_snd p hlift (f ≫ g) a)))) ∧
      (transportHom p hlift f a ≫ transportHom p hlift g (transportObj p hlift f a)) ≫ χ =
        transportHom p hlift (f ≫ g) a := by
  refine hfac _ _ _ ?_
  rw [p.map_comp, map_transportHom, map_transportHom, map_transportHom]
  refine Prod.ext ?_ ?_ <;> simp

/-- **The image along a composite is the image of the image**, naturally. -/
def transportCompIso :
    ((operationTransport p hlift hfac f).comp (operationTransport p hlift hfac g)).toFunctor ≅
      (operationTransport p hlift hfac (f ≫ g)).toFunctor :=
  have hinv : ∀ a, ∃ χ : (transportObj p hlift (f ≫ g) a).1 ⟶
      (transportObj p hlift g (transportObj p hlift f a)).1,
      p.map χ = Prod.mkHom
        (eqToHom ((transportObj p hlift (f ≫ g) a).2.trans
          (transportObj p hlift g (transportObj p hlift f a)).2.symm))
        (eqToHom ((transportObj_snd p hlift (f ≫ g) a).symm.trans
          ((transportObj_snd p hlift f a).trans (transportObj_snd p hlift g _)))) ∧
      transportHom p hlift (f ≫ g) a ≫ χ =
        transportHom p hlift f a ≫ transportHom p hlift g (transportObj p hlift f a) := fun a => by
    refine (hfac _ _ _ ?_).exists
    rw [p.map_comp, map_transportHom, map_transportHom, map_transportHom]
    refine Prod.ext ?_ ?_ <;> simp
  have hcancel : ∀ {a b c : C} (φ : a ⟶ b) (χ χ' : b ⟶ c), p.map χ = p.map χ' →
      φ ≫ χ = φ ≫ χ' → χ = χ' := fun {a b c} φ χ χ' h h' =>
    (hfac φ (φ ≫ χ') (p.map χ') (p.map_comp _ _).symm).unique ⟨h, h'⟩ ⟨rfl, rfl⟩
  let hom := fun a => (existsUnique_transportCompMap p hlift hfac f g a).choose
  have hom_spec := fun a => (existsUnique_transportCompMap p hlift hfac f g a).choose_spec.1
  let inv := fun a => (hinv a).choose
  have inv_spec := fun a => (hinv a).choose_spec
  NatIso.ofComponents
    (fun a =>
      { hom := ⟨hom a, IsHomLift.of_fac' _ _ _ (transportObj p hlift g _).2
            (transportObj p hlift (f ≫ g) a).2
            ((congrArg Prod.fst (hom_spec a).1).trans
              (by simp; exact (eqToHom_trans _ _).symm))⟩
        inv := ⟨inv a, IsHomLift.of_fac' _ _ _ (transportObj p hlift (f ≫ g) a).2
            (transportObj p hlift g _).2 ((congrArg Prod.fst (inv_spec a).1).trans
              (by simp; exact (eqToHom_trans _ _).symm))⟩
        hom_inv_id := Subtype.ext (by
          change hom a ≫ inv a = 𝟙 _
          refine hcancel (transportHom p hlift f a ≫
            transportHom p hlift g (transportObj p hlift f a)) _ _ ?_ ?_
          · rw [p.map_comp, (hom_spec a).1, (inv_spec a).1]
            refine Prod.ext ?_ ?_ <;> simp
          · rw [← Category.assoc _ (hom a), (hom_spec a).2, (inv_spec a).2, Category.comp_id])
        inv_hom_id := Subtype.ext (by
          change inv a ≫ hom a = 𝟙 _
          refine hcancel (transportHom p hlift (f ≫ g) a) _ _ ?_ ?_
          · rw [p.map_comp, (hom_spec a).1, (inv_spec a).1]
            refine Prod.ext ?_ ?_ <;> simp
          · rw [← Category.assoc, (inv_spec a).2, (hom_spec a).2, Category.comp_id]) })
    fun {a b} φ => Subtype.ext (by
      let Tf := operationTransport p hlift hfac f
      let Tg := operationTransport p hlift hfac g
      let T := operationTransport p hlift hfac (f ≫ g)
      change (Tg.map (Tf.map φ)).1 ≫ hom b = hom a ≫ (T.map φ).1
      have nf := (existsUnique_transportMap p hlift hfac f φ).choose_spec.1
      have ng := (existsUnique_transportMap p hlift hfac g (Tf.map φ)).choose_spec.1
      have nT := (existsUnique_transportMap p hlift hfac (f ≫ g) φ).choose_spec.1
      have conj : ∀ {A A' B B' : CommAlgCat.{u} k} (m : A ⟶ B) (e₁ : A' = A) (e₂ : B = B')
          {A'' B'' : CommAlgCat.{u} k} (e₃ : A'' = A') (e₄ : B' = B'') {A₀ B₀ : CommAlgCat.{u} k}
          (e₅ : B'' = B₀) (e₆ : A'' = A₀) (e₇ : A₀ = A) (e₈ : B = B₀),
          (eqToHom e₃ ≫ (eqToHom e₁ ≫ m ≫ eqToHom e₂) ≫ eqToHom e₄) ≫ eqToHom e₅ =
            eqToHom e₆ ≫ eqToHom e₇ ≫ m ≫ eqToHom e₈ := by
        intros
        subst_vars
        simp
      have nat : ∀ {A B' A₁ B₁ A₂ B₂ A₃ B₃ : C} (φ : A ⟶ B') (ta : A ⟶ A₁) (tb : B' ⟶ B₁)
          (φ₁ : A₁ ⟶ B₁) (sa : A₁ ⟶ A₂) (sb : B₁ ⟶ B₂) (φ₂ : A₂ ⟶ B₂) (ua : A ⟶ A₃)
          (ub : B' ⟶ B₃) (φ₃ : A₃ ⟶ B₃) (ha : A₂ ⟶ A₃) (hb : B₂ ⟶ B₃),
          ta ≫ φ₁ = φ ≫ tb → sa ≫ φ₂ = φ₁ ≫ sb → ua ≫ φ₃ = φ ≫ ub →
          (ta ≫ sa) ≫ ha = ua → (tb ≫ sb) ≫ hb = ub →
          p.map (φ₂ ≫ hb) = p.map (ha ≫ φ₃) → φ₂ ≫ hb = ha ≫ φ₃ := by
        intro A B' A₁ B₁ A₂ B₂ A₃ B₃ φ ta tb φ₁ sa sb φ₂ ua ub φ₃ ha hb h₁ h₂ h₃ h₄ h₅ h₆
        refine hcancel (ta ≫ sa) _ _ h₆ ?_
        rw [← Category.assoc (ta ≫ sa) ha, h₄, h₃, ← h₅]
        simp only [Category.assoc]
        rw [reassoc_of% h₂, reassoc_of% h₁]
      refine nat φ.1 _ _ _ _ _ _ _ _ _ _ _ nf.2 ng.2 nT.2 (hom_spec a).2 (hom_spec b).2 ?_
      refine (p.map_comp _ _).trans (Eq.trans (Prod.ext ?_ ?_) (p.map_comp _ _).symm)
      · refine (congrArg₂ (· ≫ ·) (fiber_map_fst p (Tg.map (Tf.map φ)))
          (congrArg Prod.fst (hom_spec b).1)).trans ?_
        refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (congrArg Prod.fst (hom_spec a).1)
          (fiber_map_fst p (T.map φ))).symm
        simp
        exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
      · refine (congrArg₂ (· ≫ ·) ((congrArg Prod.snd ng.1).trans
            (congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) (congrArg Prod.snd nf.1)))
          (congrArg Prod.snd (hom_spec b).1)).trans ?_
        refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (congrArg Prod.snd (hom_spec a).1)
          (congrArg Prod.snd nT.1)).symm
        dsimp
        exact conj _ _ _ _ _ _ _ _ _)

/-- The comparison lies over the identities of the algebras. -/
theorem map_transportCompIso_hom (a : (operationFibre p hlift hfac ρ).obj) :
    (operationFibre p hlift hfac τ).p.map ((transportCompIso p hlift hfac f g).hom.app a) =
      eqToHom ((BasedFunctor.w_obj ((operationTransport p hlift hfac f).comp
        (operationTransport p hlift hfac g)) a).trans
          (BasedFunctor.w_obj (operationTransport p hlift hfac (f ≫ g)) a).symm) := by
  unfold transportCompIso
  exact congrArg Prod.snd (existsUnique_transportCompMap p hlift hfac f g a).choose_spec.1.1

section Field

variable {k : Type u} [Field k] [CharZero k] {B : Type (u + 1)} [Category.{v} B]
  {C : Type (u + 1)} [Category.{u} C] (p : C ⥤ B × CommAlgCat.{u} k)
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {ρ σ τ : B} (f : ρ ⟶ σ) (g : σ ⟶ τ)

/-- **Universal left adjointability of transports passes to composites.** -/
theorem isUniversallyLeftAdjointable_transport_comp [InnerFibration (moduleFamilyProj k)]
    [SSet.Quasicategory (moduleFamily k)]
    (hf : Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (operationTransport p hlift hfac f)))
    (hg : Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (operationTransport p hlift hfac g))) :
    Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (operationTransport p hlift hfac (f ≫ g))) :=
  isUniversallyLeftAdjointable_deRhamMap_congr (transportCompIso p hlift hfac f g)
    (map_transportCompIso_hom p hlift hfac f g)
    (by
      rw [deRhamMap_comp']
      exact Prestack.IsUniversallyLeftAdjointable.comp
        (fun _ _ => hf.isLeftAdjointableAt_field _) hg)

end Field

end LanglandsTheory.Hecke

end
