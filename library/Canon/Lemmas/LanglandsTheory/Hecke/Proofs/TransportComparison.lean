import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.TransportCalculus

/-!
# Comparing the transports of two cofibred categories

Let two categories be cofibred in groupoids over operations and algebras, and let morphisms of
their prestacks over two operations come with natural maps, over a map of operations, from the
images of objects to the images of their images.  Then the morphisms commute with the transports up
to a vertical isomorphism, so when they are equivalences over every algebra, universal left
adjointability passes from the one transport to the other.

## Main results

* `LanglandsTheory.Hecke.exists_transportComparisonIso`
* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_transport_of_comparison`
-/

universe u v

open CategoryTheory AlgebraicGeometry SSet Simplicial Opposite DerivedGeometry InfinityCat
  LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Hecke

section Iso

variable {k : Type u} [CommRing k] {B B' C C' : Type (u + 1)} [Category.{v} B]
  [Category.{v} B'] [Category.{u} C] [Category.{u} C']
  (p : C ⥤ B × CommAlgCat.{u} k) (p' : C' ⥤ B' × CommAlgCat.{u} k)
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  (hlift' : ∀ (a : C') {d : B' × CommAlgCat.{u} k} (f : p'.obj a ⟶ d),
    ∃ (b : C') (φ : a ⟶ b), p'.IsHomLift f φ)
  (hfac' : ∀ {a b c : C'} (φ : a ⟶ b) (g : a ⟶ c) (w : p'.obj b ⟶ p'.obj c),
    p'.map φ ≫ w = p'.map g → ∃! χ : b ⟶ c, p'.map χ = w ∧ φ ≫ χ = g)
  {ρ σ : B} (f : ρ ⟶ σ) {ρ' σ' : B'} (f' : ρ' ⟶ σ')
  (Φ : (operationFibre p' hlift' hfac' ρ').toBasedCategory ⥤ᵇ
    (operationFibre p hlift hfac ρ).toBasedCategory)
  (Ψ : (operationFibre p' hlift' hfac' σ').toBasedCategory ⥤ᵇ
    (operationFibre p hlift hfac σ).toBasedCategory)
  (m : ∀ a, (Φ.obj a).1 ⟶ (Ψ.obj ((operationTransport p' hlift' hfac' f').obj a)).1)
  (hm : ∀ a, ∃ h, p.map (m a) = Prod.mkHom (eqToHom (Φ.obj a).2 ≫ f ≫
    eqToHom (Ψ.obj ((operationTransport p' hlift' hfac' f').obj a)).2.symm) (eqToHom h))
  (hnat : ∀ {a b} (φ : a ⟶ b),
    (Φ.map φ).1 ≫ m b = m a ≫ (Ψ.map ((operationTransport p' hlift' hfac' f').map φ)).1)

include hm hnat in
/-- **Comparisons that come with natural maps over a map of operations commute with the
transports**, up to an isomorphism over the identities of algebras. -/
theorem exists_transportComparisonIso :
    ∃ κ : (Φ.comp (operationTransport p hlift hfac f)).toFunctor ≅
        ((operationTransport p' hlift' hfac' f').comp Ψ).toFunctor,
      ∀ a, (operationFibre p hlift hfac σ).p.map (κ.hom.app a) =
        eqToHom ((BasedFunctor.w_obj (Φ.comp (operationTransport p hlift hfac f)) a).trans
          (BasedFunctor.w_obj ((operationTransport p' hlift' hfac' f').comp Ψ) a).symm) := by
  let T := operationTransport p hlift hfac f
  let T' := operationTransport p' hlift' hfac' f'
  have hcancel : ∀ {a b c : C} (φ : a ⟶ b) (χ χ' : b ⟶ c), p.map χ = p.map χ' →
      φ ≫ χ = φ ≫ χ' → χ = χ' := fun {a b c} φ χ χ' h h' =>
    (hfac φ (φ ≫ χ') (p.map χ') (p.map_comp _ _).symm).unique ⟨h, h'⟩ ⟨rfl, rfl⟩
  have hs : ∀ a, (p.obj (T.obj (Φ.obj a)).1).2 = (p.obj (Ψ.obj (T'.obj a)).1).2 := fun a =>
    (transportObj_snd p hlift f (Φ.obj a)).symm.trans (hm a).choose
  have conj : ∀ {r s₁ s₂ : B} (e₀ : r = ρ) (e₁ : σ = s₁) (e₂ : σ = s₂) (e₃ : s₁ = s₂),
      (eqToHom e₀ ≫ f ≫ eqToHom e₁) ≫ eqToHom e₃ = eqToHom e₀ ≫ f ≫ eqToHom e₂ := by
    intros
    subst_vars
    simp
  have hκ : ∀ a, ∃! χ : (T.obj (Φ.obj a)).1 ⟶ (Ψ.obj (T'.obj a)).1,
      p.map χ = Prod.mkHom (eqToHom ((T.obj (Φ.obj a)).2.trans (Ψ.obj (T'.obj a)).2.symm))
        (eqToHom (hs a)) ∧ transportHom p hlift f (Φ.obj a) ≫ χ = m a := fun a => by
    refine hfac _ _ _ ?_
    refine (congrArg (· ≫ _) (map_transportHom p hlift f (Φ.obj a))).trans
      (Eq.trans ?_ (hm a).choose_spec.symm)
    exact Prod.ext (conj _ _ _ ((T.obj (Φ.obj a)).2.trans (Ψ.obj (T'.obj a)).2.symm))
      (eqToHom_trans (transportObj_snd p hlift f (Φ.obj a)) (hs a))
  have hκ' : ∀ a, ∃ χ : (Ψ.obj (T'.obj a)).1 ⟶ (T.obj (Φ.obj a)).1,
      p.map χ = Prod.mkHom (eqToHom ((Ψ.obj (T'.obj a)).2.trans (T.obj (Φ.obj a)).2.symm))
        (eqToHom (hs a).symm) ∧ m a ≫ χ = transportHom p hlift f (Φ.obj a) := fun a => by
    refine (hfac _ _ _ ?_).exists
    refine (congrArg (· ≫ _) (hm a).choose_spec).trans
      (Eq.trans ?_ (map_transportHom p hlift f (Φ.obj a)).symm)
    exact Prod.ext (conj _ _ _ ((Ψ.obj (T'.obj a)).2.trans (T.obj (Φ.obj a)).2.symm))
      (eqToHom_trans (hm a).choose (hs a).symm)
  choose hom hom_spec using fun a => (hκ a).exists
  choose inv inv_spec using hκ'
  have back : ∀ {x y z : C} (l : x ⟶ y) (l' : x ⟶ z) (u : y ⟶ z) (v : z ⟶ y)
      (e₁ : (p.obj y).1 = (p.obj z).1) (e₂ : (p.obj y).2 = (p.obj z).2),
      p.map u = Prod.mkHom (eqToHom e₁) (eqToHom e₂) →
      p.map v = Prod.mkHom (eqToHom e₁.symm) (eqToHom e₂.symm) →
      l ≫ u = l' → l' ≫ v = l → u ≫ v = 𝟙 y := by
    intro x y z l l' u v e₁ e₂ hu hv h₁ h₂
    refine hcancel l _ _ ?_ (by rw [← Category.assoc, h₁, h₂, Category.comp_id])
    rw [p.map_comp, hu, hv, p.map_id]
    refine Prod.ext ?_ ?_ <;> simp
  have nat : ∀ {x x' y y' z z' : C} (φ : x ⟶ x') (t : x ⟶ y) (t' : x' ⟶ y') (φ₁ : y ⟶ y')
      (s : x ⟶ z) (s' : x' ⟶ z') (φ₂ : z ⟶ z') (u : y ⟶ z) (u' : y' ⟶ z'),
      t ≫ φ₁ = φ ≫ t' → t ≫ u = s → t' ≫ u' = s' → φ ≫ s' = s ≫ φ₂ →
      (∃ e, (p.map t).2 = eqToHom e) → (p.map φ₁).1 ≫ (p.map u').1 =
        (p.map u).1 ≫ (p.map φ₂).1 → φ₁ ≫ u' = u ≫ φ₂ := by
    intro x x' y y' z z' φ t t' φ₁ s s' φ₂ u u' h₁ h₂ h₃ h₄ ⟨e, he⟩ hfst
    have h : t ≫ φ₁ ≫ u' = t ≫ u ≫ φ₂ := by
      rw [reassoc_of% h₁, h₃, h₄, reassoc_of% h₂]
    refine hcancel t _ _ ?_ h
    have h' := congrArg (fun w => (p.map w).2) h
    simp only [p.map_comp, prod_comp_snd, he] at h'
    rw [p.map_comp, p.map_comp]
    exact Prod.ext (by simpa using hfst) (by simpa using (cancel_epi (eqToHom e)).1 h')
  have fst_eq : ∀ {x x' : C} {φ : x ⟶ x'} {e : (p.obj x).1 = (p.obj x').1}
      {e' : (p.obj x).2 = (p.obj x').2}, p.map φ = Prod.mkHom (eqToHom e) (eqToHom e') →
      (p.map φ).1 = eqToHom e := fun h => congrArg Prod.fst h
  refine ⟨NatIso.ofComponents
    (fun a =>
      { hom := ⟨hom a, IsHomLift.of_fac' _ _ _ (T.obj (Φ.obj a)).2 (Ψ.obj (T'.obj a)).2
            ((congrArg Prod.fst (hom_spec a).1).trans
              (by simp; exact (eqToHom_trans _ _).symm))⟩
        inv := ⟨inv a, IsHomLift.of_fac' _ _ _ (Ψ.obj (T'.obj a)).2 (T.obj (Φ.obj a)).2
            ((congrArg Prod.fst (inv_spec a).1).trans
              (by simp; exact (eqToHom_trans _ _).symm))⟩
        hom_inv_id := Subtype.ext (back (transportHom p hlift f (Φ.obj a)) (m a) (hom a) (inv a)
          _ _ (hom_spec a).1 (inv_spec a).1 (hom_spec a).2 (inv_spec a).2)
        inv_hom_id := Subtype.ext (back (m a) (transportHom p hlift f (Φ.obj a)) (inv a) (hom a)
          _ _ (inv_spec a).1 (hom_spec a).1 (inv_spec a).2 (hom_spec a).2) })
    (fun {a b} φ => Subtype.ext ?_), fun a => congrArg Prod.snd (hom_spec a).1⟩
  refine nat (Φ.map φ).1 (transportHom p hlift f (Φ.obj a)) (transportHom p hlift f (Φ.obj b))
    (T.map (Φ.map φ)).1 (m a) (m b) (Ψ.map (T'.map φ)).1 (hom a) (hom b)
    (existsUnique_transportMap p hlift hfac f (Φ.map φ)).choose_spec.1.2
    (hom_spec a).2 (hom_spec b).2 (hnat φ)
    ⟨transportObj_snd p hlift f (Φ.obj a),
      congrArg Prod.snd (map_transportHom p hlift f (Φ.obj a))⟩ ?_
  refine (congrArg₂ (· ≫ ·) (fiber_map_fst p (T.map (Φ.map φ))) (fst_eq (hom_spec b).1)).trans
    (Eq.trans ?_ (congrArg₂ (· ≫ ·) (fst_eq (hom_spec a).1)
      (fiber_map_fst p (Ψ.map (T'.map φ)))).symm)
  exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm

end Iso

section Field

variable {k : Type u} [Field k] [CharZero k] {B B' C C' : Type (u + 1)} [Category.{v} B]
  [Category.{v} B'] [Category.{u} C] [Category.{u} C']
  (p : C ⥤ B × CommAlgCat.{u} k) (p' : C' ⥤ B' × CommAlgCat.{u} k)
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  (hlift' : ∀ (a : C') {d : B' × CommAlgCat.{u} k} (f : p'.obj a ⟶ d),
    ∃ (b : C') (φ : a ⟶ b), p'.IsHomLift f φ)
  (hfac' : ∀ {a b c : C'} (φ : a ⟶ b) (g : a ⟶ c) (w : p'.obj b ⟶ p'.obj c),
    p'.map φ ≫ w = p'.map g → ∃! χ : b ⟶ c, p'.map χ = w ∧ φ ≫ χ = g)
  {ρ σ : B} (f : ρ ⟶ σ) {ρ' σ' : B'} (f' : ρ' ⟶ σ')
  (Φ : (operationFibre p' hlift' hfac' ρ').toBasedCategory ⥤ᵇ
    (operationFibre p hlift hfac ρ).toBasedCategory)
  (Ψ : (operationFibre p' hlift' hfac' σ').toBasedCategory ⥤ᵇ
    (operationFibre p hlift hfac σ).toBasedCategory)
  (m : ∀ a, (Φ.obj a).1 ⟶ (Ψ.obj ((operationTransport p' hlift' hfac' f').obj a)).1)
  (hm : ∀ a, ∃ h, p.map (m a) = Prod.mkHom (eqToHom (Φ.obj a).2 ≫ f ≫
    eqToHom (Ψ.obj ((operationTransport p' hlift' hfac' f').obj a)).2.symm) (eqToHom h))
  (hnat : ∀ {a b} (φ : a ⟶ b),
    (Φ.map φ).1 ≫ m b = m a ≫ (Ψ.map ((operationTransport p' hlift' hfac' f').map φ)).1)
  (hΦ : ∀ R, (Functor.Fiber.inducedFunctor
    (ClassicalPrestack.fiberInclusion_comp_eq Φ R)).IsEquivalence)
  (hΨ : ∀ R, (Functor.Fiber.inducedFunctor
    (ClassicalPrestack.fiberInclusion_comp_eq Ψ R)).IsEquivalence)

include hm hnat hΦ hΨ in
/-- **Universal left adjointability passes along comparisons that are equivalences over every
algebra.** -/
theorem isUniversallyLeftAdjointable_transport_of_comparison
    [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
    (h : Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (operationTransport p' hlift' hfac' f'))) :
    Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (operationTransport p hlift hfac f)) := by
  obtain ⟨κ, hκ⟩ := exists_transportComparisonIso p p' hlift hfac hlift' hfac' f f' Φ Ψ m hm hnat
  have eΦ : Prestack.IsPointwiseEquivalence (ClassicalPrestack.deRhamMap Φ) :=
    ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _ fun R _ => hΦ R
  have eΨ : Prestack.IsPointwiseEquivalence (ClassicalPrestack.deRhamMap Ψ) :=
    ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _ fun R _ => hΨ R
  have hcomp : Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (Φ.comp (operationTransport p hlift hfac f))) := by
    refine isUniversallyLeftAdjointable_deRhamMap_congr κ.symm (fun a => ?_) ?_
    · have key : ∀ {D : Type (u + 1)} [Category.{u} D] {E : Type (u + 1)} [Category.{u} E]
          (F : D ⥤ E) {x y : D} (e : x ≅ y) (he : F.obj x = F.obj y),
          F.map e.hom = eqToHom he → F.map e.inv = eqToHom he.symm := by
        intro D _ E _ F x y e he h
        rw [← cancel_epi (F.map e.hom), ← F.map_comp, e.hom_inv_id, F.map_id, h, eqToHom_trans,
          eqToHom_refl]
      exact key _ (κ.app a) _ (hκ a)
    · rw [deRhamMap_comp']
      exact Prestack.IsUniversallyLeftAdjointable.comp
        (fun _ _ => h.isLeftAdjointableAt_field _)
        (isUniversallyLeftAdjointable_of_isPointwiseEquivalence eΨ)
  rw [deRhamMap_comp'] at hcomp
  rw [Prestack.isUniversallyLeftAdjointable_iff_forall] at hcomp ⊢
  exact fun A t => (Prestack.hasKeptUniversalArrows_comp_iff eΦ _ t).1 (hcomp A t)

end Field

end LanglandsTheory.Hecke

end
