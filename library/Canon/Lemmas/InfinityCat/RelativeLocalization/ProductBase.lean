import Canon.Lemmas.CategoryTheory.FiberedCategory.ExplicitLifts
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.InfinityCat.NerveClassClosure
import Canon.Lemmas.InfinityCat.RelativeLocalization.Opfibration

/-!
# Classes of maps over isomorphisms, and opfibrations over a product

Let `W` be a class of maps of an opfibration that lie over isomorphisms.  To localise at `W` is to
localise at its members over identities.  If the base is a product `I × J` and these members are
stable under cocartesian transport, then so are the members over identities of `I`.

## Main results

* `InfinityCat.RelativeLocalization.isLocalizationAt_vertical_iff`
* `InfinityCat.RelativeLocalization.isStronglyCocartesian_comp_fst`
* `InfinityCat.RelativeLocalization.isStableVertical_comp_fst`
-/

universe v u

open CategoryTheory Simplicial SSet

namespace InfinityCat.RelativeLocalization

variable {T I J : Type*} [Category T] [Category I] [Category J]

/-- A map over an isomorphism is an isomorphism followed by a map over an identity. -/
theorem exists_isIso_comp_vertical {p : T ⥤ I} (hp : ∀ (a : T) {i : I} (g : p.obj a ⟶ i),
      ∃ (b : T) (ψ : a ⟶ b), p.IsStronglyCocartesian g ψ) {a b : T} (f : a ⟶ b)
    [IsIso (p.map f)] : ∃ (a' : T) (χ : a ⟶ a') (f' : a' ⟶ b), IsIso χ ∧ χ ≫ f' = f ∧
      p.IsHomLift (𝟙 (p.obj a')) f' := by
  obtain ⟨a', χ, hχ⟩ := hp a (p.map f)
  have : IsIso χ := Functor.IsStronglyCocartesian.isIso_of_base_isIso p (p.map f) χ
  have hb : p.obj a' = p.obj b := IsHomLift.codomain_eq p (p.map f) χ
  refine ⟨a', χ, inv χ ≫ f, this, IsIso.hom_inv_id_assoc _ _,
    IsHomLift.of_fac' _ _ _ rfl hb.symm ?_⟩
  have e := IsHomLift.fac' p (p.map f) χ
  simp only [Functor.map_comp, Functor.map_inv]
  rw [IsIso.inv_comp_eq, e]
  simp

/-- **Localising at maps over isomorphisms is localising at those over identities.** -/
theorem isLocalizationAt_vertical_iff {T : Type (max u v)} [Category.{v} T] {p : T ⥤ I}
    (hp : ∀ (a : T) {i : I} (g : p.obj a ⟶ i),
      ∃ (b : T) (ψ : a ⟶ b), p.IsStronglyCocartesian g ψ) {W : MorphismProperty T} [W.RespectsIso]
    (hW : ∀ ⦃a b : T⦄ (f : a ⟶ b), W f → IsIso (p.map f)) {E : SSet.{max u v}} [Quasicategory E]
    (L : nerve T ⟶ E) :
    IsLocalizationAt (nerveEdges fun a _ f => p.IsHomLift (𝟙 (p.obj a)) f ∧ W f) L ↔
      IsLocalizationAt (nerveEdges W) L := by
  have key : ∀ (E : SSet.{max u v}) [Quasicategory E] (G : nerve T ⟶ E),
      (∀ e, nerveEdges (fun a _ f => p.IsHomLift (𝟙 (p.obj a)) f ∧ W f) e →
        E.IsInvertibleEdge (G.app _ e)) → ∀ e, nerveEdges W e → E.IsInvertibleEdge (G.app _ e) := by
    intro E _ G hG e he
    obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have := hW f he
    obtain ⟨a', χ, f', hχ, rfl, hf'⟩ := exists_isIso_comp_vertical hp f
    exact isInvertibleEdge_app_comp G
      (LocalizationExistence.isInvertibleEdge_app G (isInvertibleEdge_nerve_mk₁ χ))
      (hG _ ⟨hf', (W.cancel_left_of_respectsIso χ f').1 he⟩)
  refine ⟨fun h => isLocalizationAt_of_generated h (fun _ he => he.2) key, fun h =>
    ⟨fun e he => h.1 e he.2, fun E' hE' => ⟨(h.2 E' hE').1, (h.2 E' hE').2.1, fun G =>
      ((h.2 E' hE').2.2 G).trans ⟨fun hG e he => hG e he.2, fun hG => ?_⟩⟩⟩⟩
  exact key E' (homOfVertex G) hG

variable {p : T ⥤ I × J}

/-- A strongly cocartesian map over an isomorphism of `J` is one over `I`. -/
theorem isStronglyCocartesian_comp_fst {i j : I × J} {f : i ⟶ j} [hf : IsIso f.2]
    {A B : T} {ψ : A ⟶ B} (h : p.IsStronglyCocartesian f ψ) :
    (p ⋙ CategoryTheory.Prod.fst I J).IsStronglyCocartesian f.1 ψ ∧ IsIso (p.map ψ).2 := by
  subst_hom_lift p f ψ
  refine ⟨{ toIsHomLift := inferInstanceAs ((p ⋙ CategoryTheory.Prod.fst I J).IsHomLift
    ((p ⋙ CategoryTheory.Prod.fst I J).map ψ) ψ), universal_property' := ?_ }, hf⟩
  intro B' g φ hφ
  have e : (p.map ψ).1 ≫ g = (p.map φ).1 := @IsHomLift.eq_of_isHomLift _ _ _ _ _ _ _ _ φ hφ
  let γ : p.obj B ⟶ p.obj B' := (g, inv (p.map ψ).2 ≫ (p.map φ).2)
  have hγ : p.map φ = p.map ψ ≫ γ := Prod.ext e.symm (IsIso.hom_inv_id_assoc _ _).symm
  have : p.IsHomLift (p.map ψ ≫ γ) φ := hγ ▸ inferInstance
  obtain ⟨χ, ⟨hχ, hψχ⟩, hu⟩ := h.universal_property' γ φ
  refine ⟨χ, ⟨?_, hψχ⟩, fun χ' ⟨h', hψχ'⟩ => hu χ' ⟨?_, hψχ'⟩⟩
  · have hχ' : γ = p.map χ := @IsHomLift.eq_of_isHomLift _ _ _ _ _ _ _ _ χ hχ
    rw [show g = (p ⋙ CategoryTheory.Prod.fst I J).map χ from congrArg Prod.fst hχ']
    infer_instance
  · rw [show γ = p.map χ' from Prod.ext (@IsHomLift.eq_of_isHomLift _ _ _ _ _ _ _ _ χ' h')
      ((IsIso.inv_comp_eq _).2 ((congrArg (fun t => (p.map t).2) hψχ').symm.trans
        (congrArg Prod.snd (p.map_comp ψ χ'))))]
    infer_instance

/-- The class over identities of one factor. -/
abbrev fstVertical (p : T ⥤ I × J) (W : MorphismProperty T) : MorphismProperty T := fun a _ f =>
  (p ⋙ CategoryTheory.Prod.fst I J).IsHomLift (𝟙 ((p ⋙ CategoryTheory.Prod.fst I J).obj a)) f ∧ W f

/-- **Over one factor a stable class is stable.** -/
theorem isStableVertical_comp_fst (hp : ∀ (a : T) {i : I × J} (g : p.obj a ⟶ i),
      ∃ (b : T) (ψ : a ⟶ b), p.IsStronglyCocartesian g ψ) {V W : MorphismProperty T}
    [W.RespectsIso] (hW : ∀ ⦃a b : T⦄ (f : a ⟶ b), W f → IsIso (p.map f))
    (hV : IsStableVertical p V)
    (hVW : ∀ ⦃a b : T⦄ (f : a ⟶ b), V f ↔ p.IsHomLift (𝟙 (p.obj a)) f ∧ W f) :
    IsStableVertical (p ⋙ CategoryTheory.Prod.fst I J) (fstVertical p W) where
  vertical _ _ _ h := h.1
  iso a b f _ h := ⟨h, (congrArg (@W a b) (Category.id_comp f)).mp
    ((W.cancel_right_of_respectsIso (𝟙 a) f).2 ((hVW _).1 (hV.iso (𝟙 a) inferInstance)).2)⟩
  comp a b d f g hf hg := by
    have := hf.1
    have := hg.1
    refine ⟨?_, ?_⟩
    · let q := p ⋙ CategoryTheory.Prod.fst I J
      have hb : q.obj b = q.obj a := IsHomLift.codomain_eq q (𝟙 (q.obj a)) f
      have : q.IsHomLift (𝟙 (q.obj a)) g := hb ▸ hg.1
      exact IsHomLift.comp_of_lift_id q (q.obj a) f g
    · have := hW f hf.2
      have := hW g hg.2
      obtain ⟨b', χ, g', hχ, rfl, hg'⟩ := exists_isIso_comp_vertical hp g
      have hWg : W g' := (W.cancel_left_of_respectsIso χ g').1 hg.2
      have hWf : W (f ≫ χ) := (W.cancel_right_of_respectsIso f χ).2 hf.2
      have := hW _ hWf
      obtain ⟨a', ψ, f', hψ, e, hf'⟩ := exists_isIso_comp_vertical hp (f ≫ χ)
      rw [← e] at hWf
      rw [← Category.assoc, ← e, Category.assoc]
      refine (W.cancel_left_of_respectsIso ψ _).2 ((hVW _).1 (hV.comp _ _ ((hVW _).2 ⟨hf', ?_⟩)
        ((hVW _).2 ⟨hg', hWg⟩))).2
      exact (W.cancel_left_of_respectsIso ψ f').1 hWf
  transport a a' b b' i j f φ φ' w w' hφ hφ' hw' hsq hw := by
    let q := p ⋙ CategoryTheory.Prod.fst I J
    refine ⟨?_, ?_⟩
    · obtain rfl : q.obj a' = j := IsHomLift.codomain_eq q f φ
      exact hw'
    · obtain rfl : q.obj b = i := IsHomLift.domain_eq q f φ'
      have := hW w hw.2
      obtain ⟨a₁, χ, w₁, hχ, rfl, hw₁⟩ := exists_isIso_comp_vertical hp w
      have hWw : W w₁ := (W.cancel_left_of_respectsIso χ w₁).1 hw.2
      have hb : p.obj b = p.obj a₁ := IsHomLift.codomain_eq p (𝟙 (p.obj a₁)) w₁
      let f₀ : p.obj b ⟶ (j, (p.obj b).2) := (f, 𝟙 _)
      have hp' : ∀ (c : T) {R i : I × J} (_ : p.obj c = R) (g : R ⟶ i),
          ∃ (d : T) (ψ : c ⟶ d), p.IsStronglyCocartesian g ψ := by
        rintro c _ i rfl g
        exact hp c g
      obtain ⟨a₂, φ₁, hφ₁⟩ := hp' a₁ hb.symm f₀
      obtain ⟨b₂, φ₂, hφ₂⟩ := hp' b rfl f₀
      have hf₀ : IsIso f₀.2 := inferInstanceAs (IsIso (𝟙 _))
      have h₁ : q.IsStronglyCocartesian f φ₁ := (isStronglyCocartesian_comp_fst hφ₁).1
      have h₂ : q.IsStronglyCocartesian f φ₂ := (isStronglyCocartesian_comp_fst hφ₂).1
      have ha : q.obj a = q.obj b := IsHomLift.domain_eq q f φ
      have hχ' : q.IsHomLift (𝟙 (q.obj b)) χ := by
        refine IsHomLift.of_fac' _ _ _ ha (congrArg Prod.fst hb).symm ?_
        have e₁ : q.map (χ ≫ w₁) = eqToHom ha := by
          have := hw.1
          refine (IsHomLift.fac' q (𝟙 (q.obj a)) (χ ≫ w₁)).trans ?_
          simp
        have e₂ : q.map w₁ = eqToHom (congrArg Prod.fst hb).symm := by
          refine (congrArg Prod.fst (IsHomLift.fac' p (𝟙 (p.obj a₁)) w₁)).trans ?_
          simp [eqToHom_fst]
        rw [q.map_comp, e₂] at e₁
        simp [← e₁]
      have h₃ : q.IsStronglyCocartesian f (χ ≫ φ₁) :=
        h₁.comp_left_id (Functor.IsStronglyCocartesian.of_isIso q (𝟙 (q.obj b)) χ)
      let u := Functor.IsCocartesian.codomainUniqueUpToIso q f (χ ≫ φ₁) φ
      have hu : (χ ≫ φ₁) ≫ u.hom = φ := Functor.IsCocartesian.fac q f (χ ≫ φ₁) φ
      let u' := Functor.IsCocartesian.codomainUniqueUpToIso q f φ₂ φ'
      have hu' : φ₂ ≫ u'.hom = φ' := Functor.IsCocartesian.fac q f φ₂ φ'
      have hs : φ₁ ≫ u.hom ≫ w' ≫ u'.inv = w₁ ≫ φ₂ := by
        rw [← cancel_epi χ, ← Category.assoc φ₁, ← Category.assoc χ, ← Category.assoc χ, hu,
          ← Category.assoc, hsq, ← hu']
        simp
      have hl : p.IsHomLift (𝟙 (j, (p.obj b).2)) (u.hom ≫ w' ≫ u'.inv) := by
        have ha₂ : p.obj a₂ = (j, (p.obj b).2) := IsHomLift.codomain_eq p f₀ φ₁
        have hb₂ : p.obj b₂ = (j, (p.obj b).2) := IsHomLift.codomain_eq p f₀ φ₂
        refine IsHomLift.of_fac' _ _ _ ha₂ hb₂ (Prod.ext ?_ ?_)
        · have : q.IsHomLift (𝟙 j) u.hom := Functor.IsCocartesian.map_isHomLift q f (χ ≫ φ₁) φ
          have : q.IsHomLift (𝟙 j) u'.inv := Functor.IsCocartesian.map_isHomLift q f φ' φ₂
          have := IsHomLift.comp_of_lift_id q j w' u'.inv
          have := IsHomLift.comp_of_lift_id q j u.hom (w' ≫ u'.inv)
          refine (IsHomLift.fac' q (𝟙 j) (u.hom ≫ w' ≫ u'.inv)).trans ?_
          simp [eqToHom_fst]
        · have e := congrArg Prod.snd ((p.map_comp φ₁ _).symm.trans
            ((congrArg (fun t => p.map t) hs).trans (p.map_comp w₁ φ₂)))
          rw [IsHomLift.fac' p f₀ φ₁, IsHomLift.fac' p f₀ φ₂,
            IsHomLift.fac' p (𝟙 (p.obj a₁)) w₁] at e
          simpa [eqToHom_snd, f₀, eqToHom_comp_iff] using e
      have := ((hVW _).1 (hV.transport f₀ φ₁ φ₂ w₁ _ hφ₁ hφ₂ hl hs ((hVW _).2 ⟨hw₁, hWw⟩))).2
      rwa [W.cancel_left_of_respectsIso, W.cancel_right_of_respectsIso] at this

end InfinityCat.RelativeLocalization
