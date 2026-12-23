import Canon.Lemmas.IntegralTransform.BaseChange.Colimits

/-!
# Comparison of two adjunctions over a common base by their monads

Let `l` be a left adjoint between the sources of two right adjoints to a common base, commuting
with the free functors.  If both right adjoints detect invertibility, the free objects generate
the source of `l` under colimits, and the comparison of the two monads is invertible, then `l` is
an equivalence.  This is the step by which monadicity compares a tensor product of sheaf
categories with sheaves on a fibre product: the unit of `l` is invertible on free objects, hence
everywhere, and then the counit is invertible by a triangle identity.

## Main results

* `CategoryTheory.Bicategory.isIso_whiskerLeft_unit_of_monad`: an invertible map of monads makes
  the unit invertible on free objects.
* `CategoryTheory.Bicategory.isIso_counit_of_isIso_unit`: the counit step.
* `InfinityCat.TwoCells.isEquivalence_of_generators`: a left adjoint with conservative right
  adjoint and unit invertible on generators is an equivalence.
* `InfinityCat.TwoCells.isEquivalence_of_monad`: the comparison of two monadic adjunctions.
* `InfinityCat.TwoCells.isEquivalence_of_monad_of_cocontinuous`: the same with cocontinuous
  forgetful functors, which make the right adjoint of the comparison cocontinuous.
-/

universe w v u

open CategoryTheory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B} {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r)

include adj in
/-- If whiskering with the right adjoint reflects invertibility and the unit is invertible, so is
the counit. -/
theorem isIso_counit_of_isIso_unit [IsIso adj.unit]
    (hr : ∀ ⦃x y : b ⟶ b⦄ (γ : x ⟶ y), IsIso (γ ▷ r) → IsIso γ) : IsIso adj.counit := by
  refine hr _ ?_
  have h : IsIso (r ◁ adj.unit ⊗≫ adj.counit ▷ r) := by
    have := adj.right_triangle
    dsimp only [rightZigzag] at this
    rw [this]
    infer_instance
  dsimp [bicategoricalComp] at h
  simpa only [isIso_comp_left_iff, isIso_comp_right_iff] using h

/-- Whether whiskering on the right makes a 2-cell invertible only depends on the 1-morphism up to
isomorphism. -/
theorem isIso_whiskerRight_iff_of_iso {x y : a ⟶ b} (γ : x ⟶ y) {g g' : b ⟶ c} (e : g ≅ g') :
    IsIso (γ ▷ g) ↔ IsIso (γ ▷ g') := by
  rw [← isIso_comp_right_iff (γ ▷ g) (y ◁ e.hom), ← whisker_exchange, isIso_comp_left_iff]

variable {f : c ⟶ a} {p : a ⟶ c} {f' : c ⟶ b} {p' : b ⟶ c} (adj₁ : f ⊣ p) (adj₂ : f' ⊣ p')

/-- The mate of the square of free functors with composed right adjoint is the unit. -/
theorem mateEquiv_leftUnitor_comp :
    mateEquiv adj₁ (adj₁.comp adj) (λ_ (f ≫ l)).hom =
      (ρ_ p).hom ≫ (λ_ p).inv ≫ adj.unit ▷ p ≫ (α_ l r p).hom := by
  simp only [mateEquiv_apply', Adjunction.comp_unit, Adjunction.compUnit]
  calc
    _ = 𝟙 _ ⊗≫ p ◁ adj₁.unit ⊗≫ ((p ≫ f) ◁ adj.unit ≫ adj₁.counit ▷ (l ≫ r)) ▷ p ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ rightZigzag adj₁.unit adj₁.counit ⊗≫ adj.unit ▷ p ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      dsimp only [rightZigzag]
      bicategory
    _ = _ := by
      rw [adj₁.right_triangle]
      bicategory

/-- The mate of a square of free functors is the unit followed by the conjugate of the square. -/
theorem mateEquiv_eq_unit_comp (α : 𝟙 c ≫ f' ⟶ f ≫ l) :
    mateEquiv adj₁ adj₂ α = ((ρ_ p).hom ≫ (λ_ p).inv ≫ adj.unit ▷ p ≫ (α_ l r p).hom) ≫
      l ◁ conjugateEquiv (adj₁.comp adj) adj₂ ((λ_ f').inv ≫ α) := by
  conv_lhs => rw [← show leftAdjointSquareConjugate.vcomp (λ_ (f ≫ l)).hom ((λ_ f').inv ≫ α) = α
    by simp [leftAdjointSquareConjugate.vcomp]]
  rw [mateEquiv_conjugateEquiv_vcomp adj₁ (adj₁.comp adj) adj₂, ← mateEquiv_leftUnitor_comp]
  rfl

include adj adj₁ adj₂ in
/-- **The square and the unit.**  For an invertible square of free functors with invertible mate,
the unit of `l` is invertible after the forgetful functor. -/
theorem isIso_unit_whiskerRight_of_mate (α : 𝟙 c ≫ f' ⟶ f ≫ l) [IsIso α]
    [h : IsIso (mateEquiv adj₁ adj₂ α)] : IsIso (adj.unit ▷ p) := by
  rw [mateEquiv_eq_unit_comp adj adj₁ adj₂] at h
  simpa only [Category.assoc, isIso_comp_left_iff, isIso_comp_right_iff] using h

/-- **The monad map and the unit.**  For a square of free functors with mate `U ⟶ l ≫ U'`, the
map of monads `f ≫ U ⟶ f ≫ l ≫ U'` is invertible exactly when the unit of `l` is so on free
objects, after applying the forgetful functor. -/
theorem isIso_whiskerLeft_mateEquiv_iff (α : 𝟙 c ≫ f' ⟶ f ≫ l) [IsIso α] :
    IsIso (f ◁ mateEquiv adj₁ adj₂ α) ↔ IsIso ((f ◁ adj.unit) ▷ p) := by
  rw [mateEquiv_eq_unit_comp adj adj₁ adj₂, whisker_assoc]
  simp only [whiskerLeft_comp, isIso_comp_left_iff, isIso_comp_right_iff]

/-- An invertible map of monads makes the unit invertible on free objects, when whiskering with
the forgetful functor reflects invertibility. -/
theorem isIso_whiskerLeft_unit_of_monad (α : 𝟙 c ≫ f' ⟶ f ≫ l) [IsIso α]
    (hp : ∀ ⦃x y : c ⟶ a⦄ (γ : x ⟶ y), IsIso (γ ▷ p) → IsIso γ)
    [IsIso (f ◁ mateEquiv adj₁ adj₂ α)] : IsIso (f ◁ adj.unit) :=
  hp _ ((isIso_whiskerLeft_mateEquiv_iff adj adj₁ adj₂ α).1 ‹_›)

include adj adj₁ adj₂ in
/-- The right adjoint of the comparison reflects invertibility when the forgetful functor it
commutes with does. -/
theorem isIso_of_whiskerRight_comparison (α : 𝟙 c ≫ f' ⟶ f ≫ l) [IsIso α] {d : B} {x y : d ⟶ b}
    (γ : x ⟶ y) (hp' : IsIso (γ ▷ p') → IsIso γ) (h : IsIso (γ ▷ r)) : IsIso γ := by
  refine hp' ((isIso_whiskerRight_iff_of_iso γ
    (asIso (conjugateEquiv (adj₁.comp adj) adj₂ ((λ_ f').inv ≫ α)))).1 ?_)
  rw [whiskerRight_comp]
  infer_instance

end CategoryTheory.Bicategory

open SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.TwoCells

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCatComparison (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C D E : SSet.QCat.{u}} {l : D ⟶ E} {r : E ⟶ D} (adj : Bicategory.Adjunction l r)

include adj in
/-- An adjunction of quasicategories with invertible unit and counit is an equivalence. -/
theorem isEquivalence_of_adjunction [hη : IsIso adj.unit] [hε : IsIso adj.counit] :
    IsEquivalence l.hom := by
  obtain ⟨u, u₀, u₁, hu⟩ := exists_twoCell_eq adj.unit
  obtain ⟨e, e₀, e₁, he⟩ := exists_twoCell_eq adj.counit
  have : IsIso (twoCell u u₀ u₁) := hu ▸ hη
  have : IsIso (twoCell e e₀ e₁) := he ▸ hε
  exact ⟨D.property, E.property, r.hom,
    ⟨u, u₀, u₁, isInvertibleTransformation_of_isIso_twoCell u u₀ u₁⟩,
    ⟨e, e₀, e₁, isInvertibleTransformation_of_isIso_twoCell e e₀ e₁⟩⟩

include adj in
/-- **Equivalence from generators.**  A left adjoint is an equivalence when its right adjoint is
conservative and preserves the colimits of shapes in `W`, as does the left adjoint, and the unit
is invertible at objects that generate the source under these colimits. -/
theorem isEquivalence_of_generators (W : Set SSet.{u}) (G : Set (D.obj _⦋0⦌))
    (hgen : ∀ P : Set (D.obj _⦋0⦌), G ⊆ P →
      (∀ K ∈ W, ∀ (c : K ⊗ Δ[1] ⟶ D.obj) (x : D.obj _⦋0⦌), IsColimitCocone c x →
        (∀ k, (ι₀ ≫ c).app _ k ∈ P) → x ∈ P) → ∀ x, x ∈ P)
    (hl : ∀ K ∈ W, PreservesColimitsOfShape K l.hom)
    (hr : ∀ K ∈ W, PreservesColimitsOfShape K r.hom)
    (hcons : ∀ ⦃x y : E.obj _⦋0⦌⦄ (s : Edge x y),
      IsInvertibleEdge (s.map r.hom) → IsInvertibleEdge s)
    (hm : ∀ x ∈ G, IsIso (Bicategory.whiskerLeft (pointMap x) adj.unit)) :
    IsEquivalence l.hom := by
  have : IsIso adj.unit := isIso_of_generators adj.unit W G hgen
    (fun _ _ c x h => (Category.comp_id c).symm ▸ h)
    (fun K hK => preservesColimitsOfShape_comp (hl K hK) (hr K hK)) hm
  have : IsIso adj.counit := Bicategory.isIso_counit_of_isIso_unit adj fun _ _ γ hγ =>
    isIso_of_forall_whiskerRight (fun _ : Unit => r) (fun _ _ s hs => hcons s (hs ())) γ
      fun _ => hγ
  exact isEquivalence_of_adjunction adj

include adj in
/-- **Comparison of monadic adjunctions.**  Let `f ⊣ p` and `f' ⊣ p'` be adjunctions from a
common base with conservative right adjoints, and let `l` be a left adjoint with `f' ≅ f ≫ l`,
preserving, as its right adjoint does, the colimits of shapes in `W`, under which the values of
`f` generate.  If the induced map of monads is invertible, then `l` is an equivalence. -/
theorem isEquivalence_of_monad {f : C ⟶ D} {p : D ⟶ C} {f' : C ⟶ E} {p' : E ⟶ C}
    (adj₁ : Bicategory.Adjunction f p) (adj₂ : Bicategory.Adjunction f' p')
    (α : 𝟙 C ≫ f' ⟶ f ≫ l) [IsIso α] (W : Set SSet.{u})
    (hgen : ∀ P : Set (D.obj _⦋0⦌), (∀ x, f.hom.app _ x ∈ P) →
      (∀ K ∈ W, ∀ (c : K ⊗ Δ[1] ⟶ D.obj) (x : D.obj _⦋0⦌), IsColimitCocone c x →
        (∀ k, (ι₀ ≫ c).app _ k ∈ P) → x ∈ P) → ∀ x, x ∈ P)
    (hl : ∀ K ∈ W, PreservesColimitsOfShape K l.hom)
    (hr : ∀ K ∈ W, PreservesColimitsOfShape K r.hom)
    (hp : ∀ ⦃x y : D.obj _⦋0⦌⦄ (s : Edge x y),
      IsInvertibleEdge (s.map p.hom) → IsInvertibleEdge s)
    (hp' : ∀ ⦃x y : E.obj _⦋0⦌⦄ (s : Edge x y),
      IsInvertibleEdge (s.map p'.hom) → IsInvertibleEdge s)
    [IsIso (Bicategory.whiskerLeft f (Bicategory.mateEquiv adj₁ adj₂ α))] :
    IsEquivalence l.hom := by
  have hp₂ : ∀ {A : SSet.QCat.{u}} {x y : A ⟶ D} (γ : x ⟶ y),
      IsIso (Bicategory.whiskerRight γ p) → IsIso γ := fun γ hγ =>
    isIso_of_forall_whiskerRight (fun _ : Unit => p) (fun _ _ s hs => hp s (hs ())) γ fun _ => hγ
  have hp₂' : ∀ {A : SSet.QCat.{u}} {x y : A ⟶ E} (γ : x ⟶ y),
      IsIso (Bicategory.whiskerRight γ p') → IsIso γ := fun γ hγ =>
    isIso_of_forall_whiskerRight (fun _ : Unit => p') (fun _ _ s hs => hp' s (hs ())) γ fun _ => hγ
  have hunit : IsIso adj.unit := by
    refine isIso_of_generators adj.unit W (Set.range (f.hom.app _))
      (fun P hP hcl => hgen P (fun x => hP ⟨x, rfl⟩) hcl)
      (fun _ _ c x h => (Category.comp_id c).symm ▸ h)
      (fun K hK => preservesColimitsOfShape_comp (hl K hK) (hr K hK)) ?_
    rintro _ ⟨x, rfl⟩
    have := Bicategory.isIso_whiskerLeft_unit_of_monad adj adj₁ adj₂ α fun _ _ γ hγ => hp₂ γ hγ
    rw [show pointMap (C := D) (f.hom.app _ x) = pointMap x ≫ f from
      ObjectProperty.hom_ext _ (SSet.const_comp x f.hom).symm]
    exact (Bicategory.isIso_comp_whiskerLeft_iff _ _ _).2
      (@Bicategory.whiskerLeft_isIso _ _ _ _ _ _ _ _ _ this)
  have : IsIso adj.counit := Bicategory.isIso_counit_of_isIso_unit adj fun _ _ γ hγ =>
    Bicategory.isIso_of_whiskerRight_comparison adj adj₁ adj₂ α γ (hp₂' γ) hγ
  exact isEquivalence_of_adjunction adj

include adj in
/-- **Comparison of monadic adjunctions with cocontinuous forgetful functors.**  When the two
forgetful functors preserve colimits of the shapes in `W` and these exist in the base and in the
source, so does the right adjoint of the comparison, and no condition on it is needed. -/
theorem isEquivalence_of_monad_of_cocontinuous {f : C ⟶ D} {p : D ⟶ C} {f' : C ⟶ E}
    {p' : E ⟶ C} (adj₁ : Bicategory.Adjunction f p) (adj₂ : Bicategory.Adjunction f' p')
    (α : 𝟙 C ≫ f' ⟶ f ≫ l) [IsIso α] (W : Set SSet.{u})
    (hgen : ∀ P : Set (D.obj _⦋0⦌), (∀ x, f.hom.app _ x ∈ P) →
      (∀ K ∈ W, ∀ (c : K ⊗ Δ[1] ⟶ D.obj) (x : D.obj _⦋0⦌), IsColimitCocone c x →
        (∀ k, (ι₀ ≫ c).app _ k ∈ P) → x ∈ P) → ∀ x, x ∈ P)
    (hC : ∀ K ∈ W, HasColimitsOfShape K C.obj) (hD : ∀ K ∈ W, HasColimitsOfShape K D.obj)
    (hl : ∀ K ∈ W, PreservesColimitsOfShape K l.hom)
    (hpW : ∀ K ∈ W, PreservesColimitsOfShape K p.hom)
    (hp'W : ∀ K ∈ W, PreservesColimitsOfShape K p'.hom)
    (hp : ∀ ⦃x y : D.obj _⦋0⦌⦄ (s : Edge x y),
      IsInvertibleEdge (s.map p.hom) → IsInvertibleEdge s)
    (hp' : ∀ ⦃x y : E.obj _⦋0⦌⦄ (s : Edge x y),
      IsInvertibleEdge (s.map p'.hom) → IsInvertibleEdge s)
    [IsIso (Bicategory.whiskerLeft f (Bicategory.mateEquiv adj₁ adj₂ α))] :
    IsEquivalence l.hom := by
  refine isEquivalence_of_monad adj adj₁ adj₂ α W hgen hl (fun K hK => ?_) hp hp'
  refine preservesColimitsOfShape_of_jointlyConservative (fun _ : Unit => p)
    (fun _ _ s hs => hp s (hs ())) (hD K hK) (fun _ => hpW K hK) fun _ => ?_
  exact preservesColimitsOfShape_of_iso (Bicategory.conjugateIsoEquiv (adj₁.comp adj) adj₂
    ((Bicategory.leftUnitor f').symm ≪≫ asIso α)).symm (hC K hK) (hp'W K hK)

end InfinityCat.TwoCells
