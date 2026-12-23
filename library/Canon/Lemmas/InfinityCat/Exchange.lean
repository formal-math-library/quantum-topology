import Canon.InfinityCat.ExchangeMap
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.HoTwoCells
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Natural equivalences from exchange maps

Every square of left adjoints filled by a natural transformation has an exchange map between the
composites through the right adjoints, namely the mate in the homotopy 2-category, and this is
invertible as soon as its components are isomorphisms of the homotopy category.  So natural
equivalences of composites of pullbacks and pushforwards only need computations in homotopy
categories.  As a special case right adjoints of naturally equivalent functors are naturally
equivalent.

## Main results

* `InfinityCat.Adjunction.exists_isExchangeMap`: exchange maps exist, with the mate as 2-cell.
* `InfinityCat.Adjunction.areNaturallyEquivalent_of_isIso_exchange`: the criterion on components.
* `InfinityCat.Adjunction.areNaturallyEquivalent_right`: uniqueness of right adjoints.
-/

universe w v u

open CategoryTheory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : B} {g : a ⟶ c} {h : b ⟶ d} {l₁ : a ⟶ b}
  {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c}

/-- The mate corresponds under the second adjunction to the square followed by the first
counit. -/
theorem mateEquiv_eq_homEquiv₂ (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h) :
    mateEquiv adj₁ adj₂ α = adj₂.homEquiv₂ ((α_ r₁ g l₂).hom ≫ r₁ ◁ α ≫ (α_ r₁ l₁ h).inv ≫
      adj₁.counit ▷ h ≫ (λ_ h).hom) := by
  rw [mateEquiv_apply', Adjunction.homEquiv₂_apply]
  bicategory

end CategoryTheory.Bicategory

open SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

open TwoCells

attribute [local instance] TwoCells.homCategoryQCat

/-- Naturally isomorphic functors of the homotopy 2-category are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isIso {C D : SSet.QCat.{u}} {f g : C ⟶ D} (m : f ⟶ g)
    [hm : IsIso m] : AreNaturallyEquivalent f.hom g.hom := by
  obtain ⟨h, h₀, h₁, rfl⟩ := exists_twoCell_eq m
  exact ⟨h, h₀, h₁, isInvertibleTransformation_of_isIso_twoCell h h₀ h₁⟩

/-- Two 2-cells of homotopies joined by equalities compose as the homotopies read between the
equal functors. -/
theorem TwoCells.eqToHom_twoCell_comp {C D : SSet.QCat.{u}} {f' f g g' k k' : C ⟶ D}
    {x y : C.obj ⊗ Δ[1] ⟶ D.obj} (e₀ : f' = f) (e : g = g') (e' : k = k')
    (x₀ : ι₀ ≫ x = f.hom) (x₁ : ι₁ ≫ x = g.hom) (y₀ : ι₀ ≫ y = g'.hom) (y₁ : ι₁ ≫ y = k.hom)
    {z : C ⟶ D} (x₀' : ι₀ ≫ x = f'.hom) (x₁' : ι₁ ≫ x = z.hom) (y₀' : ι₀ ≫ y = z.hom)
    (y₁' : ι₁ ≫ y = k'.hom) :
    eqToHom e₀ ≫ twoCell x x₀ x₁ ≫ eqToHom e ≫ twoCell y y₀ y₁ ≫ eqToHom e' =
      twoCell x x₀' x₁' ≫ twoCell y y₀' y₁' := by
  subst e₀ e e'
  obtain rfl : z = g := ObjectProperty.hom_ext _ (x₁'.symm.trans x₁)
  simp

namespace Adjunction

variable {C D C' D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {F' : C' ⟶ D'} {G' : D' ⟶ C'}

/-- An adjunction of quasicategories as one in the homotopy 2-category. -/
def twoCellAdjunction (adj : InfinityCat.Adjunction F G) : Bicategory.Adjunction F G where
  unit := twoCell adj.unit adj.ι₀_unit adj.ι₁_unit
  counit := twoCell adj.counit adj.ι₀_counit adj.ι₁_counit
  left_triangle := (leftZigzag_twoCell_iff _ _ _ _ _ _).2 adj.left_triangle
  right_triangle := (rightZigzag_twoCell_iff _ _ _ _ _ _).2 adj.right_triangle

/-- The transpose under `F' ⊣ G'` of the 2-cell of a homotopy `d` to `b ≫ G'` is `d` followed
by `F'` and then by the counit along `b`. -/
theorem homEquiv₂_symm_twoCell (adj' : InfinityCat.Adjunction F' G') {f : D ⟶ C'} {b : D ⟶ D'}
    (d : D.obj ⊗ Δ[1] ⟶ C'.obj) (d₀ : ι₀ ≫ d = f.hom) (d₁ : ι₁ ≫ d = (b ≫ G').hom)
    (r₀ : ι₀ ≫ d ≫ F'.hom = (f ≫ F').hom) (r₁ : ι₁ ≫ d ≫ F'.hom = ((b ≫ G') ≫ F').hom)
    (s₀ : ι₀ ≫ (b.hom ▷ Δ[1]) ≫ adj'.counit = ((b ≫ G') ≫ F').hom)
    (s₁ : ι₁ ≫ (b.hom ▷ Δ[1]) ≫ adj'.counit = b.hom) :
    adj'.twoCellAdjunction.homEquiv₂.symm (twoCell d d₀ d₁) =
      twoCell (d ≫ F'.hom) r₀ r₁ ≫ twoCell ((b.hom ▷ Δ[1]) ≫ adj'.counit) s₀ s₁ := by
  change Bicategory.whiskerRight (twoCell d d₀ d₁) F' ≫
    (Bicategory.associator b G' F').hom ≫
    Bicategory.whiskerLeft b (twoCell adj'.counit adj'.ι₀_counit adj'.ι₁_counit) ≫
    (Bicategory.rightUnitor b).hom = _
  refine ((congrArg₂ (· ≫ ·) (twoCell_whiskerRight d d₀ d₁ F' r₀ r₁)
    (congrArg₂ (· ≫ ·)
      (congrArg Iso.hom (Bicategory.Strict.associator_eqToIso b G' F'))
      (congrArg₂ (· ≫ ·)
        (whiskerLeft_twoCell adj'.counit adj'.ι₀_counit adj'.ι₁_counit b
          (by rw [ι₀_comp_assoc, adj'.ι₀_counit]; rfl) (by rw [s₁]; rfl))
        (congrArg Iso.hom (Bicategory.Strict.rightUnitor_eqToIso b))))).trans ?_)
  exact (Category.id_comp _).symm.trans
    (eqToHom_twoCell_comp rfl (Category.assoc b G' F') (Category.comp_id b)
      r₀ r₁ _ _ r₀ r₁ s₀ s₁)

/-- **Existence of exchange maps.**  A square of left adjoints filled by a natural transformation
has an exchange map, whose 2-cell is the mate. -/
theorem exists_isExchangeMap (adj : InfinityCat.Adjunction F G)
    (adj' : InfinityCat.Adjunction F' G') (a : C ⟶ C') (b : D ⟶ D')
    (α : C.obj ⊗ Δ[1] ⟶ D'.obj) (α₀ : ι₀ ≫ α = (a ≫ F').hom) (α₁ : ι₁ ≫ α = (F ≫ b).hom) :
    ∃ (d : D.obj ⊗ Δ[1] ⟶ C'.obj) (d₀ : ι₀ ≫ d = (G ≫ a).hom) (d₁ : ι₁ ≫ d = (b ≫ G').hom),
      IsExchangeMap adj adj' a b α d ∧ twoCell d d₀ d₁ =
        Bicategory.mateEquiv adj.twoCellAdjunction adj'.twoCellAdjunction
          (twoCell α α₀ α₁) := by
  obtain ⟨d, d₀, d₁, hd⟩ := exists_twoCell_eq
    (Bicategory.mateEquiv adj.twoCellAdjunction adj'.twoCellAdjunction (twoCell α α₀ α₁))
  have key := (adj'.twoCellAdjunction.homEquiv₂.symm_apply_eq).2
    (hd.trans (Bicategory.mateEquiv_eq_homEquiv₂ _ _ _))
  have p₀ : ι₀ ≫ (G.hom ▷ Δ[1]) ≫ α = (G ≫ a ≫ F').hom := by
    rw [ι₀_comp_assoc, α₀]; rfl
  have p₁ : ι₁ ≫ (G.hom ▷ Δ[1]) ≫ α = (G ≫ F ≫ b).hom := by
    rw [ι₁_comp_assoc, α₁]; rfl
  have q₀ : ι₀ ≫ adj.counit ≫ b.hom = (G ≫ F ≫ b).hom := by
    rw [← Category.assoc, adj.ι₀_counit]; rfl
  have q₁ : ι₁ ≫ adj.counit ≫ b.hom = b.hom := by
    rw [← Category.assoc, adj.ι₁_counit, Category.id_comp]
  have r₀ : ι₀ ≫ d ≫ F'.hom = ((G ≫ a) ≫ F').hom := by
    rw [← Category.assoc, d₀]; rfl
  have r₁ : ι₁ ≫ d ≫ F'.hom = ((b ≫ G') ≫ F').hom := by
    rw [← Category.assoc, d₁]; rfl
  have s₀ : ι₀ ≫ (b.hom ▷ Δ[1]) ≫ adj'.counit = ((b ≫ G') ≫ F').hom := by
    rw [ι₀_comp_assoc, adj'.ι₀_counit]; rfl
  have s₁ : ι₁ ≫ (b.hom ▷ Δ[1]) ≫ adj'.counit = b.hom := by
    rw [ι₁_comp_assoc, adj'.ι₁_counit, Category.comp_id]
  obtain ⟨e, e₀, e₁, he⟩ := exists_twoCell_eq
    (twoCell (f := (G ≫ a) ≫ F') (g := G ≫ F ≫ b) ((G.hom ▷ Δ[1]) ≫ α) p₀ p₁ ≫
      twoCell (f := G ≫ F ≫ b) (g := b) (adj.counit ≫ b.hom) q₀ q₁)
  obtain ⟨σ, σ₂, σ₀, σ₁⟩ := (twoCell_comp_twoCell_iff _ _ _ p₀ p₁ q₀ q₁ e₀ e₁).1 he.symm
  obtain ⟨τ, τ₂, τ₀, τ₁⟩ := (twoCell_comp_twoCell_iff _ _ _ r₀ r₁ s₀ s₁ e₀ e₁).1
    (by
      refine Eq.trans ?_ he.symm
      refine Eq.trans ?_ (key.trans ?_)
      · exact (homEquiv₂_symm_twoCell adj' d d₀ d₁ r₀ r₁ s₀ s₁).symm
      · change _ ≫ _ ≫ _ ≫ Bicategory.whiskerRight
          (twoCell adj.counit adj.ι₀_counit adj.ι₁_counit) b ≫ _ = _
        refine (congrArg₂ (· ≫ ·)
          (congrArg Iso.hom (Bicategory.Strict.associator_eqToIso G a F'))
          (congrArg₂ (· ≫ ·) (whiskerLeft_twoCell α α₀ α₁ G p₀ p₁)
            (congrArg₂ (· ≫ ·)
              (congrArg Iso.inv (Bicategory.Strict.associator_eqToIso G F b))
              (congrArg₂ (· ≫ ·)
                (twoCell_whiskerRight adj.counit adj.ι₀_counit adj.ι₁_counit b
                  (by rw [← Category.assoc, adj.ι₀_counit]; rfl) (by rw [q₁]; rfl))
                (congrArg Iso.hom (Bicategory.Strict.leftUnitor_eqToIso b)))))).trans ?_
        exact eqToHom_twoCell_comp (Category.assoc G a F') (Category.assoc G F b).symm
          (Category.id_comp b) p₀ p₁ _ _ p₀ p₁ q₀ q₁)
  exact ⟨d, d₀, d₁, ⟨α₀, α₁, d₀, d₁, σ, τ, σ₂, σ₀, τ₂, τ₀, σ₁.trans τ₁.symm⟩, hd⟩

/-- Exchange maps of a square have the same 2-cell: an exchange map is unique up to homotopy. -/
theorem twoCell_eq_of_isExchangeMap {adj : InfinityCat.Adjunction F G}
    {adj' : InfinityCat.Adjunction F' G'} {a : C ⟶ C'} {b : D ⟶ D'} {α : C.obj ⊗ Δ[1] ⟶ D'.obj}
    {d d' : D.obj ⊗ Δ[1] ⟶ C'.obj} (h : IsExchangeMap adj adj' a b α d)
    (h' : IsExchangeMap adj adj' a b α d') :
    twoCell (f := G ≫ a) (g := b ≫ G') d h.2.2.1 h.2.2.2.1 =
      twoCell d' h'.2.2.1 h'.2.2.2.1 := by
  obtain ⟨α₀, α₁, d₀, d₁, σ, τ, σ₂, σ₀, τ₂, τ₀, στ⟩ := h
  obtain ⟨-, -, d₀', d₁', σ', τ', σ₂', σ₀', τ₂', τ₀', στ'⟩ := h'
  have s₀ : ι₀ ≫ (b.hom ▷ Δ[1]) ≫ adj'.counit = ((b ≫ G') ≫ F').hom := by
    rw [ι₀_comp_assoc, adj'.ι₀_counit]; rfl
  have s₁ : ι₁ ≫ (b.hom ▷ Δ[1]) ≫ adj'.counit = b.hom := by
    rw [ι₁_comp_assoc, adj'.ι₁_counit, Category.comp_id]
  have r : ∀ {x : D.obj ⊗ Δ[1] ⟶ C'.obj}, ι₀ ≫ x = (G ≫ a).hom → ι₁ ≫ x = (b ≫ G').hom →
      ι₀ ≫ x ≫ F'.hom = ((G ≫ a) ≫ F').hom ∧ ι₁ ≫ x ≫ F'.hom = ((b ≫ G') ≫ F').hom :=
    fun x₀ x₁ => ⟨by rw [← Category.assoc, x₀]; rfl, by rw [← Category.assoc, x₁]; rfl⟩
  have p₀ : ι₀ ≫ (G.hom ▷ Δ[1]) ≫ α = ((G ≫ a) ≫ F').hom := by
    rw [ι₀_comp_assoc, α₀]; rfl
  have p₁ : ι₁ ≫ (G.hom ▷ Δ[1]) ≫ α = (G ≫ F ≫ b).hom := by
    rw [ι₁_comp_assoc, α₁]; rfl
  have q₀ : ι₀ ≫ adj.counit ≫ b.hom = (G ≫ F ≫ b).hom := by
    rw [← Category.assoc, adj.ι₀_counit]; rfl
  have q₁ : ι₁ ≫ adj.counit ≫ b.hom = b.hom := by
    rw [← Category.assoc, adj.ι₁_counit, Category.id_comp]
  have key : ∀ {x : D.obj ⊗ Δ[1] ⟶ C'.obj} (x₀ : ι₀ ≫ x = (G ≫ a).hom)
      (x₁ : ι₁ ≫ x = (b ≫ G').hom) (ρ π : D.obj ⊗ Δ[2] ⟶ D'.obj),
      (D.obj ◁ stdSimplex.δ 2) ≫ ρ = (G.hom ▷ Δ[1]) ≫ α →
      (D.obj ◁ stdSimplex.δ 0) ≫ ρ = adj.counit ≫ b.hom →
      (D.obj ◁ stdSimplex.δ 2) ≫ π = x ≫ F'.hom →
      (D.obj ◁ stdSimplex.δ 0) ≫ π = (b.hom ▷ Δ[1]) ≫ adj'.counit →
      (D.obj ◁ stdSimplex.δ 1) ≫ ρ = (D.obj ◁ stdSimplex.δ 1) ≫ π →
      twoCell (x ≫ F'.hom) (r x₀ x₁).1 (r x₀ x₁).2 ≫
          twoCell ((b.hom ▷ Δ[1]) ≫ adj'.counit) s₀ s₁ =
        twoCell ((G.hom ▷ Δ[1]) ≫ α) p₀ p₁ ≫ twoCell (adj.counit ≫ b.hom) q₀ q₁ := by
    intro x x₀ x₁ ρ π ρ₂ ρ₀ π₂ π₀ ρπ
    have c₀ : ι₀ ≫ (D.obj ◁ stdSimplex.δ 1) ≫ π = ((G ≫ a) ≫ F').hom := by
      rw [← Category.assoc, ← ι₀_whiskerLeft_δ_two, Category.assoc, π₂, (r x₀ x₁).1]
    have c₁ : ι₁ ≫ (D.obj ◁ stdSimplex.δ 1) ≫ π = b.hom := by
      rw [← Category.assoc, ← ι₁_whiskerLeft_δ_zero, Category.assoc, π₀, s₁]
    exact ((twoCell_comp_twoCell_iff _ _ _ _ _ _ _ c₀ c₁).2 ⟨π, π₂, π₀, rfl⟩).trans
      ((twoCell_comp_twoCell_iff _ _ _ _ _ _ _ c₀ c₁).2 ⟨ρ, ρ₂, ρ₀, ρπ⟩).symm
  have one := key d₀ d₁ σ τ σ₂ σ₀ τ₂ τ₀ στ
  have two := key d₀' d₁' σ' τ' σ₂' σ₀' τ₂' τ₀' στ'
  exact adj'.twoCellAdjunction.homEquiv₂.symm.injective
    ((homEquiv₂_symm_twoCell adj' d d₀ d₁ _ _ s₀ s₁).trans
      ((one.trans two.symm).trans (homEquiv₂_symm_twoCell adj' d' d₀' d₁' _ _ s₀ s₁).symm))

/-- One exchange map of a square is invertible exactly when every other is. -/
theorem isInvertibleTransformation_iff_of_isExchangeMap {adj : InfinityCat.Adjunction F G}
    {adj' : InfinityCat.Adjunction F' G'} {a : C ⟶ C'} {b : D ⟶ D'} {α : C.obj ⊗ Δ[1] ⟶ D'.obj}
    {d d' : D.obj ⊗ Δ[1] ⟶ C'.obj} (h : IsExchangeMap adj adj' a b α d)
    (h' : IsExchangeMap adj adj' a b α d') :
    IsInvertibleTransformation d ↔ IsInvertibleTransformation d' := by
  have d₀ : ι₀ ≫ d = (G ≫ a).hom := h.2.2.1
  have d₁ : ι₁ ≫ d = (b ≫ G').hom := h.2.2.2.1
  have d₀' : ι₀ ≫ d' = (G ≫ a).hom := h'.2.2.1
  have d₁' : ι₁ ≫ d' = (b ≫ G').hom := h'.2.2.2.1
  have key := component_eq_of_twoCell_eq (h₀ := d₀) (h₁ := d₁) (h₀' := d₀') (h₁' := d₁')
    (twoCell_eq_of_isExchangeMap h h')
  rw [isInvertibleTransformation_iff_isIso d d₀ d₁, isInvertibleTransformation_iff_isIso d' d₀' d₁']
  simp only [key]

/-- A square of left adjoints whose exchange composites are isomorphisms in the homotopy category
at every vertex gives a natural equivalence of the composites through the right adjoints. -/
theorem areNaturallyEquivalent_of_isIso_exchange (adj : InfinityCat.Adjunction F G)
    (adj' : InfinityCat.Adjunction F' G') {a : C ⟶ C'} {b : D ⟶ D'} (α : a ≫ F' ⟶ F ≫ b)
    (h : ∀ y, IsIso (adj'.homotopyCategoryAdjunction.unit.app
        (Truncated.HomotopyCategory.mk (a.hom.app _ (G.hom.app _ y))) ≫
      (HoCat.functor G').map ((toHo.map α).app
        (Truncated.HomotopyCategory.mk (G.hom.app _ y))) ≫
      (HoCat.functor G').map ((HoCat.functor b).map
        (adj.homotopyCategoryAdjunction.counit.app (Truncated.HomotopyCategory.mk y))))) :
    AreNaturallyEquivalent (G.hom ≫ a.hom) (b.hom ≫ G'.hom) := by
  have : IsIso (Bicategory.mateEquiv adj.twoCellAdjunction adj'.twoCellAdjunction α) := by
    refine (isIso_mateEquiv_iff_forall_app _ _ α).2 fun y => ?_
    have := h y
    rw [show (toHo.map adj'.twoCellAdjunction.unit).app _ = _ from toHo_twoCell_app _ _ _ _,
      show (toHo.map adj.twoCellAdjunction.counit).app _ = _ from toHo_twoCell_app _ _ _ _]
    exact this
  exact areNaturallyEquivalent_of_isIso
    (Bicategory.mateEquiv adj.twoCellAdjunction adj'.twoCellAdjunction α) (hm := this)

variable {F₁ : C ⟶ D} {G₁ : D ⟶ C}

/-- Right adjoints of naturally equivalent functors are naturally equivalent. -/
theorem areNaturallyEquivalent_right (adj : InfinityCat.Adjunction F G)
    (adj₁ : InfinityCat.Adjunction F₁ G₁) (h : AreNaturallyEquivalent F.hom F₁.hom) :
    AreNaturallyEquivalent G.hom G₁.hom := by
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent h
  have : @IsIso _ (Bicategory.homCategory C D) _ _ i.inv := Iso.isIso_inv i
  exact areNaturallyEquivalent_of_isIso
    (Bicategory.conjugateEquiv adj.twoCellAdjunction adj₁.twoCellAdjunction i.inv)
    (hm := Bicategory.conjugateEquiv_iso _ _ _)

end Adjunction

end InfinityCat
