/-
Scalars of a tricategory.
-/
import Canon.CategoryTheory.Tricategory.Algebraic

/-!
# Scalars of a tricategory

A scalar is an automorphism of every 2-morphism that commutes with all 3-morphisms and may be moved
past both compositions of 2-morphisms, like a number by which 3-morphisms are multiplied. The axioms
of a tricategory still hold when the middle 2-unitor is multiplied by a scalar, and when the
pentagonator and the two outer 2-unitors are multiplied by one scalar.

## Main definitions

* `FurtherNotions.TricategoryScalar.Scalar`: the scalars of composition functors.
-/

universe w v u u₀

open CategoryTheory Bicategory AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherNotions.TricategoryScalar

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]

/-- A **scalar** of composition functors: an automorphism of every 2-morphism that commutes with all
3-morphisms and may be moved past both compositions of 2-morphisms. -/
@[ext]
structure Scalar (comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c) where
  /-- The automorphism of a 2-morphism. -/
  app {a b : Obj} {f g : Hom a b} (x : f ⟶ g) : x ≅ x
  naturality {a b : Obj} {f g : Hom a b} {x y : f ⟶ g} (α : x ⟶ y) :
    (app x).hom ≫ α = α ≫ (app y).hom
  whiskerLeft {a b : Obj} {f g h : Hom a b} (x : f ⟶ g) (y : g ⟶ h) :
    x ◁ (app y).hom = (app (x ≫ y)).hom
  whiskerRight {a b : Obj} {f g h : Hom a b} (x : f ⟶ g) (y : g ⟶ h) :
    (app x).hom ▷ y = (app (x ≫ y)).hom
  comp_left {a b c : Obj} {f f' : Hom a b} {g g' : Hom b c} (x : f ⟶ f') (y : g ⟶ g') :
    compHomIso comp (app x) (Iso.refl y) = app (compHom comp x y)
  comp_right {a b c : Obj} {f f' : Hom a b} {g g' : Hom b c} (x : f ⟶ f') (y : g ⟶ g') :
    compHomIso comp (Iso.refl x) (app y) = app (compHom comp x y)

variable {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c}

/-- Invertible 3-morphisms are composed side by side before or after they are composed. -/
theorem compHomIso_trans {a b c : Obj} {f f' : Hom a b} {g g' : Hom b c} {x x' x'' : f ⟶ f'}
    {y y' y'' : g ⟶ g'} (e : x ≅ x') (e₁ : x' ≅ x'') (e' : y ≅ y') (e₁' : y' ≅ y'') :
    compHomIso comp (e ≪≫ e₁) (e' ≪≫ e₁') = compHomIso comp e e' ≪≫ compHomIso comp e₁ e₁' :=
  Iso.ext ((comp a b c).map₂_comp (f := x ×ₘ y) (g := x' ×ₘ y') (h := x'' ×ₘ y'')
    (Iso.prod e e').hom (Iso.prod e₁ e₁').hom)

namespace Scalar

/-- The scalar that changes nothing. -/
def one : Scalar comp where
  app x := Iso.refl x
  naturality α := (Category.id_comp α).trans (Category.comp_id α).symm
  whiskerLeft := whiskerLeft_id
  whiskerRight := id_whiskerRight
  comp_left _ _ := Iso.ext ((comp _ _ _).map₂_id _)
  comp_right _ _ := Iso.ext ((comp _ _ _).map₂_id _)

instance : Inhabited (Scalar comp) := ⟨one⟩

variable (s : Scalar comp)

/-! ### Moving a scalar to the end -/

theorem inv_naturality {a b : Obj} {f g : Hom a b} {x y : f ⟶ g} (α : x ⟶ y) :
    (s.app x).inv ≫ α = α ≫ (s.app y).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, s.naturality, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

theorem whiskerLeft_inv {a b : Obj} {f g h : Hom a b} (x : f ⟶ g) (y : g ⟶ h) :
    x ◁ (s.app y).inv = (s.app (x ≫ y)).inv :=
  congrArg Iso.inv (Iso.ext (s.whiskerLeft x y) : whiskerLeftIso x (s.app y) = s.app (x ≫ y))

theorem whiskerRight_inv {a b : Obj} {f g h : Hom a b} (x : f ⟶ g) (y : g ⟶ h) :
    (s.app x).inv ▷ y = (s.app (x ≫ y)).inv :=
  congrArg Iso.inv (Iso.ext (s.whiskerRight x y) : whiskerRightIso (s.app x) y = s.app (x ≫ y))

theorem compHomIso_left {a b c : Obj} {f f' : Hom a b} {g g' : Hom b c} {x x' : f ⟶ f'}
    {y y' : g ⟶ g'} (e : x ≅ x') (e' : y ≅ y') :
    compHomIso comp (e ≪≫ s.app x') e' = compHomIso comp e e' ≪≫ s.app _ := by
  rw [← s.comp_left, ← compHomIso_trans, Iso.trans_refl]

theorem compHomIso_right {a b c : Obj} {f f' : Hom a b} {g g' : Hom b c} {x x' : f ⟶ f'}
    {y y' : g ⟶ g'} (e : x ≅ x') (e' : y ≅ y') :
    compHomIso comp e (e' ≪≫ s.app y') = compHomIso comp e e' ≪≫ s.app _ := by
  rw [← s.comp_right, ← compHomIso_trans, Iso.trans_refl]

section

variable {a b c : Obj} {p₀ p₁ p₂ p₃ p₁' : Hom a b} {q₀ q₁ q₂ q₃ q₁' : Hom b c} {x₁ : p₀ ⟶ p₁}
  {x₂ : p₁ ⟶ p₂} {x₃ : p₂ ⟶ p₃} {y₁ : p₀ ⟶ p₁'} {y₂ : p₁' ⟶ p₃} {z₁ : q₀ ⟶ q₁} {z₂ : q₁ ⟶ q₂}
  {z₃ : q₂ ⟶ q₃} {w₁ : q₀ ⟶ q₁'} {w₂ : q₁' ⟶ q₃} (π₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂)
  (π₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂)

theorem compIso3_left : compIso3 comp (π₁ ≪≫ s.app _) π₂ = compIso3 comp π₁ π₂ ≪≫ s.app _ :=
  Iso.ext (by simp only [compIso3, compHomIso_left, Iso.trans_hom, Category.assoc, s.naturality])

theorem compIso3_right : compIso3 comp π₁ (π₂ ≪≫ s.app _) = compIso3 comp π₁ π₂ ≪≫ s.app _ :=
  Iso.ext (by simp only [compIso3, compHomIso_right, Iso.trans_hom, Category.assoc, s.naturality])

end

theorem comp_coherence {a b : Obj} {f g : Hom a b} {x y z t : f ⟶ g} [BicategoricalCoherence y z]
    (α : x ⟶ y) (β : z ⟶ t) : (α ≫ (s.app y).hom) ⊗≫ β = (α ⊗≫ β) ≫ (s.app t).hom := by
  simp only [bicategoricalComp, Category.assoc, s.naturality]

theorem coherence_comp {a b : Obj} {f g : Hom a b} {x y z t : f ⟶ g} [BicategoricalCoherence y z]
    (α : x ⟶ y) (β : z ⟶ t) : α ⊗≫ β ≫ (s.app t).hom = (α ⊗≫ β) ≫ (s.app t).hom := by
  simp only [bicategoricalComp, Category.assoc]

/-! ### The axioms of a tricategory -/

/-- A modification times a scalar is a modification. -/
theorem modification {a b : Obj} {f f' g g' : Hom a b} {u : f ⟶ f'} {u' : g ⟶ g'} {x y : f ⟶ g}
    {x' y' : f' ⟶ g'} {m : x ≅ y} {m' : x' ≅ y'} {n : u ≫ x' ≅ x ≫ u'} {n' : u ≫ y' ≅ y ≫ u'}
    (h : u ◁ m'.hom ≫ n'.hom = n.hom ≫ m.hom ▷ u') :
    u ◁ (m' ≪≫ s.app y').hom ≫ n'.hom = n.hom ≫ (m ≪≫ s.app y).hom ▷ u' := by
  simp only [Iso.trans_hom, Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight,
    Category.assoc, s.whiskerLeft, s.whiskerRight, s.naturality, reassoc_of% h]

variable {id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a}
  {associator : ∀ a b c d : Obj,
    Bicategory.Equivalence (assocSource comp a b c d) (assocTarget comp a b c d)}
  {leftUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (idComp comp id a b) (Pseudofunctor.id (Hom a b))}
  {rightUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Hom a b))}
  {π : ∀ {a b c d e : Obj} (A : Hom a b) (B : Hom b c) (C : Hom c d) (D : Hom d e),
      compHom comp (assocApp associator A B C) (𝟙 D) ≫
          assocApp associator A (compObj comp B C) D ≫
          compHom comp (𝟙 A) (assocApp associator B C D) ≅
        assocApp associator (compObj comp A B) C D ≫
          assocApp associator A B (compObj comp C D)}
  {μ : ∀ {a b c : Obj} (A : Hom a b) (B : Hom b c),
      assocApp associator A (idObj id b) B ≫ compHom comp (𝟙 A) (lApp leftUnitor B) ≅
        compHom comp (rApp rightUnitor A) (𝟙 B)}
  {ℓ : ∀ {a b c : Obj} (A : Hom a b) (B : Hom b c),
      assocApp associator (idObj id a) A B ≫ lApp leftUnitor (compObj comp A B) ≅
        compHom comp (lApp leftUnitor A) (𝟙 B)}
  {ρ : ∀ {a b c : Obj} (A : Hom a b) (B : Hom b c),
      assocApp associator A B (idObj id c) ≫ compHom comp (𝟙 A) (rApp rightUnitor B) ≅
        rApp rightUnitor (compObj comp A B)}

/-- **The pentagonator times a scalar** satisfies the axiom on composites of five. -/
theorem associahedron (h : Associahedron @π) :
    Associahedron (comp := comp) (associator := associator) fun A B C D =>
      π A B C D ≪≫ s.app _ := by
  intro a b c d e o A B C D E
  have := congrArg (fun α => ((α ≫ (s.app _).hom) ≫ (s.app _).hom) ≫ (s.app _).hom) (h A B C D E)
  simpa only [s.compIso3_left, s.compIso3_right, Iso.trans_hom, Bicategory.whiskerLeft_comp,
    Bicategory.comp_whiskerRight, s.whiskerLeft, s.whiskerRight, s.comp_coherence,
    s.coherence_comp] using this

/-- **The middle 2-unitor times a scalar** satisfies the unit axioms. -/
theorem unitPrisms_middle (h : UnitPrisms @π @μ @ℓ @ρ) :
    UnitPrisms @π (fun A B => μ A B ≪≫ s.app _) @ℓ @ρ := by
  refine ⟨fun A C D => ?_, fun A A' D => ?_⟩
  · have := congrArg (· ≫ (s.app _).hom) (h.1 A C D)
    simp only [bicategoricalComp, Category.assoc, compHomIso_left, Iso.trans_hom,
      Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, s.whiskerLeft, s.whiskerRight,
      s.naturality] at this ⊢
    exact this
  · have := congrArg (· ≫ (s.app _).inv) (h.2 A A' D)
    simp only [bicategoricalComp, Category.assoc, compHomIso_right, Iso.trans_hom, Iso.trans_inv,
      Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, s.inv_naturality,
      s.whiskerLeft_inv, s.whiskerRight_inv] at this ⊢
    exact this

/-- **The pentagonator and the outer 2-unitors times a scalar** satisfy the unit axioms. -/
theorem unitPrisms_outer (h : UnitPrisms @π @μ @ℓ @ρ) :
    UnitPrisms (comp := comp) (id := id) (associator := associator) (leftUnitor := leftUnitor)
      (rightUnitor := rightUnitor) (fun A B C D => π A B C D ≪≫ s.app _) @μ
      (fun A B => ℓ A B ≪≫ s.app _) fun A B => ρ A B ≪≫ s.app _ := by
  refine ⟨fun A C D => ?_, fun A A' D => ?_⟩
  · have := h.1 A C D
    simp only [bicategoricalComp, Category.assoc, compHomIso_right, Iso.trans_hom, Iso.trans_inv,
      Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, s.whiskerRight, s.naturality,
      s.whiskerLeft_inv] at this ⊢
    simpa only [s.inv_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id] using this
  · have := congrArg (· ≫ (s.app _).hom) (h.2 A A' D)
    simp only [bicategoricalComp, Category.assoc, compHomIso_left, Iso.trans_hom, Iso.trans_inv,
      Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, s.naturality,
      s.whiskerRight] at this ⊢
    exact this

end Scalar

end FurtherNotions.TricategoryScalar
