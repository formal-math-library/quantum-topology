/-
Braided functors on a presented category are determined by their values on the generator and on
the operations.
-/
import Canon.CategoryTheory.Monoidal.Presented
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Uniqueness of braided functors out of a presented category

An isomorphism between the values of two braided functors on the generator of a presented braided
monoidal category extends to tensor powers.  When it intertwines the operations it intertwines
all words, so the functors are monoidally isomorphic.
-/

universe u v w

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory PROB PROB.Presented Functor.LaxMonoidal Functor.OplaxMonoidal

variable {G : ℕ → ℕ → Type u} {R : ∀ a b : ℕ, Word G a b → Word G a b → Prop}
  {D : Type w} [Category.{v} D] [MonoidalCategory D] {F F' : Presented R ⥤ D}
  [F.Monoidal] [F'.Monoidal]

/-- The extension of an isomorphism on the generator to its tensor powers. -/
def powerIso (e : F.obj ⟨1⟩ ≅ F'.obj ⟨1⟩) : (n : ℕ) → (F.obj ⟨n⟩ ≅ F'.obj ⟨n⟩)
  | 0 => (Functor.Monoidal.εIso F).symm ≪≫ Functor.Monoidal.εIso F'
  | n + 1 => (Functor.Monoidal.μIso F ⟨n⟩ ⟨1⟩).symm ≪≫ (powerIso e n ⊗ᵢ e) ≪≫
      Functor.Monoidal.μIso F' ⟨n⟩ ⟨1⟩

/-- The extension to the tensor unit is the comparison of the units. -/
theorem powerIso_zero (e : F.obj ⟨1⟩ ≅ F'.obj ⟨1⟩) :
    (powerIso e 0).hom = η F ≫ ε F' := rfl

/-- The extension to one more factor. -/
theorem powerIso_succ (e : F.obj ⟨1⟩ ≅ F'.obj ⟨1⟩) (n : ℕ) :
    (powerIso e (n + 1)).hom = δ F ⟨n⟩ ⟨1⟩ ≫ ((powerIso e n).hom ⊗ₘ e.hom) ≫ μ F' ⟨n⟩ ⟨1⟩ := rfl

/-- The extensions are compatible with tensor products. -/
theorem μ_comp_powerIso (e : F.obj ⟨1⟩ ≅ F'.obj ⟨1⟩) (a b : ℕ) :
    μ F ⟨a⟩ ⟨b⟩ ≫ (powerIso e (a + b)).hom =
      ((powerIso e a).hom ⊗ₘ (powerIso e b).hom) ≫ μ F' ⟨a⟩ ⟨b⟩ := by
  induction b with
  | zero =>
    have h : μ F (⟨a⟩ : Presented R) (𝟙_ (Presented R)) =
        F.obj ⟨a⟩ ◁ η F ≫ (ρ_ (F.obj ⟨a⟩)).hom ≫ F.map (ρ_ (⟨a⟩ : Presented R)).inv := by
      rw [Functor.LaxMonoidal.right_unitality]
      simp only [Category.assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.η_ε]
      simp [← F.map_comp]
    have h' : μ F' (⟨a⟩ : Presented R) (𝟙_ (Presented R)) =
        F'.obj ⟨a⟩ ◁ η F' ≫ (ρ_ (F'.obj ⟨a⟩)).hom ≫ F'.map (ρ_ (⟨a⟩ : Presented R)).inv := by
      rw [Functor.LaxMonoidal.right_unitality]
      simp only [Category.assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.η_ε]
      simp [← F'.map_comp]
    have hr : (ρ_ (⟨a⟩ : Presented R)).inv = 𝟙 _ := rfl
    change μ F (⟨a⟩ : Presented R) (𝟙_ (Presented R)) ≫ (powerIso e a).hom =
      ((powerIso e a).hom ⊗ₘ (powerIso e 0).hom) ≫ μ F' (⟨a⟩ : Presented R) (𝟙_ (Presented R))
    rw [h, h', hr, F.map_id, F'.map_id, powerIso_zero, Category.comp_id]
    erw [Category.comp_id]
    have e₁ : F'.obj ⟨a⟩ ◁ (η F ≫ ε F') ≫ F'.obj ⟨a⟩ ◁ η F' = F'.obj ⟨a⟩ ◁ η F := by
      rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.Monoidal.ε_η,
        Category.comp_id]
    rw [MonoidalCategory.tensorHom_def, Category.assoc]
    erw [Category.assoc, reassoc_of% e₁]
    erw [← MonoidalCategory.whisker_exchange_assoc]
    simp
  | succ b ih =>
    have h := Functor.LaxMonoidal.associativity F (⟨a⟩ : Presented R) ⟨b⟩ ⟨1⟩
    have h' := Functor.LaxMonoidal.associativity F' (⟨a⟩ : Presented R) ⟨b⟩ ⟨1⟩
    have ha : (α_ (⟨a⟩ : Presented R) ⟨b⟩ ⟨1⟩).hom = 𝟙 _ := rfl
    rw [ha, F.map_id] at h
    rw [ha, F'.map_id] at h'
    erw [Category.comp_id] at h h'
    change μ F (⟨a⟩ : Presented R) (⟨b⟩ ⊗ ⟨1⟩) ≫ (powerIso e (a + b + 1)).hom =
      ((powerIso e a).hom ⊗ₘ (powerIso e (b + 1)).hom) ≫ μ F' (⟨a⟩ : Presented R) (⟨b⟩ ⊗ ⟨1⟩)
    rw [← cancel_epi ((α_ (F.obj ⟨a⟩) (F.obj ⟨b⟩) (F.obj ⟨1⟩)).hom ≫ F.obj ⟨a⟩ ◁ μ F ⟨b⟩ ⟨1⟩)]
    simp only [Category.assoc]
    rw [← reassoc_of% h, powerIso_succ, powerIso_succ]
    erw [Functor.Monoidal.μ_δ_assoc]
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, ih,
      Category.id_comp, Functor.Monoidal.μ_δ_assoc]
    rw [← Category.comp_id e.hom, ← tensorHom_comp_tensorHom_assoc, Category.comp_id,
      tensorHom_id]
    erw [h']
    rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id]

/-- The extension to one factor is the given isomorphism. -/
theorem powerIso_one (e : F.obj ⟨1⟩ ≅ F'.obj ⟨1⟩) : (powerIso e 1).hom = e.hom := by
  have h : μ F (𝟙_ (Presented R)) ⟨1⟩ =
      η F ▷ F.obj ⟨1⟩ ≫ (λ_ (F.obj ⟨1⟩)).hom ≫ F.map (λ_ (⟨1⟩ : Presented R)).inv := by
    rw [Functor.LaxMonoidal.left_unitality]
    simp only [Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, Functor.Monoidal.η_ε]
    simp [← F.map_comp]
  have h' : μ F' (𝟙_ (Presented R)) ⟨1⟩ =
      η F' ▷ F'.obj ⟨1⟩ ≫ (λ_ (F'.obj ⟨1⟩)).hom ≫ F'.map (λ_ (⟨1⟩ : Presented R)).inv := by
    rw [Functor.LaxMonoidal.left_unitality]
    simp only [Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, Functor.Monoidal.η_ε]
    simp [← F'.map_comp]
  have hl : (λ_ (⟨1⟩ : Presented R)).inv = 𝟙 _ := rfl
  rw [← cancel_epi (μ F (𝟙_ (Presented R)) ⟨1⟩), powerIso_succ, powerIso_zero]
  erw [Functor.Monoidal.μ_δ_assoc, h, h']
  rw [hl, F.map_id, F'.map_id]
  erw [Category.comp_id, Category.comp_id]
  have e₁ : (η F ≫ ε F') ▷ F'.obj ⟨1⟩ ≫ η F' ▷ F'.obj ⟨1⟩ = η F ▷ F'.obj ⟨1⟩ := by
    rw [← MonoidalCategory.comp_whiskerRight, Category.assoc, Functor.Monoidal.ε_η,
      Category.comp_id]
  rw [MonoidalCategory.tensorHom_def']
  erw [Category.assoc, reassoc_of% e₁, MonoidalCategory.whisker_exchange_assoc]
  simp

variable [BraidedCategory D]

/-- An isomorphism on the generator that intertwines the operations intertwines all words. -/
theorem powerIso_naturality {F F' : Presented R ⥤ D} [F.Braided] [F'.Braided]
    (e : F.obj ⟨1⟩ ≅ F'.obj ⟨1⟩)
    (h : ∀ {a b : ℕ} (g : G a b),
      F.map (homMk (Word.op g)) ≫ (powerIso e b).hom =
        (powerIso e a).hom ≫ F'.map (homMk (Word.op g))) :
    ∀ {a b : ℕ} (w : Word G a b),
      F.map (homMk w) ≫ (powerIso e b).hom = (powerIso e a).hom ≫ F'.map (homMk w) := by
  intro a b w
  induction w with
  | op g => exact h g
  | id a => rw [homMk_id, F.map_id, F'.map_id, Category.id_comp, Category.comp_id]
  | comp f g hf hg =>
    rw [homMk_comp, F.map_comp, F'.map_comp, Category.assoc, hg, reassoc_of% hf]
  | @tensor a b c d f g hf hg =>
    rw [← cancel_epi (μ F (⟨a⟩ : Presented R) ⟨c⟩)]
    rw [← tensorHom_homMk]
    erw [← Functor.LaxMonoidal.μ_natural_assoc F (homMk f) (homMk g)]
    erw [μ_comp_powerIso, reassoc_of% (μ_comp_powerIso e a c)]
    erw [← Functor.LaxMonoidal.μ_natural F' (homMk f) (homMk g)]
    rw [tensorHom_comp_tensorHom_assoc, hf, hg, ← tensorHom_comp_tensorHom_assoc]
  | braid a b =>
    rw [← cancel_epi (μ F (⟨a⟩ : Presented R) ⟨b⟩)]
    change μ F (⟨a⟩ : Presented R) ⟨b⟩ ≫ F.map (β_ (⟨a⟩ : Presented R) ⟨b⟩).hom ≫ _ =
      μ F (⟨a⟩ : Presented R) ⟨b⟩ ≫ (powerIso e (a + b)).hom ≫
        F'.map (β_ (⟨a⟩ : Presented R) ⟨b⟩).hom
    erw [Functor.LaxBraided.braided_assoc, μ_comp_powerIso, reassoc_of% (μ_comp_powerIso e a b),
      Functor.LaxBraided.braided, BraidedCategory.braiding_naturality_assoc]
  | braidInv a b =>
    change F.map (β_ (⟨a⟩ : Presented R) ⟨b⟩).inv ≫ (powerIso e (a + b)).hom =
      (powerIso e (b + a)).hom ≫ F'.map (β_ (⟨a⟩ : Presented R) ⟨b⟩).inv
    have hb : F.map (β_ (⟨a⟩ : Presented R) ⟨b⟩).hom ≫ (powerIso e (b + a)).hom =
        (powerIso e (a + b)).hom ≫ F'.map (β_ (⟨a⟩ : Presented R) ⟨b⟩).hom := by
      rw [← cancel_epi (μ F (⟨a⟩ : Presented R) ⟨b⟩)]
      erw [Functor.LaxBraided.braided_assoc, μ_comp_powerIso, reassoc_of% (μ_comp_powerIso e a b),
        Functor.LaxBraided.braided, BraidedCategory.braiding_naturality_assoc]
    rw [← cancel_epi (F.map (β_ (⟨a⟩ : Presented R) ⟨b⟩).hom), ← F.map_comp_assoc,
      Iso.hom_inv_id, F.map_id, reassoc_of% hb, ← F'.map_comp, Iso.hom_inv_id, F'.map_id]
    erw [Category.id_comp, Category.comp_id]

/-- Two braided functors out of a presented category with isomorphic generators and intertwined
operations are monoidally isomorphic. -/
theorem exists_monoidal_iso_of_op {F F' : Presented R ⥤ D} [F.Braided] [F'.Braided]
    (e : F.obj ⟨1⟩ ≅ F'.obj ⟨1⟩)
    (h : ∀ {a b : ℕ} (g : G a b),
      F.map (homMk (Word.op g)) ≫ (powerIso e b).hom =
        (powerIso e a).hom ≫ F'.map (homMk (Word.op g))) :
    ∃ i : F ≅ F', NatTrans.IsMonoidal i.hom := by
  refine ⟨NatIso.ofComponents (fun X => powerIso e X.rank) ?_, ?_⟩
  · intro X Y f
    obtain ⟨w, rfl⟩ := homMk_surjective f
    exact powerIso_naturality e h w
  · constructor
    · change ε F ≫ η F ≫ ε F' = ε F'
      simp
    · intro X Y
      exact μ_comp_powerIso e X.rank Y.rank

end HandleCalculus.FreeBP
