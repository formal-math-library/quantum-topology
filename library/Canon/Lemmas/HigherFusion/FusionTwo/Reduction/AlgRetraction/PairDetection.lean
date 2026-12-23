/-
An idempotent on a 1-morphism with adjoints on both sides is seen by unit and counit.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Detection
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.NaturalRetract
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Detection by unit and counit

Let `g` have the same 1-morphism `f` as left and right adjoint. An endomorphism of `g` that is
nonzero and absorbs every endomorphism up to a scalar gives a nonzero endomorphism of the
identity between the unit of one adjunction and the counit of the other. The projection on a free
augmentation, whose target has scalar endomorphisms, is such an endomorphism.

## Main results

* `HigherFusion.Reduction.pair_ne_zero`: the detection.
* `HigherFusion.Reduction.projection_free`: the projection on a free augmentation factors through
  the augmentation.
* `HigherFusion.Reduction.projection_ne_zero_of_free`,
  `HigherFusion.Reduction.projection_scalar_of_free`: the two properties.
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits

namespace HigherFusion.Reduction

variable {D : Type u} [Bicategory.{w, v} D]

section Adjoints

variable {a b : D} {f : a ⟶ b} {g : b ⟶ a}

/-- A 2-morphism is recovered from its composite with the unit. -/
theorem eq_of_unit_whiskerLeft (adj : Bicategory.Adjunction f g) (x : g ⟶ g) :
    (ρ_ g).inv ≫ g ◁ (adj.unit ≫ f ◁ x) ⊗≫ adj.counit ▷ g ≫ (λ_ g).hom = x := by
  calc _ = (ρ_ g).inv ≫ g ◁ adj.unit ⊗≫ ((g ≫ f) ◁ x ≫ adj.counit ▷ g) ≫ (λ_ g).hom := by
        bicategory
    _ = (ρ_ g).inv ≫ rightZigzag adj.unit adj.counit ≫ 𝟙 b ◁ x ≫ (λ_ g).hom := by
        rw [whisker_exchange]; unfold rightZigzag; bicategory
    _ = _ := by rw [adj.right_triangle]; simp

/-- Every 2-morphism to the identity comes from the counit. -/
theorem exists_whiskerLeft_counit (adj : Bicategory.Adjunction g f) (d : f ≫ g ⟶ 𝟙 a) :
    ∃ y : g ⟶ g, f ◁ y ≫ adj.counit = d := by
  refine ⟨𝟙 g ⊗≫ adj.unit ▷ g ⊗≫ g ◁ d ⊗≫ 𝟙 g, ?_⟩
  calc _ = 𝟙 _ ⊗≫ f ◁ adj.unit ▷ g ⊗≫ ((f ≫ g) ◁ d ≫ adj.counit ▷ 𝟙 a) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ▷ g ⊗≫ d := by
        rw [whisker_exchange]; unfold rightZigzag; bicategory
    _ = _ := by rw [adj.right_triangle]; simp [bicategoricalComp]

variable {k : Type w₀} [Field k] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]

/-- **An endomorphism of `g` that absorbs all others up to a scalar is seen between the unit and
the counit of its adjunctions with `f`.** -/
theorem pair_ne_zero (adj₁ : Bicategory.Adjunction f g) (adj₂ : Bicategory.Adjunction g f)
    (h : Linear.IsFiniteSemisimple k (a ⟶ a)) {e : g ⟶ g} (he : e ≠ 0)
    (hsc : ∀ x : g ⟶ g, ∃ c : k, e ≫ x = c • e) :
    adj₁.unit ≫ f ◁ e ≫ adj₂.counit ≠ 0 := by
  intro h0
  have hs : adj₁.unit ≫ f ◁ e ≠ 0 := fun hs => he <| by
    have := eq_of_unit_whiskerLeft adj₁ e
    rw [hs] at this
    rw [← this]
    simp [bicategoricalComp, LocallyLinear.whiskerLeft_zero (k := k)]
  obtain ⟨d, hd⟩ := h.exists_regular (adj₁.unit ≫ f ◁ e)
  obtain ⟨y, rfl⟩ := exists_whiskerLeft_counit adj₂ d
  obtain ⟨c, hc⟩ := hsc y
  refine hs ?_
  rw [← hd, ← Category.assoc (adj₁.unit ≫ f ◁ e), Category.assoc adj₁.unit,
    ← Bicategory.whiskerLeft_comp_assoc, hc, LocallyLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, h0, smul_zero, zero_comp]

end Adjoints

section Free

variable {Z W : D} {tZ : Z ⟶ Z} {tW : W ⟶ W} {εZ : tZ ⟶ 𝟙 Z} {εW : tW ⟶ 𝟙 W} {G : Z ⟶ W}
  {σ : G ≫ tW ≅ tZ ≫ G} {μW : tW ≫ tW ⟶ tW} {ηW : 𝟙 W ⟶ tW} {c : 𝟙 W ⟶ tW ≫ tW}
  (hW : IsAlgebra μW ηW εW) (hc : IsCasimir μW ηW c) {F : W ⟶ Z} {e : F ≫ G ≅ tW}
  (he : (α_ F G tW).hom ≫ F ◁ leftAct σ εZ ≫ e.hom = e.hom ▷ tW ≫ μW)

include hW hc he in
/-- On a free augmentation the projection factors through the augmentation. -/
theorem projection_free :
    F ◁ projection σ εZ εW c ≫ e.hom =
      e.hom ≫ εW ≫ c ≫ tW ◁ εW ≫ (ρ_ tW).hom := by
  unfold projection
  generalize leftAct σ εZ = a at he ⊢
  calc _ = 𝟙 _ ⊗≫ (F ≫ G) ◁ c ⊗≫ ((α_ F G tW).hom ≫ F ◁ a) ▷ tW ⊗≫
        ((F ≫ G) ◁ εW ≫ e.hom ▷ 𝟙 W) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (F ≫ G) ◁ c ⊗≫ ((α_ F G tW).hom ≫ F ◁ a ≫ e.hom) ▷ tW ⊗≫
        tW ◁ εW ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((F ≫ G) ◁ c ≫ e.hom ▷ (tW ≫ tW)) ⊗≫ μW ▷ tW ⊗≫
        tW ◁ εW ⊗≫ 𝟙 _ := by rw [he]; bicategory
    _ = 𝟙 _ ⊗≫ e.hom ⊗≫ ((ρ_ tW).inv ≫ tW ◁ c ≫ (α_ tW tW tW).inv ≫ μW ▷ tW) ⊗≫
        tW ◁ εW ⊗≫ 𝟙 _ := by rw [whisker_exchange (η := e.hom)]; bicategory
    _ = 𝟙 _ ⊗≫ e.hom ⊗≫ c ▷ tW ⊗≫ tW ◁ (μW ≫ εW) ⊗≫ 𝟙 _ := by rw [hc.comm]; bicategory
    _ = 𝟙 _ ⊗≫ e.hom ⊗≫ (c ▷ tW ≫ (tW ≫ tW) ◁ εW) ⊗≫ tW ◁ εW ⊗≫ 𝟙 _ := by
        rw [hW.mul]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

include hW hc in
/-- The element through which it factors is augmented to the identity. -/
theorem factor_aug : (c ≫ tW ◁ εW ≫ (ρ_ tW).hom) ≫ εW = 𝟙 (𝟙 W) := by
  rw [Category.assoc, Category.assoc, ← hW.mul, ← Category.assoc, hc.mul, hW.one]

variable {k : Type w₀} [Field k] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]

include hW hc he k in
/-- The projection on a free augmentation is nonzero. -/
theorem projection_ne_zero_of_free (h1 : (𝟙 (𝟙 W) : 𝟙 W ⟶ 𝟙 W) ≠ 0) :
    projection σ εZ εW c ≠ 0 := fun h0 => h1 <| by
  have h := projection_free hW hc he
  rw [h0, LocallyLinear.whiskerLeft_zero (k := k), zero_comp] at h
  have h' := congrArg (fun t => ηW ≫ e.inv ≫ t ≫ εW) h
  simp only [zero_comp, comp_zero, Category.assoc, Iso.inv_hom_id_assoc] at h'
  rw [reassoc_of% hW.one] at h'
  exact (h'.trans ((by simpa only [Category.assoc] using factor_aug hW hc))).symm

include hW hc he in
/-- The projection on a free augmentation absorbs the endomorphisms commuting with it up to
scalars. -/
theorem projection_scalar_of_free (hF : ∀ {x y : G ⟶ G}, F ◁ x = F ◁ y → x = y)
    (hk : ∀ q : 𝟙 W ⟶ 𝟙 W, ∃ s : k, q = s • 𝟙 (𝟙 W)) (x : G ⟶ G)
    (hidem : projection σ εZ εW c ≫ projection σ εZ εW c = projection σ εZ εW c)
    (hx : x ≫ projection σ εZ εW c = projection σ εZ εW c ≫ x) :
    ∃ s : k, projection σ εZ εW c ≫ x = s • projection σ εZ εW c := by
  have h := projection_free hW hc he
  generalize projection σ εZ εW c = π at h hidem hx ⊢
  generalize c ≫ tW ◁ εW ≫ (ρ_ tW).hom = u at h
  obtain ⟨s, hs⟩ := hk (u ≫ e.inv ≫ F ◁ x ≫ e.hom ≫ εW)
  refine ⟨s, hF ?_⟩
  have hπ : F ◁ π = e.hom ≫ εW ≫ u ≫ e.inv := by
    rw [← cancel_mono e.hom, h]
    simp
  have hsplit : π ≫ x = π ≫ x ≫ π := by rw [hx, ← Category.assoc, hidem]
  rw [hsplit, LocallyLinear.whiskerLeft_smul, Bicategory.whiskerLeft_comp,
    Bicategory.whiskerLeft_comp, hπ]
  simp only [Category.assoc]
  rw [reassoc_of% hs]
  simp only [Linear.smul_comp, Category.id_comp, Linear.comp_smul]

end Free

end HigherFusion.Reduction
