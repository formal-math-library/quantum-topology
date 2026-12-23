import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Retractions that do not descend

Let `f` be a left adjoint, `p₁` and `p₂` functors agreeing after `f` for which base change is
injective.  A distinguished triangle `L ⟶ M ⟶ O ⟶` with a non-zero connecting map killed by `f`
splits after `f`; if `f` is injective on the maps of `O` to the cone of the unit at `L`, the two
images of a retraction differ.

See more: Lurie, *Higher algebra*, Section 4.7.5.

## Main results

* `LanglandsSpectral.CurveClasses.map_retraction_ne`.
-/

open CategoryTheory Limits Pretriangulated

namespace LanglandsSpectral.CurveClasses

variable {E C D : Type*} [Category* E] [Category* C] [Category* D] [HasZeroObject E]
  [HasZeroObject C] [Preadditive E] [Preadditive C] [HasShift E ℤ] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated E] [Pretriangulated C] {f : E ⥤ C} [f.CommShift ℤ] [f.IsTriangulated]
  {R : C ⥤ E} (adj : f ⊣ R) {p₁ p₂ : C ⥤ D} (σ : f ⋙ p₁ = f ⋙ p₂)

/-- **The two images of a retraction of a non-split triangle differ.** -/
theorem map_retraction_ne
    (hinj : ∀ Z N : C, Function.Injective fun φ : Z ⟶ f.obj (R.obj N) =>
      p₁.map φ ≫ eqToHom (Functor.congr_obj σ (R.obj N)) ≫ p₂.map (adj.counit.app N))
    {L M O : E} {ι : L ⟶ M} {β : M ⟶ O} {h : O ⟶ L⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ι β h ∈ distTriang E) (h0 : h ≠ 0) (hf : f.map h = 0)
    (hK : ∀ {K : E} (v : R.obj (f.obj L) ⟶ K) (δ : K ⟶ L⟦(1 : ℤ)⟧),
      Triangle.mk (adj.unit.app L) v δ ∈ distTriang E → ∀ ψ : O ⟶ K, f.map ψ = 0 → ψ = 0)
    {r : f.obj M ⟶ f.obj L} (hr : f.map ι ≫ r = 𝟙 _) :
    p₁.map r ≫ eqToHom (Functor.congr_obj σ L) ≠
      eqToHom (Functor.congr_obj σ M) ≫ p₂.map r := by
  intro heq
  obtain ⟨K, v, δ, hU⟩ := distinguished_cocone_triangle (adj.unit.app L)
  let m : M ⟶ R.obj (f.obj L) := adj.homEquiv _ _ r
  have hm : ι ≫ m = adj.unit.app L := by
    refine (adj.homEquiv_naturality_left ι r).symm.trans ?_
    rw [hr, adj.homEquiv_id]
  have hmε : f.map m ≫ adj.counit.app (f.obj L) = r :=
    (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv _ _).symm_apply_apply r)
  obtain ⟨ψ, hψ₁, hψ₂⟩ : ∃ ψ : O ⟶ K, β ≫ ψ = m ≫ v ∧ h ≫ (𝟙 L)⟦(1 : ℤ)⟧' = ψ ≫ δ :=
    complete_distinguished_triangle_morphism _ _ hT hU (𝟙 L) m
      (hm.trans (Category.id_comp _).symm)
  -- `f m` is the retraction followed by the unit, as both have the same images
  have hfm : f.map m = r ≫ f.map (adj.unit.app L) := by
    refine hinj _ _ ?_
    have hn : ∀ {A B : E} (g : A ⟶ B), p₁.map (f.map g) ≫ eqToHom (Functor.congr_obj σ B) =
        eqToHom (Functor.congr_obj σ A) ≫ p₂.map (f.map g) := fun {A B} g => by
      have := Functor.congr_hom σ g
      simp only [Functor.comp_map] at this
      simp [this]
    dsimp only
    rw [reassoc_of% hn m, ← p₂.map_comp, hmε, ← heq, p₁.map_comp, Category.assoc,
      reassoc_of% hn (adj.unit.app L), ← p₂.map_comp, adj.left_triangle_components, p₂.map_id]
    exact congrArg (p₁.map r ≫ ·) (Category.comp_id _).symm
  have hfψ : f.map ψ = 0 := by
    have h3 : (f.mapTriangle.obj (Triangle.mk ι β h)).mor₃ = 0 := by
      change f.map h ≫ _ = 0
      exact (congrArg (· ≫ _) hf).trans zero_comp
    have : Epi (f.map β) :=
      (Triangle.mor₃_eq_zero_iff_epi₂ _ (f.map_distinguished _ hT)).1 h3
    rw [← cancel_epi (f.map β), comp_zero, ← f.map_comp]
    refine (congrArg f.map hψ₁).trans ?_
    rw [f.map_comp, hfm, Category.assoc, ← f.map_comp]
    exact (congrArg (fun t => r ≫ f.map t) (comp_distTriang_mor_zero₁₂ _ hU)).trans
      ((congrArg (r ≫ ·) (f.map_zero _ _)).trans comp_zero)
  refine h0 ?_
  have hψ := hK v δ hU ψ hfψ
  subst hψ
  simpa using hψ₂

end LanglandsSpectral.CurveClasses
