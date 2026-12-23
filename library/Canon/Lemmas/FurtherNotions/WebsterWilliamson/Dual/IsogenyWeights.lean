import Canon.Lemmas.StatementNotions.WebsterWilliamson.Isogenies
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedSheaves

/-!
# The weights of isogenous Weil sheaves

A map in an abelian category is an isogeny, if a power of `ℓ` kills its kernel and its cokernel.
Isogenous Weil sheaves have the same weights.

## Main results

* `WebsterWilliamson.isogenies_of_nsmul_eq_zero`: isogenies in abelian categories.
* `WebsterWilliamson.isogenies_of_forall`: isogenies of presheaves of modules.
* `WebsterWilliamson.hasPointwiseWeights_iff_of_isogenies`: the weights.
-/

open CategoryTheory Limits MorphismProperty

namespace WebsterWilliamson

theorem exists_isogenies_of_iso {C : Type*} [Category* C] [Preadditive C] {X Y X' Y' : C} {ℓ : ℕ}
    (h : ∃ f : X ⟶ Y, isogenies C ℓ f) (e : X ≅ X') (e' : Y ≅ Y') :
    ∃ f : X' ⟶ Y', isogenies C ℓ f :=
  let ⟨f, g, n, h₁, h₂⟩ := h
  ⟨e.inv ≫ f ≫ e'.hom, e'.inv ≫ g ≫ e.hom, n, by simp [reassoc_of% h₁], by simp [reassoc_of% h₂]⟩

/-- A map is an isogeny, if a power of `ℓ` kills its kernel and its cokernel. -/
theorem isogenies_of_nsmul_eq_zero {C : Type*} [Category* C] [Abelian C] {X Y : C} {f : X ⟶ Y}
    {ℓ r : ℕ} (h₁ : ℓ ^ r • kernel.ι f = 0) (h₂ : ℓ ^ r • cokernel.π f = 0) :
    isogenies C ℓ f := by
  obtain ⟨I, q, m, _, _, rfl⟩ : ∃ (I : C) (q : X ⟶ I) (m : I ⟶ Y), Epi q ∧ Mono m ∧ q ≫ m = f :=
    ⟨_, _, _, inferInstance, inferInstance, image.fac f⟩
  obtain ⟨v, hv⟩ : ∃ v, q ≫ v = ℓ ^ r • 𝟙 X := by
    refine ⟨Abelian.epiDesc q (ℓ ^ r • 𝟙 X) ?_, Abelian.comp_epiDesc _ _ _⟩
    rw [← kernel.lift_ι (q ≫ m) (kernel.ι q) (by simp), Category.assoc, Preadditive.comp_nsmul,
      Category.comp_id, h₁, comp_zero]
  obtain ⟨w, hw⟩ : ∃ w, w ≫ m = ℓ ^ r • 𝟙 Y := by
    refine ⟨Abelian.monoLift m (ℓ ^ r • 𝟙 Y) ?_, Abelian.monoLift_comp _ _ _⟩
    rw [← cokernel.π_desc (q ≫ m) (cokernel.π m) (by simp), ← Category.assoc,
      Preadditive.nsmul_comp, Category.id_comp, h₂, zero_comp]
  have hv' : v ≫ q = ℓ ^ r • 𝟙 _ := by
    rw [← cancel_epi q, reassoc_of% hv]
    simp
  have hw' : m ≫ w = ℓ ^ r • 𝟙 _ := by
    rw [← cancel_mono m, Category.assoc, hw]
    simp
  refine ⟨w ≫ v, r + r, ?_, ?_⟩
  · rw [Category.assoc, reassoc_of% hw', Preadditive.nsmul_comp, Category.id_comp,
      Preadditive.comp_nsmul, hv, smul_smul, pow_add]
  · rw [Category.assoc, reassoc_of% hv', Preadditive.nsmul_comp, Category.id_comp,
      Preadditive.comp_nsmul, hw, smul_smul, pow_add]

/-- A map of presheaves of modules is an isogeny, if a power of `ℓ` kills the sections that vanish
under it, and the multiples of all sections by this power come from the source. -/
theorem isogenies_of_forall {C : Type*} [Category* C] {R : Type*} [CommRing R]
    {P Q : C ⥤ ModuleCat R} {φ : P ⟶ Q} {ℓ r : ℕ}
    (h₁ : ∀ X (s : P.obj X), φ.app X s = 0 → ℓ ^ r • s = 0)
    (h₂ : ∀ X (t : Q.obj X), ∃ s, φ.app X s = ℓ ^ r • t) : isogenies _ ℓ φ := by
  refine isogenies_of_nsmul_eq_zero (r := r) ?_ ?_
  · ext X s
    exact h₁ X _ congr(($(kernel.condition φ)).app X s)
  · ext X t
    obtain ⟨s, hs⟩ := h₂ X t
    refine (map_nsmul ((cokernel.π φ).app X).hom _ t).symm.trans ?_
    rw [← hs]
    exact congr(($(cokernel.condition φ)).app X s)

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O] [CharZero O] {V W : WeilSystem S F O}
  {U : Set ℤ}

/-- Isogenous Weil sheaves have the same weights. -/
theorem hasPointwiseWeights_iff_of_isogenies {ℓ : ℕ} (hℓ : ℓ ≠ 0) {f : V ⟶ W}
    (hf : isogenies _ ℓ f) (hU : U.Nonempty) :
    HasPointwiseWeights V U ↔ HasPointwiseWeights W U := by
  obtain ⟨g, r, h₁, h₂⟩ := hf
  exact ⟨fun h ↦ h.of_isSummandUpTo hℓ (fun N hN ↦ ⟨r, h₂ ▸ hN g f⟩) hU,
    fun h ↦ h.of_isSummandUpTo hℓ (fun N hN ↦ ⟨r, h₁ ▸ hN f g⟩) hU⟩

end WebsterWilliamson
