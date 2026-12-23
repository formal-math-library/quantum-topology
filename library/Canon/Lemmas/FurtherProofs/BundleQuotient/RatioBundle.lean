/-
Line bundles with given ratios of sections.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.CocycleTwist
import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPullback
import Canon.Lemmas.StatementNotions.AmpleLineBundle.NonvanishingLocus
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Line bundles with given ratios of sections

Let a scheme be covered by open sets, one for each section that a line bundle is to have. Functions
`r i j` on these sets with `r i i = 1` and `r i l = r i j * r j l` where two of them meet are the
ratios of sections `σ i` of a line bundle: on the set `i` the section `σ i` is a generator and
`σ j = r i j • σ i`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_sections_of_ratio`: ratios on open sets.
* `AlgebraicGeometry.Scheme.Modules.exists_sections_of_cover`: ratios on an open cover.
-/

noncomputable section

universe u

open CategoryTheory Limits StatementNotions

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Ratios on open sets numbered by a type in the lowest universe. -/
theorem exists_sections_of_ratio_type {ι : Type} {U : ι → X.Opens} (hU : ∀ x, ∃ i, x ∈ U i)
    (r : ∀ i, ι → Γ(X, U i)) (hr : ∀ i, r i i = 1)
    (hr' : ∀ i j l, X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (r i l) =
      X.presheaf.map (homOfLE inf_le_left).op (r i j) *
        X.presheaf.map (homOfLE inf_le_right).op (r j l)) :
    ∃ (N : X.Modules) (σ : ι → Γ(N, ⊤)), N.IsInvertible ∧
      ∀ i, IsGenerator N (N.res (le_top : U i ≤ ⊤) (σ i)) ∧
        ∀ j, N.res (le_top : U i ≤ ⊤) (σ j) = r i j • N.res (le_top : U i ≤ ⊤) (σ i) := by
  have hres {W : X.Opens} {i j : ι} (h : W ≤ U i ⊓ U j) (l : ι) :
      X.presheaf.map (homOfLE (h.trans inf_le_left)).op (r i j) *
        X.presheaf.map (homOfLE (h.trans inf_le_right)).op (r j l) =
          X.presheaf.map (homOfLE (h.trans inf_le_left)).op (r i l) := by
    have := congrArg (X.presheaf.map (homOfLE h).op) (hr' i j l)
    simp only [map_mul, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      homOfLE_comp] at this
    exact this.symm
  let C : TransitionCocycle U :=
    { g i j := X.presheaf.map (homOfLE inf_le_left).op (r i j)
      self i := by rw [hr, map_one]
      mul i j l := by
        simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
        exact hres inf_le_left l }
  choose σ hσ using fun j ↦ TransitionCocycle.exists_coordinate_eq (C := C)
    (M := functionsModule X) (W := ⊤) (fun i ↦ (show Γ(functionsModule X, U i ⊓ ⊤) from
      X.presheaf.map (homOfLE inf_le_left).op (r i j))) fun i l ↦ by
    show toFunctions (_ • _) = toFunctions _
    rw [toFunctions_smul, toFunctions_res, toFunctions_res]
    simp only [C, toFunctions, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      homOfLE_comp]
    exact hres inf_le_left j
  have h1 : ∀ i j, C.module.res (le_top : U i ≤ ⊤) (σ j) = r i j • C.generator i := fun i j ↦ by
    have h := congrArg (C.module.res (le_inf le_rfl le_top : U i ≤ U i ⊓ ⊤))
      (C.res_eq_coordinate_smul_generator (σ j) i)
    rw [hσ, res_smul, res_res, res_res, res_self] at h
    refine h.trans (congrArg (· • _) ?_)
    exact (resRing_resRing _ _ _).trans (ConcreteCategory.congr_hom (X.presheaf.map_id _) _)
  have h2 : ∀ i, C.module.res (le_top : U i ≤ ⊤) (σ i) = C.generator i := fun i ↦ by
    rw [h1, hr, one_smul]
  have h3 : ∀ i, IsGenerator C.module (C.generator i) := fun i _ h ↦ C.bijective_smul_generator h
  refine ⟨C.module, σ, isInvertible_of_isGenerator fun x ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hU x
    exact ⟨U i, hi, C.generator i, h3 i⟩
  · rw [h2]
    exact ⟨h3 i, h1 i⟩

variable {ι : Type*} [Finite ι]

/-- **Functions on the sets of an open cover that change as ratios do** are the ratios of sections
of a line bundle. -/
theorem exists_sections_of_ratio {U : ι → X.Opens} (hU : ∀ x, ∃ i, x ∈ U i)
    (r : ∀ i, ι → Γ(X, U i)) (hr : ∀ i, r i i = 1)
    (hr' : ∀ i j l, X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (r i l) =
      X.presheaf.map (homOfLE inf_le_left).op (r i j) *
        X.presheaf.map (homOfLE inf_le_right).op (r j l)) :
    ∃ (N : X.Modules) (σ : ι → Γ(N, ⊤)), N.IsInvertible ∧
      ∀ i, IsGenerator N (N.res (le_top : U i ≤ ⊤) (σ i)) ∧
        ∀ j, N.res (le_top : U i ≤ ⊤) (σ j) = r i j • N.res (le_top : U i ≤ ⊤) (σ i) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨N, σ, hN, h⟩ := exists_sections_of_ratio_type (U := U ∘ e.symm)
    (fun x ↦ (hU x).imp' e fun i hi ↦ by simpa using hi) (fun i j ↦ r (e.symm i) (e.symm j))
    (fun _ ↦ hr _) fun _ _ _ ↦ hr' _ _ _
  refine ⟨N, σ ∘ e, hN, e.symm.surjective.forall.2 fun i ↦ ?_⟩
  simp only [Function.comp_apply, e.apply_symm_apply]
  exact ⟨(h i).1, e.symm.surjective.forall.2 fun j ↦ by
    rw [e.apply_symm_apply]
    exact (h i).2 j⟩

/-- A function on the image of an open immersion is determined by its inverse image. -/
theorem appLE_injective_of_subset_range {P : Scheme.{u}} (m : P ⟶ X) [IsOpenImmersion m]
    {W : X.Opens} (h : ⊤ ≤ m ⁻¹ᵁ W) (hW : (W : Set X) ⊆ Set.range m) :
    Function.Injective (m.appLE W ⊤ h) := by
  obtain rfl : W = m ''ᵁ ⊤ := le_antisymm (fun x hx ↦ (hW hx).imp fun s hs ↦ ⟨trivial, hs⟩)
    (by rintro _ ⟨s, hs, rfl⟩; exact h hs)
  rw [← m.appIso_hom']
  exact (ConcreteCategory.bijective_of_isIso _).1

/-- **Functions on the members of an open cover that change as ratios do** are the ratios of
sections of a line bundle. The section `j` vanishes where its ratios do. -/
theorem exists_sections_of_cover {Z : ι → Scheme.{u}} (c : ∀ i, Z i ⟶ X)
    [∀ i, IsOpenImmersion (c i)] (hc : ∀ x, ∃ i, x ∈ Set.range (c i)) (t : ∀ i, ι → Γ(Z i, ⊤))
    (ht : ∀ i, t i i = 1) (ht' : ∀ i j l, (pullback.fst (c i) (c j)).appTop (t i j) *
      (pullback.snd (c i) (c j)).appTop (t j l) = (pullback.fst (c i) (c j)).appTop (t i l)) :
    ∃ (N : X.Modules) (σ : ι → Γ(N, ⊤)), N.IsInvertible ∧
      (∀ i j s, c i s ∈ nonvanishingLocus N (σ j) ↔ s ∈ (Z i).basicOpen (t i j)) ∧
      ∀ (i j : ι) {T : Scheme.{u}} (a : T ⟶ Z i) (p : T ⟶ X), a ≫ c i = p →
        pullbackSectionHom p N (le_top : ⊤ ≤ p ⁻¹ᵁ ⊤) (σ j) =
          a.appTop (t i j) • pullbackSectionHom p N (le_top : ⊤ ≤ p ⁻¹ᵁ ⊤) (σ i) := by
  let U i : X.Opens := c i ''ᵁ ⊤
  let r i j : Γ(X, U i) := ((c i).appIso ⊤).inv (t i j)
  have hr : ∀ i j {T : Scheme.{u}} (a : T ⟶ Z i) {p : T ⟶ X} (_ : a ≫ c i = p)
      (h : ⊤ ≤ p ⁻¹ᵁ U i), p.appLE (U i) ⊤ h (r i j) = a.appTop (t i j) := by
    rintro i j T a _ rfl h
    have h1 : ⊤ ≤ c i ⁻¹ᵁ U i := fun x _ ↦ ⟨x, trivial, rfl⟩
    rw [← Scheme.Hom.appLE_comp_appLE a (c i) (U i) ⊤ ⊤ h1 le_top, ConcreteCategory.comp_apply,
      ← (c i).appIso_hom', Iso.inv_hom_id_apply]
    exact congr($(a.appLE_eq_app) (t i j))
  obtain ⟨N, σ, hN, hσ⟩ := exists_sections_of_ratio (U := U)
    (fun x ↦ (hc x).imp fun i ⟨s, hs⟩ ↦ ⟨s, trivial, hs⟩) r
    (fun i ↦ by simp only [r, ht, map_one]) fun i j l ↦ by
      let m := pullback.fst (c i) (c j) ≫ c i
      have h1 : pullback.snd (c i) (c j) ≫ c j = m := pullback.condition.symm
      have h2 : ⊤ ≤ m ⁻¹ᵁ (U i ⊓ U j) := fun x _ ↦
        ⟨⟨_, trivial, rfl⟩, ⟨pullback.snd (c i) (c j) x, trivial, congr($h1 x)⟩⟩
      have h3 {V : X.Opens} (h : U i ⊓ U j ≤ V) (x : Γ(X, V)) :
          m.appLE _ ⊤ h2 (X.presheaf.map (homOfLE h).op x) =
            m.appLE V ⊤ (h2.trans (m.preimage_mono h)) x :=
        congr($(m.map_appLE h2 (homOfLE h).op) x)
      apply appLE_injective_of_subset_range m h2
      · rw [Scheme.Pullback.range_fst_comp]
        exact fun x hx ↦ ⟨hx.1.imp fun _ h ↦ h.2, hx.2.imp fun _ h ↦ h.2⟩
      · rw [map_mul, h3, h3, h3, hr i l _ rfl, hr i j _ rfl, hr j l _ h1, ht']
  refine ⟨N, σ, hN, fun i j s ↦ ?_, fun i j T a p h ↦ ?_⟩
  · have hs : c i s ∈ U i := ⟨s, trivial, rfl⟩
    rw [mem_nonvanishingLocus_iff (hσ i).1 ((hσ i).2 j) hs, ← Scheme.image_basicOpen,
      Scheme.Hom.apply_mem_image_iff]
  · have h1 : ⊤ ≤ p ⁻¹ᵁ U i := by
      subst h
      exact fun x _ ↦ ⟨a x, trivial, rfl⟩
    have h2 := congrArg (pullbackSectionHom p N h1) ((hσ i).2 j)
    rwa [pullbackSection_smul, pullbackSection_res, pullbackSection_res, hr i j a h] at h2

end AlgebraicGeometry.Scheme.Modules
