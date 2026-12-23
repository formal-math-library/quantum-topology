/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CategoryTheory.RetractionExtension
import Canon.Lemmas.ClassicalLanglands.DModule.Components
import Canon.Lemmas.ClassicalLanglands.DModule.Devissage
import Canon.Lemmas.LanglandsStatement.Satake.Abelian
import Canon.Lemmas.LanglandsStatement.Satake.SemisimpleLevel
import Canon.Lemmas.LanglandsStatement.Satake.SimpleObjects

/-!
# The levels are semisimple when extensions of `IC` by `IC` split

Quasi-coherent submodules and quotients of an object of the Satake category at a level are
objects and simple subquotients are modules `IC`. So by dévissage in either end every object is
a biproduct of modules `IC` once the objects that are extensions of one of them by another split.

## Main results

* `MatrixRealisation.isSumOfIntersectionCohomologyAtLevels_of_extensions`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands Opposite

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] smooth_latticeAmbient sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H} {N : ℕ}
  {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

include hG

variable (P ρ)

/-- An object that is an extension of any object by a module `IC` splits when those by modules
`IC` do. -/
theorem exists_retraction_of_intersectionCohomology_sub
    (hext : ∀ {l m : X →+ ℤ}, P.IsDominant l → P.IsDominant m →
      ∀ {A M B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
        {i : A ⟶ M} {q : M ⟶ B} {w : i ≫ q = 0}, (ShortComplex.mk i q w).ShortExact →
        ρ.IsSatakeModule P N M → ρ.IsIntersectionCohomology P N l A →
        ρ.IsIntersectionCohomology P N m B → ∃ r, i ≫ r = 𝟙 A)
    {l : X →+ ℤ} (hl : P.IsDominant l)
    {A B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsIntersectionCohomology P N l A) (hB : ρ.IsSatakeModule P N B) {i : A ⟶ M}
    {q : M ⟶ B} {w : i ≫ q = 0} (hS : (ShortComplex.mk i q w).ShortExact)
    (hM : ρ.IsSatakeModule P N M) : ∃ r : M ⟶ A, i ≫ r = 𝟙 A := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := ρ.isProper_latticeAmbient N k
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  refine (hB.1.devissage (p := fun B' => IsHolonomicDModule B' ∧
    ∀ (M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))
      (i' : A ⟶ M') (q' : M' ⟶ B') (w' : i' ≫ q' = 0), (ShortComplex.mk i' q' w').ShortExact →
      ρ.IsSatakeModule P N M' → ∃ r, i' ≫ r = 𝟙 A) ?_ ?_ ?_).2 M i q w hS hM
  · intro E hE
    refine ⟨isHolonomicDModule_of_isZero hE, fun M' i' q' w' hS' _ => ?_⟩
    have : Mono i' := hS'.mono_f
    have : Epi i' := hS'.exact.epi_f (hE.eq_of_tgt _ _)
    have : IsIso i' := isIso_of_mono_of_epi i'
    exact ⟨inv i', IsIso.hom_inv_id i'⟩
  · intro S hSB h₁ h₃
    refine ⟨isHolonomicDModule_of_shortExact hSB h₁.1 h₃.1, fun M' i' q' w' hS' hM' => ?_⟩
    refine hS'.exists_retraction_of_extension hSB (fun M₁ κ i₁ q₁ w₁ _ _ h =>
      h₁.2 M₁ i₁ q₁ w₁ h (hM'.of_mono κ ?_)) fun M₃ π i₃ q₃ w₃ _ _ h =>
      h₃.2 M₃ i₃ q₃ w₃ h (hM'.of_epi π ?_)
    · exact (isHolonomicDModule_of_shortExact h hA.2.isHolonomic h₁.1).isQuasicoherent
    · exact (isHolonomicDModule_of_shortExact h hA.2.isHolonomic h₃.1).isQuasicoherent
  · intro E T π t _ _ hE hThol hT
    refine ⟨hThol, fun M' i' q' w' hS' hM' => ?_⟩
    obtain ⟨m, hm, hTm⟩ :=
      ρ.exists_isIntersectionCohomology_of_subquotient hG P π hE.1.1 t hB hT
    exact hext hl hm hS' hM' hA hTm

/-- **Every object at a level is a biproduct of modules `IC` when their extensions split.** -/
theorem isSumOfIntersectionCohomologyAtLevels_of_extensions
    (hext : ∀ {N : ℕ} {l m : X →+ ℤ}, P.IsDominant l → P.IsDominant m →
      ∀ {A M B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
        {i : A ⟶ M} {q : M ⟶ B} {w : i ≫ q = 0}, (ShortComplex.mk i q w).ShortExact →
        ρ.IsSatakeModule P N M → ρ.IsIntersectionCohomology P N l A →
        ρ.IsIntersectionCohomology P N m B → ∃ r, i ≫ r = 𝟙 A) :
    ρ.IsSumOfIntersectionCohomologyAtLevels P := by
  intro N M hM
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := ρ.isProper_latticeAmbient N k
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  refine (hM.1.devissage (p := fun E => IsHolonomicDModule E ∧ (ρ.IsSatakeModule P N E →
    ∃ (r : ℕ) (l : Fin r → X →+ ℤ)
      (S : Fin r → SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))
      (b : Bicone S), (∀ i, P.IsDominant (l i) ∧ ρ.IsIntersectionCohomology P N (l i) (S i)) ∧
        b.pt = E ∧ Nonempty b.IsBilimit)) ?_ ?_ ?_).2 hM
  · intro E hE
    exact ⟨isHolonomicDModule_of_isZero hE, fun _ => ⟨0, Fin.elim0, Fin.elim0,
      { pt := E, π := fun q => q.elim0, ι := fun q => q.elim0, ι_π := fun q => q.elim0 },
      fun q => q.elim0, rfl, ⟨isBilimitOfTotal _ (hE.eq_of_src _ _)⟩⟩⟩
  · rintro ⟨i, q, w⟩ hS h₁ h₃
    refine ⟨isHolonomicDModule_of_shortExact hS h₁.1 h₃.1, fun h₂ => ?_⟩
    have : Mono i := hS.mono_f
    have : Epi q := hS.epi_g
    have hX₃ := h₂.of_epi q h₃.1.isQuasicoherent
    obtain ⟨r, l, S, ⟨pt, π, ι, hιπ⟩, hS₁, hpt, ⟨hb⟩⟩ := h₁.2 (h₂.of_mono i h₁.1.isQuasicoherent)
    dsimp only at hpt
    subst hpt
    obtain ⟨s, m, S', ⟨pt', π', ι', hιπ'⟩, hS₃, hpt', ⟨hb'⟩⟩ := h₃.2 hX₃
    dsimp only at hpt'
    subst hpt'
    have key : ∀ a, ∃ g, i ≫ g = π a := fun a =>
      haveI : Epi (π a) := (⟨⟨ι a, by rw [hιπ a a, dif_pos rfl, eqToHom_refl]⟩⟩ :
        IsSplitEpi (π a)).epi
      hS.exists_comp_eq_of_pushout (π a) fun M' p i' q' w' _ h =>
        ρ.exists_retraction_of_intersectionCohomology_sub hG P hext (hS₁ a).1 (hS₁ a).2 hX₃ h
          (h₂.of_epi p
            (isHolonomicDModule_of_shortExact h (hS₁ a).2.2.isHolonomic h₃.1).isQuasicoherent)
    choose g hg using key
    let R := ∑ a, g a ≫ ι a
    have hR : i ≫ R = 𝟙 _ := by
      simp only [R, Preadditive.comp_sum, ← Category.assoc, hg]
      exact CategoryTheory.Limits.IsBilimit.total hb
    let sp := ShortComplex.Splitting.ofExactOfRetraction _ hS.exact R hR hS.epi_g
    have hs : sp.s ≫ q = 𝟙 _ := sp.s_g
    have hsR : sp.s ≫ R = 0 := sp.s_r
    have htot : R ≫ i + q ≫ sp.s = 𝟙 _ := sp.id
    refine ⟨r + s, Fin.append l m, Fin.append S S', ?_⟩
    let c : Bicone (Fin.append S S') :=
      { pt := _
        π := Fin.addCases (fun a => R ≫ π a ≫ eqToHom (Fin.append_left S S' a).symm)
          (fun a => q ≫ π' a ≫ eqToHom (Fin.append_right S S' a).symm)
        ι := Fin.addCases (fun a => eqToHom (Fin.append_left S S' a) ≫ ι a ≫ i)
          (fun a => eqToHom (Fin.append_right S S' a) ≫ ι' a ≫ sp.s)
        ι_π := fun a b => by
          induction a using Fin.addCases with
          | left a =>
            induction b using Fin.addCases with
            | left b =>
              simp only [Fin.addCases_left, Category.assoc, reassoc_of% hR]
              rw [reassoc_of% (hιπ a b)]
              by_cases hab : a = b
              · subst hab; simp
              · rw [dif_neg hab, dif_neg fun h => hab (Fin.castAdd_injective _ _ h)]; simp
            | right b =>
              simp only [Fin.addCases_left, Fin.addCases_right, Category.assoc, reassoc_of% w]
              rw [dif_neg fun h => absurd (congrArg Fin.val h) (by simp; omega)]; simp
          | right a =>
            induction b using Fin.addCases with
            | left b =>
              simp only [Fin.addCases_left, Fin.addCases_right, Category.assoc,
                reassoc_of% hsR]
              rw [dif_neg fun h => absurd (congrArg Fin.val h) (by simp; omega)]; simp
            | right b =>
              simp only [Fin.addCases_right, Category.assoc, reassoc_of% hs]
              rw [reassoc_of% (hιπ' a b)]
              by_cases hab : a = b
              · subst hab; simp
              · rw [dif_neg hab, dif_neg fun h => hab (Fin.natAdd_injective _ _ h)]; simp }
    refine ⟨c, fun a => ?_, rfl, ⟨isBilimitOfTotal _ ?_⟩⟩
    · induction a using Fin.addCases with
      | left a => simpa using hS₁ a
      | right a => simpa using hS₃ a
    · change ∑ a, c.π a ≫ c.ι a = 𝟙 _
      have hl : ∑ a, π a ≫ ι a = 𝟙 _ := CategoryTheory.Limits.IsBilimit.total hb
      have hr : ∑ a, π' a ≫ ι' a = 𝟙 _ := CategoryTheory.Limits.IsBilimit.total hb'
      rw [Fin.sum_univ_add, ← htot]
      simp only [c, Fin.addCases_left, Fin.addCases_right, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
      simp only [← Preadditive.comp_sum]
      simp only [← Category.assoc (π _), ← Category.assoc (π' _), ← Preadditive.sum_comp, hl, hr,
        Category.id_comp]
  · intro E T π t _ _ _ hThol hT
    refine ⟨hThol, fun hTS => ?_⟩
    obtain ⟨l, hl, hTl⟩ := ρ.exists_isIntersectionCohomology_of_mono hG P (𝟙 T) hTS hT
    exact ⟨1, fun _ => l, fun _ => T,
      { pt := T, π := fun _ => 𝟙 T, ι := fun _ => 𝟙 T,
        ι_π := fun a b => by rw [dif_pos (Subsingleton.elim a b)]; simp },
      fun _ => ⟨hl, hTl⟩, rfl, ⟨isBilimitOfTotal _ (by simp)⟩⟩

end LanglandsStatement.MatrixRealisation

end
