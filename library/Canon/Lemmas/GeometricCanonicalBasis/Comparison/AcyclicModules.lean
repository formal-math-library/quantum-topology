import Canon.Lemmas.GeometricCanonicalBasis.DerivedSections

/-!
# Sheaves of modules with exact Čech complexes compute right derived functors

The class of sheaves of modules with exact Čech complexes is adapted to direct images along affine
morphisms, so complexes of such sheaves compute the right derived functors.

## Main definitions

* `cechAcyclicModules`: the class of sheaves of modules with exact Čech complexes.

## Main results

* `isAcyclicClass_cechAcyclicModules`: the class is adapted to all functors that take maps that are
  surjective on sections to epimorphisms.
* `AdicSheaf.isAcyclicClass_pushforward`: direct images along affine morphisms.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

section Modules

variable {C : Type (u + 1)} [Category.{u} C] [HasPullbacks C] {J : GrothendieckTopology C}
  {A : ObjectProperty C} {R : Sheaf J RingCat.{u + 1}} [HasSheafify J AddCommGrpCat.{u + 1}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]

variable (A R) in
/-- The sheaves of modules with exact Čech complexes. -/
def cechAcyclicModules : ObjectProperty (SheafOfModules.{u + 1} R) :=
  fun M ↦ IsCechAcyclic J A M.val.presheaf

/-- The class of sheaves of modules with exact Čech complexes is adapted to a functor if it takes
the maps that are surjective on objects in `A` to epimorphisms. -/
theorem isAcyclicClass_cechAcyclicModules (hA : HasEnoughCovers J A) {E : Type*} [Category* E]
    [Abelian E] {F : SheafOfModules.{u + 1} R ⥤ E}
    (hF : ∀ {M N : SheafOfModules.{u + 1} R} (g : M ⟶ N),
      (∀ U, A U → Function.Surjective (g.val.app (op U))) → Epi (F.map g)) :
    F.IsAcyclicClass (cechAcyclicModules A R) where
  of_isZero {M} hM := by
    have : Injective M := hM.injective
    exact isCechAcyclic_of_injective_module M
  of_injective M _ := isCechAcyclic_of_injective_module M
  of_iso {M N} e hM U V p hU hV hp := by
    have h (E : Cᵒᵖ) : IsIso (((SheafOfModules.toSheaf.{u + 1} R).map e.hom).hom.app E) :=
      inferInstanceAs (IsIso ((SheafOfModules.toSheaf.{u + 1} R ⋙ sheafToPresheaf J _ ⋙
        (evaluation _ _).obj E).map e.hom))
    exact (IsAmitsurExact.iff_of_bijective (α := Functor.whiskerLeft (Over.forget U).op
      ((SheafOfModules.toSheaf.{u + 1} R).map e.hom).hom)
        fun q ↦ (ConcreteCategory.isIso_iff_bijective _).1 (h _)).1 (hM p hU hV hp)
  biprod {M N} hM hN := IsCechAcyclic.of_shortExact₂ (shortExact_toSheaf
    (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact) hA hM hN
  epi_map hS h₁ := hF _ fun _ hU ↦ surjective_app_g (shortExact_toSheaf hS) hA h₁ hU
  of_shortExact hS h₁ h₂ := h₁.of_shortExact (shortExact_toSheaf hS) hA h₂

end Modules

variable {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- Affine objects have affine base changes along affine morphisms. -/
theorem isAffine_proEtBaseChange (f : Y ⟶ X) [IsAffineHom f] {V : X.ProEt} (hV : IsAffine V.left) :
    IsAffine ((proEtBaseChange f).obj V).left := by
  have h : IsPullback (proEtBaseChangeFst f V) ((proEtBaseChange f).obj V).hom V.hom f :=
    .of_hasPullback V.hom f
  have : IsAffineHom (proEtBaseChangeFst f V) := MorphismProperty.of_isPullback h.flip ‹_›
  exact isAffine_of_isAffineHom (proEtBaseChangeFst f V)

namespace AdicSheaf

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The class of sheaves with exact Čech complexes is adapted to direct images along affine
morphisms. -/
theorem isAcyclicClass_pushforward (f : Y ⟶ X) [IsAffineHom f] :
    (AdicSheaf.pushforward ℓ f).IsAcyclicClass
      (cechAcyclicModules (affineObjects Y) (coefficientSheaf ℓ Y)) := by
  refine isAcyclicClass_cechAcyclicModules hasEnoughCovers_affineObjects fun {M N} g hg ↦ ?_
  let φ := (AdicSheaf.pushforward ℓ f).map g
  have h : Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf.{u + 1} _).map φ) :=
    ⟨fun {U} s ↦ mem_topology_of_forall_affine fun V i hV ↦ by
      rw [Sieve.pullback_eq_top_of_mem _ (hg _ (isAffine_proEtBaseChange f hV) _)]
      exact (Scheme.ProEt.topology X).top_mem V⟩
  have : Epi ((SheafOfModules.toSheaf.{u + 1} _).map φ) :=
    (Sheaf.isLocallySurjective_iff_epi' _ _).1 h
  exact (SheafOfModules.toSheaf.{u + 1} _).epi_of_epi_map this

end AdicSheaf

end ComparisonTheorems.GeometricCanonicalBasis
