import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LaterMembers
import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# Exact direct images

Let `u` be a continuous functor of sites. If the coverings of the objects `u.obj X` come from
coverings of `X`, up to objects with empty images, then the composition of sheaves of modules with
`u` is exact, and it commutes with sheafification. This applies to direct images for closed
embeddings.

## Main results

* `WebsterWilliamson.nonempty_presheafToSheaf_comp_iso`
* `WebsterWilliamson.preservesFiniteColimits_sheafPushforwardContinuous`
* `WebsterWilliamson.preservesFiniteLimits_of_forgetSystem`,
  `WebsterWilliamson.preservesFiniteColimits_of_forgetSystem`: a functor of Weil systems is exact,
  if it is exact on their members.
-/

open CategoryTheory Limits Opposite

namespace WebsterWilliamson

section

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [EssentiallySmall.{0} C]
  [EssentiallySmall.{0} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D} (u : C ⥤ D)
  [u.IsContinuous J K] (R : Type) [Ring R]

instance : PreservesFiniteLimits (u.sheafPushforwardContinuous (ModuleCat.{0} R) J K) := by
  have : PreservesFiniteLimits (u.sheafPushforwardContinuous (ModuleCat.{0} R) J K ⋙
      sheafToPresheaf _ _) :=
    inferInstanceAs (PreservesFiniteLimits
      (sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj u.op))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf _ _)

variable {u R} (h : ∀ (X : C), ∀ T ∈ K (u.obj X), ∃ T' ∈ J X, ∀ ⦃Y⦄ (f : Y ⟶ X), T' f →
  T (u.map f) ∨ ⊥ ∈ K (u.obj Y))

include h

section

omit [EssentiallySmall.{0} C] [EssentiallySmall.{0} D] [u.IsContinuous J K]

variable {P Q : Dᵒᵖ ⥤ ModuleCat.{0} R} (g : P ⟶ Q)

theorem isLocallyInjective_whiskerLeft_op [Presheaf.IsLocallyInjective K g]
    (hP : ∀ X, ⊥ ∈ K (u.obj X) → Subsingleton (P.obj (op (u.obj X)))) :
    Presheaf.IsLocallyInjective J (Functor.whiskerLeft u.op g) := ⟨fun {X} s t hst ↦ by
  obtain ⟨T, hT, h'⟩ := h _ _ (Presheaf.equalizerSieve_mem K g (X := op (u.obj X.unop)) s t hst)
  exact J.superset_covering (fun Y f hf ↦ (h' f hf).elim id fun h₀ ↦
    have := hP _ h₀
    Subsingleton.elim (α := P.obj (op (u.obj Y))) _ _) hT⟩

theorem isLocallySurjective_whiskerLeft_op [Presheaf.IsLocallySurjective K g]
    (hQ : ∀ X, ⊥ ∈ K (u.obj X) → Subsingleton (Q.obj (op (u.obj X)))) :
    Presheaf.IsLocallySurjective J (Functor.whiskerLeft u.op g) := ⟨fun {X} s ↦ by
  obtain ⟨T, hT, h'⟩ := h X _ (Presheaf.imageSieve_mem K g s)
  exact J.superset_covering (fun Y f hf ↦ (h' f hf).elim id fun h₀ ↦
    have := hQ _ h₀
    ⟨0, Subsingleton.elim (α := Q.obj (op (u.obj Y))) _ _⟩) hT⟩

end

/-- The composition of a presheaf with a functor `u` commutes with sheafification, if the coverings
of the objects `u.obj X` come from coverings of `X`, up to objects where the presheaf has no
sections. -/
theorem nonempty_presheafToSheaf_comp_iso (P : Dᵒᵖ ⥤ ModuleCat.{0} R)
    (hP : ∀ X, ⊥ ∈ K (u.obj X) → Subsingleton (P.obj (op (u.obj X)))) :
    Nonempty ((presheafToSheaf J _).obj (u.op ⋙ P) ≅
      (u.sheafPushforwardContinuous _ J K).obj ((presheafToSheaf K _).obj P)) := by
  have : J.WEqualsLocallyBijective (ModuleCat.{0} R) := .ofEssentiallySmall _
  have : K.WEqualsLocallyBijective (ModuleCat.{0} R) := .ofEssentiallySmall _
  let g := toSheafify K P
  have := isLocallyInjective_whiskerLeft_op h g hP
  have := isLocallySurjective_whiskerLeft_op h g fun X hX ↦ ModuleCat.subsingleton_of_isZero
    (((presheafToSheaf K _).obj P).isTerminalOfBotCover _ hX).isZero
  have := (J.W_iff _).1 (J.W_of_isLocallyBijective (Functor.whiskerLeft u.op g))
  exact ⟨asIso ((presheafToSheaf J _).map (Functor.whiskerLeft u.op g)) ≪≫
    (sheafificationIso ((u.sheafPushforwardContinuous _ J K).obj _)).symm⟩

variable (R) in
/-- The composition of sheaves of modules with a functor `u` is exact, if the coverings of the
objects `u.obj X` come from coverings of `X`, up to objects with empty images. -/
theorem preservesFiniteColimits_sheafPushforwardContinuous :
    PreservesFiniteColimits (u.sheafPushforwardContinuous (ModuleCat.{0} R) J K) := by
  have : J.WEqualsLocallyBijective (ModuleCat.{0} R) := .ofEssentiallySmall _
  have : K.WEqualsLocallyBijective (ModuleCat.{0} R) := .ofEssentiallySmall _
  let G := u.sheafPushforwardContinuous (ModuleCat.{0} R) J K
  have : G.Additive := { }
  have : G.PreservesEpimorphisms := ⟨fun {_ H} g _ ↦ by
    have := (Sheaf.isLocallySurjective_iff_epi' _ g).2 inferInstance
    exact (Sheaf.isLocallySurjective_iff_epi' _ _).1 (isLocallySurjective_whiskerLeft_op h g.hom
      fun X hX ↦ ModuleCat.subsingleton_of_isZero (H.isTerminalOfBotCover _ hX).isZero)⟩
  have := Functor.preservesHomology_of_preservesEpis_and_kernels G
  exact Functor.preservesFiniteColimits_of_preservesHomology _

end

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {Φ : WeilSystem S F R ⥤ WeilSystem T F R}
  {G : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) ⥤
    Sheaf (lisseEtaleTopology T F) (ModuleCat.{0} R)}
  (e : Φ ⋙ forgetSystem T F R ≅ forgetSystem S F R ⋙ (Functor.whiskeringRight _ _ _).obj G)

include e

/-- A functor of Weil systems preserves finite limits, if it does so for the members. -/
theorem preservesFiniteLimits_of_forgetSystem [PreservesFiniteLimits G] :
    PreservesFiniteLimits Φ := by
  have : PreservesFiniteLimits ((Functor.whiskeringRight ℕᵒᵖ _ _).obj G) :=
    ⟨fun J _ _ ↦ inferInstance⟩
  have := comp_preservesFiniteLimits (forgetSystem S F R) ((Functor.whiskeringRight _ _ _).obj G)
  have := preservesFiniteLimits_of_natIso e.symm
  have := reflectsFiniteLimits_of_reflectsIsomorphisms (forgetSystem T F R)
  exact preservesFiniteLimits_of_reflects_of_preserves Φ (forgetSystem T F R)

/-- A functor of Weil systems preserves finite colimits, if it does so for the members. -/
theorem preservesFiniteColimits_of_forgetSystem [PreservesFiniteColimits G] :
    PreservesFiniteColimits Φ := by
  have : PreservesFiniteColimits ((Functor.whiskeringRight ℕᵒᵖ _ _).obj G) :=
    ⟨fun J _ _ ↦ inferInstance⟩
  have := comp_preservesFiniteColimits (forgetSystem S F R) ((Functor.whiskeringRight _ _ _).obj G)
  have := preservesFiniteColimits_of_natIso e.symm
  have : ReflectsFiniteColimits (forgetSystem T F R) :=
    { reflects _ _ _ := reflectsColimitsOfShape_of_reflectsIsomorphisms }
  exact preservesFiniteColimits_of_reflects_of_preserves Φ (forgetSystem T F R)

end WebsterWilliamson
