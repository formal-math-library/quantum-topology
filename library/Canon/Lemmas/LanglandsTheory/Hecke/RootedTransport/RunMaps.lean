import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.RootSystem

/-!
# Maps of relative determinants of runs, as functions

When relative determinants have one image along every morphism of chains, the images compose, and
over isomorphisms of algebras they and the maps of roots are injective.  A family of maps of roots
squaring to images is a morphism of chains with roots when it keeps products.

## Main definitions

* `LanglandsTheory.Hecke.runPush`: the image of an element of the relative determinant of a run.

## Main results

* `LanglandsTheory.Hecke.exists_inverse_of_span`, `LanglandsTheory.Hecke.exists_rootedHom`.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open scoped TensorProduct

namespace LanglandsTheory.Hecke

section Inverse

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S} {M N : Type u} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module S N] [Module.Invertible R M] [Module.Invertible S N]

/-- Over a bijective map of rings a spanning map of invertible modules has an inverse. -/
theorem exists_inverse_of_span {τ : S →+* R} (hτ : ∀ r, τ (σ r) = r) (hτ' : ∀ s, σ (τ s) = s)
    {f : M →ₛₗ[σ] N} (hf : Submodule.span S (Set.range f) = ⊤) :
    ∃ g : N →ₛₗ[τ] M, (∀ x, g (f x) = x) ∧ ∀ z, f (g z) = z := by
  obtain ⟨g, hg, -⟩ := existsUnique_semilinear_extension (τ := τ) (ν := RingHom.id R) hf
    (fun r => (hτ r).symm) LinearMap.id
  have e : semilinearComp (ν := RingHom.id S) f g (fun s => (hτ' s).symm) = LinearMap.id :=
    LinearMap.ext_on hf (by
      rintro _ ⟨x, rfl⟩
      exact congrArg f (hg x))
  exact ⟨g, hg, fun z => LinearMap.congr_fun e z⟩

/-- Over a bijective map of rings a spanning map of invertible modules is injective. -/
theorem injective_of_span (hσ : Function.Bijective σ) {f : M →ₛₗ[σ] N}
    (hf : Submodule.span S (Set.range f) = ⊤) : Function.Injective f := by
  obtain ⟨g, hg, -⟩ := exists_inverse_of_span (τ := (RingEquiv.ofBijective σ hσ).symm.toRingHom)
    (fun r => (RingEquiv.ofBijective σ hσ).symm_apply_apply r)
    (fun s => (RingEquiv.ofBijective σ hσ).apply_symm_apply s) hf
  exact Function.LeftInverse.injective hg

end Inverse

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hinv : ∀ (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)

section Push

variable {A B C : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
  {D : RootSet A.operation} {E : RootSet B.operation} (h : RootSet.IsComap f.operation D E)

/-- The image of an element of the relative determinant of a run along a morphism of chains. -/
def runPush : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E :=
  (hpush f h).choose

/-- The image spans. -/
theorem span_runPush : Submodule.span B.algebra (Set.range (runPush hpush f h)) = ⊤ :=
  (hpush f h).choose_spec.1

/-- Being pushed is being the image. -/
theorem isRunPushed_iff {x : A.RunDet D} {y : B.RunDet E} :
    ChainPoint.IsRunPushed f h x y ↔ y = runPush hpush f h x :=
  (hpush f h).choose_spec.2 x y

variable {f h}

/-- Equal morphisms have equal images. -/
theorem runPush_congr {g : ChainPoint.Hom A B} (e : f = g)
    (h' : RootSet.IsComap g.operation D E) (x : A.RunDet D) :
    runPush hpush f h x = runPush hpush g h' x := by
  subst e
  rfl

/-- Images compose. -/
theorem runPush_comp (g : ChainPoint.Hom B C) {F : RootSet C.operation}
    (h' : RootSet.IsComap g.operation E F) {fg : ChainPoint.Hom A C}
    (e : ChainPoint.Hom.comp f g = fg) (h'' : RootSet.IsComap fg.operation D F)
    (x : A.RunDet D) :
    runPush hpush g h' (runPush hpush f h x) = runPush hpush fg h'' x := by
  subst e
  exact (isRunPushed_iff hpush _ h'').1 (isRunPushed_comp f g h h' h''
    ((isRunPushed_iff hpush f h).2 rfl) ((isRunPushed_iff hpush g h').2 rfl))

/-- The identity takes an element to itself. -/
theorem runPush_id {D : RootSet A.operation}
    (h : RootSet.IsComap (ChainPoint.Hom.id A).operation D D) (x : A.RunDet D) :
    runPush hpush (ChainPoint.Hom.id A) h x = x :=
  ((isRunPushed_iff hpush _ h).1 (ChainPoint.isRunPushed_self h x)).symm

include hinv in
/-- Over an isomorphism of algebras the image is injective. -/
theorem injective_runPush (hf : IsIso f.map) : Function.Injective (runPush hpush f h) :=
  have := hinv A D
  have := hinv B E
  injective_of_span (ConcreteCategory.bijective_of_isIso f.map) (span_runPush hpush f h)

end Push

section Rooted

variable {A B : RootedChainPoint.{u, w} k H X}

/-- The squares of images of roots. -/
theorem square_root (m : A ⟶ B) {D : RootSet A.chain.operation} {E : RootSet B.chain.operation}
    (h : RootSet.IsComap (RootedChainPoint.Hom.chain m).operation D E) (x y : A.root D) :
    B.square E (m.root h x ⊗ₜ m.root h y) =
      runPush hpush (RootedChainPoint.Hom.chain m) h (A.square D (x ⊗ₜ y)) :=
  (isRunPushed_iff hpush _ h).1 (RootedChainPoint.Hom.root_square m h x y)

/-- Over an isomorphism of algebras the maps of roots are injective. -/
theorem injective_root (m : A ⟶ B) (hm : IsIso (RootedChainPoint.Hom.chain m).map)
    {D : RootSet A.chain.operation} {E : RootSet B.chain.operation}
    (h : RootSet.IsComap (RootedChainPoint.Hom.chain m).operation D E) :
    Function.Injective (m.root h) :=
  have := A.invertible D
  have := B.invertible E
  injective_of_span (ConcreteCategory.bijective_of_isIso (RootedChainPoint.Hom.chain m).map)
    (RootedChainPoint.Hom.span_root m h)

include hinv in
/-- Maps of roots that square to images and keep products form a morphism. -/
theorem exists_rootedHom (f : ChainPoint.Hom A.chain B.chain)
    (r : ∀ {D : RootSet A.chain.operation} {E : RootSet B.chain.operation},
      RootSet.IsComap f.operation D E → A.root D →ₛₗ[f.map.hom.toRingHom] B.root E)
    (hsq : ∀ {D E} (h : RootSet.IsComap f.operation D E) (x y : A.root D),
      B.square E (r h x ⊗ₜ r h y) = runPush hpush f h (A.square D (x ⊗ₜ y)))
    (hmul : ∀ {D₁ D₂ D₃ E₁ E₂ E₃} (h₁ : RootSet.IsComap f.operation D₁ E₁)
      (h₂ : RootSet.IsComap f.operation D₂ E₂) (h₃ : RootSet.IsComap f.operation D₃ E₃)
      (h : RootSet.IsSplit D₁ D₂ D₃) (h' : RootSet.IsSplit E₁ E₂ E₃) (x : A.root D₁)
      (y : A.root D₂), r h₃ (A.mul h (x ⊗ₜ y)) = B.mul h' (r h₁ x ⊗ₜ r h₂ y)) :
    ∃ m : A ⟶ B, RootedChainPoint.Hom.chain m = f ∧ ∀ {D E}
      (h : RootSet.IsComap f.operation D E)
      (h' : RootSet.IsComap (RootedChainPoint.Hom.chain m).operation D E) (x : A.root D),
      m.root h' x = r h x :=
  ⟨{ chain := f
     root := r
     span_root := fun {D E} h =>
      have := A.invertible D
      have := B.invertible E
      have := hinv B.chain E
      span_range_of_square (A.square_bijective D).surjective (B.square_bijective E).surjective
        (span_runPush hpush f h) (hsq h)
     root_square := fun {_ _} h x y => (isRunPushed_iff hpush f h).2 (hsq h x y)
     root_mul := fun h₁ h₂ h₃ h h' => hmul h₁ h₂ h₃ h h' }, rfl, fun _ _ _ => rfl⟩

end Rooted

end LanglandsTheory.Hecke
