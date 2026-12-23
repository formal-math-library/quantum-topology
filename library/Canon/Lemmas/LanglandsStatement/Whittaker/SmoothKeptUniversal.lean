import Canon.Lemmas.CategoryTheory.UniversalArrowLocal
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus
import Canon.Lemmas.LanglandsStatement.Whittaker.SmoothFactor
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.Etale.Basic

/-!
# Base change along smooth maps from base change along étale maps and projections

Let `D` send algebras to prestacks and let a class of sheaves on them be kept by pullback, with
universal arrows to pullbacks. If changes of base along étale maps and along `A' → A'[X]` keep
these universal arrows, and pullbacks to covers by basic opens jointly reflect isomorphisms,
then changes of base along smooth maps keep them: near each prime a smooth map is composed of
such steps, the squares of pullbacks paste strictly, and universality is local.

## Main results

* `DerivedGeometry.algPullback`: pullback along a map of algebras.
* `DerivedGeometry.isKeptUniversal_of_smooth`: base change along smooth maps.
-/

noncomputable section

open CategoryTheory Opposite Polynomial
open scoped TensorProduct

universe u

namespace DerivedGeometry

open Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] (D : (CommAlgCat.{u} k)ᵒᵖ ⥤ Prestack k)

/-- Sheaves on the prestack of an algebra, up to homotopy. -/
abbrev AlgSheaves (A : Type u) [CommRing A] [Algebra k A] :=
  qcohHo.obj (op (D.obj (op (CommAlgCat.of k A))))

section

variable (A B C : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C]
  [Algebra k C] [Algebra A B] [IsScalarTower k A B] [Algebra B C] [IsScalarTower k B C]
  [Algebra A C] [IsScalarTower k A C] [IsScalarTower A B C]

/-- Pullback of sheaves along a map of algebras. -/
abbrev algPullback : AlgSheaves D A ⥤ AlgSheaves D B :=
  sheafPullback (D.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)).op)

/-- Pullback along a composite of maps of algebras is the composite. -/
theorem algPullback_comp : algPullback D A C = algPullback D A B ⋙ algPullback D B C := by
  rw [← sheafPullback_comp, ← D.map_comp, ← op_comp, ← CommAlgCat.ofHom_comp]
  exact congrArg (fun g => sheafPullback (D.map (CommAlgCat.ofHom g).op))
    (AlgHom.ext fun a => IsScalarTower.algebraMap_apply A B C a)

variable (A' B' : Type u) [CommRing A'] [Algebra k A'] [CommRing B'] [Algebra k B'] [Algebra A A']
  [IsScalarTower k A A'] [Algebra A' B'] [IsScalarTower k A' B'] [Algebra B B']
  [IsScalarTower k B B'] [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B']

omit [Algebra B C] [IsScalarTower k B C] [Algebra A C] [IsScalarTower k A C]
  [IsScalarTower A B C] in
/-- A square of algebras gives one of pullbacks. -/
theorem algPullback_square :
    algPullback D A B ⋙ algPullback D B B' = algPullback D A A' ⋙ algPullback D A' B' := by
  have := IsScalarTower.to₁₂₄ k A A' B'
  rw [← algPullback_comp, ← algPullback_comp]

/-- The arrow stays universal after the change of base along a map of algebras. -/
def IsKeptUniversalAlong {M : AlgSheaves D B} {N : AlgSheaves D A}
    (η : M ⟶ (algPullback D A B).obj N) : Prop :=
  (algPullback D A' B').IsUniversalArrowTo ((algPullback D B B').map η ≫
    eqToHom (Functor.congr_obj (algPullback_square D A B A' B') N))

end

variable (Good : ∀ (B : Type u) [CommRing B] [Algebra k B], AlgSheaves D B → Prop)
  (hgood : ∀ (B B' : Type u) [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    [Algebra B B'] [IsScalarTower k B B'] (M : AlgSheaves D B),
      Good B M → Good B' ((algPullback D B B').obj M))
  (hexists : ∀ (A B : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] [Algebra.Smooth k A] [Algebra.Smooth k B] {n d : ℕ}
    (_ : CoordinateSystem k A (Fin n))
    (_ : CoordinateSystem k B (Fin d)) (M : AlgSheaves D B), Good B M →
      ∃ (N : AlgSheaves D A) (η : M ⟶ (algPullback D A B).obj N),
        (algPullback D A B).IsUniversalArrowTo η)
  (hetale : ∀ (A B A' B' : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] [CommRing A'] [Algebra k A'] [CommRing B'] [Algebra k B']
    [Algebra A A'] [IsScalarTower k A A'] [Algebra A' B'] [IsScalarTower k A' B'] [Algebra B B']
    [IsScalarTower k B B'] [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B']
    [Algebra.Smooth k A] [Algebra.Smooth k B] [Algebra.Etale A A'] [Algebra.IsPushout A A' B B']
    {n d : ℕ}
    (_ : CoordinateSystem k A (Fin n)) (_ : CoordinateSystem k B (Fin d)) (M : AlgSheaves D B)
    (N : AlgSheaves D A) (η : M ⟶ (algPullback D A B).obj N), Good B M →
      (algPullback D A B).IsUniversalArrowTo η → IsKeptUniversalAlong D A B A' B' η)
  (hpoly : ∀ (A B B' : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] [CommRing B'] [Algebra k B'] [Algebra A[X] B']
    [IsScalarTower k A[X] B'] [Algebra B B'] [IsScalarTower k B B'] [Algebra A B']
    [IsScalarTower A A[X] B'] [IsScalarTower A B B'] [Algebra.IsPushout A A[X] B B']
    [Algebra.Smooth k A] [Algebra.Smooth k B] {n d : ℕ}
    (_ : CoordinateSystem k A (Fin n)) (_ : CoordinateSystem k B (Fin d)) (M : AlgSheaves D B)
    (N : AlgSheaves D A) (η : M ⟶ (algPullback D A B).obj N), Good B M →
      (algPullback D A B).IsUniversalArrowTo η → IsKeptUniversalAlong D A B A[X] B' η)
  (hcons : ∀ (A : Type u) [CommRing A] [Algebra k A] [Algebra.Smooth k A] {n : ℕ}
    (_ : CoordinateSystem k A (Fin n))
    {ι : Type u} (f : ι → A), Ideal.span (Set.range f) = ⊤ →
      ∀ {N N' : AlgSheaves D A} (φ : N ⟶ N'),
        (∀ i, IsIso ((algPullback D A (Localization.Away (f i))).map φ)) → IsIso φ)
  {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B]
  [IsScalarTower k A B] [Algebra.Smooth k A] [Algebra.Smooth k B] {n d : ℕ}
  (cA : CoordinateSystem k A (Fin n))
  (cB : CoordinateSystem k B (Fin d)) {M : AlgSheaves D B} (hM : Good B M) {N : AlgSheaves D A}
  {η : M ⟶ (algPullback D A B).obj N} (hη : (algPullback D A B).IsUniversalArrowTo η)

/-- Base change of the arrow to an algebra with coordinates keeps it universal, and the changed
algebra is smooth and has coordinates. -/
def KeptWithCoordinates (A' : Type u) [CommRing A'] [Algebra k A'] [Algebra A A']
    [IsScalarTower k A A'] : Prop :=
  ∀ (B' : Type u) [CommRing B'] [Algebra k B'] [Algebra A' B'] [IsScalarTower k A' B']
    [Algebra B B'] [IsScalarTower k B B'] [Algebra A B'] [IsScalarTower A A' B']
    [IsScalarTower A B B'] [Algebra.IsPushout A A' B B'],
      Algebra.Smooth k B' ∧ (∃ d', Nonempty (CoordinateSystem k B' (Fin d'))) ∧
        IsKeptUniversalAlong D A B A' B' η

omit [Algebra.Smooth k A] [Algebra.Smooth k B] in
include hgood hM in
/-- A step that keeps universal arrows carries the property on. -/
theorem keptWithCoordinates_step {A' A'' : Type u} [CommRing A'] [Algebra k A'] [Algebra A A']
    [IsScalarTower k A A'] [CommRing A''] [Algebra k A''] [Algebra A A''] [IsScalarTower k A A'']
    [Algebra A' A''] [IsScalarTower k A' A''] [IsScalarTower A A' A'']
    (h' : KeptWithCoordinates D (B := B) (η := η) A')
    (hstep : ∀ (B' B'' : Type u) [CommRing B'] [Algebra k B'] [Algebra A' B']
      [IsScalarTower k A' B'] [CommRing B''] [Algebra k B''] [Algebra A'' B'']
      [IsScalarTower k A'' B''] [Algebra B' B''] [IsScalarTower k B' B''] [Algebra A' B'']
      [IsScalarTower A' A'' B''] [IsScalarTower A' B' B''] [Algebra.IsPushout A' A'' B' B'']
      [Algebra.Smooth k B'] {d' : ℕ} (_ : CoordinateSystem k B' (Fin d')),
        (Algebra.Smooth k B'' ∧ ∃ d'', Nonempty (CoordinateSystem k B'' (Fin d''))) ∧
          ∀ (M' : AlgSheaves D B') (N' : AlgSheaves D A') (η' : M' ⟶ (algPullback D A' B').obj N'),
            Good B' M' → (algPullback D A' B').IsUniversalArrowTo η' →
              IsKeptUniversalAlong D A' B' A'' B'' η') :
    KeptWithCoordinates D (B := B) (η := η) A'' := by
  intro B'' _ _ _ _ _ _ _ _ _ _
  let : Algebra A' B'' := ((algebraMap A'' B'').comp (algebraMap A' A'')).toAlgebra
  have : IsScalarTower A' A'' B'' := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A A' B'' := IsScalarTower.to₁₂₄ A A' A'' B''
  have : IsScalarTower k A' B'' := IsScalarTower.to₁₂₄ k A' A'' B''
  let _ := Algebra.TensorProduct.rightAlgebra (R := A) (A := A') (B := B)
  let g : A' ⊗[A] B →ₐ[A] B'' := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom A A' B'')
    (IsScalarTower.toAlgHom A B B'') fun x y => Commute.all _ _
  let : Algebra (A' ⊗[A] B) B'' := g.toRingHom.toAlgebra
  have : IsScalarTower A (A' ⊗[A] B) B'' := IsScalarTower.of_algHom g
  have : IsScalarTower A' (A' ⊗[A] B) B'' := IsScalarTower.of_algebraMap_eq fun x => by
    show _ = g (x ⊗ₜ 1)
    simp [g]
  have : IsScalarTower B (A' ⊗[A] B) B'' := IsScalarTower.of_algebraMap_eq fun x => by
    show _ = g (1 ⊗ₜ x)
    simp [g]
  have : IsScalarTower k B (A' ⊗[A] B) := IsScalarTower.of_algebraMap_eq fun r => by
    show (algebraMap k A' r) ⊗ₜ[A] (1 : B) = (1 : A') ⊗ₜ[A] algebraMap k B r
    rw [IsScalarTower.algebraMap_apply k A A', IsScalarTower.algebraMap_apply k A B,
      Algebra.algebraMap_eq_smul_one (A := A'), Algebra.algebraMap_eq_smul_one (A := B),
      TensorProduct.smul_tmul]
  have : IsScalarTower k (A' ⊗[A] B) B'' := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply k A' B'', IsScalarTower.algebraMap_apply k A' (A' ⊗[A] B),
      ← IsScalarTower.algebraMap_apply A' (A' ⊗[A] B) B'']
  have : Algebra.IsPushout A' A'' (A' ⊗[A] B) B'' :=
    (Algebra.IsPushout.comp_iff A A' (R' := B) (S' := A' ⊗[A] B) (T := A'') (T' := B'')).1
      inferInstance
  obtain ⟨hs, ⟨d', ⟨c'⟩⟩, h₁⟩ := h' (A' ⊗[A] B)
  obtain ⟨⟨h₂, h₂'⟩, h₃⟩ := hstep (A' ⊗[A] B) B'' c'
  refine ⟨h₂, h₂', ?_⟩
  exact (Functor.IsUniversalArrowTo.map_horizontal_iff
    (algPullback_square D A B A' (A' ⊗[A] B))
    (algPullback_square D A' (A' ⊗[A] B) A'' B'')
    (algPullback_comp D B (A' ⊗[A] B) B'') (algPullback_comp D A A' A'')
    (algPullback_square D A B A'' B'') η).2 (h₃ _ _ _ (hgood _ _ _ hM) h₁)

include hgood hexists hetale hpoly hcons cA cB hM hη in
/-- **Changes of base along smooth maps keep universal arrows.** -/
theorem isKeptUniversal_of_smooth {A₂ B₂ : Type u} [CommRing A₂] [Algebra k A₂] [CommRing B₂]
    [Algebra k B₂] [Algebra A A₂] [IsScalarTower k A A₂] [Algebra A₂ B₂] [IsScalarTower k A₂ B₂]
    [Algebra B B₂] [IsScalarTower k B B₂] [Algebra A B₂] [IsScalarTower A A₂ B₂]
    [IsScalarTower A B B₂] [Algebra.IsPushout A A₂ B B₂] [Algebra.Smooth A A₂] {n₂ d₂ : ℕ}
    (cA₂ : CoordinateSystem k A₂ (Fin n₂)) (cB₂ : CoordinateSystem k B₂ (Fin d₂)) :
    IsKeptUniversalAlong D A B A₂ B₂ η := by
  have hlocal : ∀ p : PrimeSpectrum A₂, ∃ f ∉ p.asIdeal, ∃ (n' : ℕ)
      (_ : CoordinateSystem k (Localization.Away f) (Fin n')),
        Algebra.Smooth k (Localization.Away f) ∧
          KeptWithCoordinates D (B := B) (η := η) (Localization.Away f) := fun p => by
    refine cA.smooth_induction
      (fun A' _ _ _ _ _ _ => Algebra.Smooth k A' ∧ KeptWithCoordinates D (B := B) (η := η) A')
      ?_ ?_ ?_ A₂ p.asIdeal
    · refine ⟨inferInstance, ?_⟩
      intro B' _ _ i₁ _ _ _ i₂ hT _ _
      obtain rfl : i₂ = i₁ := Algebra.algebra_ext _ _ fun a =>
        @IsScalarTower.algebraMap_apply A A B' _ _ _ _ i₁ i₂ hT a
      have : Algebra.IsPushout A B A B' := Algebra.IsPushout.symm inferInstance
      have : Algebra.Etale B B' := Algebra.Etale.of_equiv (Algebra.IsPushout.equiv A B A B')
      exact ⟨Algebra.Smooth.comp k B B', ⟨d, ⟨cB.ofFormallyEtale B'⟩⟩,
        hetale A B A B' cA cB M N η hM hη⟩
    · intro A' _ _ _ _ n' c' h'
      obtain ⟨hsA', h'⟩ := h'
      have : Algebra.Smooth A' A'[X] :=
        { formallySmooth := inferInstance
          finitePresentation := Algebra.FinitePresentation.polynomial A' A' }
      refine ⟨Algebra.Smooth.comp k A' A'[X], keptWithCoordinates_step D Good hgood hM h'
        fun B' B'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ {d'} cB' => ⟨?_,
          fun M' N' η' hM' hη' => hpoly A' B' B'' c' cB' M' N' η' hM' hη'⟩⟩
      have : Algebra.IsPushout A' B' A'[X] B'' := Algebra.IsPushout.symm inferInstance
      have : Algebra.Smooth B' B'' :=
        Algebra.Smooth.of_equiv (Algebra.IsPushout.equiv A' B' A'[X] B'')
      obtain ⟨c'', -⟩ := cB'.exists_pushout_adjoinVariable (A := A') (B' := B'')
      exact ⟨Algebra.Smooth.comp k B' B'', d' + 1,
        ⟨c''.reindex ((Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv)⟩⟩
    · intro A' A'' _ _ _ _ _ _ _ _ _ _ _ _ n' c' h'
      obtain ⟨hsA', h'⟩ := h'
      refine ⟨Algebra.Smooth.comp k A' A'', keptWithCoordinates_step D Good hgood hM h'
        fun B' B'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ {d'} cB' => ?_⟩
      have : Algebra.IsPushout A' B' A'' B'' := Algebra.IsPushout.symm inferInstance
      have : Algebra.Etale B' B'' :=
        Algebra.Etale.of_equiv (Algebra.IsPushout.equiv A' B' A'' B'')
      exact ⟨⟨Algebra.Smooth.comp k B' B'', d', ⟨cB'.ofFormallyEtale B''⟩⟩,
        fun M' N' η' hM' hη' => hetale A' B' A'' B'' c' cB' M' N' η' hM' hη'⟩
  choose f hf n' c' hP using hlocal
  have hspan : Ideal.span (Set.range f) = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    exact hf ⟨m, hm.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  let (p : PrimeSpectrum A₂) := Algebra.TensorProduct.rightAlgebra
    (R := A₂) (A := Localization.Away (f p)) (B := B₂)
  have : Algebra.Smooth k A₂ := Algebra.Smooth.comp k A A₂
  have : Algebra.Smooth k B₂ := by
    have : Algebra.IsPushout A B A₂ B₂ := Algebra.IsPushout.symm inferInstance
    have : Algebra.Smooth B B₂ := Algebra.Smooth.of_equiv (Algebra.IsPushout.equiv A B A₂ B₂)
    exact Algebra.Smooth.comp k B B₂
  obtain ⟨N₁, η₁, hη₁⟩ := hexists A₂ B₂ cA₂ cB₂ _ (hgood _ _ M hM)
  have hkB : ∀ p, IsScalarTower k B₂ (Localization.Away (f p) ⊗[A₂] B₂) := fun p =>
    IsScalarTower.of_algebraMap_eq fun r => by
      show (algebraMap k (Localization.Away (f p)) r) ⊗ₜ[A₂] (1 : B₂) =
        (1 : Localization.Away (f p)) ⊗ₜ[A₂] algebraMap k B₂ r
      rw [IsScalarTower.algebraMap_apply k A₂ (Localization.Away (f p)),
        IsScalarTower.algebraMap_apply k A₂ B₂,
        Algebra.algebraMap_eq_smul_one (A := Localization.Away (f p)),
        Algebra.algebraMap_eq_smul_one (A := B₂), TensorProduct.smul_tmul]
  let (p : PrimeSpectrum A₂) : Algebra B (Localization.Away (f p) ⊗[A₂] B₂) :=
    ((algebraMap B₂ (Localization.Away (f p) ⊗[A₂] B₂)).comp (algebraMap B B₂)).toAlgebra
  have hBB₂ : ∀ p, IsScalarTower B B₂ (Localization.Away (f p) ⊗[A₂] B₂) := fun p =>
    IsScalarTower.of_algebraMap_eq' rfl
  have : ∀ p, IsScalarTower k B (Localization.Away (f p) ⊗[A₂] B₂) := fun p =>
    IsScalarTower.to₁₂₄ k B B₂ _
  have hAB₂T : ∀ p, IsScalarTower A B₂ (Localization.Away (f p) ⊗[A₂] B₂) := fun p =>
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsScalarTower.algebraMap_apply A A₂ (Localization.Away (f p) ⊗[A₂] B₂),
        IsScalarTower.algebraMap_apply A A₂ B₂,
        ← IsScalarTower.algebraMap_apply A₂ B₂ (Localization.Away (f p) ⊗[A₂] B₂)]
  have hABT : ∀ p, IsScalarTower A B (Localization.Away (f p) ⊗[A₂] B₂) := fun p =>
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsScalarTower.algebraMap_apply B B₂ (Localization.Away (f p) ⊗[A₂] B₂),
        ← IsScalarTower.algebraMap_apply A B B₂, ← IsScalarTower.algebraMap_apply A B₂]
  have : ∀ p, Algebra.IsPushout A (Localization.Away (f p)) B
      (Localization.Away (f p) ⊗[A₂] B₂) := fun p =>
    (Algebra.IsPushout.comp_iff A A₂ (R' := B) (S' := B₂)).2 inferInstance
  exact Functor.IsUniversalArrowTo.map_of_local (algPullback_square D A B A₂ B₂)
    (fun p => algPullback_square D A₂ B₂ (Localization.Away (f p))
      (Localization.Away (f p) ⊗[A₂] B₂)) (hcons A₂ cA₂ f hspan)
    (fun p => algPullback_comp D B B₂ _) (fun p => algPullback_comp D A A₂ _)
    (fun p => algPullback_square D A B _ _) hη₁
    (fun p => hetale A₂ B₂ _ _ cA₂ cB₂ _ _ η₁ (hgood _ _ M hM) hη₁)
    fun p => ((hP p).2 _).2.2

end DerivedGeometry

end
