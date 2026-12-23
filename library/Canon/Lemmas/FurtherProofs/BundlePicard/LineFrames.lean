/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BundlePicard.WordFrame
import Canon.Lemmas.FurtherProofs.BundleProducts.AffineSpaces
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-!
# Frames of line bundles over the bundles glued by words

Every line bundle on the stack of bundles on a curve has frames over the bundles glued by words in
the root elements of the group, and they change by a cocycle of words.  A word with parameters in
`R` is the value of a word over the symmetric algebra of `R` whose letters are linear in the
parameters.  This is an affine space, so a generator over it is given by its value at the origin,
where the word is trivial.

## Main results

* `ClassicalLanglands.BunG.gluedMap_comp`: composites of maps of glued bundles.
* `HopfAlgebra.CellDatum.WordCocycle.exists_isFrame`: frames of line bundles.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct StatementNotions
open AlgebraicGeometry.Scheme.Modules (IsGenerator)
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {g g' g'' : Points k H (R ⊗[k] C.A)}
  {u₀ v₀ : Points k H (R ⊗[k] C.A₀)} {u₁ v₁ : Points k H (R ⊗[k] C.A₁)}

/-- The unit carries a transition to itself. -/
theorem carries_one (h : g = g') : C.Carries 1 1 g g' := by
  rw [Carries, map_one, map_one, mul_one, one_mul, h]

/-- Points that carry transitions can be multiplied. -/
theorem Carries.mul (h : C.Carries u₀ u₁ g g') (h' : C.Carries v₀ v₁ g' g'') :
    C.Carries (u₀ * v₀) (u₁ * v₁) g g'' := by
  rw [Carries, map_mul, map_mul, ← mul_assoc, h, mul_assoc, h', mul_assoc]

/-- Points that carry transitions still do so after a change of parameters. -/
theorem Carries.map (f : R →ₐ[k] R') (h : C.Carries u₀ u₁ g g') :
    C.Carries (paramMap H _ f u₀) (paramMap H _ f u₁) (paramMap H _ f g) (paramMap H _ f g') := by
  have h₀ : (Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp ((C.res₀ R).restrictScalars k) =
      ((C.res₀ R').restrictScalars k).comp (Algebra.TensorProduct.map f (AlgHom.id k C.A₀)) :=
    Algebra.TensorProduct.ext' fun r a => by simp
  have h₁ : (Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp ((C.res₁ R).restrictScalars k) =
      ((C.res₁ R').restrictScalars k).comp (Algebra.TensorProduct.map f (AlgHom.id k C.A₁)) :=
    Algebra.TensorProduct.ext' fun r a => by simp
  rw [Carries, pointsMap_pointsMap_apply, pointsMap_pointsMap_apply, ← h₀, ← h₁,
    ← pointsMap_pointsMap_apply, ← pointsMap_pointsMap_apply, ← map_mul, h, map_mul]

end ClassicalLanglands.Picard.TwoChartCurve

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {R R' R'' : Type u} [CommRing R]
  [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing R''] [Algebra k R'']
  {f : R →ₐ[k] R'} {f' : R' →ₐ[k] R''} {f'' : R →ₐ[k] R''}
  {g : Points k H (R ⊗[k] C.toTwoChartCurve.A)} {g' : Points k H (R' ⊗[k] C.toTwoChartCurve.A)}
  {g'' : Points k H (R'' ⊗[k] C.toTwoChartCurve.A)} {u₀ : Points k H (R' ⊗[k] C.toTwoChartCurve.A₀)}
  {u₁ : Points k H (R' ⊗[k] C.toTwoChartCurve.A₁)}
  {v₀ w₀ : Points k H (R'' ⊗[k] C.toTwoChartCurve.A₀)}
  {v₁ w₁ : Points k H (R'' ⊗[k] C.toTwoChartCurve.A₁)}

variable (f f') in
/-- **Composites of maps of glued bundles.** -/
theorem gluedMap_comp (h : C.toTwoChartCurve.Carries u₀ u₁ (paramMap H C.toTwoChartCurve.A f g) g')
    (h' : C.toTwoChartCurve.Carries v₀ v₁ (paramMap H C.toTwoChartCurve.A f' g') g'') :
    ∃ h'' : C.toTwoChartCurve.Carries (paramMap H _ f' u₀ * v₀) (paramMap H _ f' u₁ * v₁)
        (paramMap H C.toTwoChartCurve.A (f'.comp f) g) g'',
      gluedMap C f' h' ≫ gluedMap C f h = gluedMap C (f'.comp f) h'' := by
  have t := TwoChartTorsor.isTransition_glue (C := C.toTwoChartCurve) g
  have t' := TwoChartTorsor.isTransition_glue (C := C.toTwoChartCurve) g'
  have t'' := TwoChartTorsor.isTransition_glue (C := C.toTwoChartCurve) g''
  obtain ⟨e₀, e₁⟩ := (t.exists_hom t' f u₀ u₁ h).choose_spec
  obtain ⟨e₀', e₁'⟩ := (t'.exists_hom t'' f' v₀ v₁ h').choose_spec
  let φ := (t'.exists_hom t'' f' v₀ v₁ h').choose.comp (t.exists_hom t' f u₀ u₁ h).choose
  have c₀ : φ.hom₀.mapTrivialisation (TwoChartTorsor.trivialisation₀ g) = AffineTorsor.translateLeft
      (paramMap H _ f' u₀ * v₀) (TwoChartTorsor.trivialisation₀ g'') := by
    rw [← AffineTorsor.translateLeft_translateLeft, ← e₀',
      ← AffineTorsor.Hom.mapTrivialisation_translateLeft, ← e₀]
    rfl
  have c₁ : φ.hom₁.mapTrivialisation (TwoChartTorsor.trivialisation₁ g) = AffineTorsor.translateLeft
      (paramMap H _ f' u₁ * v₁) (TwoChartTorsor.trivialisation₁ g'') := by
    rw [← AffineTorsor.translateLeft_translateLeft, ← e₁',
      ← AffineTorsor.Hom.mapTrivialisation_translateLeft, ← e₁]
    rfl
  obtain ⟨w₀, w₁, d₀, d₁, h''⟩ := t.exists_points t'' φ
  obtain rfl := (AffineTorsor.existsUnique_translateLeft_eq _ _).unique d₀.symm c₀.symm
  obtain rfl := (AffineTorsor.existsUnique_translateLeft_eq _ _).unique d₁.symm c₁.symm
  obtain ⟨b₀, b₁⟩ := (t.exists_hom t'' (f'.comp f) _ _ h'').choose_spec
  exact ⟨h'', (Model.map_comp _ _ _ _ _).symm.trans (congrArg (Model.map _ _)
    (TwoChartTorsor.Hom.ext_of_trivialisation (c₀.trans b₀.symm) (c₁.trans b₁.symm)))⟩

/-- The unit and the identity of the parameters give the identity. -/
theorem gluedMap_id
    (h : C.toTwoChartCurve.Carries 1 1 (paramMap H C.toTwoChartCurve.A (AlgHom.id k R) g) g) :
    gluedMap C (AlgHom.id k R) h = 𝟙 _ := by
  obtain ⟨h', e⟩ := gluedMap_comp _ _ h h
  have hb : Bun.toBase.map (gluedMap C (AlgHom.id k R) h) = 𝟙 _ :=
    Over.OverMorphism.ext (Spec.map_id _)
  have : IsIso (Bun.toBase.map (gluedMap C (AlgHom.id k R) h)) := by
    rw [hb]
    infer_instance
  have := Functor.IsFiberedInGroupoids.isIso_of_isIso_map (p := Bun.toBase)
    (gluedMap C (AlgHom.id k R) h)
  refine (cancel_epi (gluedMap C (AlgHom.id k R) h)).1 (e.trans ?_)
  rw [Category.comp_id]
  congr 1
  all_goals simp

variable {M : StackModule (Bun.toBase (C := X) (G := (Spec (.of H)).asOver (Spec (.of k))))}
  {x y : Γ(M.obj (gluedBundle C g), ⊤)}

/-- Inverse images of sections along composites of maps of glued bundles. -/
theorem restrictSection_gluedMap (hM : M.IsLineBundle) (hf : f'.comp f = f'')
    (h₀ : paramMap H _ f' u₀ * v₀ = w₀) (h₁ : paramMap H _ f' u₁ * v₁ = w₁)
    (h : C.toTwoChartCurve.Carries u₀ u₁ (paramMap H C.toTwoChartCurve.A f g) g')
    (h' : C.toTwoChartCurve.Carries v₀ v₁ (paramMap H C.toTwoChartCurve.A f' g') g'')
    (h'' : C.toTwoChartCurve.Carries w₀ w₁ (paramMap H C.toTwoChartCurve.A f'' g) g'')
    (x : Γ(M.obj (gluedBundle C g), ⊤)) :
    restrictSection M (gluedMap C f' h') (restrictSection M (gluedMap C f h) x) =
      restrictSection M (gluedMap C f'' h'') x := by
  subst hf h₀ h₁
  rw [← restrictSection_comp _ hM, (gluedMap_comp f f' h h').choose_spec]

/-- The multiple of a section over a glued bundle by a parameter. -/
def paramSmul (r : R) (x : Γ(M.obj (gluedBundle C g), ⊤)) : Γ(M.obj (gluedBundle C g), ⊤) :=
  (show Γ((Bun.toBase.obj (gluedBundle C g)).left, ⊤) from (gluedModel C g).function r) • x

/-- The multiple by one. -/
theorem one_paramSmul : paramSmul 1 x = x :=
  (congrArg (· • x) (map_one _)).trans (one_smul _ x)

/-- The multiple by a product. -/
theorem mul_paramSmul (r s : R) : paramSmul (r * s) x = paramSmul r (paramSmul s x) :=
  (congrArg (· • x) (map_mul _ r s)).trans (mul_smul _ _ x)

/-- Inverse images of multiples. -/
theorem restrictSection_paramSmul
    (h : C.toTwoChartCurve.Carries u₀ u₁ (paramMap H C.toTwoChartCurve.A f g) g') (r : R) :
    restrictSection M (gluedMap C f h) (paramSmul r x) =
      paramSmul (f r) (restrictSection M (gluedMap C f h) x) := by
  refine (restrictSection_smul _ _ _).trans (congrArg (· • _) ?_)
  exact (gluedModel C g).appTop_function (gluedModel C g') ((TwoChartTorsor.isTransition_glue
    g).exists_hom (TwoChartTorsor.isTransition_glue g') f u₀ u₁ h).choose r

/-- Comparisons of sections by multiples compose. -/
theorem restrictSection_eq_paramSmul (hM : M.IsLineBundle) (hf : f'.comp f = f'')
    (h₀ : paramMap H _ f' u₀ * v₀ = w₀) (h₁ : paramMap H _ f' u₁ * v₁ = w₁)
    {h : C.toTwoChartCurve.Carries u₀ u₁ (paramMap H C.toTwoChartCurve.A f g) g'}
    {h' : C.toTwoChartCurve.Carries v₀ v₁ (paramMap H C.toTwoChartCurve.A f' g') g''}
    (h'' : C.toTwoChartCurve.Carries w₀ w₁ (paramMap H C.toTwoChartCurve.A f'' g) g'')
    {y : Γ(M.obj (gluedBundle C g'), ⊤)} {z : Γ(M.obj (gluedBundle C g''), ⊤)} {a : R'} {b : R''}
    (hx : restrictSection M (gluedMap C f h) x = paramSmul a y)
    (hy : restrictSection M (gluedMap C f' h') y = paramSmul b z) :
    restrictSection M (gluedMap C f'' h'') x = paramSmul (f' a * b) z := by
  rw [← restrictSection_gluedMap hM hf h₀ h₁ h h' h'', hx, restrictSection_paramSmul, hy,
    mul_paramSmul]

/-- The multiples of a generator by different parameters are different. -/
theorem paramSmul_injective (hx : IsGenerator _ x) : Function.Injective (paramSmul · x) := by
  let i : R ≃+* Γ((gluedBundle C g).base.left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
  refine fun a b h => i.injective ((hx ⊤ le_rfl).1 ?_)
  dsimp only
  rw [Scheme.Modules.res_self]
  exact h

/-- Two generators differ by an invertible parameter. -/
theorem exists_paramSmul_eq (hx : IsGenerator _ x) (hy : IsGenerator _ y) :
    ∃ a : Rˣ, paramSmul a.1 x = y := by
  let i : R ≃+* Γ((gluedBundle C g).base.left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
  obtain ⟨u, hu, h⟩ := hx.exists_isUnit_smul hy
  obtain ⟨a, rfl⟩ := i.surjective u
  exact ⟨((MulEquiv.isUnit_map i).1 hu).unit, h⟩

/-- The unit that compares two generators along a map of glued bundles, if there is one. -/
theorem exists_restrictSection_eq_paramSmul (hM : M.IsLineBundle)
    {z : Γ(M.obj (gluedBundle C g'), ⊤)} (hx : IsGenerator _ x) (hz : IsGenerator _ z)
    (f : R →ₐ[k] R') (u₀ : Points k H (R' ⊗[k] C.toTwoChartCurve.A₀))
    (u₁ : Points k H (R' ⊗[k] C.toTwoChartCurve.A₁)) :
    ∃ a : R'ˣ, ∀ h : C.toTwoChartCurve.Carries u₀ u₁ (paramMap H _ f g) g',
      restrictSection M (gluedMap C f h) x = paramSmul a.1 z := by
  by_cases h : C.toTwoChartCurve.Carries u₀ u₁ (paramMap H _ f g) g'
  · exact (exists_paramSmul_eq hz (isGenerator_restrictSection hM (gluedMap C f h) hx)).imp
      fun a ha _ => ha.symm
  · exact ⟨1, fun h' => (h h').elim⟩

end ClassicalLanglands.BunG

namespace HopfAlgebra.CellDatum

section Linear

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  (D : CellDatum ℂ H ι X Y) {A R R' : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R]
  [CommRing R'] [Algebra ℂ R']

/-- A word whose letters vanish has the product one. -/
theorem word_eq_one {w : List (ι × R)} (h : ∀ p ∈ w, p.2 = 0) : D.word w = 1 :=
  List.prod_eq_one fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    exact (congrArg (D.x p.1) (h p hp)).trans (D.isRootHom p.1).rootPoint_zero

/-- The word over the symmetric algebra of the parameters whose letters are linear in them. -/
def linearWord (w : List (ι × R ⊗[ℂ] A)) : List (ι × SymmetricAlgebra ℂ R ⊗[ℂ] A) :=
  w.map (Prod.map id ((SymmetricAlgebra.ι ℂ R).rTensor A))

/-- The values of the linear word. -/
theorem paramMap_lift_linearWord (φ : R →ₗ[ℂ] R') (w : List (ι × R ⊗[ℂ] A)) :
    paramMap H A (SymmetricAlgebra.lift φ) (D.word (linearWord w)) =
      D.word (w.map (Prod.map id (φ.rTensor A))) := by
  rw [paramMap, map_word, linearWord, List.map_map]
  refine congrArg D.word (List.map_congr_left fun p _ => Prod.ext rfl ?_)
  refine (DFunLike.congr_fun (LinearMap.rTensor_comp A
    (SymmetricAlgebra.lift φ).toLinearMap (SymmetricAlgebra.ι ℂ R)) p.2).symm.trans ?_
  exact congrArg (fun g => LinearMap.rTensor A g p.2) (SymmetricAlgebra.lift_comp_ι φ)

/-- The linear word has the given word as its value. -/
theorem paramMap_linearWord (w : List (ι × R ⊗[ℂ] A)) :
    paramMap H A (SymmetricAlgebra.lift LinearMap.id) (D.word (linearWord w)) = D.word w := by
  rw [paramMap_lift_linearWord, LinearMap.rTensor_id]
  exact congrArg D.word (List.map_id _)

/-- The linear word is trivial at the origin. -/
theorem paramMap_zero_linearWord (w : List (ι × R ⊗[ℂ] A)) :
    paramMap H A SymmetricAlgebra.algebraMapInv (D.word (linearWord w)) = 1 := by
  rw [SymmetricAlgebra.algebraMapInv, paramMap_lift_linearWord, LinearMap.rTensor_zero]
  refine D.word_eq_one fun p hp => ?_
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
  rfl

/-- Linear words agree with changes of the parameters. -/
theorem paramMap_map_linearWord (f : R →ₐ[ℂ] R') (w : List (ι × R ⊗[ℂ] A)) :
    paramMap H A (SymmetricAlgebra.lift (SymmetricAlgebra.ι ℂ R' ∘ₗ f.toLinearMap))
      (D.word (linearWord w)) = D.word (linearWord (mapWord A f w)) := by
  rw [paramMap_lift_linearWord, linearWord, mapWord, List.map_map]
  refine congrArg D.word (List.map_congr_left fun p _ => Prod.ext rfl ?_)
  exact DFunLike.congr_fun (LinearMap.rTensor_comp A (SymmetricAlgebra.ι ℂ R') f.toLinearMap) p.2

end Linear

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum ℂ H ι X Y}
  {Z : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve Z.hom] {C : TwoChartCover Z.hom}
  {M : StackModule (Bun.toBase (C := Z) (G := (Spec (.of H)).asOver (Spec (.of ℂ))))}

open ClassicalLanglands.Picard.TwoChartCurve (carries_one)

/-- A generator over the linear family of a word is given by its value at the origin. -/
theorem existsUnique_linear_generator (hM : M.IsLineBundle)
    {ε : Γ(M.obj (gluedBundle C (1 : Points ℂ H (ℂ ⊗[ℂ] C.toTwoChartCurve.A))), ⊤)}
    (hε : IsGenerator _ ε) {R : Type} [CommRing R] [Algebra ℂ R]
    (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)) :
    ∃! s : Γ(M.obj (gluedBundle C (D.word (linearWord w))), ⊤), IsGenerator _ s ∧
      restrictSection M (gluedMap C SymmetricAlgebra.algebraMapInv
        (carries_one (D.paramMap_zero_linearWord w))) s = ε := by
  refine StackModule.existsUnique_isGenerator hM _ ?_
    (σ := Module.Basis.ofVectorSpaceIndex ℂ R) ?_ hε
  · have h : (Bun.toBase.obj (gluedBundle C
        (1 : Points ℂ H (ℂ ⊗[ℂ] C.toTwoChartCurve.A)))).hom = 𝟙 _ := asOver_self_hom ℂ
    rw [h]
    exact inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of ℂ))))
  · let e : CommAlgCat.of ℂ (SymmetricAlgebra ℂ R) ≅
        CommAlgCat.of ℂ (MvPolynomial (Module.Basis.ofVectorSpaceIndex ℂ R) ℂ) :=
      CommAlgCat.isoMk (SymmetricAlgebra.equivMvPolynomial (Module.Basis.ofVectorSpace ℂ R))
    exact ⟨(algSpec (CommRingCat.of ℂ)).mapIso e.symm.op⟩

variable (M) in
/-- Generators over the bundles glued by words that agree with changes of parameters and, over the
trivial words, with each other. -/
structure IsWordGenerator
    (e : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)),
      Γ(M.obj (gluedBundle C (D.word w)), ⊤)) : Prop where
  isGenerator {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)) :
    IsGenerator _ (e w)
  restrict_map {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R']
    (f : R →ₐ[ℂ] R') (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)) (h : C.toTwoChartCurve.Carries 1 1
      (paramMap H _ f (D.word w)) (D.word (mapWord _ f w))) :
    restrictSection M (gluedMap C f h) (e w) = e (mapWord _ f w)
  restrict_zero {R : Type} [CommRing R] [Algebra ℂ R]
    {w w' : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)} (hw : ∀ p ∈ w, p.2 = 0) (hw' : ∀ p ∈ w', p.2 = 0)
    (h : C.toTwoChartCurve.Carries 1 1 (paramMap H _ (AlgHom.id ℂ R) (D.word w)) (D.word w')) :
    restrictSection M (gluedMap C (AlgHom.id ℂ R) h) (e w) = e w'

/-- **Line bundles have generators** over the bundles glued by words. -/
theorem exists_isWordGenerator (hM : M.IsLineBundle) :
    ∃ e : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)),
      Γ(M.obj (gluedBundle C (D.word w)), ⊤), IsWordGenerator M e := by
  obtain ⟨ε, hε⟩ : ∃ ε : Γ(M.obj (gluedBundle C
      (1 : Points ℂ H (ℂ ⊗[ℂ] C.toTwoChartCurve.A))), ⊤), IsGenerator _ ε := by
    let i : CommAlgCat.of ℂ (MvPolynomial Empty ℂ) ≅ CommAlgCat.of ℂ ℂ :=
      CommAlgCat.isoMk (MvPolynomial.isEmptyAlgEquiv ℂ Empty)
    exact exists_isGenerator_of_affineSpace ((algSpec (CommRingCat.of ℂ)).mapIso i.op)
      (isInvertible_of_rank_one (hM.isLocallyFree _))
  let s {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)) :=
    (existsUnique_linear_generator (D := D) hM hε w).choose
  have hs {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)) :=
    (existsUnique_linear_generator (D := D) hM hε w).choose_spec
  let e {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)) :
      Γ(M.obj (gluedBundle C (D.word w)), ⊤) :=
    restrictSection M (gluedMap C (SymmetricAlgebra.lift LinearMap.id)
      (carries_one (D.paramMap_linearWord w))) (s w)
  -- a word whose letters vanish comes from the origin
  have h₀ {R : Type} [CommRing R] [Algebra ℂ R] {w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)}
      (hw : ∀ p ∈ w, p.2 = 0) : e w = restrictSection M (gluedMap C (Algebra.ofId ℂ R)
        (carries_one ((map_one _).trans (D.word_eq_one hw).symm))) ε := by
    have hw' : D.word (linearWord w) = 1 := D.word_eq_one fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact (congrArg _ (hw q hq)).trans (map_zero _)
    have key : restrictSection M (gluedMap C (Algebra.ofId ℂ (SymmetricAlgebra ℂ R))
        (carries_one ((map_one _).trans hw'.symm))) ε = s w := by
      refine (hs w).2 _ ⟨isGenerator_restrictSection hM _ hε, ?_⟩
      refine (restrictSection_gluedMap hM (Subsingleton.elim _ (AlgHom.id ℂ ℂ)) (by simp)
        (by simp) _ _ (carries_one (paramMap_id _)) ε).trans ?_
      rw [gluedMap_id, restrictSection_id hM]
    refine (congrArg (restrictSection M _) key).symm.trans ?_
    exact restrictSection_gluedMap hM (Subsingleton.elim _ _) (by simp) (by simp) _ _ _ ε
  refine ⟨e, fun w => isGenerator_restrictSection hM _ (hs w).1.1, fun {R R'} _ _ _ _ f w h => ?_,
    fun {R} _ _ {w w'} hw hw' h => ?_⟩
  · have key : restrictSection M (gluedMap C _ (carries_one (D.paramMap_map_linearWord f w)))
        (s w) = s (mapWord _ f w) := by
      refine (hs _).2 _ ⟨isGenerator_restrictSection hM _ (hs w).1.1, ?_⟩
      refine (restrictSection_gluedMap hM ?_ (by simp) (by simp) _ _ (carries_one
        (D.paramMap_zero_linearWord w)) _).trans (hs w).1.2
      ext r
      simp [SymmetricAlgebra.algebraMapInv]
    refine (restrictSection_gluedMap hM rfl (by simp) (by simp) _ _ (carries_one ?_) _).trans
      ((restrictSection_gluedMap hM ?_ (by simp) (by simp) _ _ _ _).symm.trans
        (congrArg (restrictSection M _) key))
    · rw [← paramMap_paramMap, D.paramMap_linearWord, paramMap, map_word]
    · ext r
      simp
  · refine (congrArg (restrictSection M (gluedMap C _ h)) (h₀ hw)).trans (Eq.trans ?_ (h₀ hw').symm)
    exact restrictSection_gluedMap hM (Subsingleton.elim _ _) (by simp) (by simp) _ _ _ ε

/-- The comparison of these generators is a cocycle of words. -/
theorem IsWordGenerator.exists_wordCocycle (hM : M.IsLineBundle)
    {e : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)),
      Γ(M.obj (gluedBundle C (D.word w)), ⊤)} (he : IsWordGenerator M e) :
    ∃ τ : D.WordCocycle C.toTwoChartCurve, ∀ {R : Type} [CommRing R] [Algebra ℂ R]
      {w w' : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)}
      {u₀ : Points ℂ H (R ⊗[ℂ] C.toTwoChartCurve.A₀)}
      {u₁ : Points ℂ H (R ⊗[ℂ] C.toTwoChartCurve.A₁)}
      (h : C.toTwoChartCurve.Carries u₀ u₁ (paramMap H _ (AlgHom.id ℂ R) (D.word w)) (D.word w')),
      restrictSection M (gluedMap C (AlgHom.id ℂ R) h) (e w) =
        paramSmul (τ.unit w w' u₀ u₁).1 (e w') := by
  have hid {R : Type} [CommRing R] [Algebra ℂ R] {w w' : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)}
      {u₀ : Points ℂ H (R ⊗[ℂ] C.toTwoChartCurve.A₀)}
      {u₁ : Points ℂ H (R ⊗[ℂ] C.toTwoChartCurve.A₁)}
      (h : C.toTwoChartCurve.Carries u₀ u₁ (D.word w) (D.word w')) :
      C.toTwoChartCurve.Carries u₀ u₁ (paramMap H _ (AlgHom.id ℂ R) (D.word w)) (D.word w') := by
    rwa [paramMap_id]
  let u {R : Type} [CommRing R] [Algebra ℂ R] (w w' : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A))
      (u₀ : Points ℂ H (R ⊗[ℂ] C.toTwoChartCurve.A₀))
      (u₁ : Points ℂ H (R ⊗[ℂ] C.toTwoChartCurve.A₁)) : Rˣ :=
    (exists_restrictSection_eq_paramSmul hM (he.isGenerator w) (he.isGenerator w')
      (AlgHom.id ℂ R) u₀ u₁).choose
  have hu {R : Type} [CommRing R] [Algebra ℂ R] (w w' : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A))
      (u₀ : Points ℂ H (R ⊗[ℂ] C.toTwoChartCurve.A₀))
      (u₁ : Points ℂ H (R ⊗[ℂ] C.toTwoChartCurve.A₁))
      (h : C.toTwoChartCurve.Carries u₀ u₁ (paramMap H _ (AlgHom.id ℂ R) (D.word w)) (D.word w')) :
      restrictSection M (gluedMap C (AlgHom.id ℂ R) h) (e w) = paramSmul (u w w' u₀ u₁).1 (e w') :=
    (exists_restrictSection_eq_paramSmul hM (he.isGenerator w) (he.isGenerator w')
      (AlgHom.id ℂ R) u₀ u₁).choose_spec h
  refine ⟨{ unit := u, map_unit := ?_, unit_mul_unit := ?_, unit_zero := ?_ },
    fun {R} _ _ {w w' u₀ u₁} h => hu w w' u₀ u₁ h⟩
  · intro R R' _ _ _ _ f w w' u₀ u₁ h
    have hw (v : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)) :
      paramMap H _ f (D.word v) = D.word (mapWord _ f v) := D.map_word _ v
    have h₃ := h.map f
    rw [hw w'] at h₃
    have h' := h₃
    rw [hw w] at h'
    have h₁ := restrictSection_eq_paramSmul hM (f.comp_id) (mul_one _) (mul_one _) h₃
      (hu w w' u₀ u₁ (hid h))
      ((he.restrict_map f w' (carries_one (hw w'))).trans one_paramSmul.symm)
    have h₂ := restrictSection_eq_paramSmul hM (f.id_comp) (by simp) (by simp) h₃
      ((he.restrict_map f w (carries_one (hw w))).trans one_paramSmul.symm) (hu _ _ _ _ (hid h'))
    exact Units.ext ((mul_one _).symm.trans ((paramSmul_injective (he.isGenerator _)
      (h₁.symm.trans h₂)).trans (one_mul _)))
  · intro R _ _ w w' w'' u₀ v₀ u₁ v₁ h h'
    refine Units.ext (paramSmul_injective (he.isGenerator w'') ?_)
    exact (restrictSection_eq_paramSmul hM (AlgHom.comp_id _) (by rw [paramMap_id])
      (by rw [paramMap_id]) (hid (h.mul h')) (hu w w' u₀ u₁ (hid h))
        (hu w' w'' v₀ v₁ (hid h'))).symm.trans (hu _ _ _ _ _)
  · intro R _ _ w w' h h'
    have h₁ := hid (carries_one ((D.word_eq_one h).trans (D.word_eq_one h').symm))
    exact Units.ext (paramSmul_injective (he.isGenerator _) ((hu w w' 1 1 h₁).symm.trans
      ((he.restrict_zero h h' h₁).trans one_paramSmul.symm)))

/-- **Frames of line bundles**: every line bundle has generators over the bundles glued by words,
which change by a cocycle of words. -/
theorem WordCocycle.exists_isFrame (hM : M.IsLineBundle) :
    ∃ (τ : D.WordCocycle C.toTwoChartCurve)
      (e : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)),
        Γ(M.obj (gluedBundle C (D.word w)), ⊤)), τ.IsFrame M e := by
  obtain ⟨e, he⟩ := exists_isWordGenerator (D := D) (C := C) hM
  obtain ⟨τ, hτ⟩ := he.exists_wordCocycle hM
  refine ⟨τ, e, he.isGenerator, fun {R R'} _ _ _ _ f {w w' u₀ u₁} h => ?_⟩
  have h₁ : paramMap H _ f (D.word w) = D.word (mapWord _ f w) := D.map_word _ w
  have h₂ : C.toTwoChartCurve.Carries u₀ u₁ (paramMap H _ (AlgHom.id ℂ R') (D.word (mapWord _ f w)))
    (D.word w') := by rwa [paramMap_id, ← h₁]
  refine Eq.trans ?_ (hτ h₂)
  rw [← he.restrict_map f w (carries_one h₁)]
  exact (restrictSection_gluedMap hM f.id_comp (by simp) (by simp) _ _ _ _).symm

end HopfAlgebra.CellDatum
