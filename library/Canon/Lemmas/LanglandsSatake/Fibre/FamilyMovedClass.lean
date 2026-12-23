/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyMovedInjective
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyMovedModule

/-!
# The family of classes of the lowest part of a family

Let `π : T' ⟶ T` be a family over a curve, `b : L ⟶ K` a map on `T'`, as the lowest part of a
direct image of `K'` from `X`, and let the direct image of `L` to `T` be a module `N`.  When `b` is
a monomorphism on one fibre and `N` has constant direct image, the adjunct of `b` is a family of
classes by codimension from `f^* N` into `K'` along which the classes of the functions of `T` move
injectively.  Here `K` is often the direct image of `K'` along a map `q : X ⟶ T'` over `π`.

## Main results

* `LanglandsSatake.exists_codimensionClasses_of_fibre_mono`
* `LanglandsSatake.exists_codimensionClasses_of_composite`: for a direct image to `T'`.
* `LanglandsSatake.mono_pull_map_shift`: monomorphisms of a fibre after a shift.
-/

universe u t

open CategoryTheory Limits Pretriangulated AlgebraicGeometry DerivedGeometry TopologicalSpace
  DerivedCategory ClassicalLanglands ClassicalLanglands.ProperComparison
  CategoryTheory.Abelian

noncomputable section

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasFiniteBiproducts.of_hasFiniteProducts

/-- A shift of a map whose restriction is a monomorphism restricts to a monomorphism. -/
theorem mono_pull_map_shift {k : Type u} [Field k] {H : SmoothVariety k → Type*}
    [∀ X, Category (H X)] [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)]
    [∀ X, Preadditive (H X)] [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive]
    [∀ X, Pretriangulated (H X)] (O : ProperComparison.Operations H) {T₀ T : SmoothVariety k}
    (i : T₀ ⟶ T) {A B : H T} (b : A ⟶ B) [Mono ((O.pull i).map b)] (n : ℤ) :
    Mono ((O.pull i).map (b⟦n⟧' )) := by
  have h : (O.pull i).map (b⟦n⟧' ) = ((O.pull i).commShiftIso n).hom.app A ≫
      ((O.pull i).map b)⟦n⟧' ≫ ((O.pull i).commShiftIso n).inv.app B := by
    rw [Functor.commShiftIso_inv_naturality, Iso.hom_inv_id_app_assoc]
  rw [h]
  infer_instance

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{u + 1} k} (I : HolonomicInputs P) {X T S T₀ : SmoothVariety k}
  [Smooth X.obj.hom] [Smooth T.obj.hom] [CompactSpace X.obj.left] (f : X ⟶ T) [Smooth f.hom.left]
  [PreservesFiniteLimits (modulePullback f.hom)] [PreservesFiniteColimits (modulePullback f.hom)]
  [SmoothOfRelativeDimension 1 S.obj.hom] [(I.operations.pull (toPoint S)).Full]
  [(I.operations.pull (toPoint S)).Faithful] (base : T ⟶ S) (i : T₀ ⟶ T) (f₀ : T₀ ⟶ point)
  (p : point ⟶ S)
  (hp : IsPullback (toSchemeHom i) (toSchemeHom f₀) (toSchemeHom base) (toSchemeHom p))
  {ι : Type t} [Finite ι] {V : ι → SmoothVariety k} (j : ∀ n, V n ⟶ T)
  [∀ n, IsOpenImmersion (toSchemeHom (j n))]
  (hdisj : Pairwise fun n n' =>
    (toSchemeHom (j n)).opensRange ⊓ (toSchemeHom (j n')).opensRange = ⊥)
  (hcov : ⨆ n, (toSchemeHom (j n)).opensRange = ⊤) (e : ι → ℕ)
  [∀ n, SmoothOfRelativeDimension (e n) (j n ≫ base).hom.left]
  {T' T₀' : SmoothVariety k} (π : T' ⟶ T) (i' : T₀' ⟶ T') (g₀ : T₀' ⟶ T₀)
  (hsq : IsPullback (toSchemeHom i') (toSchemeHom g₀) (toSchemeHom π) (toSchemeHom i))
  {L K : Hol.{u + 1} T'} (b : L ⟶ K) [Mono ((I.operations.pull i').map b)]
  (hL : constantObjects I.operations S
    ((I.operations.push base).obj ((I.operations.push π).obj L)))
  {N : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
  (eN : (holonomicComplexes T.obj).ι.obj ((I.operations.push π).obj L) ≅
    (singleFunctor _ 0).obj N)
  {K' : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (δ : ℕ)
  (eK : (holonomicComplexes T.obj).ι.obj ((I.operations.push π).obj K) ≅
    ((directImage f.hom).obj ((singleFunctor _ 0).obj K'))⟦-(δ : ℤ)⟧)

include hp hdisj hcov e hsq b hL eN eK in
/-- **The family of the lowest part moves the classes of the functions injectively.** -/
theorem exists_codimensionClasses_of_fibre_mono :
    ∃ Ψ ∈ codimensionClasses f.hom δ N K', ∀ O : SheafOfModules.{u} (differentialOperatorSheaf
      T.obj), (O ≅ structureModule T.obj) → Function.Injective fun x : ∀ m, Ext O N m =>
        gradedComp (gradedMap (modulePullback f.hom) x) Ψ := by
  let a := eN.inv ≫ (holonomicComplexes T.obj).ι.map ((I.operations.push π).map b) ≫ eK.hom
  obtain ⟨Ψ, hΨ, hinj⟩ := exists_codimensionClasses_injective f.hom δ a
  refine ⟨Ψ, hΨ, fun O u => hinj O fun m y y' hy => ?_⟩
  let c := (shiftFunctor (DerivedCategory _) (-(m : ℤ))).mapIso ((singleFunctor _ 0).mapIso u)
  refine (cancel_epi c.inv).1 (injective_comp_single_of_fibre_mono I base i f₀ p hp j hdisj hcov e π
    i' g₀ hsq b hL eN eK (-(m : ℤ)) ?_)
  simpa only [Category.assoc] using congrArg (c.inv ≫ ·) hy

include hp hdisj hcov e hsq b hL eN in
/-- **The same for the direct image along a composite** `f = q ≫ π`. -/
theorem exists_codimensionClasses_of_composite (q : X ⟶ T') (hq : q ≫ π = f)
    (hK' : IsHolonomicDModule K')
    (eq : K ≅ ((P.holPush q).obj ⟨(singleFunctor _ 0).obj K', holonomicComplexes_single _ hK'⟩)⟦-(δ :
      ℤ)⟧) :
    ∃ Ψ ∈ codimensionClasses f.hom δ N K', ∀ O : SheafOfModules.{u} (differentialOperatorSheaf
      T.obj), (O ≅ structureModule T.obj) → Function.Injective fun x : ∀ m, Ext O N m =>
        gradedComp (gradedMap (modulePullback f.hom) x) Ψ := by
  let M : Hol.{u + 1} X := ⟨(singleFunctor _ 0).obj K', holonomicComplexes_single _ hK'⟩
  let J := (holonomicComplexes T.obj).ι
  let e₀ : (I.operations.push π).obj K ≅ ((P.holPush f).obj M)⟦-(δ : ℤ)⟧ :=
    (I.operations.push π).mapIso eq ≪≫
      ((I.operations.push π).commShiftIso (-(δ : ℤ))).app _ ≪≫
        (shiftFunctor _ (-(δ : ℤ))).mapIso
          ((I.operations.pushComp q π).some.app M ≪≫
            (eqToIso (congrArg I.operations.push hq)).app M)
  exact exists_codimensionClasses_of_fibre_mono I f base i f₀ p hp j hdisj hcov e π i' g₀ hsq b hL
    eN δ (J.mapIso e₀ ≪≫ (J.commShiftIso (-(δ : ℤ))).app _)

end LanglandsSatake

end
