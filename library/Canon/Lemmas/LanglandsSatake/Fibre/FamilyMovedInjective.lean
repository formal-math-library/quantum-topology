/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.CutInstance
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyInjective

/-!
# Classes of the functions are moved injectively when one fibre is

The space `T` of a family over a curve need not have one dimension, so its functions are only part
by part inverse images of constant objects.  A map between objects on `T` which is injective on
the classes of one fibre, its source having constant direct image, is injective on the maps out of
every shift of the functions.  In particular the lowest part of a family moves these classes
injectively when it is a monomorphism on one fibre.

## Main results

* `LanglandsSatake.injective_comp_of_parts`: injectivity, part by part.
* `LanglandsSatake.injective_comp_structureModule_of_fibre`: for the functions, from one fibre.
* `LanglandsSatake.injective_comp_single_of_fibre_mono`: for the lowest part of a family.
-/

universe w u v v' t

open CategoryTheory Limits Pretriangulated AlgebraicGeometry DerivedGeometry TopologicalSpace
  DerivedCategory ClassicalLanglands ClassicalLanglands.ProperComparison

noncomputable section

namespace LanglandsSatake

section Operations

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{v'} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  {T : SmoothVariety k} {ι : Type t} {P : ι → SmoothVariety k} (j : ∀ n, P n ⟶ T)
  (hsplit : ∀ A K : H T, Function.Bijective fun (x : A ⟶ K) n => (O.pull (j n)).map x)

include hsplit in
/-- Following by a map is injective out of an object which is, on each part, one out of which it
is injective. -/
theorem injective_comp_of_parts {A M N : H T} (a : M ⟶ N) (B : ι → H T)
    (e : ∀ n, (O.pull (j n)).obj A ≅ (O.pull (j n)).obj (B n))
    (h : ∀ n, Function.Injective fun y : B n ⟶ M => y ≫ a) :
    Function.Injective fun y : A ⟶ M => y ≫ a := fun y y' hy => (hsplit A M).1 <| funext fun n => by
  classical
  let x := fun y : A ⟶ M =>
    Pi.single (M := fun i => (O.pull (j i)).obj (B n) ⟶ (O.pull (j i)).obj M) n
      ((e n).inv ≫ (O.pull (j n)).map y)
  have hx : ∀ y, ∃ z : B n ⟶ M, (fun i => (O.pull (j i)).map z) = x y := fun y =>
    (hsplit (B n) M).2 (x y)
  obtain ⟨z, hz⟩ := hx y
  obtain ⟨z', hz'⟩ := hx y'
  have hy' : (O.pull (j n)).map y ≫ (O.pull (j n)).map a =
      (O.pull (j n)).map y' ≫ (O.pull (j n)).map a := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ hy
  have hzz : z = z' := h n ((hsplit (B n) N).1 (funext fun i => by
    simp only [Functor.map_comp, congrFun hz i, congrFun hz' i, x]
    rcases eq_or_ne i n with rfl | hi
    · simp [hy']
    · simp [Pi.single_eq_of_ne hi]))
  have hn := (congrFun hz n).symm.trans ((congrArg _ hzz).trans (congrFun hz' n))
  simpa [x] using hn

end Operations

/-- Injectivity of following by a map passes along a fully faithful functor and isomorphisms. -/
theorem injective_comp_map {C D : Type*} [Category C] [Category D] (J : C ⥤ D) [J.Full]
    [J.Faithful] {A M N : C} (a : M ⟶ N) (h : Function.Injective fun y : A ⟶ M => y ≫ a)
    {A' M' N' : D} (eA : J.obj A ≅ A') (eM : J.obj M ≅ M') (eN : J.obj N ≅ N') :
    Function.Injective fun y : A' ⟶ M' => y ≫ eM.inv ≫ J.map a ≫ eN.hom := fun y y' hy => by
  obtain ⟨x, hx⟩ := J.map_surjective (eA.hom ≫ y ≫ eM.inv)
  obtain ⟨x', hx'⟩ := J.map_surjective (eA.hom ≫ y' ≫ eM.inv)
  have hxx : x = x' := h (J.map_injective ((cancel_mono eN.hom).1 (by
    simp only [Functor.map_comp, hx, hx', Category.assoc]
    exact congrArg (eA.hom ≫ ·) hy)))
  rw [hxx, hx', cancel_epi, cancel_mono] at hx
  exact hx.symm

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {T S T₀ : SmoothVariety k}
  [SmoothOfRelativeDimension 1 S.obj.hom] [(I.operations.pull (toPoint S)).Full]
  [(I.operations.pull (toPoint S)).Faithful] (f : T ⟶ S) (i : T₀ ⟶ T) (f₀ : T₀ ⟶ point)
  (p : point ⟶ S)
  (hp : IsPullback (toSchemeHom i) (toSchemeHom f₀) (toSchemeHom f) (toSchemeHom p)) {ι : Type t}
  [Finite ι] {V : ι → SmoothVariety k} (j : ∀ n, V n ⟶ T)
  [∀ n, IsOpenImmersion (toSchemeHom (j n))]
  (hdisj : Pairwise fun n n' =>
    (toSchemeHom (j n)).opensRange ⊓ (toSchemeHom (j n')).opensRange = ⊥)
  (hcov : ⨆ n, (toSchemeHom (j n)).opensRange = ⊤) (e : ι → ℕ)
  [∀ n, SmoothOfRelativeDimension (e n) (j n ≫ f).hom.left]

include hp hdisj hcov e in
/-- **Injectivity on the shifts of the functions, from one fibre.** -/
theorem injective_comp_structureModule_of_fibre {M N : Hol.{w} T}
    (hM : constantObjects I.operations S ((I.operations.push f).obj M)) (a : M ⟶ N)
    (h : ∀ U : Hol.{w} (point (k := k)), Function.Injective fun z : U ⟶
        (I.operations.push f₀).obj ((I.operations.pull i).obj M) =>
      z ≫ (I.operations.push f₀).map ((I.operations.pull i).map a)) (m : ℤ) :
    Function.Injective fun y : (⟨(singleFunctor _ 0).obj (structureModule T.obj),
      holonomicComplexes_single _ isHolonomicDModule_structureModule⟩ : Hol.{w} T)⟦m⟧ ⟶ M =>
        y ≫ a := by
  let O := I.operations
  choose W eW using fun n => exists_pull_structureModule_iso I f j e n
  let A := fun n => ((O.pull (toPoint S)).obj (W n))⟦m⟧
  refine injective_comp_of_parts O j
    (fun X Y => ((P.holSplitFamily j hdisj hcov).homEquiv X Y).bijective) a
    (fun n => (O.star f).obj (A n)) (fun n => ?_) fun n =>
      injective_comp_of_fibre O f i f₀ p hp (O.starAdj f) (A₀ := A n) ?_ hM a (h _)
  · have adj := (nonempty_shift_pull_adjunction_push I (j n ≫ f) (e n)).some
    exact ((O.pull (j n)).commShiftIso m).app _ ≪≫ (shiftFunctor _ m).mapIso (eW n).some ≪≫
      shiftComm _ _ _ ≪≫
      (shiftFunctor _ (-(2 * e n : ℤ))).mapIso (((O.pull (j n ≫ f)).commShiftIso m).symm.app _) ≪≫
      ((O.starAdj (j n ≫ f)).leftAdjointUniq adj).symm.app (A n) ≪≫
      (O.starComp (j n) f).some.symm.app _ ≪≫ (O.nonempty_star_iso_pull (j n)).some.app _
  · exact ⟨(W n)⟦m⟧, ⟨((O.pull (toPoint S)).commShiftIso m).app _⟩⟩

include hp hdisj hcov e in
/-- **The lowest part of a family moves the classes of the functions injectively** when it is a
monomorphism on one fibre: for `b : L ⟶ K` on a family `π : T' ⟶ T`, read after direct image and
isomorphisms to a module and to a complex on `T`. -/
theorem injective_comp_single_of_fibre_mono {T' T₀' : SmoothVariety k} (π : T' ⟶ T)
    (i' : T₀' ⟶ T') (g₀ : T₀' ⟶ T₀)
    (hsq : IsPullback (toSchemeHom i') (toSchemeHom g₀) (toSchemeHom π) (toSchemeHom i))
    {L K : Hol.{w} T'} (b : L ⟶ K) [Mono ((I.operations.pull i').map b)]
    (hL : constantObjects I.operations S ((I.operations.push f).obj ((I.operations.push π).obj L)))
    {N : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
    {D : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf T.obj))}
    (eN : (holonomicComplexes T.obj).ι.obj ((I.operations.push π).obj L) ≅
      (singleFunctor _ 0).obj N)
    (eK : (holonomicComplexes T.obj).ι.obj ((I.operations.push π).obj K) ≅ D) (m : ℤ) :
    Function.Injective fun y : ((singleFunctor _ 0).obj (structureModule T.obj))⟦m⟧ ⟶
        (singleFunctor _ 0).obj N =>
      y ≫ eN.inv ≫ (holonomicComplexes T.obj).ι.map ((I.operations.push π).map b) ≫ eK.hom :=
  injective_comp_map (holonomicComplexes T.obj).ι ((I.operations.push π).map b)
    (injective_comp_structureModule_of_fibre I f i f₀ p hp j hdisj hcov e hL _
      (fun U => injective_comp_push_map_pull_push I.operations π i i' g₀ hsq f₀ (U := U) b) m)
    (((holonomicComplexes T.obj).ι.commShiftIso m).app _) eN eK

end LanglandsSatake

end
