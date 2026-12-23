import Canon.Lemmas.DerivedGeometry.SemifreeLocalisation.ConstantForms
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Pullback.ExtensionPullback
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# The square of a cone

A complex `C` of modules sits in the square `C → cone C → C[1]`, `C → 0 → C[1]`, which is a
pullback along a surjection, and whose left corner is contractible.  So after extension its left
and right corners have the same homology and its right leg is bijective on `H₀`.

## Main definitions and results

* `LanglandsSpectral.coneSquare`: the square.
* `LanglandsSpectral.isHomologyBijective_cone_to_zero`: the left corner.
* `LanglandsSpectral.bijective_homologyZeroMap_coneSquare`: the right leg.
-/

universe u

open CategoryTheory Limits TrivSqZeroExt CommDGAlgCat DerivedGeometry
open scoped ZeroObject

noncomputable section

namespace LanglandsSpectral

open ComplexTotal (component)

/-- The base change of a trivial module is trivial. -/
theorem subsingleton_extendedModule {k T A : Type u} [CommRing k] [CommRing T] [Algebra k T]
    [CommRing A] [Algebra k A] (φ : T →ₐ[k] A) (N : Type u) [AddCommGroup N] [Module T N]
    [Subsingleton N] : Subsingleton (ExtendedModule φ N) :=
  subsingleton_of_forall_eq 0 fun x => (ExtendedModule.mapLinear_id φ x).symm.trans
    ((congrArg (fun F => ExtendedModule.mapLinear φ F x)
      (Subsingleton.elim (LinearMap.id : N →ₗ[T] N) 0)).trans (ExtendedModule.mapLinear_zero φ x))

/-- An extension trivial in degree zero has the algebra as its `H₀`. -/
theorem bijective_homologyZeroMap_fst {k T : Type u} [CommRing k] [CommRing T]
    [Algebra k T] (C : ChainComplex (ModuleCat.{u} T) ℕ) [Subsingleton (C.X 0)] :
    Function.Bijective (homologyZeroMap (complexExtensionFst k C)) := by
  refine bijective_homologyZeroMap _ (fun b => ?_) fun a ha => ?_
  · refine ⟨⟨(inl (b.1 : T) : TrivSqZeroExt T (ComplexTotal C)), inl_mem_complexDeg _,
      eq_zero_of_connective (complexExtension_connective k C) (by omega)
        ((complexExtension k C).obj.d_mem (inl_mem_complexDeg (k := k) (C := C) (b.1 : T)))⟩, ?_⟩
    exact (congrArg (· ∈ homogeneousBoundaries (CommDGAlgCat.ofAlgebra k T) 0)
      (sub_eq_zero.2 (fst_inl (ComplexTotal C) (b.1 : T)))).mpr (zero_mem _)
  · let a' : TrivSqZeroExt T (ComplexTotal C) := a.1
    obtain ⟨w, -, hw⟩ := ha
    have h0 : a'.fst = 0 := hw.symm
    have hsnd : ∀ n, component n a'.snd = 0 := fun n => by
      by_cases hn : n = 0
      · subst hn
        exact Subsingleton.elim _ _
      · exact a.2.1.2 n (by simpa using hn)
    exact (congrArg (· ∈ homogeneousBoundaries (complexExtension k C) 0)
      (show a' = 0 from TrivSqZeroExt.ext h0
        (ComplexTotal.ext fun n => (hsnd n).trans (map_zero _).symm))).mpr (zero_mem _)

/-- Maps of extensions trivial in degree zero are bijective on `H₀`. -/
theorem bijective_homologyZeroMap_of_subsingleton {k T : Type u} [CommRing k] [CommRing T]
    [Algebra k T] {C C' : ChainComplex (ModuleCat.{u} T) ℕ} (g : C ⟶ C')
    [Subsingleton (C.X 0)] [Subsingleton (C'.X 0)] :
    Function.Bijective (homologyZeroMap (A := complexExtension k C) (B := complexExtension k C')
      ((complexExtensionFunctor k).map g)) := by
  have key : ∀ {P Q R : CommDGAlgCat.{u} k} {f : P ⟶ Q} {f' : Q ⟶ R} {h : P ⟶ R}, f ≫ f' = h →
      Function.Bijective (homologyZeroMap f') → Function.Bijective (homologyZeroMap h) →
        Function.Bijective (homologyZeroMap f) := fun hw hf' hh => by
    refine (Function.Bijective.of_comp_iff' hf' _).1 ?_
    rw [← RingHom.coe_comp, ← homologyZeroMap_comp, hw]
    exact hh
  exact key (complexExtensionFunctor_map_fst g) (bijective_homologyZeroMap_fst (k := k) C')
    (bijective_homologyZeroMap_fst (k := k) C)

section Cone

variable {K : Type u} [CommRing K] (C : ChainComplex (ModuleCat.{u} K) ℕ)

/-- The terms of the shifted complex. -/
def shiftTerm : ℕ → ModuleCat.{u} K
  | 0 => ModuleCat.of K PUnit.{u + 1}
  | n + 1 => C.X n

/-- The differential of the shifted complex. -/
def shiftD : ∀ n, shiftTerm C (n + 1) →ₗ[K] shiftTerm C n
  | 0 => 0
  | n + 1 => -(C.d (n + 1) n).hom

/-- A term of the shifted complex in the complex. -/
def shiftBack (n : ℕ) : shiftTerm C (n + 1) →ₗ[K] C.X n :=
  LinearMap.id (M := C.X n)

/-- The shifted complex `C[1]`. -/
def shiftedComplex : ChainComplex (ModuleCat.{u} K) ℕ :=
  ChainComplex.of (shiftTerm C) (fun n => ModuleCat.ofHom (shiftD C n)) fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x => by
      cases n with
      | zero => rfl
      | succ n =>
        show -(C.d (n + 1) n).hom (-(C.d (n + 2) (n + 1)).hom x) = 0
        rw [map_neg, neg_neg]
        exact congrArg (fun f => f.hom x) (C.d_comp_d (n + 2) (n + 1) n))

/-- The differential of the cone. -/
def coneD (n : ℕ) : (C.X (n + 1) × shiftTerm C (n + 1)) →ₗ[K] C.X n × shiftTerm C n :=
  ((C.d (n + 1) n).hom.coprod (shiftBack C n)).prod ((shiftD C n).comp (LinearMap.snd K _ _))

/-- The cone of a complex. -/
def coneOf : ChainComplex (ModuleCat.{u} K) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of K (C.X n × shiftTerm C n))
    (fun n => ModuleCat.ofHom (coneD C n)) fun n => ModuleCat.hom_ext (LinearMap.ext fun x => by
      refine Prod.ext ?_ ?_
      · show (C.d (n + 1) n).hom ((C.d (n + 2) (n + 1)).hom x.1 + shiftBack C (n + 1) x.2) +
          -(C.d (n + 1) n).hom (shiftBack C (n + 1) x.2) = 0
        rw [map_add, add_neg_cancel_right]
        exact congrArg (fun f => f.hom x.1) (C.d_comp_d (n + 2) (n + 1) n)
      · show shiftD C n (shiftD C (n + 1) x.2) = 0
        cases n with
        | zero => rfl
        | succ n =>
          show -(C.d (n + 1) n).hom (-(C.d (n + 2) (n + 1)).hom _) = 0
          rw [map_neg, neg_neg]
          exact congrArg (fun f : C.X (n + 2) ⟶ C.X n => f.hom x.2) (C.d_comp_d (n + 2) (n + 1) n))

/-- The differential of the cone on elements. -/
theorem coneOf_d (n : ℕ) (x : C.X (n + 1) × shiftTerm C (n + 1)) :
    ((coneOf C).d (n + 1) n).hom x =
      ((C.d (n + 1) n).hom x.1 + shiftBack C n x.2, shiftD C n x.2) := by
  rw [show (coneOf C).d (n + 1) n = ModuleCat.ofHom (coneD C n) from
    ChainComplex.of_d (fun n => ModuleCat.of K (C.X n × shiftTerm C n))
      (fun n => ModuleCat.ofHom (coneD C n)) n]
  rfl

/-- The inclusion in the cone. -/
def extensionConeIncl : C ⟶ coneOf C where
  f n := ModuleCat.ofHom (LinearMap.inl K (C.X n) (shiftTerm C n))
  comm' i j h := by
    obtain rfl : j + 1 = i := h
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    refine (coneOf_d C j (x, 0)).trans (Prod.ext ?_ ?_)
    · exact (congrArg _ (map_zero (shiftBack C j))).trans (add_zero _)
    · exact map_zero _

/-- The projection to the shifted complex. -/
def coneProj : coneOf C ⟶ shiftedComplex C where
  f n := ModuleCat.ofHom (LinearMap.snd K (C.X n) (shiftTerm C n))
  comm' i j h := by
    obtain rfl : j + 1 = i := h
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : C.X (j + 1) × shiftTerm C (j + 1)) => ?_)
    show ((shiftedComplex C).d (j + 1) j).hom x.2 = (((coneOf C).d (j + 1) j).hom x).2
    rw [show (shiftedComplex C).d (j + 1) j = ModuleCat.ofHom (shiftD C j) by
      simp only [shiftedComplex, ChainComplex.of]; exact ChainComplex.of_d _ _ j]
    exact (congrArg Prod.snd (coneOf_d C j x)).symm

/-- The inclusion followed by the projection vanishes. -/
theorem extensionConeIncl_coneProj : extensionConeIncl C ≫ coneProj C = 0 :=
  HomologicalComplex.hom_ext _ _ fun _ => rfl

/-- **The square of a cone.** -/
def coneSquare : WithInitial WalkingCospan ⥤ ChainComplex (ModuleCat.{u} K) ℕ :=
  WithInitial.lift (cospan (coneProj C) (0 : (0 : ChainComplex (ModuleCat.{u} K) ℕ) ⟶ _))
    (fun j => match j with
      | WalkingCospan.left => extensionConeIncl C
      | WalkingCospan.right => (0 : C ⟶ 0)
      | WalkingCospan.one => (0 : C ⟶ shiftedComplex C))
    fun x y f => by
      match x, y, f with
      | _, _, WalkingCospan.Hom.id _ =>
        exact (congrArg _ (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)
      | _, _, WalkingCospan.Hom.inl => exact extensionConeIncl_coneProj C
      | _, _, WalkingCospan.Hom.inr => exact Limits.zero_comp

/-- The terms of the right corner are trivial. -/
theorem subsingleton_zero_term (n : ℕ) :
    Subsingleton ((0 : ChainComplex (ModuleCat.{u} K) ℕ).X n) :=
  ModuleCat.subsingleton_of_isZero
    ((HomologicalComplex.eval (ModuleCat.{u} K) _ n).map_isZero (isZero_zero _))

variable {k : Type u} [CommRing k] [Algebra k K] {A : Type u} [CommRing A] [Algebra k A]
  (φ : K →ₐ[k] A)

/-- **The cone is contractible**, so its extension has the homology of the algebra. -/
theorem isHomologyBijective_cone_to_zero :
    IsHomologyBijective ((complexExtensionFunctor k).map
      ((extendComplexes φ).map (0 : coneOf C ⟶ 0))) := by
  let Z : ChainComplex (ModuleCat.{u} K) ℕ := 0
  let s : Z ⟶ coneOf C := 0
  let h : ∀ n, (coneOf C).X n →ₗ[K] (coneOf C).X (n + 1) := fun n =>
    (LinearMap.inr K (C.X (n + 1)) (C.X n)).comp (LinearMap.fst K (C.X n) (shiftTerm C n))
  have hs : IsHomologyBijective ((complexExtensionFunctor k).map ((extendComplexes φ).map s)) := by
    refine isHomologyBijective_extended_of_splitting φ s (fun _ => 0) h
      (fun i j => ((HomologicalComplex.eval (ModuleCat.{u} K) _ i).map_isZero
        (isZero_zero _)).eq_of_src _ _)
      (fun n c => (subsingleton_zero_term n).elim _ _) (fun n c => rfl) fun n => ?_
    cases n with
    | zero =>
      refine ⟨0, fun c => ?_⟩
      have key : ((coneOf C).d 1 0).hom (h 0 c) = c := by
        refine (coneOf_d C 0 (0, c.1)).trans (Prod.ext ?_ ?_)
        · exact (congrArg (· + c.1) (map_zero _)).trans (zero_add _)
        · exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
      exact (add_zero _).trans ((zero_add _).trans key)
    | succ m =>
      refine ⟨h m, fun c => ?_⟩
      have key : ((coneOf C).d (m + 2) (m + 1)).hom (h (m + 1) c) +
          h m (((coneOf C).d (m + 1) m).hom c) = c := by
        refine (congrArg₂ (· + ·) (coneOf_d C (m + 1) (0, c.1))
          (congrArg (h m) (coneOf_d C m c))).trans (Prod.ext ?_ ?_)
        · show (C.d (m + 2) (m + 1)).hom 0 + c.1 + 0 = c.1
          rw [map_zero, zero_add, add_zero]
        · show -(C.d (m + 1) m).hom c.1 + ((C.d (m + 1) m).hom c.1 + shiftBack C m c.2) =
            shiftBack C m c.2
          exact neg_add_cancel_left _ _
      exact (congrArg (· + h m (((coneOf C).d (m + 1) m).hom c)) (zero_add _)).trans key
  refine hs.of_comp_left ?_
  rw [← Functor.map_comp, ← Functor.map_comp, show s ≫ (0 : coneOf C ⟶ Z) = 𝟙 Z from
    (isZero_zero _).eq_of_src _ _, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact isHomologyBijective_id _

/-- **The right leg is bijective on `H₀`.** -/
theorem bijective_homologyZeroMap_coneSquare :
    Function.Bijective (homologyZeroMap ((extendedSquares (k := k) φ (coneSquare C)).map
      (WithInitial.incl.map WalkingCospan.Hom.inr))) := by
  have : Subsingleton (((extendComplexes φ).obj (0 : ChainComplex (ModuleCat.{u} K) ℕ)).X 0) :=
    have := subsingleton_zero_term (K := K) 0
    subsingleton_extendedModule φ _
  have : Subsingleton (((extendComplexes φ).obj (shiftedComplex C)).X 0) :=
    have : Subsingleton ((shiftedComplex C).X 0) := inferInstanceAs (Subsingleton PUnit.{u + 1})
    subsingleton_extendedModule φ _
  exact bijective_homologyZeroMap_of_subsingleton
    ((extendComplexes φ).map (0 : (0 : ChainComplex (ModuleCat.{u} K) ℕ) ⟶ shiftedComplex C))

end Cone

end LanglandsSpectral

end
