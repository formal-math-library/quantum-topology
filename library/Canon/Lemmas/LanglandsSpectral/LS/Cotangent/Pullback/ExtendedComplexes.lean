import Canon.Lemmas.DerivedGeometry.Postnikov.SplitLevels
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Pullback.ComplexExtension

/-!
# Complexes of vector spaces extended to an algebra

The base change of modules along a map of algebras is a functor in linear maps, so it extends
complexes, and the algebras `A ⊕ (A ⊗ C)` are natural in the map of algebras.

## Main definitions

* `LanglandsSpectral.ExtendedModule.mapLinear`: the base change of a linear map.
* `LanglandsSpectral.extendComplexes`: the base change of complexes.
* `LanglandsSpectral.extendedSquares`: the extensions of a diagram of complexes along a map of
  algebras, and `LanglandsSpectral.extendedSquaresMap` their naturality.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace LanglandsSpectral.ExtendedModule

open DerivedGeometry DerivedGeometry.ExtendedModule

variable {k : Type u} [CommRing k] {T : Type u} [CommRing T] [Algebra k T] {A B : Type u}
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (φ : T →ₐ[k] A) {N N' N'' : Type u}
  [AddCommGroup N] [Module T N] [AddCommGroup N'] [Module T N'] [AddCommGroup N'']
  [Module T N'']

/-- The base change of a linear map. -/
def mapLinear (f : N →ₗ[T] N') : ExtendedModule φ N →ₗ[A] ExtendedModule φ N' :=
  letI := φ.toRingHom.toAlgebra
  f.baseChange A

/-- The base change of a linear map on `a ⊗ n`. -/
@[simp]
theorem mapLinear_tmul (f : N →ₗ[T] N') (a : A) (n : N) :
    mapLinear φ f (tmul φ a n) = tmul φ a (f n) :=
  rfl

/-- The base change of an identity. -/
theorem mapLinear_id (x : ExtendedModule φ N) : mapLinear φ LinearMap.id x = x := by
  induction x using induction_on with
  | h₀ => exact map_zero _
  | ht a n => rfl
  | ha x y hx hy => rw [map_add, hx, hy]

/-- The base change of a composite. -/
theorem mapLinear_comp (f : N →ₗ[T] N') (g : N' →ₗ[T] N'') (x : ExtendedModule φ N) :
    mapLinear φ (g.comp f) x = mapLinear φ g (mapLinear φ f x) := by
  induction x using induction_on with
  | h₀ => simp
  | ht a n => rfl
  | ha x y hx hy => simp only [map_add, hx, hy]

/-- The base change of a sum. -/
theorem mapLinear_add (f g : N →ₗ[T] N') (x : ExtendedModule φ N) :
    mapLinear φ (f + g) x = mapLinear φ f x + mapLinear φ g x := by
  induction x using induction_on with
  | h₀ => simp
  | ht a n =>
    let := φ.toRingHom.toAlgebra
    exact TensorProduct.tmul_add a (f n) (g n)
  | ha x y hx hy => simp only [map_add, hx, hy]; abel

/-- The base change of zero. -/
theorem mapLinear_zero (x : ExtendedModule φ N) : mapLinear φ (0 : N →ₗ[T] N') x = 0 := by
  induction x using induction_on with
  | h₀ => simp
  | ht a n =>
    let := φ.toRingHom.toAlgebra
    exact TensorProduct.tmul_zero N' a
  | ha x y hx hy => simp only [map_add, hx, hy, add_zero]

/-- Base changes of linear maps commute with the maps along maps of algebras. -/
theorem map_mapLinear {φ : T →ₐ[k] A} {φ' : T →ₐ[k] B} (g : A →ₐ[k] B) (h : g.comp φ = φ')
    (f : N →ₗ[T] N') (x : ExtendedModule φ N) :
    map g h (mapLinear φ f x) = mapLinear φ' f (map g h x) := by
  induction x using induction_on with
  | h₀ => simp
  | ht a n => rfl
  | ha x y hx hy => simp only [map_add, hx, hy]

end LanglandsSpectral.ExtendedModule

namespace LanglandsSpectral

open DerivedGeometry (ExtendedModule)

variable {k : Type u} [CommRing k] {K : Type u} [CommRing K] [Algebra k K] {A B : Type u}
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (φ : K →ₐ[k] A)

/-- The base change of a complex. -/
def extendedComplex (C : ChainComplex (ModuleCat.{u} K) ℕ) :
    ChainComplex (ModuleCat.{u} A) ℕ where
  X n := ModuleCat.of A (ExtendedModule φ (C.X n))
  d i j := ModuleCat.ofHom (ExtendedModule.mapLinear φ (C.d i j).hom)
  shape i j h := ModuleCat.hom_ext (LinearMap.ext fun x => by
    show ExtendedModule.mapLinear φ (C.d i j).hom x = 0
    rw [C.shape i j h]
    exact ExtendedModule.mapLinear_zero φ x)
  d_comp_d' i j l _ _ := ModuleCat.hom_ext (LinearMap.ext fun x => by
    show ExtendedModule.mapLinear φ (C.d j l).hom (ExtendedModule.mapLinear φ (C.d i j).hom x) = 0
    exact (ExtendedModule.mapLinear_comp φ (C.d i j).hom (C.d j l).hom x).symm.trans
      ((congrArg (fun h : C.X i ⟶ C.X l => ExtendedModule.mapLinear φ h.hom x)
        (C.d_comp_d i j l)).trans (ExtendedModule.mapLinear_zero φ x)))

/-- The base change of complexes along a map of algebras. -/
def extendComplexes :
    ChainComplex (ModuleCat.{u} K) ℕ ⥤ ChainComplex (ModuleCat.{u} A) ℕ where
  obj C := extendedComplex φ C
  map {C C'} f :=
    { f := fun n => ModuleCat.ofHom (ExtendedModule.mapLinear φ (f.f n).hom)
      comm' := fun i j _ => ModuleCat.hom_ext (LinearMap.ext fun x => by
        show ExtendedModule.mapLinear φ (C'.d i j).hom
            (ExtendedModule.mapLinear φ (f.f i).hom x) =
          ExtendedModule.mapLinear φ (f.f j).hom (ExtendedModule.mapLinear φ (C.d i j).hom x)
        exact (ExtendedModule.mapLinear_comp φ (f.f i).hom (C'.d i j).hom x).symm.trans
          ((congrArg (fun h : C.X i ⟶ C'.X j => ExtendedModule.mapLinear φ h.hom x)
            (f.comm i j)).trans (ExtendedModule.mapLinear_comp φ (C.d i j).hom (f.f j).hom x))) }
  map_id C := HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    ExtendedModule.mapLinear_id φ x)
  map_comp f g := HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    ExtendedModule.mapLinear_comp φ (f.f n).hom (g.f n).hom x)

/-- The algebras `A ⊕ (A ⊗ C)` of a diagram of complexes. -/
abbrev extendedSquares {J : Type} [SmallCategory J] (D : J ⥤ ChainComplex (ModuleCat.{u} K) ℕ) :
    J ⥤ CommDGAlgCat.{u} k :=
  D ⋙ extendComplexes φ ⋙ complexExtensionFunctor k

variable {φ} in
/-- The map of extensions by complexes along a map of algebras. -/
def extendedMap {φ' : K →ₐ[k] B} (g : A →ₐ[k] B) (h : g.comp φ = φ')
    (C : ChainComplex (ModuleCat.{u} K) ℕ) :
    complexExtension k (extendedComplex φ C) ⟶ complexExtension k (extendedComplex φ' C) :=
  complexExtensionMap g (fun _ => ExtendedModule.map g h)
    (fun _ t c => ExtendedModule.map_smul g h t c)
    fun n c => ExtendedModule.map_mapLinear g h (C.d (n + 1) n).hom c

variable {φ} in
/-- Naturality of the extensions of a diagram in the map of algebras. -/
def extendedSquaresMap {J : Type} [SmallCategory J] (D : J ⥤ ChainComplex (ModuleCat.{u} K) ℕ)
    {φ' : K →ₐ[k] B} (g : A →ₐ[k] B) (h : g.comp φ = φ') :
    extendedSquares φ D ⟶ extendedSquares φ' D where
  app j := extendedMap g h (D.obj j)
  naturality i j u := by
    let F : ∀ n, (extendedComplex φ (D.obj i)).X n →+ (extendedComplex φ' (D.obj j)).X n := fun n =>
      (ExtendedModule.mapLinear φ' ((D.map u).f n).hom).toAddMonoidHom.comp (ExtendedModule.map g h)
    have hF : ∀ n t c, F n (t • c) = g t • F n c := fun n t c =>
      (congrArg (ExtendedModule.mapLinear φ' ((D.map u).f n).hom)
        (ExtendedModule.map_smul g h t c)).trans
        ((ExtendedModule.mapLinear φ' ((D.map u).f n).hom).map_smul (g t)
          (ExtendedModule.map g h c))
    have hd : ∀ n c, F n (((extendedComplex φ (D.obj i)).d (n + 1) n).hom c) =
        ((extendedComplex φ' (D.obj j)).d (n + 1) n).hom (F (n + 1) c) := fun n c =>
      (congrArg (ExtendedModule.mapLinear φ' ((D.map u).f n).hom)
        (ExtendedModule.map_mapLinear g h ((D.obj i).d (n + 1) n).hom c)).trans
        (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (((extendComplexes φ').map (D.map u)).comm (n + 1) n).symm) _)
    refine (complexExtensionMap_eq_comp _ _ _
      (fun n c => congrArg (fun h => h.hom c)
        (((extendComplexes φ).map (D.map u)).comm (n + 1) n).symm)
      _ _ _ _ g F hF hd (fun _ => rfl) fun n c => ?_).symm.trans
        (complexExtensionMap_eq_comp _ _ _ _ _ _ _
          (fun n c => congrArg (fun h => h.hom c)
            (((extendComplexes φ').map (D.map u)).comm (n + 1) n).symm)
          g F hF hd (fun _ => rfl) fun n c => rfl)
    exact (ExtendedModule.map_mapLinear g h ((D.map u).f n).hom c).symm

end LanglandsSpectral

end
