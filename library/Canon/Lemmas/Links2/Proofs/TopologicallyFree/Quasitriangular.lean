/-
Quasitriangular pairs of series, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.TopologicallyFree.Invertible
import Canon.Lemmas.Links2.Proofs.TopologicallyFree.Monoidal
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Quasitriangular pairs of series

Let `g` be a Lie algebra over a field of characteristic zero.  The proofs and the official library
each say when a series `Φ` in `U(g)^{⊗ 3}[[ℏ]]`, as associativity constraint, and a series `R` in
`U(g)^{⊗ 2}[[ℏ]]`, followed by the flip as braiding, make the topologically free modules of `g` a
braided monoidal category.  The two notions agree.

The two categories of topologically free modules are isomorphic by functors that respect the tensor
products and the constraints, and a braiding is carried from each of them to the other.

## Main definition

* `Published2.Links.TopologicallyFree.toOfficialFunctor`: the modules of the proofs over a field, as
  official modules.

## Main result

* `Published2.Links.TopologicallyFree.isBraidedMonoidalPair_iff`: the quasitriangular pairs.
-/

universe u

open CategoryTheory MonoidalCategory TopologicallyFreeLieModule
open Canon.FiniteType Canon.FiniteType.TopologicallyFreeModule
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Published2.Links.TopologicallyFree

section Constant

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The constant series of the identity. -/
private abbrev idSeries (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] : ℕ → V →ₗ[k] V :=
  FormalHom.const LinearMap.id

/-- Composition with the identities changes nothing. -/
private theorem comp_comp_eq {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] (s : ℕ → A →ₗ[k] B) {i : ℕ → A →ₗ[k] A} {j : ℕ → B →ₗ[k] B}
    (hj : j = idSeries k B) (hi : i = idSeries k A) :
    FormalHom.comp (FormalHom.comp j s) i = s := by
  rw [hi, hj, FormalHom.comp_const_id, FormalHom.const_id_comp]

variable {V : Type u} [AddCommGroup V] [Module k V] [Module.Free k V]
  {a b : g →ₗ⁅k⁆ PowerSeries (Module.End k V)}

private theorem isEquivariant_idSeries (h : a = b) :
    IsEquivariant (ofFormalAction V a) (ofFormalAction V b) (idSeries k V) := by
  subst h
  exact isEquivariant_id _

/-- Two equal actions on the same module give isomorphic official modules. -/
private def constIso (h : a = b) : ofFormalAction V a ≅ ofFormalAction V b where
  hom := ⟨idSeries k V, isEquivariant_idSeries h⟩
  inv := ⟨idSeries k V, isEquivariant_idSeries h.symm⟩
  hom_inv_id := Subtype.ext (FormalHom.comp_const_id (idSeries k V))
  inv_hom_id := Subtype.ext (FormalHom.comp_const_id (idSeries k V))

end Constant

section Structure

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]
  (X Y Z : TopologicallyFreeModule k g) [Module.Free k X.space] [Module.Free k Y.space]
  [Module.Free k Z.space]

private instance : Module.Free k (TopologicallyFreeModule.unit k g).space :=
  inferInstanceAs (Module.Free k k)

private theorem tensorAction_eq :
    (act₂ (toOfficial X) (toOfficial Y)).toLieHom.comp (UniversalEnvelopingAlgebra.diag k g _) =
      (X.tensor Y).action := by
  refine LieHom.ext fun x => ((tensorObj_ρ_apply (toOfficial X) (toOfficial Y) x).symm.trans
    (LieHom.congr_fun (tensorObj_ρ (toOfficial X) (toOfficial Y)) x)).symm.trans ?_
  rw [ρ_toOfficial, ρ_toOfficial]
  rfl

/-- The tensor products of official modules and of modules of the proofs. -/
private def tensorIso : tensorObj (toOfficial X) (toOfficial Y) ≅ toOfficial (X.tensor Y) :=
  @constIso k _ g _ _ (X.space ⊗[k] Y.space) _ _ free_tensor _ _ (tensorAction_eq X Y)

/-- The unit objects. -/
private def unitIso :
    TopologicallyFreeLieModule.unit k g ≅ toOfficial (TopologicallyFreeModule.unit k g) :=
  constIso (V := k) rfl

private theorem whiskerLeft_toOfficial {Y Z : TopologicallyFreeModule k g} [Module.Free k Y.space]
    [Module.Free k Z.space] (f : Y ⟶ Z) :
    homEquiv (TopologicallyFreeModule.whiskerLeft X f) =
      (tensorIso X Y).inv ≫ lTensorHom (toOfficial X) (homEquiv f) ≫ (tensorIso X Z).hom :=
  Subtype.ext (comp_comp_eq (A := X.space ⊗[k] Y.space) (B := X.space ⊗[k] Z.space)
    (FormalHom.lTensor X.space f.series) rfl rfl).symm

private theorem whiskerRight_toOfficial {X Y : TopologicallyFreeModule k g} [Module.Free k X.space]
    [Module.Free k Y.space] (f : X ⟶ Y) :
    homEquiv (TopologicallyFreeModule.whiskerRight f Z) =
      (tensorIso X Z).inv ≫ rTensorHom (homEquiv f) (toOfficial Z) ≫ (tensorIso Y Z).hom :=
  Subtype.ext (comp_comp_eq (A := X.space ⊗[k] Z.space) (B := Y.space ⊗[k] Z.space)
    (FormalHom.rTensor Z.space f.series) rfl rfl).symm

variable {X Y} in
private theorem tensorHom_toOfficial {X' Y' : TopologicallyFreeModule k g} [Module.Free k X'.space]
    [Module.Free k Y'.space] (f : X ⟶ X') (f' : Y ⟶ Y') :
    homEquiv (TopologicallyFreeModule.whiskerRight f Y ≫
        TopologicallyFreeModule.whiskerLeft X' f') =
      (tensorIso X Y).inv ≫ (rTensorHom (homEquiv f) (toOfficial Y) ≫
        lTensorHom (toOfficial X') (homEquiv f')) ≫ (tensorIso X' Y').hom :=
  Subtype.ext (comp_comp_eq (A := X.space ⊗[k] Y.space) (B := X'.space ⊗[k] Y'.space)
    (FormalHom.comp (FormalHom.lTensor X'.space f'.series)
      (FormalHom.rTensor Y.space f.series)) rfl rfl).symm

private theorem lTensor_comp_rTensor_idSeries (A B : Type*) [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] :
    FormalHom.comp (FormalHom.lTensor A (idSeries k B)) (FormalHom.rTensor B (idSeries k A)) =
      idSeries k (A ⊗[k] B) := by
  rw [FormalHom.rTensor_const_id, FormalHom.lTensor_const_id, FormalHom.comp_const_id]

private theorem associator_toOfficial {Φ : PowerSeries (EnvelopingPower k g 3)}
    {f : (X.tensor Y).tensor Z ⟶ X.tensor (Y.tensor Z)}
    (hf : f.series = assocSeries Φ (toOfficial X) (toOfficial Y) (toOfficial Z)) :
    homEquiv f =
      ((tensorIso (X.tensor Y) Z).inv ≫ (rTensorHom (tensorIso X Y).inv (toOfficial Z) ≫
          lTensorHom (tensorObj (toOfficial X) (toOfficial Y)) (𝟙 (toOfficial Z)))) ≫
        (associator Φ (toOfficial X) (toOfficial Y) (toOfficial Z)).hom ≫
          (rTensorHom (𝟙 (toOfficial X)) (tensorObj (toOfficial Y) (toOfficial Z)) ≫
            lTensorHom (toOfficial X) (tensorIso Y Z).hom) ≫ (tensorIso X (Y.tensor Z)).hom :=
  Subtype.ext <| by
    have h₁ : FormalHom.comp (idSeries k (X.space ⊗[k] (Y.space ⊗[k] Z.space)))
        (FormalHom.comp (FormalHom.lTensor X.space (idSeries k (Y.space ⊗[k] Z.space)))
          (FormalHom.rTensor (Y.space ⊗[k] Z.space) (idSeries k X.space))) = idSeries k _ := by
      rw [lTensor_comp_rTensor_idSeries, FormalHom.comp_const_id]
    have h₂ : FormalHom.comp (FormalHom.comp
        (FormalHom.lTensor (X.space ⊗[k] Y.space) (idSeries k Z.space))
          (FormalHom.rTensor Z.space (idSeries k (X.space ⊗[k] Y.space))))
        (idSeries k ((X.space ⊗[k] Y.space) ⊗[k] Z.space)) = idSeries k _ := by
      rw [lTensor_comp_rTensor_idSeries, FormalHom.comp_const_id]
    exact hf.trans (comp_comp_eq (A := (X.space ⊗[k] Y.space) ⊗[k] Z.space)
      (B := X.space ⊗[k] (Y.space ⊗[k] Z.space)) _ h₁ h₂).symm

private theorem leftUnitor_toOfficial :
    homEquiv (TopologicallyFreeModule.leftUnitor X).hom =
      ((tensorIso (TopologicallyFreeModule.unit k g) X).inv ≫
        (rTensorHom unitIso.inv (toOfficial X) ≫
          lTensorHom (TopologicallyFreeLieModule.unit k g) (𝟙 (toOfficial X)))) ≫
            (lid (toOfficial X)).hom :=
  Subtype.ext <| by
    change FormalHom.const (TensorProduct.lid k X.space).toLinearMap =
      FormalHom.comp (FormalHom.const (TensorProduct.lid k X.space).toLinearMap)
        (FormalHom.comp (FormalHom.comp (FormalHom.lTensor k (idSeries k X.space))
          (FormalHom.rTensor X.space (idSeries k k))) (idSeries k (k ⊗[k] X.space)))
    rw [lTensor_comp_rTensor_idSeries, FormalHom.comp_const_id, FormalHom.comp_const_id]

private theorem rightUnitor_toOfficial :
    homEquiv (TopologicallyFreeModule.rightUnitor X).hom =
      ((tensorIso X (TopologicallyFreeModule.unit k g)).inv ≫
        (rTensorHom (𝟙 (toOfficial X)) (TopologicallyFreeLieModule.unit k g) ≫
          lTensorHom (toOfficial X) unitIso.inv)) ≫ (rid (toOfficial X)).hom :=
  Subtype.ext <| by
    change FormalHom.const (TensorProduct.rid k X.space).toLinearMap =
      FormalHom.comp (FormalHom.const (TensorProduct.rid k X.space).toLinearMap)
        (FormalHom.comp (FormalHom.comp (FormalHom.lTensor X.space (idSeries k k))
          (FormalHom.rTensor k (idSeries k X.space))) (idSeries k (X.space ⊗[k] k)))
    rw [lTensor_comp_rTensor_idSeries, FormalHom.comp_const_id, FormalHom.comp_const_id]

end Structure

variable {k : Type u} [Field k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- Over a field every module of the proofs is an official module, and the morphisms are the
same. -/
def toOfficialFunctor : TopologicallyFreeModule k g ⥤ TopologicallyFreeLieModule k g where
  obj X := toOfficial X
  map f := homEquiv f
  map_id _ := rfl
  map_comp _ _ := rfl

private instance : (toOfficialFunctor (k := k) (g := g)).Faithful where
  map_injective h := homEquiv.injective h

private theorem ofOfficial_toOfficial (X : TopologicallyFreeModule k g) :
    ofOfficial (toOfficial X) = X :=
  congrArg Subtype.val (equiv.symm_apply_apply ⟨X, inferInstance⟩)

/-- A pair of series that is quasitriangular officially is one of the proofs. -/
private theorem isBraidedMonoidalPair_of_isQuasitriangular [CharZero k]
    {Φ : PowerSeries (EnvelopingPower k g 3)} {R : (PowerSeries (EnvelopingPower k g 2))ˣ}
    (h : DrinfeldCategory.IsQuasitriangular k g Φ R) : IsBraidedMonoidalPair Φ R.val := by
  obtain ⟨hR, M', B', ⟨h₂, hp, hc, h₁, rfl⟩, hB'⟩ := h
  let M' := monoidalOfPentagon h₁ h₂ hp hc
  have h₃ : IsInvariantSeries h₁.unit.val := fun n => isInvariant_iff.2 (h₂ n)
  have h₄ : IsInvariantSeries R.val := fun n => isInvariant_iff.2 (hR n)
  let α (X Y Z : TopologicallyFreeModule k g) : (X.tensor Y).tensor Z ≅ X.tensor (Y.tensor Z) :=
    BraidedPair.tripleIso X Y Z h₁.unit h₃ ≪≫ BraidedPair.assocIso X Y Z
  let c (X Y : TopologicallyFreeModule k g) : X.tensor Y ≅ Y.tensor X :=
    BraidedPair.pairIso X Y R h₄ ≪≫ BraidedPair.flipIso X Y
  have hα : ∀ X Y Z, (α X Y Z).hom.series = associatorSeries X Y Z Φ := fun X Y Z =>
    (BraidedPair.associatorSeries_eq X Y Z Φ).symm
  have hα' : ∀ X Y Z, (α X Y Z).hom.series =
      assocSeries Φ (toOfficial X) (toOfficial Y) (toOfficial Z) := fun X Y Z =>
    (hα X Y Z).trans (eq_of_heq (associatorSeries_heq h₁ h₂ (ofOfficial_toOfficial X)
      (ofOfficial_toOfficial Y) (ofOfficial_toOfficial Z)))
  let S := tensorStruct α
  let F : Monoidal.InducingFunctorData (toOfficialFunctor (k := k) (g := g)) :=
    { μIso := fun X Y => tensorIso X Y
      εIso := unitIso
      whiskerLeft_eq := fun X _ _ f => whiskerLeft_toOfficial X f
      whiskerRight_eq := fun f Z => whiskerRight_toOfficial Z f
      tensorHom_eq := fun f f' => tensorHom_toOfficial f f'
      associator_eq := fun X Y Z => associator_toOfficial X Y Z (hα' X Y Z)
      leftUnitor_eq := fun X => leftUnitor_toOfficial X
      rightUnitor_eq := fun X => rightUnitor_toOfficial X }
  let M := Monoidal.induced _ F
  refine ⟨α, c, M, BraidedCategory.ofFaithful toOfficialFunctor c fun X Y => ?_, hα,
    fun X Y => funext fun N => congrFun (LinearSeries.comp_const _ _) N, rfl, fun _ _ => HEq.rfl⟩
  refine Subtype.ext ?_
  have h : (c X Y).hom.series =
      (@BraidedCategory.braiding _ _ M' B' (toOfficial X) (toOfficial Y)).hom.1 := by
    rw [eq_of_heq (hB' (toOfficial X) (toOfficial Y))]
    exact congrArg (FormalHom.comp (FormalHom.const
      (TensorProduct.comm k X.space Y.space).toLinearMap)) (series_pairIso X Y R h₄)
  change FormalHom.comp (c X Y).hom.series (idSeries k (X.space ⊗[k] Y.space)) =
    FormalHom.comp (idSeries k (Y.space ⊗[k] X.space))
      (@BraidedCategory.braiding _ _ M' B' (toOfficial X) (toOfficial Y)).hom.1
  refine (FormalHom.comp_const_id _).trans (h.trans ?_)
  exact (FormalHom.const_id_comp (V := X.space ⊗[k] Y.space) (W := Y.space ⊗[k] X.space) _).symm

/-- A pair of series that is quasitriangular in the proofs is so officially. -/
private theorem isQuasitriangular_of_isBraidedMonoidalPair [CharZero k]
    {Φ : PowerSeries (EnvelopingPower k g 3)} {R : PowerSeries (EnvelopingPower k g 2)}
    (h : IsBraidedMonoidalPair Φ R) :
    ∃ J : (PowerSeries (EnvelopingPower k g 2))ˣ, J.val = R ∧
      DrinfeldCategory.IsQuasitriangular k g Φ J := by
  have h₂ := fun n => isInvariant_iff.1 (BraidedPair.isInvariantSeries_of_isBraidedMonoidalPair h n)
  have hp := pentagon_iff.1 (BraidedPair.pentagon_of_isBraidedMonoidalPair h)
  have hε : PowerSeries.map (UniversalEnvelopingAlgebra.counitAt k g 1).toRingHom Φ = 1 := by
    have h := BraidedPair.counit_of_isBraidedMonoidalPair h 1
    rw [legMapSeries, legMap_eq_tensorPowerMap] at h
    exact h
  obtain ⟨α, c, M, B, hα, hc, hM, hB⟩ := h
  have h₁ := isUnit_of_associator hα
  have hR := fun n => isInvariant_iff.1 (isInvariantSeries_of_braiding hc n)
  obtain ⟨J, rfl⟩ := isUnit_of_braiding hc
  refine ⟨J, rfl, hR, monoidalOfPentagon h₁ h₂ hp hε, ?_⟩
  obtain @⟨S, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀⟩ := M
  change S = tensorStruct α at hM
  subst hM
  let M' := monoidalOfPentagon h₁ h₂ hp hε
  let M := @MonoidalCategory.mk _ _ (tensorStruct α) a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀
  let F : (functor (k := k) (g := g)).CoreMonoidal :=
    { εIso := isoOfLinearEquiv (LinearEquiv.refl k k) fun x N =>
        congrArg (PowerSeries.coeff N) (TopologicallyFreeLieModule.unit_ρ_apply x).symm
      μIso X Y := isoOfLinearEquiv (LinearEquiv.refl k (X.V ⊗[k] Y.V)) fun x N =>
        congrArg (PowerSeries.coeff N) (TopologicallyFreeLieModule.tensorObj_ρ_apply X Y x).symm
      μIso_hom_natural_left f X' := hom_ext ((comp_const_refl _).trans (const_refl_comp _).symm)
      μIso_hom_natural_right X' f := hom_ext ((comp_const_refl _).trans (const_refl_comp _).symm)
      associativity X Y Z := hom_ext <| by
        refine Eq.trans (?_ : LinearSeries.comp (fun N => (LinearSeries.const
            (LinearEquiv.refl k (X.V ⊗[k] Y.V)).toLinearMap N).rTensor Z.V)
            (LinearSeries.comp (LinearSeries.const (LinearEquiv.refl k _).toLinearMap)
              (assocSeries Φ X Y Z)) =
          LinearSeries.comp (assocSeries Φ X Y Z)
            (LinearSeries.comp (fun N => (LinearSeries.const
              (LinearEquiv.refl k (Y.V ⊗[k] Z.V)).toLinearMap N).lTensor X.V)
              (LinearSeries.const (LinearEquiv.refl k _).toLinearMap)))
          (congrArg (LinearSeries.comp · _) ((hα _ _ _).trans
            (associatorSeries_ofOfficial X Y Z h₁ h₂)).symm)
        rw [rTensor_const_refl, lTensor_const_refl, const_refl_comp, const_refl_comp,
          comp_const_refl, comp_const_refl]
      left_unitality := @Functor.CoreMonoidal.left_unitality _ _ (DrinfeldCategory.monoidal k g) _ _
        (BraidedPair.monoidal k g) _ (coreMonoidal k g)
      right_unitality := @Functor.CoreMonoidal.right_unitality _ _ (DrinfeldCategory.monoidal k g) _
        _ (BraidedPair.monoidal k g) _ (coreMonoidal k g) }
  let _ := F.toMonoidal
  have := (fullyFaithful (k := k) (g := g)).faithful
  refine ⟨BraidedCategory.ofFaithful functor (fun X Y => DrinfeldCategory.pairIso X Y J hR ≪≫
    DrinfeldCategory.flipIso X Y) fun X Y => ?_, ⟨h₂, hp, hε, h₁, rfl⟩, fun _ _ => HEq.rfl⟩
  refine hom_ext ?_
  have h : (@BraidedCategory.braiding _ _ M B (ofOfficial X) (ofOfficial Y)).hom.series =
      (DrinfeldCategory.pairIso X Y J hR ≪≫ DrinfeldCategory.flipIso X Y).hom.1 := by
    rw [eq_of_heq (hB (ofOfficial X) (ofOfficial Y)), hc]
    change _ = FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
      (FormalHom.ofSeries (actSeries₂ X Y J.val))
    rw [FormalHom.const_comp]
    exact funext fun N => congrArg (TensorProduct.comm k X.V Y.V).toLinearMap.comp
      (actSeries_pairAction X Y J.val N)
  change LinearSeries.comp (LinearSeries.const (LinearEquiv.refl k (X.V ⊗[k] Y.V)).toLinearMap)
      (DrinfeldCategory.pairIso X Y J hR ≪≫ DrinfeldCategory.flipIso X Y).hom.1 =
    LinearSeries.comp (@BraidedCategory.braiding _ _ M B (ofOfficial X) (ofOfficial Y)).hom.series
      (LinearSeries.const (LinearEquiv.refl k (Y.V ⊗[k] X.V)).toLinearMap)
  refine (const_refl_comp _).trans (h.symm.trans ?_)
  exact (comp_const_refl _).symm

/-- **Quasitriangular pairs of series agree**: over a field of characteristic zero, the series `Φ`
as associativity constraint and `R`, followed by the flip, as braiding make the topologically free
modules of the proofs a braided monoidal category exactly when `R` is invertible and the pair is
quasitriangular officially. -/
theorem isBraidedMonoidalPair_iff [CharZero k] {Φ : PowerSeries (EnvelopingPower k g 3)}
    {R : PowerSeries (EnvelopingPower k g 2)} :
    IsBraidedMonoidalPair Φ R ↔ ∃ J : (PowerSeries (EnvelopingPower k g 2))ˣ, J.val = R ∧
      DrinfeldCategory.IsQuasitriangular k g Φ J := by
  refine ⟨isQuasitriangular_of_isBraidedMonoidalPair, ?_⟩
  rintro ⟨J, rfl, h⟩
  exact isBraidedMonoidalPair_of_isQuasitriangular h

end Published2.Links.TopologicallyFree
