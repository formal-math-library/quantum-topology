/-
Characters of algebras of super vector spaces and the simple summands of the units.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Families
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Points.Character
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Finiteness

/-!
# Values at the elements of an algebra

Let `K : S ⥤ D` be a monoidal functor.  A morphism `K R ⟶ 𝟙` has values in the endomorphisms of the
unit at the elements `𝟙 ⟶ R`.  Let `K` be the central functor of a multifusion 2-category with
centre `sVect`, and let `K R ⟶ 𝟙` be a character such that the values are a bijection.  Then the
simple summands of the unit are the characters of `R`.

## Main definitions

* `FurtherProofs.MultifusionClassification.unitValue`: the values.

## Main results

* `FurtherProofs.MultifusionClassification.SuperMultifusion.exists_point`: characters are simple
  summands of the unit.
* `FurtherProofs.MultifusionClassification.SuperMultifusion.exists_character_of_point`: simple
  summands of the unit are characters.
-/

universe u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory HigherFusion TensorCat

open scoped MonObj

namespace FurtherProofs.MultifusionClassification

section

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] (K : S ⥤ D) [K.Monoidal] {R : S}

/-- The value of a morphism to the unit at an element. -/
def unitValue (f : K.obj R ⟶ 𝟙_ D) (a : 𝟙_ S ⟶ R) : End (𝟙_ D) :=
  Functor.LaxMonoidal.ε K ≫ K.map a ≫ f

/-- Multiplicative morphisms to the unit have multiplicative values. -/
theorem unitValue_mul [MonObj R] {f : K.obj R ⟶ 𝟙_ D}
    (h : Functor.LaxMonoidal.μ K R R ≫ K.map μ[R] ≫ f = (f ⊗ₘ f) ≫ (λ_ (𝟙_ D)).hom)
    (a b : 𝟙_ S ⟶ R) :
    unitValue K f ((λ_ (𝟙_ S)).inv ≫ (a ⊗ₘ b) ≫ μ[R]) = unitValue K f b ≫ unitValue K f a := by
  rw [← unit_tensorHom, unitValue, unitValue, unitValue, ← tensorHom_comp_tensorHom_assoc,
    ← tensorHom_comp_tensorHom_assoc, ← h, Functor.LaxMonoidal.μ_natural_assoc, K.map_comp,
    K.map_comp, ← Functor.LaxMonoidal.left_unitality_inv,
    MonoidalCategory.tensorHom_def' (Functor.LaxMonoidal.ε K)]
  simp only [Category.assoc, leftUnitor_inv_naturality_assoc]

/-- The value at the image of an element. -/
theorem unitValue_comp {R' : S} (f : K.obj R' ⟶ 𝟙_ D) (a : 𝟙_ S ⟶ R) (g : R ⟶ R') :
    unitValue K f (a ≫ g) = unitValue K (K.map g ≫ f) a := by
  rw [unitValue, unitValue, K.map_comp, Category.assoc]

/-- Monoidal functors carry values to values. -/
theorem unitValue_push {D' : Type*} [Category* D'] [MonoidalCategory D'] {K' : S ⥤ D'} [K'.Monoidal]
    (Ψ : D ⥤ D') [Ψ.Monoidal] (κ : K ⋙ Ψ ≅ K') (hκ : NatTrans.IsMonoidal κ.hom)
    (f : K.obj R ⟶ 𝟙_ D) (a : 𝟙_ S ⟶ R) : unitValue K' (push Ψ κ f) a =
      Functor.LaxMonoidal.ε Ψ ≫ Ψ.map (unitValue K f a) ≫ Functor.OplaxMonoidal.η Ψ := by
  have h1 := hκ.unit
  rw [Functor.LaxMonoidal.comp_ε, Category.assoc] at h1
  rw [unitValue, unitValue, map_comp_push, ← h1, Category.assoc, Category.assoc, hom_comp_push,
    ← Ψ.map_comp_assoc]

end

instance (k : Type u) [Field k] : IsFusion k (SuperVec k).1 := SuperVec.isFusion k

instance (k : Type u) [Field k] : Simple (𝟙_ (SuperVec k).1) := IsFusion.simple_unit k _

namespace SuperMultifusion

variable {k : Type u} [Field k]

/-- The central functor of a multifusion 2-category with centre `sVect`. -/
abbrev central (Y : SuperMultifusion k) := Y.toCentralCat.central.fn 0

/-- Weak equivalences carry values to values. -/
theorem unitMap_unitValue {Y Z : SuperMultifusion k} (Φ : Y ⟶ Z) {v : (SuperVec k).1}
    (f : Y.central.obj v ⟶ 𝟙_ (Y.toCentralCat.toGrayCat.EndUnit 0)) (a : 𝟙_ (SuperVec k).1 ⟶ v) :
    unitMap Φ (unitValue Y.central f a) = unitValue Z.central (pushCentral Φ.1 f) a :=
  (unitValue_push Y.central (Φ.1.functor.endMap 0) (Φ.1.compat.iso 0) (Φ.1.compat.isMonoidal 0) f
    a).symm

/-- The values as a linear map. -/
def valueMap (Y : SuperMultifusion k) {R : (SuperVec k).1}
    (f : Y.central.obj R ⟶ 𝟙_ (Y.toCentralCat.toGrayCat.EndUnit 0)) :
    (𝟙_ (SuperVec k).1 ⟶ R) →ₗ[k] Y.Unit where
  toFun := unitValue Y.central f
  map_add' a b := by
    have := (Y.toCentralCat.central.linear 0).1
    simp [unitValue, Y.central.map_add]
  map_smul' r a := by
    have := (Y.toCentralCat.central.linear 0).2
    simp [unitValue, Y.central.map_smul]

variable [IsAlgClosed k] (Y : SuperMultifusion k) {R : (SuperVec k).1} [MonObj R]
  {f : Y.central.obj R ⟶ 𝟙_ (Y.toCentralCat.toGrayCat.EndUnit 0)}
  (h₁ : Functor.LaxMonoidal.ε Y.central ≫ Y.central.map η[R] ≫ f = 𝟙 _)
  (h₂ : Functor.LaxMonoidal.μ Y.central R R ≫ Y.central.map μ[R] ≫ f = (f ⊗ₘ f) ≫ (λ_ _).hom)

include h₁ h₂

/-- **Characters of an algebra are simple summands of the unit**, if its elements are the
endomorphisms of the identity of the unit. -/
theorem exists_point (hf : Function.Bijective (unitValue Y.central f)) {ξ : R ⟶ 𝟙_ (SuperVec k).1}
    (hξ₁ : η[R] ≫ ξ = 𝟙 _) (hξ₂ : μ[R] ≫ ξ = (ξ ⊗ₘ ξ) ≫ (λ_ _).hom) :
    ∃ χ : Y.Point, ∀ a,
      χ.toFun (unitValue Y.central f a) = unitScalar k (SuperVec k).1 (a ≫ ξ) := by
  let T := LinearEquiv.ofBijective (Y.valueMap f) hf
  let c : (𝟙_ (SuperVec k).1 ⟶ R) →ₗ[k] k :=
    (unitScalar k (SuperVec k).1).toLinearMap ∘ₗ Linear.rightComp k (𝟙_ (SuperVec k).1) ξ
  have hT a : T.symm (unitValue Y.central f a) = a := T.symm_apply_apply a
  refine ⟨{
    toFun := c ∘ₗ T.symm
    map_mul := fun a b => ?_
    map_one := ?_ }, fun a => congrArg c (hT a)⟩
  · obtain ⟨a, rfl⟩ := hf.2 a
    obtain ⟨b, rfl⟩ := hf.2 b
    rw [← unitValue_mul _ h₂]
    refine (congrArg c (hT _)).trans (Eq.trans ?_ (congrArg₂ (c · * c ·) (hT a) (hT b)).symm)
    have h : ((λ_ (𝟙_ (SuperVec k).1)).inv ≫ (b ⊗ₘ a) ≫ μ[R]) ≫ ξ = (a ≫ ξ) ≫ b ≫ ξ := by
      rw [Category.assoc, Category.assoc, hξ₂, tensorHom_comp_tensorHom_assoc, unit_tensorHom]
    let x : End (𝟙_ (SuperVec k).1) := a ≫ ξ
    let y : End (𝟙_ (SuperVec k).1) := b ≫ ξ
    exact (congrArg (unitScalar k (SuperVec k).1) h).trans
      ((map_mul (unitScalar k (SuperVec k).1) y x).trans (mul_comm _ _))
  · have h3 : unitValue Y.central f η[R] = 𝟙 _ := h₁
    rw [← h3]
    refine (congrArg c (hT η[R])).trans ?_
    exact (congrArg (unitScalar k (SuperVec k).1) hξ₁).trans (map_one (unitScalar k (SuperVec k).1))

/-- **Simple summands of the unit are characters** of the algebras with values in the endomorphisms
of the identity of the unit. -/
theorem exists_character_of_point (h2 : (2 : k) ≠ 0) [IsCommMonObj R] (χ : Y.Point) :
    ∃ ξ : R ⟶ 𝟙_ (SuperVec k).1, η[R] ≫ ξ = 𝟙 _ ∧ μ[R] ≫ ξ = (ξ ⊗ₘ ξ) ≫ (λ_ _).hom ∧
      ∀ a, χ.toFun (unitValue Y.central f a) = unitScalar k (SuperVec k).1 (a ≫ ξ) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := (SuperVec k).1)
  have := IsMultitensor.monoidalLinear (k := k) (C := (SuperVec k).1)
  let c : (𝟙_ (SuperVec k).1 ⟶ R) →ₗ[k] k := χ.toFun ∘ₗ Y.valueMap f
  obtain ⟨ξ, hξ⟩ := exists_hom_of_linear k (𝟙_ (SuperVec k).1) R c
  refine ⟨ξ, ?_, mul_comp_of_even k h2 (braiding_of_simple k) (c := c) (fun a b => ?_) hξ,
    fun a => ?_⟩
  · rw [hξ]
    have h3 : c η[R] = 1 := (congrArg χ.toFun h₁).trans χ.map_one
    rw [h3, one_smul]
  · refine (congrArg χ.toFun (unitValue_mul Y.central h₂ a b)).trans ?_
    exact (χ.map_mul _ _).trans (mul_comm _ _)
  · rw [hξ]
    exact (unitScalar_smul k (c a)).symm

end SuperMultifusion

end FurtherProofs.MultifusionClassification
