/-
The group of invertible classes that realise the characters of a grading group.
-/
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.DoubleBraidingScalar
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.TensorCat.FusionGrading
import Canon.TensorCat.Modular
import Canon.TensorCat.SpinRefinable.BraidingCoefficient

/-!
# Invertible classes with prescribed braiding coefficients

* `FurtherTheory.braidingCoefficient_eq_iff`: a unit of the field is the braiding coefficient of
  two classes exactly when it gives the double braiding of their objects.
* `FurtherTheory.eq_of_doubleBraiding_eq`: in a modular category an invertible simple object is
  determined by its braiding coefficients.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace FurtherTheory

universe w w' v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]

/-- Objects with the same class in the skeleton are isomorphic. -/
theorem nonempty_iso_of_toSkeleton_eq {X Y : C} (h : toSkeleton X = toSkeleton Y) :
    Nonempty (X ≅ Y) :=
  Quotient.exact (s := isIsomorphicSetoid C) h

variable [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]

/-- A scalar double braiding is the same scalar on isomorphic objects. -/
theorem doubleBraiding_of_iso {X X' Y Y' : C} (e : X ≅ X') (f : Y ≅ Y') {s : k}
    (h : (β_ X Y).hom ≫ (β_ Y X).hom = s • 𝟙 (X ⊗ Y)) :
    (β_ X' Y').hom ≫ (β_ Y' X').hom = s • 𝟙 (X' ⊗ Y') := by
  calc (β_ X' Y').hom ≫ (β_ Y' X').hom
      = (e.inv ⊗ₘ f.inv) ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (e.hom ⊗ₘ f.hom) := by
        rw [Category.assoc, ← BraidedCategory.braiding_naturality,
          ← BraidedCategory.braiding_naturality_assoc]
        simp
    _ = s • 𝟙 (X' ⊗ Y') := by
        rw [h, Linear.smul_comp, Category.id_comp, Linear.comp_smul]
        simp

omit [Preadditive C] [Linear k C] [BraidedCategory C] in
/-- An object in an invertible class is invertible. -/
theorem isInvertible_of_toSkeleton_eq {X : C} {g : InvertibleClasses C}
    (h : toSkeleton X = (g : Skeleton C)) : IsInvertible X :=
  (exists_exactPairing_isIso_iff _).2 ((isUnit_toSkeleton_iff _).1 (h ▸ g.isUnit))

omit [Linear k C] [BraidedCategory C] in
/-- The product of an invertible object with a simple object is simple. -/
theorem simple_tensor {X : C} (hX : IsInvertible X) (Y : C) [Simple Y] : Simple (X ⊗ Y) := by
  obtain ⟨Z, ⟨e⟩, ⟨e'⟩⟩ := (exists_exactPairing_isIso_iff X).1 hX
  have : (tensorLeft X).IsEquivalence := (CategoryTheory.Equivalence.mk (tensorLeft X) (tensorLeft Z)
    ((leftUnitorNatIso C).symm ≪≫ (tensoringLeft C).mapIso e'.symm ≪≫ tensorLeftTensor Z X)
    ((tensorLeftTensor X Z).symm ≪≫ (tensoringLeft C).mapIso e ≪≫
      leftUnitorNatIso C)).isEquivalence_functor
  exact simple_obj (tensorLeft X) Y

/-- A unit `s` is the braiding coefficient of the class `b` with the class `g` exactly when the
double braiding of an object `X` of `g` with `b` is `s`. -/
theorem braidingCoefficient_eq_iff (b : SimpleClass C) {g : InvertibleClasses C} {X : C}
    (hX : toSkeleton X = (g : Skeleton C)) (s : kˣ) :
    braidingCoefficient k b g = s ↔
      (β_ X b.out).hom ≫ (β_ b.out X).hom = (s : k) • 𝟙 (X ⊗ b.out) := by
  obtain ⟨e⟩ := nonempty_iso_of_toSkeleton_eq
    (hX.trans (toSkeleton_fromSkeleton_obj (g : Skeleton C)).symm)
  refine ⟨fun h => doubleBraiding_of_iso e.symm (Iso.refl _) ?_, fun h => ?_⟩
  · rw [← h]
    refine (endScalar_smul_self k ?_).symm
    by_contra h1
    refine s.ne_zero (h.symm.trans (dif_neg fun h2 => h1 h2.exists))
  · rw [braidingCoefficient, doubleBraiding_of_iso e (Iso.refl _) h]
    have := simple_tensor ((isInvertible_of_toSkeleton_eq hX).of_iso e) b.out
    exact endScalar_smul_id k (id_nonzero _) _

variable [IsFusion k C]

/-- Braiding coefficients with one class multiply over the group of invertible objects. -/
theorem braidingCoefficient_mul (b : SimpleClass C) {g g' : InvertibleClasses C} {s s' : kˣ}
    (h : braidingCoefficient k b g = s) (h' : braidingCoefficient k b g' = s') :
    braidingCoefficient k b (g * g') = ((s * s' : kˣ) : k) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hg := toSkeleton_fromSkeleton_obj (g : Skeleton C)
  have hg' := toSkeleton_fromSkeleton_obj (g' : Skeleton C)
  refine (braidingCoefficient_eq_iff b
    (X := (fromSkeleton C).obj (g : Skeleton C) ⊗ (fromSkeleton C).obj (g' : Skeleton C))
    (by rw [Skeleton.toSkeleton_tensorObj, hg, hg', Units.val_mul]) _).2 ?_
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, (braidingCoefficient_eq_iff b hg s).1 h]
  simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, (braidingCoefficient_eq_iff b hg' s').1 h']
  simp [MonoidalLinear.whiskerLeft_smul, smul_smul]

/-- In a modular category a simple object whose double braidings with the simple objects are
scalars is determined by these scalars, whatever the field. -/
theorem eq_of_doubleBraiding_eq [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hC : IsModular k θ)
    {a a' : SimpleClass C} (s : SimpleClass C → k)
    (h : ∀ b : SimpleClass C,
      (β_ a.out b.out).hom ≫ (β_ b.out a.out).hom = s b • 𝟙 (a.out ⊗ b.out))
    (h' : ∀ b : SimpleClass C,
      (β_ a'.out b.out).hom ≫ (β_ b.out a'.out).hom = s b • 𝟙 (a'.out ⊗ b.out)) : a = a' := by
  obtain ⟨⟨-, hθ⟩, hfin, hS⟩ := hC
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  classical
  have row : ∀ {x : SimpleClass C}, (∀ b : SimpleClass C,
      (β_ x.out b.out).hom ≫ (β_ b.out x.out).hom = s b • 𝟙 (x.out ⊗ b.out)) →
      ∀ b, sMatrix k θ x b = ribbonScalarDim k θ x.out * (s b * ribbonScalarDim k θ b.out) := by
    intro x hx b
    rw [sMatrix, sPairing, hx b, ribbonTrace_smul, endScalar_smul IsFusion.unit_end]
    change s b * endScalar k (ribbonDim θ (x.out ⊗ b.out)) = _
    rw [ribbonDim_tensor hθ.1, endScalar_comp IsFusion.unit_end]
    simp only [ribbonScalarDim]
    ring
  have zero := fun v => hS.separatingLeft.eq_zero_of_vecMul_eq_zero (v := v)
  have dim : ∀ {x : SimpleClass C}, (∀ b : SimpleClass C,
      (β_ x.out b.out).hom ≫ (β_ b.out x.out).hom = s b • 𝟙 (x.out ⊗ b.out)) →
      ribbonScalarDim k θ x.out ≠ 0 := by
    intro x hx h0
    have := zero (Pi.single x 1) (by ext b; simp [row hx b, h0])
    simpa using congrFun this x
  by_contra hne
  have h0 := zero (Pi.single a (ribbonScalarDim k θ a'.out) -
    Pi.single a' (ribbonScalarDim k θ a.out)) (by
      ext b
      simp [Matrix.sub_vecMul, row h b, row h' b]
      ring)
  exact dim h' (by simpa [Pi.single_eq_of_ne hne] using congrFun h0 a)

variable {G : Type w'} [CommGroup G]

/-- An invertible simple object realises `χ` by its double braidings exactly when its class in the
group of invertible objects does so by its braiding coefficients. -/
theorem isInvertible_and_doubleBraiding_iff (γ : FusionGrading k G C) (χ : G →* kˣ)
    (a : SimpleClass C) :
    (IsInvertible a.out ∧ ∀ b : SimpleClass C,
      (β_ a.out b.out).hom ≫ (β_ b.out a.out).hom =
        ((χ (γ.deg b) : kˣ) : k) • 𝟙 (a.out ⊗ b.out)) ↔
      ∃ g : InvertibleClasses C, toSkeleton a.out = (g : Skeleton C) ∧
        ∀ b : SimpleClass C, braidingCoefficient k b g = χ (γ.deg b) := by
  constructor
  · rintro ⟨ha, h⟩
    obtain ⟨g, hg⟩ := (isUnit_toSkeleton_iff _).2 ((exists_exactPairing_isIso_iff _).1 ha)
    exact ⟨g, hg.symm, fun b => (braidingCoefficient_eq_iff b hg.symm _).2 (h b)⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨isInvertible_of_toSkeleton_eq hg, fun b => (braidingCoefficient_eq_iff b hg _).1 (h b)⟩

variable (k) in
omit [BraidedCategory C] in
include k in
/-- An invertible class is the class of the representative of a simple class. -/
theorem exists_simpleClass_toSkeleton (g : InvertibleClasses C) :
    ∃ a : SimpleClass C, toSkeleton a.out = (g : Skeleton C) := by
  have := IsFusion.simple_unit k C
  have hg := toSkeleton_fromSkeleton_obj (g : Skeleton C)
  have := simple_tensor (isInvertible_of_toSkeleton_eq hg) (𝟙_ C)
  have := Simple.of_iso (ρ_ ((fromSkeleton C).obj (g : Skeleton C))).symm
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso ((fromSkeleton C).obj (g : Skeleton C))
  exact ⟨_, (congr_toSkeleton_of_iso e).trans hg⟩

/-- In a modular category every character of `G` is realised by an invertible simple object with a
property `R` exactly when the characters map onto a group of such objects. -/
theorem forall_exists_iff_exists_subgroup [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hC : IsModular k θ) (γ : FusionGrading k G C) (R : (G →* kˣ) → SimpleClass C → Prop) :
    (∀ χ : G →* kˣ, ∃ a : SimpleClass C,
      (IsInvertible a.out ∧ ∀ b : SimpleClass C, (β_ a.out b.out).hom ≫ (β_ b.out a.out).hom =
        ((χ (γ.deg b) : kˣ) : k) • 𝟙 (a.out ⊗ b.out)) ∧ R χ a) ↔
    ∃ (H : Subgroup (InvertibleClasses C)) (e : (G →* kˣ) →* H), Function.Surjective e ∧
      ∀ χ : G →* kˣ, (∀ b : SimpleClass C, braidingCoefficient k b (e χ) = χ (γ.deg b)) ∧
        ∃ a : SimpleClass C, toSkeleton a.out = ((e χ : InvertibleClasses C) : Skeleton C) ∧
          R χ a := by
  simp only [isInvertible_and_doubleBraiding_iff]
  constructor
  · intro h
    choose t ht hR using h
    choose g hg hχ using ht
    have uniq : ∀ {χ : G →* kˣ} {x y : InvertibleClasses C},
        (∀ b : SimpleClass C, braidingCoefficient k b x = χ (γ.deg b)) →
        (∀ b : SimpleClass C, braidingCoefficient k b y = χ (γ.deg b)) → x = y := by
      intro χ x y hx hy
      obtain ⟨a, ha⟩ := exists_simpleClass_toSkeleton k x
      obtain ⟨a', ha'⟩ := exists_simpleClass_toSkeleton k y
      have := eq_of_doubleBraiding_eq hC (fun b => ((χ (γ.deg b) : kˣ) : k))
        (fun b => (braidingCoefficient_eq_iff b ha _).1 (hx b))
        (fun b => (braidingCoefficient_eq_iff b ha' _).1 (hy b))
      exact Units.ext (ha.symm.trans (this ▸ ha'))
    let e : (G →* kˣ) →* InvertibleClasses C := MonoidHom.mk' g fun χ ψ =>
      uniq (hχ (χ * ψ)) fun b => braidingCoefficient_mul b (hχ χ b) (hχ ψ b)
    exact ⟨e.range, e.rangeRestrict, e.rangeRestrict_surjective,
      fun χ => ⟨hχ χ, t χ, hg χ, hR χ⟩⟩
  · rintro ⟨H, e, -, h⟩ χ
    obtain ⟨hχ, a, ha, hR⟩ := h χ
    exact ⟨a, ⟨_, ha, hχ⟩, hR⟩

end FurtherTheory
