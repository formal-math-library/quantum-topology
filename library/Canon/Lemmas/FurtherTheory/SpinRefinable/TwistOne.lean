/-
Gradings of a modular category whose braiding characters are realised with twist one.
-/
import Canon.Lemmas.FurtherTheory.SpinRefinable.Refinable
import Canon.Lemmas.TensorCat.TwistCentralizeSimple
import Canon.Lemmas.TensorCat.UniversalGrading.Factorization
import Canon.Lemmas.TensorCat.UniversalGrading.InvertibleDual

/-!
# Gradings with realisers of twist one

Let a modular category over an algebraically closed field of characteristic zero be graded by a
finite abelian group.  Every character of the group is the double braiding with an invertible
object, and when all these objects have twist one they lie in trivial degree, so that the category
is refinable with trivial spin character.

* `FurtherTheory.deg_eq_mul_of_fusionCoeff_ne_zero`: degrees multiply on the fusion rule.
* `FurtherTheory.exists_invertibleClass_of_character`: every character of the group of degrees is
  the double braiding with an invertible class.
* `FurtherTheory.isSpinRefinable_one_of_twistScalar_eq_one`: the refinable grading.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open ReshetikhinTuraev (RealisesCharacter IsSpinRefinable)

namespace FurtherTheory

universe w w' v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] {G : Type w'}

/-- The degree of a class in the fusion rule of two others is the product of their degrees. -/
theorem deg_eq_mul_of_fusionCoeff_ne_zero [Group G] (γ : FusionGrading k G C)
    (x y z : SimpleClass C) (h : fusionCoeff k x.out y.out z.out ≠ 0) :
    γ.deg z = γ.deg x * γ.deg y := by
  obtain ⟨f, hf⟩ : ∃ f : z.out ⟶ x.out ⊗ y.out, f ≠ 0 := by
    by_contra! h0
    have : Subsingleton (z.out ⟶ x.out ⊗ y.out) := ⟨fun f g => (h0 f).trans (h0 g).symm⟩
    exact h Module.finrank_zero_of_subsingleton
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨D⟩ := nonempty_decomposition_out k (x.out ⊗ y.out)
  obtain ⟨j, hj⟩ : ∃ j, f ≫ D.π j ≠ 0 := by
    by_contra! h0
    apply hf
    rw [← Category.comp_id f, ← D.total, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, h0 j, zero_comp]
  have := isIso_of_hom_simple hj
  have hr : Retract z.out (x.out ⊗ y.out) :=
    ⟨(f ≫ D.π j) ≫ D.ι j, D.π j ≫ inv (f ≫ D.π j), by
      rw [Category.assoc, ← Category.assoc (D.ι j), D.ι_π, Category.id_comp, IsIso.hom_inv_id]⟩
  have h' := γ.deg_eq_mul x.out y.out z.out ⟨hr⟩
  rwa [SimpleClass.mk_out, SimpleClass.mk_out, SimpleClass.mk_out] at h'

variable [IsAlgClosed k] [CharZero k] [BraidedCategory C] [RightRigidCategory C] [CommGroup G]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- In a graded modular category every character of the group of degrees is the double braiding
with an invertible class. -/
theorem exists_invertibleClass_of_character (hC : IsModular k θ) (γ : FusionGrading k G C)
    (χ : G →* kˣ) :
    ∃ g : InvertibleClasses C, ∀ b : SimpleClass C, braidingCharacter k b g = χ (γ.deg b) := by
  have hM : HasTrivialMugerCenter C :=
    ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ hC.1 fun X _ =>
      IsLocallyFinite.bijective_algebraMap_end k X).1 hC).2
  obtain ⟨U, _, d, hd, hmul, hone, -⟩ := exists_universalDegree.{w, w'} k (C := C)
  obtain ⟨π, hπ, -⟩ := exists_unique_monoidHom_of_degree k d hd hmul (fun a => (hone a).1) γ.deg
    (deg_eq_mul_of_fusionCoeff_ne_zero γ)
  obtain ⟨e, he⟩ := exists_mulEquiv_monoidHom_of_universalDegree k hM d hd hmul hone
  have := finite_units_skeleton k (C := C)
  have : Finite (InvertibleClasses C) := this
  have : NeZero (Monoid.exponent (InvertibleClasses C) : k) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  refine ⟨CommGroup.monoidHomMonoidHomEquiv (InvertibleClasses C) k
    ((χ.comp π).comp e.symm.toMonoidHom), fun b => ?_⟩
  have hb : braidingCharacter k b = e (d b) := MonoidHom.ext fun g => Units.ext (he b g).symm
  rw [hb, CommGroup.apply_monoidHomMonoidHomEquiv]
  simp [hπ]

/-- A graded modular category is refinable with trivial spin character as soon as every object
realising a character of the finite group of degrees has twist one. -/
theorem isSpinRefinable_one_of_twistScalar_eq_one [Finite G] (hC : IsModular k θ)
    {γ : FusionGrading k G C}
    (hγ : ∀ (χ : G →* kˣ) (a : SimpleClass C), RealisesCharacter k γ χ a →
      twistScalar k θ a.out = 1) : IsSpinRefinable k θ γ 1 := by
  have : NeZero (Monoid.exponent G : k) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have hsep : ∀ g : G, (∀ χ : G →* kˣ, χ g = 1) → g = 1 := fun g hg => by
    by_contra hne
    obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G k hne
    exact hχ (hg χ)
  have key : ∀ (χ : G →* kˣ) (g : InvertibleClasses C),
      (∀ b, braidingCharacter k b g = χ (γ.deg b)) → ∀ a : SimpleClass C, IsInvertible a.out →
        toSkeleton a.out = (g : Skeleton C) → RealisesCharacter k γ χ a := fun χ g hg a ha hag =>
    ⟨ha, fun b => by rw [braidingCharacter_spec k b hag, hg]⟩
  refine ⟨hC, ⟨one_mul 1, hsep⟩, fun χ => ?_⟩
  obtain ⟨g, hg⟩ := exists_invertibleClass_of_character hC γ χ
  obtain ⟨a, hag, ha⟩ := exists_simpleClass_invertible k g
  have hχ := key χ g hg a ha hag
  refine ⟨a, hχ, hsep _ fun ψ => ?_, (hγ χ a hχ).trans (by rw [map_one, Units.val_one])⟩
  obtain ⟨h, hh⟩ := exists_invertibleClass_of_character hC γ ψ
  obtain ⟨b, hbh, hb⟩ := exists_simpleClass_invertible k h
  have hψ := key ψ h hh b hb hbh
  have hcen : Centralize b.out a.out := by
    refine IsTwist.centralize_of_twistScalar_eq_mul k hC.1.2.1 b.out a.out fun z hz => ?_
    have := hb.simple_tensor_left k a.out
    obtain ⟨f, hf⟩ : ∃ f : z.out ⟶ b.out ⊗ a.out, f ≠ 0 := by
      by_contra! h0
      have : Subsingleton (z.out ⟶ b.out ⊗ a.out) := ⟨fun f g => (h0 f).trans (h0 g).symm⟩
      exact hz Module.finrank_zero_of_subsingleton
    have := IsLocallyFinite.hasKernels k C
    have := isIso_of_hom_simple hf
    rw [hγ χ a hχ, hγ ψ b hψ, hγ (ψ * χ) z, one_mul]
    refine key (ψ * χ) (h * g) (fun x => by rw [map_mul, hh, hg, MonoidHom.mul_apply]) z
      ((hb.tensor ha).of_iso (asIso f).symm) ?_
    rw [congr_toSkeleton_of_iso (asIso f), Skeleton.toSkeleton_tensorObj, hbh, hag, Units.val_mul]
  have h1 := hψ.2 a
  rw [show (β_ b.out a.out).hom ≫ (β_ a.out b.out).hom = 𝟙 _ from hcen] at h1
  have := hb.simple_tensor_left k a.out
  refine Units.ext (smul_id_inj (id_nonzero (b.out ⊗ a.out)) ?_).symm
  rw [← h1, Units.val_one, one_smul]

end FurtherTheory
