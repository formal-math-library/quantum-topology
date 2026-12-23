/-
Additive maps on the Grothendieck ring: a function on objects that is additive on short exact
sequences, also after tensoring with objects on both sides, descends to the Grothendieck ring.
In a semisimple multitensor category this applies to the dimensions of the spaces of morphisms
from a fixed object.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.Grothendieck
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.Semisimple.Projective
import Mathlib.CategoryTheory.Adjunction.Limits

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace GrothendieckRing

section Lift

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- A function on objects that is invariant under isomorphism and additive on the short exact
sequences obtained from short exact sequences by tensoring with objects on both sides induces
an additive map on the Grothendieck ring. -/
theorem exists_addMonoidHom_of_shortExact {A : Type*} [AddCommGroup A] (φ : C → A)
    (hiso : ∀ X Y : C, Nonempty (X ≅ Y) → φ X = φ Y)
    (hex : ∀ S : ShortComplex C, S.ShortExact → ∀ U V : C,
      φ ((U ⊗ S.X₂) ⊗ V) = φ ((U ⊗ S.X₁) ⊗ V) + φ ((U ⊗ S.X₃) ⊗ V)) :
    ∃ m : GrothendieckRing C →+ A, ∀ X : C, m (mk X) = φ X := by
  let φ' : Skeleton C → A := fun x => φ ((fromSkeleton C).obj x)
  have hφ' : ∀ X : C, φ' (toSkeleton X) = φ X := fun X =>
    hiso _ _ ⟨fromSkeletonToSkeletonIso X⟩
  let M : MonoidAlgebra ℤ (Skeleton C) →+ A :=
    (Finsupp.liftAddHom fun x => zmultiplesHom A (φ' x)).comp
      MonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have hM : ∀ x : Skeleton C, M (MonoidAlgebra.of ℤ _ x) = φ' x := by
    intro x
    simp [M]
  have hof : ∀ U X V : C, MonoidAlgebra.of ℤ _ (toSkeleton U) *
      MonoidAlgebra.of ℤ _ (toSkeleton X) * MonoidAlgebra.of ℤ _ (toSkeleton V) =
      MonoidAlgebra.of ℤ _ (toSkeleton ((U ⊗ X) ⊗ V)) := by
    intro U X V
    rw [← map_mul, ← map_mul, ← Skeleton.toSkeleton_tensorObj, ← Skeleton.toSkeleton_tensorObj]
  have hrel : ∀ a b, GrothendieckRing.Rel C a b → ∀ x y, M (x * a * y) = M (x * b * y) := by
    rintro _ _ ⟨S, hS, rfl, rfl⟩ x y
    induction x using MonoidAlgebra.induction_on with
    | of u =>
      induction y using MonoidAlgebra.induction_on with
      | of v =>
        obtain ⟨U, rfl⟩ : ∃ U, toSkeleton U = u := ⟨_, toSkeleton_fromSkeleton_obj u⟩
        obtain ⟨V, rfl⟩ : ∃ V, toSkeleton V = v := ⟨_, toSkeleton_fromSkeleton_obj v⟩
        rw [mul_add, add_mul, map_add, hof, hof, hof, hM, hM, hM, hφ', hφ', hφ', hex S hS]
      | add y y' hy hy' => rw [mul_add, mul_add, map_add, map_add, hy, hy']
      | smul r y hy => rw [mul_smul_comm, mul_smul_comm, map_zsmul, map_zsmul, hy]
    | add x x' hx hx' =>
      rw [add_mul, add_mul, add_mul, add_mul, map_add, map_add, hx, hx']
    | smul r x hx =>
      rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, map_zsmul, map_zsmul,
        hx]
  have hRel : ∀ a b, RingQuot.Rel (GrothendieckRing.Rel C) a b →
      ∀ x y, M (x * a * y) = M (x * b * y) := by
    intro a b h
    induction h with
    | of h => exact hrel _ _ h
    | add_left _ ih =>
      intro x y
      rw [mul_add, add_mul, mul_add, add_mul, map_add, map_add, ih]
    | mul_left _ ih =>
      intro x y
      rw [← mul_assoc, ← mul_assoc, mul_assoc _ _ y, mul_assoc _ _ y, ih]
    | mul_right _ ih =>
      intro x y
      rw [← mul_assoc, ← mul_assoc, ih]
  let f : GrothendieckRing C → A := fun q =>
    Quot.lift M (fun a b h => by simpa using hRel a b h 1 1)
      (q : RingQuot (GrothendieckRing.Rel C)).toQuot
  have hf : ∀ a, f (ofMonoidAlgebra a) = M a := by
    intro a
    simp only [f, ofMonoidAlgebra, RingQuot.mkRingHom_def]
    rfl
  refine ⟨{ toFun := f, map_zero' := ?_, map_add' := ?_ }, fun X => ?_⟩
  · rw [← map_zero ofMonoidAlgebra, hf, map_zero]
  · intro x y
    obtain ⟨a, rfl⟩ := ofMonoidAlgebra_surjective x
    obtain ⟨b, rfl⟩ := ofMonoidAlgebra_surjective y
    rw [← map_add, hf, hf, hf, map_add]
  · change f (ofMonoidAlgebra _) = _
    rw [hf, hM, hφ']

end Lift

section Multiplicity

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] [IsSemisimple C]

/-- In a semisimple multitensor category the dimension of the space of morphisms from a fixed
object `Z` is additive on the Grothendieck ring: there is an additive map on the Grothendieck
ring with the value `dim Hom(Z, Y)` on the class of every object `Y`. -/
theorem exists_addMonoidHom_finrank_hom (Z : C) :
    ∃ m : GrothendieckRing C →+ ℤ, ∀ Y : C, m (mk Y) = (Module.finrank k (Z ⟶ Y) : ℤ) := by
  let := IsLocallyFinite.toAbelian k C
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have hiso : ∀ X Y : C, Nonempty (X ≅ Y) →
      (Module.finrank k (Z ⟶ X) : ℤ) = Module.finrank k (Z ⟶ Y) := by
    rintro X Y ⟨e⟩
    rw [(Linear.homCongr k (Iso.refl Z) e).finrank_eq]
  have hadd : ∀ X Y : C, (Module.finrank k (Z ⟶ X ⊞ Y) : ℤ) =
      Module.finrank k (Z ⟶ X) + Module.finrank k (Z ⟶ Y) := by
    intro X Y
    let e : (Z ⟶ X ⊞ Y) ≃ₗ[k] (Z ⟶ X) × (Z ⟶ Y) :=
      { toFun := fun f => (f ≫ biprod.fst, f ≫ biprod.snd)
        invFun := fun p => biprod.lift p.1 p.2
        map_add' := fun f g => by simp
        map_smul' := fun c f => by simp
        left_inv := fun f => by
          apply biprod.hom_ext <;> simp
        right_inv := fun p => by simp }
    rw [e.finrank_eq, Module.finrank_prod]
    norm_cast
  refine exists_addMonoidHom_of_shortExact (fun Y => (Module.finrank k (Z ⟶ Y) : ℤ)) hiso ?_
  intro S hS U V
  have h1 : PreservesFiniteLimits (tensorLeft U) := by
    have : PreservesLimitsOfSize.{0, 0} (tensorLeft U) :=
      (tensorLeftAdjunction U (Uᘁ)).rightAdjoint_preservesLimits
    exact ⟨fun J _ _ => inferInstance⟩
  have h2 : PreservesFiniteColimits (tensorLeft U) := by
    have : PreservesColimitsOfSize.{0, 0} (tensorLeft U) :=
      (tensorLeftAdjunction (ᘁU) U).leftAdjoint_preservesColimits
    exact ⟨fun J _ _ => inferInstance⟩
  have h3 : PreservesFiniteLimits (tensorRight V) := by
    have : PreservesLimitsOfSize.{0, 0} (tensorRight V) :=
      (tensorRightAdjunction (ᘁV) V).rightAdjoint_preservesLimits
    exact ⟨fun J _ _ => inferInstance⟩
  have h4 : PreservesFiniteColimits (tensorRight V) := by
    have : PreservesColimitsOfSize.{0, 0} (tensorRight V) :=
      (tensorRightAdjunction V (Vᘁ)).leftAdjoint_preservesColimits
    exact ⟨fun J _ _ => inferInstance⟩
  have h5 : PreservesFiniteLimits (tensorLeft U ⋙ tensorRight V) :=
    comp_preservesFiniteLimits _ _
  have h6 : PreservesFiniteColimits (tensorLeft U ⋙ tensorRight V) :=
    comp_preservesFiniteColimits _ _
  exact CategoryTheory.Semisimple.map_shortExact_of_map_biprod IsSemisimple.isSemisimpleObject
    (fun Y => (Module.finrank k (Z ⟶ Y) : ℤ)) hiso hadd _
    (hS.map_of_exact (tensorLeft U ⋙ tensorRight V))

end Multiplicity

end GrothendieckRing

end TensorCat
