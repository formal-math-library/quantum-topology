/-
The constant homomorphism to the Morita bicategory, read through an extension of scalars.
-/
import Canon.AlgebraicTopology.TQFT.Extended.OnceExtended
import Canon.Bordism.Bicategory
import Canon.Lemmas.CategoryTheory.ConstMonoidal
import Canon.Lemmas.HandleCalculus.ExtendedRestriction.EndSwap
import Canon.Lemmas.Morita.EndUnit
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# The constant homomorphism and extensions of scalars

Over a commutative ring `k` the constant homomorphism to the Morita bicategory has the value `k` on
closed manifolds and the identity on bordisms, compatibly with disjoint unions.  An extension of
scalars from `k` preserves this and the symmetry.  Modules over a ring with zero divisors are not
the vector spaces over a field, whatever the functor that reads them.

## Main results

* `HandleCalculus.ScalarExtension.constValuesIso_isMonoidal`
* `HandleCalculus.ScalarExtension.μ_map_endSwap`
* `HandleCalculus.ScalarExtension.eq_zero_or_eq_zero_of_fullyFaithful`
-/

open CategoryTheory CategoryTheory.Bicategory Functor.LaxMonoidal Morita Morita.Alg2
open scoped TensorProduct

noncomputable section

set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 4000000

namespace HandleCalculus.ScalarExtension

universe u

section Constant

variable {k : Type u} [CommRing k] (m : ℕ)

/-- The category of closed manifolds and bordisms, as the endomorphisms of the empty manifold. -/
abbrev Closed (m : ℕ) :=
  EndMonoidal (BordismB.BordismBicat m).monoidal.tensorUnit.unit

variable (k) in
/-- The restriction of the constant homomorphism to closed manifolds, in modules. -/
abbrev constValues : Closed m ⥤ ModuleCat.{u} k :=
  OnceExtendedTFT.restriction (constHom k (BordismB.BordismBicat m)) ⋙ unitValues k

/-- The constant value is the unit. -/
def constRestrictionIso (f : Closed m) :
    (OnceExtendedTFT.restriction (constHom k (BordismB.BordismBicat m))).obj f ≅ 𝟙 (ground k) :=
  show 𝟙 (ground k) ≫ 𝟙 (ground k) ≫ 𝟙 (ground k) ≅ 𝟙 (ground k) from λ_ _ ≪≫ λ_ _

variable (k) in
/-- The trivial theory: every closed manifold has value `k` and every bordism the identity. -/
abbrev trivialTheory : Closed m ⥤ ModuleCat.{u} k :=
  (Functor.const _).obj (MonoidalCategoryStruct.tensorUnit _)

instance : (trivialTheory k m).Monoidal :=
  Functor.constUnitMonoidalB _

/-- The constant homomorphism restricts to the trivial theory. -/
def constValuesIso : constValues k m ≅ trivialTheory k m :=
  NatIso.ofComponents
    (fun f => (endValues k).mapIso (constRestrictionIso m f) ≪≫ Iso.refl _)
    (fun {f g} η => by
      have : (OnceExtendedTFT.restriction (constHom k (BordismB.BordismBicat m))).map η ≫
          (constRestrictionIso m g).hom = (constRestrictionIso m f).hom := by
        change 𝟙 (ground k) ◁ 𝟙 (𝟙 (ground k)) ▷ 𝟙 (ground k) ≫
          ((λ_ _).hom ≫ (λ_ _).hom) = (λ_ _).hom ≫ (λ_ _).hom
        simp
      change (endValues k).map _ ≫ ((endValues k).map _ ≫ 𝟙 _) =
        ((endValues k).map _ ≫ 𝟙 _) ≫ 𝟙 _
      exact ((congrArg ((endValues k).map _ ≫ ·) (Category.comp_id _)).trans
        ((((endValues k).map_comp _ _).symm.trans (congrArg (endValues k).map this)).trans
          ((Category.comp_id _).symm.trans (Category.comp_id _).symm))))

variable {m}

/-- The marked element of a value of the constant homomorphism. -/
def constBase (f : Closed m) : (constValues k m).obj f :=
  Based.base (f := 𝟙 (ground k) ≫ 𝟙 (ground k) ≫ 𝟙 (ground k))

/-- The marked element is the number one. -/
theorem constValuesIso_base (f : Closed m) :
    (constValuesIso m).hom.app f (constBase f) = (1 : k) :=
  Preserves.map_base (η := (λ_ (𝟙 (ground k) ≫ 𝟙 (ground k)) ≪≫ λ_ (𝟙 (ground k))).hom)

/-- The marked element spans the value. -/
theorem exists_smul_constBase (f : Closed m) (x : (constValues k m).obj f) :
    ∃ a : k, a • (constBase f : (constValues k m).obj f) = x := by
  obtain ⟨a, ha⟩ := Cyclic.exists_lsmul (f := 𝟙 (ground k) ≫ 𝟙 (ground k) ≫ 𝟙 (ground k)) x
  exact ⟨a, (lsmul_eq (𝟙 (ground k) ≫ 𝟙 (ground k) ≫ 𝟙 (ground k)) a _).symm.trans ha⟩

/-- The unit comparison gives the marked element. -/
theorem constValues_ε :
    ε (constValues k m) (1 : k) = constBase (MonoidalCategoryStruct.tensorUnit _) :=
  Preserves.map_base (η := (Iso.refl (𝟙 (ground k)) ≪≫ (λ_ (𝟙 (ground k))).symm ≪≫
    whiskerLeftIso (𝟙 (ground k)) (λ_ (𝟙 (ground k))).symm).hom)

/-- The tensor comparison carries marked elements to the marked element. -/
theorem constValues_μ (f g : Closed m) :
    μ (constValues k m) f g (constBase f ⊗ₜ[k] constBase g) =
      constBase (MonoidalCategoryStruct.tensorObj f g) := by
  exact Preserves.map_base
    (η := (α_ (𝟙 (ground k)) (𝟙 (ground k) ≫ 𝟙 (ground k)) _ ≪≫
      whiskerLeftIso (𝟙 (ground k))
        (α_ (𝟙 (ground k)) (𝟙 (ground k)) (𝟙 (ground k) ≫ 𝟙 (ground k) ≫ 𝟙 (ground k)) ≪≫
          whiskerLeftIso (𝟙 (ground k)) ((α_ _ _ _).symm ≪≫
            whiskerRightIso (ρ_ (𝟙 (ground k))) (𝟙 (ground k) ≫ 𝟙 (ground k)) ≪≫ λ_ _) ≪≫
          (α_ _ _ _).symm)).hom ≫
      𝟙 (ground k) ◁ (λ_ (𝟙 (ground k))).hom ▷ 𝟙 (ground k))

/-- The identification with the trivial theory is monoidal. -/
theorem constValuesIso_isMonoidal :
    NatTrans.IsMonoidal (constValuesIso (k := k) m).hom where
  unit := ModuleCat.hom_ext (LinearMap.ext_ring
    ((congrArg ((constValuesIso m).hom.app _) constValues_ε).trans (constValuesIso_base _)))
  tensor f g := ModuleCat.hom_ext (TensorProduct.ext' fun x y => by
    obtain ⟨a, rfl⟩ := exists_smul_constBase f x
    obtain ⟨b, rfl⟩ := exists_smul_constBase g y
    have e : (a • constBase (k := k) f) ⊗ₜ[k] (b • constBase (k := k) g) =
        (a * b) • (constBase (k := k) f ⊗ₜ[k] constBase (k := k) g) :=
      TensorProduct.smul_tmul_smul a b _ _
    have key : (constValuesIso (k := k) m).hom.app (MonoidalCategoryStruct.tensorObj f g)
          (μ (constValues k m) f g (constBase f ⊗ₜ[k] constBase g)) =
        (id ((constValuesIso (k := k) m).hom.app f (constBase f)) : k) *
          (id ((constValuesIso (k := k) m).hom.app g (constBase g)) : k) :=
      ((congrArg ((constValuesIso (k := k) m).hom.app _) (constValues_μ f g)).trans
        (constValuesIso_base _)).trans
        (((one_mul (1 : k)).symm).trans (congrArg₂ (· * ·)
          (constValuesIso_base (k := k) f).symm (constValuesIso_base (k := k) g).symm))
    exact (congrArg _ e).trans (((LinearMap.map_smul _ _ _).trans
      (congrArg ((a * b) • ·) key)).trans
        (((MonoidalCategoryStruct.tensorHom ((constValuesIso (k := k) m).hom.app f)
          ((constValuesIso (k := k) m).hom.app g) ≫ μ (trivialTheory k m) f g).hom.map_smul
            (a * b) (constBase f ⊗ₜ[k] constBase g)).symm.trans (congrArg _ e).symm)))

end Constant

section Unit

open MonoidalCategory

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- A monoidal functor keeps the product of two maps to the unit. -/
theorem tensor_toUnit {a b : C} (u : a ⟶ 𝟙_ C) (v : b ⟶ 𝟙_ C) :
    μ F a b ≫ F.map ((u ⊗ₘ v) ≫ (λ_ (𝟙_ C)).hom) ≫ Functor.OplaxMonoidal.η F =
      ((F.map u ≫ Functor.OplaxMonoidal.η F) ⊗ₘ (F.map v ≫ Functor.OplaxMonoidal.η F)) ≫
        (λ_ (𝟙_ D)).hom := by
  rw [F.map_comp, Category.assoc, ← μ_natural_assoc, Functor.Monoidal.map_leftUnitor,
    Category.assoc, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    ← MonoidalCategory.leftUnitor_naturality]
  rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc]
  simp

variable {A B : Type*} [Category A] [MonoidalCategory A] [Category B] [MonoidalCategory B]
  (R : A ⥤ B) [R.Monoidal] (U : B ⥤ C) [U.Monoidal]

/-- The condition on the unit for a composite with a monoidal functor. -/
theorem unit_comp (x : U.obj (R.obj (𝟙_ A)) ⟶ 𝟙_ C) (hx : ε (R ⋙ U) ≫ x = 𝟙 _) :
    ε (R ⋙ (U ⋙ F)) ≫ F.map x ≫ Functor.OplaxMonoidal.η F = 𝟙 _ := by
  rw [Functor.LaxMonoidal.comp_ε, Category.assoc] at hx
  simp only [Functor.LaxMonoidal.comp_ε, Functor.comp_map, Category.assoc,
    ← Functor.map_comp_assoc, hx, CategoryTheory.Functor.map_id, Category.id_comp,
    Functor.Monoidal.ε_η]

/-- The condition on tensor products for a composite with a monoidal functor. -/
theorem tensor_comp (a b : A) (z : U.obj (R.obj (a ⊗ b)) ⟶ 𝟙_ C) (u : U.obj (R.obj a) ⟶ 𝟙_ C)
    (v : U.obj (R.obj b) ⟶ 𝟙_ C) (hz : μ (R ⋙ U) a b ≫ z = (u ⊗ₘ v) ≫ (λ_ (𝟙_ C)).hom) :
    μ (R ⋙ (U ⋙ F)) a b ≫ F.map z ≫ Functor.OplaxMonoidal.η F =
      ((F.map u ≫ Functor.OplaxMonoidal.η F) ⊗ₘ (F.map v ≫ Functor.OplaxMonoidal.η F)) ≫
        (λ_ (𝟙_ D)).hom := by
  rw [Functor.LaxMonoidal.comp_μ, Category.assoc] at hz
  simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, hz]
  exact tensor_toUnit F u v

end Unit

section Scalars

open MonoidalCategory

variable {K L : Type} [CommRing K] [CommRing L] (f : K →+* L)

/-- Extension of scalars preserves the symmetry. -/
theorem μ_map_braiding (M N : ModuleCat.{0} K) :
    μ (ModuleCat.extendScalars f) M N ≫ (ModuleCat.extendScalars f).map (β_ M N).hom =
      (β_ _ _).hom ≫ μ (ModuleCat.extendScalars f) N M := by
  let := f.toAlgebra
  have h : (ModuleCat.extendScalars f).map (β_ M N).hom ≫
      Functor.OplaxMonoidal.δ (ModuleCat.extendScalars f) N M =
      Functor.OplaxMonoidal.δ (ModuleCat.extendScalars f) M N ≫ (β_ _ _).hom :=
    ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).injective
      (ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl)
  rw [← cancel_mono (Functor.OplaxMonoidal.δ (ModuleCat.extendScalars f) N M), Category.assoc, h]
  simp

/-- Extension of scalars along a surjection that has a linear section is full. -/
theorem extendScalars_full (p : L → K) (hadd : ∀ x y, p (x + y) = p x + p y)
    (hsmul : ∀ a x, p (f a * x) = a * p x) (hp : ∀ x, f (p x) = x) :
    (ModuleCat.extendScalars.{0, 0, 0} f).Full := by
  let := f.toAlgebra
  let q : L →ₗ[K] K :=
    { toFun := p
      map_add' := hadd
      map_smul' := fun a x => (congrArg p (Algebra.smul_def a x)).trans (hsmul a x) }
  refine ⟨fun {M N} g => ?_⟩
  let g' : L ⊗[K] M →ₗ[L] L ⊗[K] N := g.hom
  let h : M →ₗ[K] N := (TensorProduct.lid K N).toLinearMap ∘ₗ q.rTensor N ∘ₗ
    g'.restrictScalars K ∘ₗ TensorProduct.mk K L M 1
  have hq : ∀ t : L ⊗[K] N, (1 : L) ⊗ₜ[K] (TensorProduct.lid K N (q.rTensor N t)) = t := fun t => by
    induction t with
    | zero => simp
    | tmul x n =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
      rw [← TensorProduct.smul_tmul, Algebra.smul_def]
      exact congrArg (· ⊗ₜ[K] n) ((mul_one _).trans (hp x))
    | add x y hx hy => rw [map_add, map_add, TensorProduct.tmul_add, hx, hy]
  exact ⟨ModuleCat.ofHom h, ModuleCat.ExtendScalars.hom_ext fun m => hq (g' (1 ⊗ₜ[K] m))⟩

/-- Every vector space is an extension of scalars. -/
theorem exists_extendScalars_iso {K L : Type} [CommRing K] [Field L] (f : K →+* L)
    (V : ModuleCat.{0} L) :
    ∃ ι : Type, Nonempty ((ModuleCat.extendScalars f).obj (ModuleCat.of K (ι →₀ K)) ≅ V) := by
  let := f.toAlgebra
  classical
  exact ⟨_, ⟨((TensorProduct.finsuppScalarRight K L L _).trans
    (Module.Basis.ofVectorSpace L V).repr.symm).toModuleIso⟩⟩

/-- The endomorphisms of the unit of the Morita bicategory of `K`, read as modules over `L`. -/
abbrev extendedValues :
    EndMonoidal (symMonBicat.{0} K).monoidal.tensorUnit.unit ⥤ ModuleCat.{0} L :=
  unitValues K ⋙ ModuleCat.extendScalars f

/-- The interchange, read as modules over `L`, is the symmetry. -/
theorem μ_map_endSwap
    (θ : (symMonBicat.{0} K).monoidal.tensorUnit.lApp (symMonBicat.{0} K).monoidal.tensorUnit.unit ≅
      (symMonBicat.{0} K).monoidal.tensorUnit.rApp (symMonBicat.{0} K).monoidal.tensorUnit.unit)
    (g h : EndMonoidal (symMonBicat.{0} K).monoidal.tensorUnit.unit) :
    μ (extendedValues f) g h ≫
        (extendedValues f).map ((symMonBicat.{0} K).monoidal.tensorUnit.endSwap θ g h).hom =
      (β_ ((extendedValues f).obj g) ((extendedValues f).obj h)).hom ≫
        μ (extendedValues f) h g := by
  have := endValues_isEquivalence K
  have : (unitValues K).Faithful := inferInstanceAs (endValues K).Faithful
  have hU : μ (unitValues K) g h ≫ (unitValues K).map
      ((symMonBicat.{0} K).monoidal.tensorUnit.endSwap θ g h).hom =
      (β_ _ _).hom ≫ μ (unitValues K) h g := by
    rw [endSwap_eq _ (unitValues K) _ (unitorsIso K)]
    exact endValues_map_endSwap K g h
  rw [Functor.comp_map, Functor.LaxMonoidal.comp_μ, Category.assoc, ← Functor.map_comp, hU,
    Functor.map_comp, ← Category.assoc, μ_map_braiding, Category.assoc,
    Functor.LaxMonoidal.comp_μ]
  rfl

end Scalars

section Domain

open MonoidalCategory

universe v w

/-- If modules over `K` and over a domain `L` are read fully faithfully from one monoidal category,
then `K` has no zero divisors either. -/
theorem eq_zero_or_eq_zero_of_fullyFaithful {E : Type w} [Category.{v} E] [MonoidalCategory E]
    {K L : Type u} [CommRing K] [CommRing L] [IsDomain L] (F : E ⥤ ModuleCat.{u} K) [F.Monoidal]
    [F.Full] [F.Faithful] (Φ : E ⥤ ModuleCat.{u} L) [Φ.Monoidal] [Φ.Full] [Φ.Faithful] {a b : K}
    (h : a * b = 0) : a = 0 ∨ b = 0 := by
  let s : K → (𝟙_ E ⟶ 𝟙_ E) := fun a => F.preimage (a • 𝟙 _)
  have hs : ∀ a, F.map (s a) = a • 𝟙 _ := fun a => F.map_preimage _
  have hne : ∀ a, s a = s 0 → a = 0 := fun a h => by
    have h1 : a • 𝟙 (F.obj (𝟙_ E)) = 0 := by rw [← hs, h, hs, zero_smul]
    have h2 := congrArg (fun g => (ε F ≫ g ≫ Functor.OplaxMonoidal.η F).hom (1 : K)) h1
    simpa [-ModuleCat.hom_comp] using h2
  have hzero : Φ.map (s 0) = 0 := by
    obtain ⟨c, hc⟩ := Φ.map_surjective (0 : Φ.obj (𝟙_ E) ⟶ Φ.obj (𝟙_ E))
    have : s 0 ≫ c = s 0 := F.map_injective (by rw [F.map_comp, hs]; simp)
    rw [← this, Φ.map_comp, hc, Limits.comp_zero]
  let r : (𝟙_ E ⟶ 𝟙_ E) → L := fun x => (ε Φ ≫ Φ.map x ≫ Functor.OplaxMonoidal.η Φ).hom (1 : L)
  have hr : ∀ x, Φ.map x = r x • 𝟙 _ := fun x => by
    have h1 : ε Φ ≫ Φ.map x ≫ Functor.OplaxMonoidal.η Φ = r x • 𝟙 _ :=
      ModuleCat.hom_ext (LinearMap.ext_ring (by simp [r]))
    have h2 := congrArg (fun g => Functor.OplaxMonoidal.η Φ ≫ g ≫ ε Φ) h1
    simpa using h2
  have h0 : r (s a) * r (s b) = 0 := by
    have h1 : s a ≫ s b = s 0 := F.map_injective (by
      rw [F.map_comp, hs, hs, hs]
      simp [smul_smul, mul_comm b a, h])
    have h2 := (congrArg Φ.map h1).trans hzero
    rw [Φ.map_comp, hr, hr] at h2
    have h3 := congrArg (fun g => (ε Φ ≫ g ≫ Functor.OplaxMonoidal.η Φ).hom (1 : L)) h2
    simpa [-ModuleCat.hom_comp, smul_smul, mul_comm] using h3
  exact (mul_eq_zero.1 h0).imp (fun h => hne a (Φ.map_injective (by rw [hr, h, hzero, zero_smul])))
    fun h => hne b (Φ.map_injective (by rw [hr, h, hzero, zero_smul]))

end Domain

end HandleCalculus.ScalarExtension

end
