/-
Group algebras of finite abelian groups as BP Hopf algebras.
-/
import Canon.Lemmas.CategoryTheory.BPHopf.RibbonUnit
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Group algebras as BP Hopf algebras

Let `z` be an element of square one of a finite abelian group `A`.  The group algebra `K[A]` is a BP
Hopf algebra among vector spaces: the ribbon morphism multiplies by `z`, the copairing is trivial,
the integral form is the coefficient of the unit and the integral element is the sum of the elements
of `A`.

## Main definitions

* `FurtherTheory.groupAlgebra`: the BP Hopf algebra `K[A]`.
* `FurtherTheory.groupAlgebraIso`: the isomorphism of vector spaces that a bijection gives.

## Main results

* `FurtherTheory.groupAlgebraIso_spec`: it respects everything but the product if the bijection
  respects the units, the inverses and the multiplications by the elements of square one.  The
  bijection `FurtherTheory.balancedDigits` between two groups of order nine does so.
-/

universe u

open CategoryTheory MonoidalCategory MonoidAlgebra TensorProduct
open scoped MonObj ComonObj HopfObj

noncomputable section

namespace FurtherTheory

variable (K : Type u) [Field K] {A B : Type u} [CommGroup A] [CommGroup B]

/-- An element of a group as a unit of the group algebra. -/
def groupUnit (z : A) : (MonoidAlgebra K A)ˣ where
  val := single z 1
  inv := single z⁻¹ 1
  val_inv := by simp [single_mul_single, one_def]
  inv_val := by simp [single_mul_single, one_def]

/-- The coefficient of the unit. -/
def unitCoeff (A : Type u) [CommGroup A] : MonoidAlgebra K A →ₗ[K] K :=
  Finsupp.lapply 1 ∘ₗ (coeffLinearEquiv K).toLinearMap

@[simp]
theorem unitCoeff_single [DecidableEq A] (a : A) (r : K) :
    unitCoeff K A (single a r) = if a = 1 then r else 0 := by
  simp [unitCoeff, Finsupp.single_apply]

/-- The sum of the elements of the group. -/
def total (A : Type u) [CommGroup A] [Fintype A] : MonoidAlgebra K A := ∑ a, single a 1

/-- The data of the group algebra with an element of square one as ribbon element. -/
def groupRibbonUnit [Fintype A] (z : A) (hz : z * z = 1) : RibbonUnit K (MonoidAlgebra K A) where
  v := groupUnit K z
  W := 1
  lam := unitCoeff K A
  Lam := total K A
  cocomm := LinearMap.congr_fun (f := (TensorProduct.comm K _ _).toLinearMap ∘ₗ Coalgebra.comul)
    (g := Coalgebra.comul) (by ext; simp)
  W_eq := by
    change 1 = _ * Coalgebra.comul (R := K) (single z⁻¹ (1 : K))
    simp [groupUnit, one_def, Algebra.TensorProduct.one_def, single_mul_single]
  W_comul := by simp
  W_antipode_left := by simp
  W_antipode_right := by simp
  counit_v := by simp [groupUnit]
  antipode_v := by
    simp [groupUnit, inv_eq_of_mul_eq_one_right hz]
  comul_lam := LinearMap.congr_fun (f := (TensorProduct.rid K _).toLinearMap ∘ₗ
      LinearMap.lTensor _ (unitCoeff K A) ∘ₗ Coalgebra.comul)
    (g := Algebra.linearMap K _ ∘ₗ unitCoeff K A) (by
      classical
      ext a : 2
      by_cases h : a = 1 <;> simp [h])
  Lam_mul := LinearMap.congr_fun (f := LinearMap.mulLeft K (total K A))
    (g := LinearMap.toSpanSingleton K _ (total K A) ∘ₗ Coalgebra.counit) (by
      ext a : 2
      simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.mulLeft_apply, total, Finset.sum_mul,
        single_mul_single, mul_one, LinearMap.toSpanSingleton_apply, counit_single,
        CommSemiring.counit_apply, one_smul]
      exact Fintype.sum_equiv (Equiv.mulRight a) _ _ fun _ => rfl)
  lam_Lam := by
    classical
    simp [total]
  antipode_Lam := by
    simp only [total, map_sum, antipode_single, HopfAlgebra.antipode_one]
    exact Fintype.sum_equiv (Equiv.inv A) _ _ fun _ => rfl
  antipode_antipode := LinearMap.congr_fun (f := HopfAlgebra.antipode K ∘ₗ HopfAlgebra.antipode K)
    (g := .id) (by ext; simp)
  lam_antipode := LinearMap.congr_fun (f := unitCoeff K A ∘ₗ HopfAlgebra.antipode K)
    (g := unitCoeff K A) (by classical ext; simp)

/-- The group algebra of a finite abelian group as a BP Hopf algebra among vector spaces, with an
element of square one as ribbon element. -/
def groupAlgebra [Fintype A] (z : A) (hz : z * z = 1) :
    BPHopfObj (ModuleCat.of K (MonoidAlgebra K A)) :=
  (groupRibbonUnit K z hz).bpHopf

variable [Fintype A] [Fintype B]

/-- The isomorphism of group algebras that a bijection gives. -/
def groupAlgebraIso (f : A ≃ B) :
    ModuleCat.of K (MonoidAlgebra K A) ≅ ModuleCat.of K (MonoidAlgebra K B) :=
  ((coeffLinearEquiv K).trans ((Finsupp.domLCongr f).trans (coeffLinearEquiv K).symm)).toModuleIso

attribute [local instance] moduleHopf

/-- A bijection that respects the units, the inverses and the multiplications by the elements of
square one gives an isomorphism that respects everything but the product. -/
theorem groupAlgebraIso_spec {z : A} {z' : B} (hz : z * z = 1) (hz' : z' * z' = 1) (f : A ≃ B)
    (h₁ : f 1 = 1) (h₂ : ∀ a, f a⁻¹ = (f a)⁻¹) (h₃ : ∀ a, f (z * a) = z' * f a) :
    η ≫ (groupAlgebraIso K f).hom = η ∧
      Δ ≫ ((groupAlgebraIso K f).hom ⊗ₘ (groupAlgebraIso K f).hom) =
        (groupAlgebraIso K f).hom ≫ Δ ∧
      ε = (groupAlgebraIso K f).hom ≫ ε ∧
      𝒮 ≫ (groupAlgebraIso K f).hom = (groupAlgebraIso K f).hom ≫ 𝒮 ∧
      (groupAlgebra K z hz).ribbon.hom ≫ (groupAlgebraIso K f).hom =
        (groupAlgebraIso K f).hom ≫ (groupAlgebra K z' hz').ribbon.hom ∧
      (groupAlgebra K z hz).integral =
        (groupAlgebraIso K f).hom ≫ (groupAlgebra K z' hz').integral ∧
      (groupAlgebra K z hz).cointegral ≫ (groupAlgebraIso K f).hom =
        (groupAlgebra K z' hz').cointegral ∧
      (groupAlgebra K z hz).copairing ≫
          ((groupAlgebraIso K f).hom ⊗ₘ (groupAlgebraIso K f).hom) =
        (groupAlgebra K z' hz').copairing := by
  let e : MonoidAlgebra K A →ₗ[K] MonoidAlgebra K B := (groupAlgebraIso K f).hom.hom
  have he (a : A) (r : K) : e (single a r) = single (f a) r := by
    change (coeffLinearEquiv K).symm (Finsupp.domLCongr f (Finsupp.single a r)) = _
    rw [Finsupp.domLCongr_single]
    rfl
  refine ⟨ModuleCat.hom_ext (LinearMap.ext_ring ?_), ModuleCat.hom_ext ?_, ModuleCat.hom_ext ?_,
    ModuleCat.hom_ext ?_, ModuleCat.hom_ext ?_, ModuleCat.hom_ext ?_,
    ModuleCat.hom_ext (LinearMap.ext_ring ?_), ModuleCat.hom_ext (LinearMap.ext_ring ?_)⟩
  · change e (algebraMap K _ 1) = algebraMap K _ 1
    rw [(algebraMap K _).map_one, (algebraMap K _).map_one, one_def, one_def, he, h₁]
  · change TensorProduct.map e e ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ e
    ext a : 2
    simp [he]
  · change Coalgebra.counit = Coalgebra.counit ∘ₗ e
    ext a : 2
    simp [he]
  · change e ∘ₗ HopfAlgebra.antipode K = HopfAlgebra.antipode K ∘ₗ e
    ext a : 2
    simp [he, h₂]
  · change e ∘ₗ LinearMap.mulLeft K (single z 1) = LinearMap.mulLeft K (single z' 1) ∘ₗ e
    ext a : 2
    simp [he, h₃, single_mul_single]
  · change unitCoeff K A = unitCoeff K B ∘ₗ e
    classical
    ext a : 2
    have : f a = 1 ↔ a = 1 := by rw [← h₁, f.injective.eq_iff]
    simp [he, this]
  · change e ((1 : K) • total K A) = (1 : K) • total K B
    rw [one_smul, one_smul, total, map_sum]
    exact Fintype.sum_equiv f _ _ fun a => he a 1
  · change TensorProduct.map e e ((1 : K) • 1) = (1 : K) • 1
    rw [one_smul, one_smul, Algebra.TensorProduct.one_def, TensorProduct.map_tmul, one_def, he, h₁]
    rfl

/-- The two balanced ternary digits of a residue modulo nine: a bijection with the pairs of residues
modulo three that respects the inverses. -/
def balancedDigits : Multiplicative (ZMod 9) ≃ Multiplicative (ZMod 3 × ZMod 3) :=
  .ofBijective (fun a => .ofAdd (((a.toAdd.val + 1) / 3 : ℕ), (a.toAdd.val : ℕ))) (by decide)

theorem balancedDigits_spec : balancedDigits 1 = 1 ∧ ∀ a, balancedDigits a⁻¹ = (balancedDigits a)⁻¹ := by
  decide

end FurtherTheory
