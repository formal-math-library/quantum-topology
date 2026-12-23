/-
The free category on a BP Hopf algebra is a ribbon category.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.Free
import Canon.Lemmas.FurtherTheory.BPHopf.Duality
import Canon.Lemmas.FurtherTheory.BPHopf.PresentedDuality

/-!
# The free category on a BP Hopf algebra is a ribbon category

The square of the antipode of a Hopf object satisfies the balancing formula with the product and
with the coproduct, and it commutes with the other structure morphisms of a BP Hopf algebra.  So it
gives a twist of the free category, which is a ribbon structure for the duality in which every
tensor power of the generator is its own dual.

## Main results

* `CategoryTheory.FreeBPHopfCat.twist`: the twist.
* `CategoryTheory.FreeBPHopfCat.isRibbon_twist`: it is a ribbon structure.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.BP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

section

variable [HopfObj X]

/-- The square of the antipode and the product. -/
theorem mul_antipode_sq : μ[X] ≫ 𝒮[X] ≫ 𝒮[X] =
    Pivotal.monodromy X X ≫ ((𝒮[X] ≫ 𝒮[X]) ⊗ₘ (𝒮[X] ≫ 𝒮[X])) ≫ μ[X] := by
  rw [reassoc_of% (HopfObj.mul_antipode X), HopfObj.mul_antipode,
    ← BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom_assoc,
    BraidedCategory.braiding_naturality_assoc,
    BraidedCategory.braiding_naturality_assoc, Pivotal.monodromy, Category.assoc]

/-- The square of the antipode and the coproduct. -/
theorem antipode_sq_comul : (𝒮[X] ≫ 𝒮[X]) ≫ Δ[X] =
    Δ[X] ≫ Pivotal.monodromy X X ≫ ((𝒮[X] ≫ 𝒮[X]) ⊗ₘ (𝒮[X] ≫ 𝒮[X])) := by
  rw [Category.assoc, HopfObj.antipode_comul, reassoc_of% (HopfObj.antipode_comul X),
    BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom, Pivotal.monodromy,
    Category.assoc]

end

/-- The copairing is fixed by the balanced product of the squares of the antipode. -/
theorem copairing_antipode_sq (H : BPHopfObj X) : letI := H.hopf
    H.copairing ≫ Pivotal.monodromy X X ≫ ((𝒮[X] ≫ 𝒮[X]) ⊗ₘ (𝒮[X] ≫ 𝒮[X])) = H.copairing := by
  let := H.hopf
  have h := copairing_reversal H
  calc _ = (H.copairing ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom) ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom := by
        rw [Pivotal.monodromy, Category.assoc, Category.assoc, Category.assoc,
          ← BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom_assoc,
          BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality]
    _ = _ := by rw [h, h]

end HandleCalculus.BP

namespace CategoryTheory.FreeBPHopfCat

open PROB PROB.Presented HandleCalculus

/-- The square of the antipode of the generator. -/
def antipodeSq : (gen : FreeBPHopfCat) ⟶ gen :=
  homMk Sw ≫ homMk Sw

instance antipodeSq_isIso : IsIso antipodeSq := by
  have : IsIso (homMk Sw : (gen : FreeBPHopfCat) ⟶ gen) :=
    ⟨homMk S'w, homMk_sound (.rel .antipode_antipodeInv), homMk_sound (.rel .antipodeInv_antipode)⟩
  exact inferInstanceAs (IsIso (homMk Sw ≫ homMk Sw))

/-- The square of the antipode commutes with the structure morphisms. -/
theorem op_comp_balanceApp (a b : ℕ) (g : Op a b) :
    (homMk (.op g) : (PROB.Presented.mk a : FreeBPHopfCat) ⟶ PROB.Presented.mk b) ≫
        balanceApp antipodeSq (PROB.Presented.mk b) =
      balanceApp antipodeSq (PROB.Presented.mk a) ≫ homMk (.op g) := by
  have h1 : balanceApp antipodeSq (PROB.Presented.mk 1) = antipodeSq := balanceApp_gen _
  have h2 : balanceApp antipodeSq (PROB.Presented.mk 2) =
      Pivotal.monodromy gen gen ≫ (antipodeSq ⊗ₘ antipodeSq) :=
    (balanceApp_tensor_gen antipodeSq gen).trans (by rw [h1])
  have h0 : balanceApp antipodeSq (PROB.Presented.mk 0) = 𝟙 _ := rfl
  let H := bpHopfObj
  let := H.hopf
  cases g with
  | mul =>
    rw [h1, h2, Category.assoc]
    exact BP.mul_antipode_sq (X := gen)
  | unit =>
    rw [h1, h0, Category.id_comp]
    exact (HopfObj.one_antipode_assoc gen _).trans (HopfObj.one_antipode gen)
  | comul =>
    rw [h1, h2]
    exact (BP.antipode_sq_comul (X := gen)).symm
  | counit =>
    rw [h1, h0, Category.comp_id]
    exact ((Category.assoc _ _ _).trans ((congrArg _ (HopfObj.antipode_counit gen)).trans
      (HopfObj.antipode_counit gen))).symm
  | antipode =>
    rw [h1]
    exact (Category.assoc _ _ _).symm
  | antipodeInv =>
    rw [h1]
    have e1 : H.antipodeInv ≫ 𝒮[gen] ≫ 𝒮[gen] = 𝒮[gen] := by
      rw [reassoc_of% H.antipodeInv_antipode]
    have e2 : (𝒮[gen] ≫ 𝒮[gen]) ≫ H.antipodeInv = 𝒮[gen] := by
      rw [Category.assoc, H.antipode_antipodeInv, Category.comp_id]
    exact e1.trans e2.symm
  | integral =>
    rw [h1, h0, Category.comp_id]
    exact ((Category.assoc _ _ _).trans ((congrArg _ H.antipode_integral).trans
      H.antipode_integral)).symm
  | cointegral =>
    rw [h1, h0, Category.id_comp]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) H.cointegral_antipode).trans
      H.cointegral_antipode)
  | ribbon =>
    rw [h1]
    have e : H.ribbon.hom ≫ 𝒮[gen] ≫ 𝒮[gen] = (𝒮[gen] ≫ 𝒮[gen]) ≫ H.ribbon.hom := by
      rw [reassoc_of% H.ribbon_antipode, H.ribbon_antipode, Category.assoc]
    exact e
  | ribbonInv =>
    rw [h1]
    have e : H.ribbon.inv ≫ 𝒮[gen] ≫ 𝒮[gen] = (𝒮[gen] ≫ 𝒮[gen]) ≫ H.ribbon.inv := by
      rw [reassoc_of% (BP.ribbonInv_antipode H), BP.ribbonInv_antipode H, Category.assoc]
    exact e
  | copairing =>
    rw [h2, h0, Category.id_comp]
    exact BP.copairing_antipode_sq H

/-- The twist of the free category on a BP Hopf algebra: the square of the antipode on the
generator, balanced on the tensor powers. -/
noncomputable def twist : 𝟭 FreeBPHopfCat ≅ 𝟭 FreeBPHopfCat :=
  twistOf antipodeSq op_comp_balanceApp

/-- The twist of the generator is the square of the antipode. -/
theorem twist_gen : twist.hom.app gen = antipodeSq :=
  balanceApp_gen antipodeSq

/-- The generator `H` is its own dual, with `ev = λ ∘ μ ∘ (id ⊗ S)` and `coev = Δ ∘ Λ`. -/
@[instance_reducible]
def genPairing : ExactPairing (PROB.Presented.mk 1 : FreeBPHopfCat) (PROB.Presented.mk 1) :=
  letI := bpHopfObj.hopf
  (BP.integrals bpHopfObj).exactPairing

attribute [local instance] genPairing

/-- The pairing of `Hⁿ` with itself, with `evₙ₊₁ = ev ∘ (id ⊗ evₙ ⊗ id)`. -/
@[instance_reducible]
def pairing (n : ℕ) : ExactPairing (PROB.Presented.mk n : FreeBPHopfCat) (PROB.Presented.mk n) :=
  selfPairing n

/-- The dual of `Hⁿ` is `Hⁿ`. -/
@[instance_reducible]
def rightRigidCategory : RightRigidCategory FreeBPHopfCat where
  rightDual X := { rightDual := X, exact := pairing X.rank }

/-- The square of the antipode slides over the evaluation of the generator. -/
theorem antipodeSq_whiskerRight_ev : antipodeSq ▷ (gen : FreeBPHopfCat) ≫ ε_ gen gen =
    (gen : FreeBPHopfCat) ◁ antipodeSq ≫ ε_ gen gen :=
  letI := bpHopfObj.hopf
  (BP.integrals bpHopfObj).antipode_sq_whiskerRight_ev

/-- The twisted crossing does not change the evaluation of the generator. -/
theorem antipodeSq_braiding_ev : antipodeSq ▷ (gen : FreeBPHopfCat) ≫
    (β_ (gen : FreeBPHopfCat) gen).hom ≫ ε_ gen gen = ε_ gen gen :=
  letI := bpHopfObj.hopf
  (BP.integrals bpHopfObj).antipode_sq_braiding_ev

/-- The free category on a BP Hopf algebra is a ribbon category. -/
theorem isRibbon_twist : letI := rightRigidCategory; TensorCat.IsRibbon twist :=
  letI := rightRigidCategory
  isRibbon_twistOf op_comp_balanceApp antipodeSq_whiskerRight_ev

/-- The duality of the free category is two-sided, with the identity as pivotal structure: the
transposes of a morphism `Hᵐ ⟶ Hⁿ` on the left and on the right agree. -/
theorem matesAgree {m n : ℕ}
    (f : (PROB.Presented.mk m : FreeBPHopfCat) ⟶ PROB.Presented.mk n) :
    letI := pairing m
    letI := pairing n
    Pivotal.MatesAgree (PROB.Presented.mk m) (PROB.Presented.mk m) (PROB.Presented.mk n)
      (PROB.Presented.mk n) f :=
  PROB.Presented.matesAgree op_comp_balanceApp antipodeSq_braiding_ev f

/-- The twist of `Hⁿ` is the curl `(evₙ ⊗ id) ∘ (id ⊗ c) ∘ (coevₙ ⊗ id)`. -/
theorem twist_eq_curl (n : ℕ) :
    letI := pairing n
    let X : FreeBPHopfCat := PROB.Presented.mk n
    twist.hom.app X = (λ_ X).inv ≫ η_ X X ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫
      (α_ X X X).inv ≫ ε_ X X ▷ X ≫ (λ_ X).hom :=
  twistOf_eq_curl op_comp_balanceApp antipodeSq_whiskerRight_ev antipodeSq_braiding_ev n

end CategoryTheory.FreeBPHopfCat
