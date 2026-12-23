/-
Invertible module categories over a braided semisimple category form a subgroup of bimodule
classes.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.AlphaEquivalence
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.GeneratorProduct
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.LeftFactor
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.SwapProduct
import Canon.Lemmas.TensorCat.Picard.InvertibleBimodule
import Canon.Lemmas.TensorCat.Picard.InverseUnits
import Canon.Lemmas.TensorCat.Picard.SelfTransport

/-!
# Invertible module categories as a subgroup of invertible bimodule categories

Let `C` be a braided finite tensor category that is semisimple, over any field: its unit may be
decomposable and it may be degenerate. If `M ⊠_C N` is `C` then `M` has a retraction generator, so
products with `M` on the right exist, and `E = N ⊠_C M` satisfies `M ⊠_C E ≅ M`. As `α₊` of `M` is
an equivalence, `M` cancels and `E` is `C`: an inverse on one side is one on both.

* `FurtherTheory.PicardClosure.nonempty_product_symm`: both orders of the product.
* `FurtherTheory.PicardClosure.exists_product_of_isInvertible`: products with invertible module
  categories exist.
* `FurtherTheory.PicardClosure.isInvertible_product_of_fusion`: they are invertible if both
  factors are.
* `FurtherTheory.PicardClosure.isInvertible_reverse_iff_of_fusion`: the reversed braiding has the
  same invertible module categories.
* `FurtherTheory.PicardClosure.isInvertible_toBimod_of_fusion`: the induced bimodule category of an
  invertible module category is invertible.
* `FurtherTheory.PicardClosure.picardSubgroup`: the classes form a subgroup of the units
  among the classes of bimodule categories.
-/

noncomputable section

namespace FurtherTheory.PicardClosure

open TensorCat TensorCat.SemisimpleModuleCat CategoryTheory MonoidalCategory

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]

/-- The class of the bimodule category induced by a module category. -/
def bimodClassOf (M : SemisimpleModuleCat k C) : Skeleton (EquivClassCat C C) :=
  toSkeleton ⟨M.toBimod⟩

/-- Classes of products are products of classes. -/
theorem bimodClassOf_product {M N P : SemisimpleModuleCat k C} (c : Product M N P) :
    bimodClassOf P = bimodClassOf M * bimodClassOf N := by
  obtain ⟨e⟩ := EquivClassCat.nonempty_iso_of_composite (M := ⟨M.toBimod⟩) (N := ⟨N.toBimod⟩)
    (L := ⟨P.toBimod⟩) c.1
  exact Eq.trans (_root_.Quotient.sound ⟨e.symm⟩) (Skeleton.toSkeleton_tensorObj _ _)

/-- Equivalent module categories have the same class, and conversely. -/
theorem bimodClassOf_eq_iff (M N : SemisimpleModuleCat k C) :
    bimodClassOf M = bimodClassOf N ↔ M.IsEquivalent N := by
  constructor
  · intro h
    obtain ⟨e⟩ := _root_.Quotient.exact h
    exact isEquivalent_of_toBimod ⟨EquivClassCat.rep e.hom,
      EquivClassCat.Class.rep_isEquivalence e.hom⟩
  · rintro ⟨F, -, hF⟩
    exact _root_.Quotient.sound
      ⟨asIso (EquivClassCat.homMk (M := ⟨M.toBimod⟩) (N := ⟨N.toBimod⟩) F hF)⟩

variable [IsSemisimple C.carrier]

/-- The class of `C` is the identity. -/
theorem bimodClassOf_self : bimodClassOf (self C) = 1 := by
  rw [Skeleton.one_eq]
  exact _root_.Quotient.sound ⟨asIso (EquivClassCat.homMk
    (M := ⟨(self C).toBimod⟩) (N := 𝟙_ (EquivClassCat C C)) (selfToRegular C)
      (inferInstanceAs (𝟭 C.carrier).IsEquivalence))⟩

variable {M N P : SemisimpleModuleCat k C}

/-- A product whose class is the identity is `C`. -/
theorem nonempty_product_self_of_class (h : bimodClassOf M * bimodClassOf N = 1) :
    Nonempty (Product M N (self C)) := by
  obtain ⟨i⟩ : Nonempty ((⟨M.toBimod⟩ : EquivClassCat C C) ⊗ ⟨N.toBimod⟩ ≅ 𝟙_ _) :=
    _root_.Quotient.exact ((Skeleton.toSkeleton_tensorObj _ _).trans (h.trans Skeleton.one_eq))
  let c := EquivClassCat.compositeOfIso i
  let q : PreComposite M N (self C) :=
    { functor := c.functor
      leftLinear := c.leftLinear
      lineator_natural := c.isBimoduleBalanced.1
      lineator_balancing := c.isBimoduleBalanced.2.2.2.1 }
  exact ⟨productOfPreComposite q c.isRelativeDeligneProduct⟩

/-- **An inverse on one side is one on both.** -/
theorem bimodClassOf_mul_eq_one_symm (h : bimodClassOf M * bimodClassOf N = 1) :
    bimodClassOf N * bimodClassOf M = 1 := by
  obtain ⟨c⟩ := nonempty_product_self_of_class h
  obtain ⟨⟨m, hm⟩, -⟩ := exists_faithful c.1
  obtain ⟨R⟩ := nonempty_retractGenerator c.1
  obtain ⟨E, ⟨d⟩⟩ := exists_product_of_retractGenerator N R
  have := isEquivalence_alphaPlus_of_product_self c
  have hME : bimodClassOf M * bimodClassOf E = bimodClassOf M := by
    rw [bimodClassOf_product d, ← mul_assoc, h, one_mul]
  obtain ⟨i⟩ : Nonempty ((⟨M.toBimod⟩ : EquivClassCat C C) ⊗ ⟨E.toBimod⟩ ≅ ⟨M.toBimod⟩) :=
    _root_.Quotient.exact ((Skeleton.toSkeleton_tensorObj _ _).trans hME)
  rw [← bimodClassOf_product d, ← (bimodClassOf_eq_iff (self C) E).2
    (isEquivalent_self_of_composite (EquivClassCat.compositeOfIso i) hm), bimodClassOf_self]

/-- **If `M ⊠_C N` is `C` then so is `N ⊠_C M`.** -/
theorem nonempty_product_symm (h : Nonempty (Product M N (self C))) :
    Nonempty (Product N M (self C)) := by
  obtain ⟨c⟩ := h
  exact nonempty_product_self_of_class (bimodClassOf_mul_eq_one_symm
    ((bimodClassOf_product c).symm.trans bimodClassOf_self))

/-- Invertibility in terms of classes: the class is a unit with an inverse among the classes of
module categories. -/
theorem isInvertible_iff_exists_inverse_class :
    M.IsInvertible ↔ ∃ N : SemisimpleModuleCat k C,
      bimodClassOf M * bimodClassOf N = 1 ∧ bimodClassOf N * bimodClassOf M = 1 :=
  ⟨fun ⟨N, ⟨c⟩⟩ =>
    have h := (bimodClassOf_product c).symm.trans bimodClassOf_self
    ⟨N, h, bimodClassOf_mul_eq_one_symm h⟩,
    fun ⟨N, h, _⟩ => ⟨N, nonempty_product_self_of_class h⟩⟩

/-- **Products with invertible module categories exist.** -/
theorem exists_product_of_isInvertible (M : SemisimpleModuleCat k C) (hN : N.IsInvertible) :
    ∃ P : SemisimpleModuleCat k C, Nonempty (Product M N P) :=
  have ⟨_, ⟨c⟩⟩ := hN
  have ⟨R⟩ := nonempty_retractGenerator c.1
  exists_product_of_retractGenerator M R

/-- **The reversed braiding has the same invertible module categories.** -/
theorem isInvertible_reverse_iff_of_fusion :
    @SemisimpleModuleCat.IsInvertible k _ C (reverseBraiding C.carrier) _ M ↔ M.IsInvertible := by
  constructor
  · rintro ⟨N, h⟩
    obtain ⟨c⟩ := @nonempty_product_symm k _ C (reverseBraiding C.carrier) _ M N h
    exact ⟨N, ⟨⟨@swapComposite k _ C (reverseBraiding C.carrier) N M _ c.1,
      @isModuleComposite_swapComposite k _ C (reverseBraiding C.carrier) N M _ c.1 c.2⟩⟩⟩
  · rintro ⟨N, h⟩
    obtain ⟨c⟩ := nonempty_product_symm h
    exact ⟨N, ⟨⟨swapComposite c.1, isModuleComposite_swapComposite c.2⟩⟩⟩

/-- **The bimodule category of an invertible module category is invertible.** -/
theorem isInvertible_toBimod_of_fusion (h : M.IsInvertible) : M.toBimod.IsInvertible := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨c'⟩ := nonempty_product_symm hN
  obtain ⟨c⟩ := hN
  have hs : (selfToRegular C).toFunctor.IsEquivalence :=
    inferInstanceAs (𝟭 C.carrier).IsEquivalence
  exact ⟨N.toBimod, ⟨c.1.postcomp (selfToRegular C) hs⟩,
    ⟨c'.1.postcomp (selfToRegular C) hs⟩⟩

/-- **Products of invertible module categories are invertible.** -/
theorem isInvertible_product_of_fusion (c : Product M N P) (hM : M.IsInvertible)
    (hN : N.IsInvertible) : P.IsInvertible := by
  obtain ⟨M', hM₁, hM₂⟩ := isInvertible_iff_exists_inverse_class.1 hM
  obtain ⟨N', hN₁, -⟩ := isInvertible_iff_exists_inverse_class.1 hN
  obtain ⟨Q, ⟨d⟩⟩ := exists_product_of_isInvertible N' ⟨M, nonempty_product_self_of_class hM₂⟩
  refine ⟨Q, nonempty_product_self_of_class ?_⟩
  rw [bimodClassOf_product c, bimodClassOf_product d, mul_assoc, ← mul_assoc (bimodClassOf N),
    hN₁, one_mul, hM₁]

variable (k C) in
/-- The classes of invertible module categories among those of bimodule categories, as a
subgroup of the units. -/
def picardSubgroup : Subgroup (Skeleton (EquivClassCat C C))ˣ where
  carrier := {u | ∃ M : SemisimpleModuleCat k C, M.IsInvertible ∧ bimodClassOf M = u}
  one_mem' := ⟨self C, isInvertible_self, bimodClassOf_self⟩
  mul_mem' := by
    rintro u v ⟨M, hM, hu⟩ ⟨N, hN, hv⟩
    obtain ⟨P, ⟨c⟩⟩ := exists_product_of_isInvertible M hN
    exact ⟨P, isInvertible_product_of_fusion c hM hN, by
      rw [bimodClassOf_product c, hu, hv, Units.val_mul]⟩
  inv_mem' := by
    rintro u ⟨M, hM, hu⟩
    obtain ⟨N, h, h'⟩ := isInvertible_iff_exists_inverse_class.1 hM
    exact ⟨N, ⟨M, nonempty_product_self_of_class h'⟩,
      (Units.inv_eq_of_mul_eq_one_right (by rw [← hu]; exact h)).symm⟩

/-- Every invertible module category has its class in the subgroup. -/
theorem exists_mem_picardSubgroup (hM : M.IsInvertible) :
    ∃ u ∈ picardSubgroup k C, (u : Skeleton (EquivClassCat C C)) = bimodClassOf M := by
  obtain ⟨N, h, h'⟩ := isInvertible_iff_exists_inverse_class.1 hM
  exact ⟨⟨bimodClassOf M, bimodClassOf N, h, h'⟩, ⟨M, hM, rfl⟩, rfl⟩

/-- The class of an invertible module category has an inverse. -/
theorem isUnit_bimodClassOf (hM : M.IsInvertible) : IsUnit (bimodClassOf M) :=
  let ⟨u, _, hu⟩ := exists_mem_picardSubgroup hM
  ⟨u, hu⟩

end FurtherTheory.PicardClosure

end
