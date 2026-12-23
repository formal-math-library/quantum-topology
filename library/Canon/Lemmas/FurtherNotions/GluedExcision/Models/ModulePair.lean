import Canon.Lemmas.FurtherTheory.GluedHomology.Witnesses.DiscLike
import Canon.Lemmas.InfinityCat.UnderlyingMap
import Canon.Lemmas.FurtherNotions.GluedExcision.Algebra
import Canon.Lemmas.FurtherNotions.GluedExcision.Collar
import Canon.Lemmas.FurtherNotions.GluedExcision.IntervalCore
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# The pair of modules of a collar-gluing

Let `f` be a collar-gluing of a manifold `M` whose two pieces and collar belong to a class of
manifolds, and `F` a symmetric monoidal functor on the class.  The values of `F` on the products
`M₀ × U` of the level set over `0` with the disc-like open subsets of the line are an
`E₁`-algebra, and the values on the preimages under `f` of the disc-like open subsets of `[-1, 1]`
are a pair of a left and a right module over it.

## Main definitions

* `FurtherNotions.GluedExcision.IsMemberGluing f`: the hypotheses on `f`.
* `FurtherNotions.GluedExcision.IsMemberGluing.algebra`, `FurtherNotions.GluedExcision.IsMemberGluing.pair`:
  the algebra and the pair of modules.
* `FurtherNotions.GluedExcision.IsMemberGluing.cocone`: the cocone with vertex `F(M)` that the
  inclusions give.

## Main results

* `FurtherNotions.GluedExcision.IsMemberGluing.isModulePair`
-/

universe u

open CategoryTheory Simplicial Set Topology InfinityCat MonoidalCategory
open FactorizationHomology (IntervalOp IsModulePair IsCollarGluing)
open FurtherTheory.GluedHomology

noncomputable section

namespace FurtherNotions.GluedExcision

open FactorizationHomology.IntervalOp (Disc IsDiscLike)

variable {n : ℕ} {P : ManifoldClass.{u} n} {M : Mfld P} {f : C(M, ℝ)}

/-- The function `f` is a collar-gluing of the manifold `M`, and its two pieces and the product of
the level set over `0` with the line belong to the class. -/
structure IsMemberGluing (f : C(M, ℝ)) : Prop where
  isCollarGluing : IsCollarGluing n f
  left : P.Mem (f ⁻¹' Ico (-1 : ℝ) 1)
  right : P.Mem (f ⁻¹' Ioc (-1 : ℝ) 1)
  collar : P.Mem ((f ⁻¹' {(0 : ℝ)}) × ℝ)

namespace IsMemberGluing

variable (h : IsMemberGluing f)

include h in
/-- The preimages of the disc-like open subsets of `[-1, 1]` belong to the class. -/
theorem mem_preimage {U : Set ℝ} (hU : IsDiscLike (Icc (-1 : ℝ) 1) U) : P.Mem (f ⁻¹' U) :=
  P.preimage_discLike h.isCollarGluing h.left h.right h.collar (isDiscLike_iff.1 hU)

/-- The product of the level set over `0` with the line, as a manifold of the class. -/
abbrev product : Mfld P :=
  ⟨TopCat.of ((f ⁻¹' {(0 : ℝ)}) × ℝ), h.collar⟩

/-- The projection of the product to the line. -/
abbrev height : C(h.product, ℝ) :=
  ContinuousMap.snd

/-- The products of the level set over `0` with the disc-like open subsets of the line belong to
the class. -/
theorem mem_preimage_height {U : Set ℝ} (hU : IsDiscLike univ U) : P.Mem (h.height ⁻¹' U) := by
  obtain ⟨e, he⟩ := h.isCollarGluing.exists_homeomorph_prod_Ioo
  obtain ⟨j, hj, hjU⟩ := exists_isEmbedding_prod e he (orderIsoIooNegOneOne ℝ)
  exact P.of_homeomorph (h.mem_preimage (hU.image_orderIso _))
    ((hj.homeomorphImage _).trans (Homeomorph.setCongr (hjU U))).symm

variable {V : SSet.{u + 1}} (F : MfldOp P ⟶ V)

/-- The values of `F` on the products `M₀ × U` of the level set over `0` with the disc-like open
subsets `U` of the line. -/
def algebra : (IntervalOp.{u} univ).1 ⟶ V :=
  preimageMap h.height (fun _ => h.mem_preimage_height) ≫ F

/-- The values of `F` on the preimages `f ⁻¹' U` of the disc-like open subsets `U` of `[-1, 1]`. -/
def pair : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V :=
  preimageMap f (fun _ => h.mem_preimage) ≫ F

/-- The cocone with vertex `F(M)` given by the values of `F` on the inclusions of the preimages
`f ⁻¹' U` in `M`. -/
def cocone : nerve (Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ V :=
  preimageCone f (fun _ => h.mem_preimage) ≫ F

/-- The cocone starts at the values of the pair. -/
theorem ι₀_cocone : SSet.ι₀ ≫ h.cocone F = nerveMap (Disc.single (Icc (-1 : ℝ) 1)) ≫ h.pair F :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ F) (ι₀_preimageCone f fun _ => h.mem_preimage)).trans (Category.assoc _ _ _))

/-- The cocone ends constantly at the value at the manifold. -/
theorem ι₁_cocone : SSet.ι₁ ≫ h.cocone F = SSet.const (F.app _ (MfldOp.pt M)) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ F) (ι₁_preimageCone f fun _ => h.mem_preimage)).trans (SSet.const_comp _ _))

variable {F} {q : V ⟶ NFin.{u + 1}}

/-- The cocone comes from the underlying ∞-category. -/
theorem exists_comp_eq_cocone (hF : F ≫ q = MfldOp.proj P) :
    ∃ (c : nerve (Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1}))
      (z : (underlying q : SSet.{u + 1}) _⦋0⦌),
      c ≫ (underlying q).ι = h.cocone F ∧ SSet.ι₁ ≫ c = SSet.const z := by
  refine ⟨SSet.Subcomplex.lift (h.cocone F) (range_le_fibre q _ _ ?_),
    (underlyingMap F hF).app _ (mfldVertex M), SSet.Subcomplex.lift_ι _ _, ?_⟩
  · rw [cocone, Category.assoc, hF, preimageCone_comp_proj]
  · refine (cancel_mono (underlying q).ι).1 ?_
    rw [Category.assoc, SSet.Subcomplex.lift_ι, ι₁_cocone, SSet.const_comp]
    rfl

variable [IsSymmetricMonoidal q]

/-- **The pair of modules of a collar-gluing.**  The values of a symmetric monoidal functor on the
preimages of the disc-like open subsets of `[-1, 1]` under a collar-gluing are a pair of a left and
a right module over the `E₁`-algebra of its values on the products of the level set over `0` with
the disc-like open subsets of the line. -/
theorem isModulePair (hF : IsSymMonFunctor (MfldOp.proj P) q F) :
    IsModulePair q (h.algebra F) (h.pair F) := by
  obtain ⟨e, he⟩ := h.isCollarGluing.exists_homeomorph_prod_Ioo
  obtain ⟨j, hj, hjU⟩ := exists_isEmbedding_prod e he (orderIsoIooNegOneOne ℝ)
  obtain ⟨e', he'⟩ : ∃ e' : (f ⁻¹' interior (Icc (-1 : ℝ) 1)) ≃ₜ
      (f ⁻¹' {(0 : ℝ)}) × interior (Icc (-1 : ℝ) 1), ∀ x, ((e' x).2 : ℝ) = f x := by
    rw [interior_Icc]
    exact ⟨e, he⟩
  exact ⟨isAlgebra_preimageMap_comp (Y := f ⁻¹' {(0 : ℝ)})
      (e := ((Homeomorph.setCongr (by rw [interior_univ, preimage_univ])).trans
        (Homeomorph.Set.univ _)).trans ((Homeomorph.refl _).prodCongr
          ((Homeomorph.Set.univ ℝ).symm.trans (Homeomorph.setCongr interior_univ.symm)))) _
      ordConnected_univ (fun _ => rfl) (fun _ => mem_univ _) inferInstance hF,
    isAlgebra_preimageMap_comp _ ordConnected_Icc he' h.isCollarGluing.2.1 inferInstance hF,
    orderIsoIooNegOneOne ℝ, areNaturallyEquivalentOver_preimageMap hF.1 (N := h.product) ⟨j, hj⟩ hjU⟩

end IsMemberGluing

end FurtherNotions.GluedExcision
