import Canon.Lemmas.FurtherTheory.GluedHomology.Witnesses.Comparison
import Canon.Lemmas.FurtherNotions.GluedExcision.Comparison
import Canon.Lemmas.FurtherNotions.GluedExcision.Models.ModulePair
import Canon.Lemmas.FurtherNotions.GluedExcision.Models.RelativeTensor

/-!
# ⊗-excision and relative tensor products

A symmetric monoidal functor `F` on a class of manifolds satisfies ⊗-excision exactly when it sends
every collar-gluing, with pieces and collar in the class, to a relative tensor product: the
inclusions exhibit `F(M)` as the relative tensor product of the values on the two pieces over the
value on the collar.  If relative tensor products exist, this says that the canonical morphism from
the relative tensor product to `F(M)` is an equivalence.

## Main results

* `FurtherNotions.GluedExcision.isExcisive_iff`
* `FurtherNotions.GluedExcision.isExcisive_iff_isInvertibleEdge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Set InfinityCat
open FactorizationHomology (IntervalOp IsModulePair IsRelativeTensorProduct)
open FurtherTheory FurtherTheory.GluedHomology

noncomputable section

namespace FurtherNotions.GluedExcision

open FactorizationHomology.IntervalOp (Disc IsDiscLike)

variable {n : ℕ} {P : ManifoldClass.{u} n} {M : Mfld P} {f : C(M, ℝ)}

namespace IsMemberGluing

variable (h : IsMemberGluing f)

/-- The chains of the index of ⊗-excision are the chains of disc-like subsets. -/
def indexChains : nerve (DiscLikeIndex P f) ≅ nerve (Disc.{u} (Icc (-1 : ℝ) 1)) where
  hom := nerveMap
    { obj := fun U => (⟨U.down.1, isDiscLike_iff.2 U.down.2.1⟩ : Disc.{u} (Icc (-1 : ℝ) 1))
      map := fun a => ⟨⟨a.down.down⟩⟩ }
  inv := nerveMap
    { obj := fun U => (⟨U.down.1, isDiscLike_iff.1 U.down.2, h.mem_preimage U.down.2⟩ :
        DiscLikeIndex P f)
      map := fun a => ⟨⟨a.down.down⟩⟩ }
  hom_inv_id := rfl
  inv_hom_id := rfl

variable {V : SSet.{u + 1}} (F : MfldOp P ⟶ V)

/-- The cocone of ⊗-excision is the cocone of the values on the preimages of disc-like subsets. -/
theorem indexChains_comp_cocone : h.indexChains.hom ▷ Δ[1] ≫ h.cocone F =
    nerveCocone (preimageCocone P f) ≫ MfldOp.ofNerve P ≫ F :=
  congrArg (· ≫ MfldOp.ofNerve P ≫ F)
    (whiskerRight_nerveMap_comp_nerveHomotopy _
      (preimagesCocone f fun _ => h.mem_preimage).ι)

variable {F} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]

/-- The cocone of a collar-gluing exhibits its vertex as a relative tensor product exactly when its
restriction to the index of ⊗-excision comes from a colimit cocone. -/
theorem isRelativeTensorProduct_cocone_iff (hF : IsSymMonFunctor (MfldOp.proj P) q F) :
    IsRelativeTensorProduct q (h.algebra F) (h.pair F) (h.cocone F) ↔
      ∃ (c : nerve (DiscLikeIndex P f) ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1}))
        (x : (underlying q : SSet.{u + 1}) _⦋0⦌),
        c ≫ (underlying q).ι = nerveCocone (preimageCocone P f) ≫ MfldOp.ofNerve P ≫ F ∧
          IsColimitCocone c x := by
  have : Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre q _
  constructor
  · intro hrel
    obtain ⟨-, h₀, c, x, hc, hx, -⟩ := id hrel
    rw [← hc] at hrel h₀
    refine ⟨h.indexChains.hom ▷ Δ[1] ≫ c, x, by
      rw [Category.assoc, hc, indexChains_comp_cocone], ?_⟩
    exact (isColimitCocone_whiskerRight_iff h.indexChains c x hx).2
      ((isRelativeTensorProduct_iff (h.isModulePair hF) h₀ hx).1 hrel)
  · rintro ⟨c, x, hc, hcol⟩
    have hc' : (h.indexChains.inv ▷ Δ[1] ≫ c) ≫ (underlying q).ι = h.cocone F := by
      rw [Category.assoc, hc, ← indexChains_comp_cocone h, ← comp_whiskerRight_assoc,
        Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    rw [← hc']
    refine (isRelativeTensorProduct_iff (h.isModulePair hF) (by rw [hc', ι₀_cocone])
      (by rw [ι₁_comp_assoc, hcol.1, comp_const])).2 ?_
    exact (isColimitCocone_whiskerRight_iff h.indexChains.symm c x hcol.1).2 hcol

variable (F q) in
/-- The morphism `u` of the underlying ∞-category is a *canonical morphism* of the collar-gluing,
from the relative tensor product of the values of `F` on the two pieces over the value on the collar
to the value at the manifold: the cocone `c` of the inclusions, with the latter as vertex, is the
cocone `t` of the relative tensor product followed by `u`. -/
def IsCanonicalMorphism {y z : (underlying q : SSet.{u + 1}) _⦋0⦌} (u : Edge y z) : Prop :=
  ∃ t c : nerve (Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1}),
    IsRelativeTensorProduct q (h.algebra F) (h.pair F) (t ≫ (underlying q).ι) ∧
      ι₁ ≫ t = SSet.const y ∧ c ≫ (underlying q).ι = h.cocone F ∧ ι₁ ≫ c = SSet.const z ∧
        IsFollowedBy t u c

/-- A canonical morphism of a collar-gluing is invertible exactly when the inclusions exhibit the
value at the manifold as the relative tensor product. -/
theorem IsCanonicalMorphism.isInvertibleEdge_iff {h : IsMemberGluing f}
    {y z : (underlying q : SSet.{u + 1}) _⦋0⦌} {u : Edge y z} (hu : h.IsCanonicalMorphism F q u) :
    IsInvertibleEdge u ↔ IsRelativeTensorProduct q (h.algebra F) (h.pair F) (h.cocone F) := by
  have : Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre q _
  obtain ⟨t, c, ht, hy, hc, hz, hu⟩ := hu
  have hc₀ : ι₀ ≫ c ≫ (underlying q).ι = nerveMap (Disc.single (Icc (-1 : ℝ) 1)) ≫ h.pair F := by
    rw [hc, ι₀_cocone]
  rw [← hc, isRelativeTensorProduct_iff ht.1 hc₀ hz]
  refine (isColimitCocone_iff_isInvertibleEdge ((isRelativeTensorProduct_iff ht.1 ht.2.1 hy).1 ht)
    ((cancel_mono (underlying q).ι).1 ?_) hz hu).symm
  exact (Category.assoc _ _ _).trans (hc₀.trans (ht.2.1.symm.trans (Category.assoc _ _ _).symm))

/-- If the relative tensor product exists, there is a canonical morphism from it. -/
theorem exists_isCanonicalMorphism (hF : F ≫ q = MfldOp.proj P)
    {t : nerve (Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ V}
    (ht : IsRelativeTensorProduct q (h.algebra F) (h.pair F) t) :
    ∃ (y z : (underlying q : SSet.{u + 1}) _⦋0⦌) (u : Edge y z), h.IsCanonicalMorphism F q u := by
  have : Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre q _
  obtain ⟨-, h₀, t, y, rfl, hy, -⟩ := id ht
  obtain ⟨c, z, hc, hz⟩ := h.exists_comp_eq_cocone hF
  obtain ⟨u, hu⟩ := exists_isFollowedBy ((isRelativeTensorProduct_iff ht.1 h₀ hy).1 ht)
    (c := c) (z := z) ((cancel_mono (underlying q).ι).1 ((Category.assoc _ _ _).trans
      ((congrArg (ι₀ ≫ ·) hc).trans ((h.ι₀_cocone F).trans
        (h₀.symm.trans (Category.assoc _ _ _).symm))))) hz
  exact ⟨y, z, u, t, c, ht, hy, hc, hz, hu⟩

end IsMemberGluing

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q] {F : MfldOp P ⟶ V}

/-- **⊗-excision and relative tensor products.**  A symmetric monoidal functor on a class of
manifolds satisfies ⊗-excision exactly when the inclusions exhibit its value at every collar-gluing,
with pieces and collar in the class, as the relative tensor product of the values on the pieces over
the value on the collar. -/
theorem isExcisive_iff : IsExcisive P q F ↔ IsSymMonFunctor (MfldOp.proj P) q F ∧
    ∀ (M : Mfld P) (f : C(M, ℝ)) (h : IsMemberGluing f),
      IsRelativeTensorProduct q (h.algebra F) (h.pair F) (h.cocone F) :=
  and_congr_right fun hF => forall₂_congr fun _ _ =>
    ⟨fun H h => (h.isRelativeTensorProduct_cocone_iff hF).2
        (H h.isCollarGluing h.left h.right h.collar),
      fun H hf h₁ h₂ h₀ => (IsMemberGluing.isRelativeTensorProduct_cocone_iff ⟨hf, h₁, h₂, h₀⟩ hF).1
        (H ⟨hf, h₁, h₂, h₀⟩)⟩

/-- **⊗-excision and the canonical morphism.**  A symmetric monoidal functor on a class of manifolds
satisfies ⊗-excision exactly when for every collar-gluing, with pieces and collar in the class, the
relative tensor product of the values on the pieces over the value on the collar exists and the
canonical morphism from it to the value at the manifold is an equivalence. -/
theorem isExcisive_iff_isInvertibleEdge :
    IsExcisive P q F ↔ IsSymMonFunctor (MfldOp.proj P) q F ∧
      ∀ (M : Mfld P) (f : C(M, ℝ)) (h : IsMemberGluing f),
        (∃ t, IsRelativeTensorProduct q (h.algebra F) (h.pair F) t) ∧
          ∀ {y z : (underlying q : SSet.{u + 1}) _⦋0⦌} (u : Edge y z),
            h.IsCanonicalMorphism F q u → IsInvertibleEdge u := by
  refine isExcisive_iff.trans (and_congr_right fun hF => forall₃_congr fun M f h =>
    ⟨fun H => ⟨⟨_, H⟩, fun u hu => hu.isInvertibleEdge_iff.2 H⟩, fun ⟨⟨t, ht⟩, H⟩ => ?_⟩)
  obtain ⟨y, z, u, hu⟩ := h.exists_isCanonicalMorphism hF.1 ht
  exact hu.isInvertibleEdge_iff.1 (H u hu)

end FurtherNotions.GluedExcision
