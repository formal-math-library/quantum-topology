import Canon.FactorizationHomology.GluedHomology
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.Proofs.CollarPair
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.Proofs.PairColimits
import Canon.Lemmas.FactorizationHomology.AssocRL.Proofs.ModulePair
import Canon.Lemmas.InfinityCat.FunTensorEquivalent
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.FurtherNotions.GluedExcision.LittleIntervals
import Canon.Lemmas.FurtherNotions.GluedExcision.Models.Excision
import Canon.FurtherNotions.IsotopyEquivalences

/-!
# ⊗-excision and the two-sided bar construction

Let `f : M → [-1, 1]` be a collar-gluing of a finitary manifold, with the pieces `M'` and `M''` and
the level set `M₀` over `0`, and let `F` be a symmetric monoidal functor from finitary manifolds to
`V`.  Ayala and Francis ask for ⊗-excision that the canonical morphism
`F(M') ⊗_{F(M₀ × ℝ)} F(M'') ≃ ∫_{[-1,1]} F ∘ f⁻¹ ⟶ F(M)` is an equivalence.  Its source is the
geometric realisation of the two-sided bar construction of the modules `F(M')` and `F(M'')` over the
algebra `F(M₀ × ℝ)`, and also the colimit of `F ∘ f⁻¹` over the disks in the interval.

## Main definition and results

* `FurtherTheory.IsExcisionMorphism hF f u`: the morphism `u` is the canonical one.
* `FurtherTheory.isGluedExcisive_iff_isExcisionMorphism`: `FurtherTheory.IsGluedExcisive` is the
  ⊗-excision of Ayala and Francis, and `FurtherTheory.isGluedExcisive_iff_forall_isInvertibleEdge`
  says so when all relative tensor products exist.
* `FurtherTheory.GluedHomologyTheory.exists_toHom_eq_iff_isExcisionMorphism`: the objects of
  `FurtherTheory.GluedHomologyTheory` are the functors with this property.
* `FurtherTheory.IsExcisionMorphism.exists_isColimitCocone`: the source of the canonical morphism is
  the factorization homology of the interval.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat FactorizationHomology
open ComparisonTheorems.IntervalAlgebra (assocRL IsAlgebraOf)
open ComparisonTheorems.IntervalModules
open FurtherNotions.GluedExcision (IsFollowedBy IsMemberGluing)

namespace FurtherTheory

/-- The cocone of the inclusions of the preimages of disks, as families with one member and as
single manifolds. -/
theorem preimageCocone_eq_preimageCone {n : ℕ} {M : GluedMfld.{u} n} {f : C(M, ℝ)} {J : Set ℝ}
    (hM : IsGluedManifold n M)
    (hf : ∀ U, IntervalOp.IsDiscLike J U → IsGluedManifold n (f ⁻¹' U)) :
    preimageCocone f hf hM =
      FurtherNotions.GluedExcision.preimageCone (P := gluedClass n) (M := M) f hf := by
  refine Eq.trans (congrArg (· ≫ CoherentNerve.ofNerve (OperadicNerve.Fam (GluedMfld.forget n)
    GluedMfld.continuous_comp)) (Eq.trans ?_ (nerveHomotopy_whiskerRight _ _).symm))
      (Category.assoc _ _ _)
  exact nerveHomotopy_congr rfl rfl fun _ => heq_of_eq (Subtype.ext (funext fun i => by
    obtain rfl := Subsingleton.elim (0 : Fin 1) i
    rfl))

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {F : (GluedMfldOp.{u} n).1 ⟶ V}
  {hF : F ≫ q = (GluedMfldOp n).2} {M : GluedMfld.{u} n} {f : C(M, ℝ)}
  {X : (underlying q : SSet.{u + 1}) _⦋0⦌}

/-- A cocone that `F` makes of the inclusions of the preimages of disks ends at `F(M)`. -/
theorem ι₁_eq_const_of_comp_eq_cocone (h : IsMemberGluing (P := gluedClass n) (M := M) f)
    {d : nerve (IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1})}
    (hd : d ≫ (underlying q).ι = h.cocone F) :
    ι₁ ≫ d = SSet.const ((underlyingMap F hF).app _ (GluedMfldOp.pt M)) :=
  (cancel_mono (underlying q).ι).1 ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hd).trans
    ((h.ι₁_cocone F).trans (SSet.const_comp ((underlyingMap F hF).app _ (GluedMfldOp.pt M))
      (underlying q).ι).symm)))

variable [InfinityCat.IsSymmetricMonoidal q]

variable (hF f) in
/-- Let `f : M → [-1, 1]` be a collar-gluing with the pieces `M' = f⁻¹[-1, 1)` and
`M'' = f⁻¹(-1, 1]` and the level set `M₀ = f⁻¹{0}`.  The morphism `u` from `X` to `F(M)` is *the
canonical morphism* `F(M') ⊗_{F(M₀ × ℝ)} F(M'') ≃ ∫_{[-1,1]} F ∘ f⁻¹ ⟶ F(M)`:

* `R` is the functor `f⁻¹` from the disks in `[-1, 1]` to manifolds, and `c` consists of the
  inclusions of the manifolds `f⁻¹ U` in `M`;
* `E` is the algebra `F(M₀ × ℝ)` with the right module `F(M')` and the left module `F(M'')` that
  the functor `F ∘ f⁻¹` gives, and `S` is the two-sided bar construction
  `F(M') ⊗ F(M₀ × ℝ) ⊗ ⋯ ⊗ F(M₀ × ℝ) ⊗ F(M'')`;
* `X` is the relative tensor product, the geometric realisation of `S`, by the colimit cocone `b`;
* `t` consists of morphisms from the values `F(f⁻¹ U)` to `X`.  A disk `U` that contains both end
  points has the value `S` at the number of its gaps, and there `t` is `b`;
* `d` consists of the values of `F` on the inclusions of the `f⁻¹ U` in `M`, and it is `t` followed
  by `u`. -/
def IsExcisionMorphism (u : Edge X ((underlyingMap F hF).app _ (GluedMfldOp.pt M))) : Prop :=
  ∃ R c, IsPreimageFunctor n (Set.Icc (-1) 1) f R c ∧
    ∃ E S, IsAlgebraOf (Set.Icc (-1) 1) q E (R ≫ F) ∧ IsBarConstruction q E S ∧
      ∃ b t d, (ι₀ ≫ b = S ∧ IsColimitCocone b X) ∧
        (ι₁ ≫ t = SSet.const X ∧
          AreEquivalentFunctors (nerveMap BothEnds.ι ▷ Δ[1] ≫ t) (gaps ▷ Δ[1] ≫ b)) ∧
        (d ≫ (underlying q).ι = c ≫ F ∧ ι₀ ≫ d = ι₀ ≫ t) ∧ IsFollowedBy t u d

section

variable {u : Edge X ((underlyingMap F hF).app _ (GluedMfldOp.pt M))}
  (hu : IsExcisionMorphism hF f u)

include hu

/-- The source of the canonical morphism is the colimit of the values on all disks, and the morphism
is the one that the inclusions in `M` induce on this colimit. -/
theorem IsExcisionMorphism.exists_cocone : ∃ R c, IsPreimageFunctor n (Set.Icc (-1) 1) f R c ∧
    ∃ hT : IntervalOp.IsAlgebra (Set.Icc (-1) 1) q (R ≫ F), ∃ t d, ι₀ ≫ t = valueDiagram hT.2.1 ∧
      IsColimitCocone t X ∧ d ≫ (underlying q).ι = c ≫ F ∧ ι₀ ≫ d = ι₀ ≫ t ∧
        IsFollowedBy t u d := by
  obtain ⟨R, c, hR, E, S, ⟨hE, hT, hT', hET⟩, hS, b, t, d, ⟨hb₀, hb⟩, ⟨ht, hbt⟩, ⟨hd, hdt⟩, hu⟩ :=
    hu
  have ht₀ : ι₀ ≫ t = valueDiagram hT := by
    refine hdt.symm.trans ((cancel_mono (underlying q).ι).1 ((Category.assoc _ _ _).trans
      ((congrArg (ι₀ ≫ ·) hd).trans (Eq.trans ?_ (Subcomplex.lift_ι _ _).symm))))
    obtain ⟨-, -, -, -, hW, hf, rfl, rfl⟩ := hR
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ F) (ι₀_nerveCocone_assoc (preimageInclusions f hf hW) _))
  exact ⟨R, c, hR, ⟨‹_›, hT, hT'⟩, t, d, ht₀, ((((colimits_of_intervals ⟨‹_›, hT, hT'⟩ hE hET).2.2 S
    hS).2 t X ht₀ ht).2.2 b hb₀ hb.1 hbt).2 hb, hd, hdt, hu⟩

/-- The canonical morphism is invertible exactly when the inclusions exhibit `F(M)` as the relative
tensor product. -/
theorem IsExcisionMorphism.isInvertibleEdge_iff (hF' : IsSymMonFunctor (GluedMfldOp n).2 q F)
    (h : IsMemberGluing (P := gluedClass n) (M := M) f) : IsInvertibleEdge u ↔
      FactorizationHomology.IsRelativeTensorProduct q (h.algebra F) (h.pair F) (h.cocone F) := by
  have : Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre q _
  obtain ⟨R, c, ⟨-, -, -, -, hM, hf, rfl, rfl⟩, -, t, d, -, ht, hd, hdt, hu⟩ := hu.exists_cocone
  replace hd : d ≫ (underlying q).ι = h.cocone F :=
    hd.trans (congrArg (· ≫ F) (preimageCocone_eq_preimageCone hM hf))
  have hd₁ := ι₁_eq_const_of_comp_eq_cocone (hF := hF) h hd
  rw [← hd, FurtherNotions.GluedExcision.isRelativeTensorProduct_iff (h.isModulePair hF')
    ((congrArg (ι₀ ≫ ·) hd).trans (h.ι₀_cocone F)) hd₁]
  exact (FurtherNotions.GluedExcision.isColimitCocone_iff_isInvertibleEdge ht hdt hd₁ hu).symm

/-- **Factorization homology of the interval is a relative tensor product** (Corollary 3.12 of Ayala
and Francis).  The source of the canonical morphism is a colimit of `F ∘ f⁻¹` over every ∞-category
`D` of disks in `[-1, 1]`, a localization of the ordinary category of disks at the isotopy
equivalences. -/
theorem IsExcisionMorphism.exists_isColimitCocone {D : SSet.{u + 1}}
    {L : nerve (IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)) ⟶ D}
    (hL : InfinityCat.IsLocalization L (isotopyEquivalences (Set.Icc (-1) 1))) :
    ∃ R c, IsPreimageFunctor n (Set.Icc (-1) 1) f R c ∧
      ∃ (hT : IsSymMonFunctor (IntervalOp (Set.Icc (-1) 1)).2 q (R ≫ F)) (i : D ⊗ Δ[1] ⟶ _),
        AreEquivalentFunctors (valueDiagram hT) (L ≫ ι₀ ≫ i) ∧ IsColimitCocone i X := by
  have : Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre q _
  have := hL.1
  obtain ⟨R, c, hR, hT, t, d, ht₀, ht, -⟩ := hu.exists_cocone
  obtain ⟨i, hi, hti⟩ := FurtherNotions.GluedExcision.exists_isColimitCocone_of_isLocalizationAt
    (isLocalizationAt_mem_of_isLocalization hL) FurtherNotions.GluedExcision.isColimitCocone_const_disc
    ht fun e he => by
      rw [ht₀]
      exact FurtherNotions.GluedExcision.isInvertibleEdge_of_isIsotopyEdge hT (Subcomplex.lift_ι _ _) he
  refine ⟨R, c, hR, hT.2.1, i, ?_, hi⟩
  rw [← ht₀, ← ι₀_comp_assoc]
  exact CobordismGeneral.Localisation.natEquiv_of_areNaturallyEquivalent (hti.comp_left ι₀)

end

variable (hF : IsSymMonFunctor (GluedMfldOp.{u} n).2 q F)

/-- If the relative tensor product exists, there is a canonical morphism from it. -/
theorem exists_isExcisionMorphism (h : IsMemberGluing (P := gluedClass n) (M := M) f)
    {E : assocRL.{u + 1}.1 ⟶ V} (hE : IsAlgebraOf (Set.Icc (-1) 1) q E (h.pair F))
    (hX : ComparisonTheorems.IntervalModules.IsRelativeTensorProduct q E X) :
    ∃ u : Edge X ((underlyingMap F hF.1).app _ (GluedMfldOp.pt M)),
      IsExcisionMorphism hF.1 f u := by
  have : Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre q _
  obtain ⟨hE', hT, hT', hET⟩ := id hE
  obtain ⟨h₁, -, h₃⟩ := colimits_of_intervals ⟨‹_›, hT, hT'⟩ hE' hET
  obtain ⟨t, ht₀, ht⟩ := (h₁ X).2 hX
  obtain ⟨S, hS, -⟩ := hX
  obtain ⟨-, ⟨b, hb₀, hb₁, hb⟩, key⟩ := (h₃ S hS).2 t X ht₀ ht.1
  obtain ⟨d, -, hd, -⟩ := h.exists_comp_eq_cocone hF.1
  have hdt : ι₀ ≫ d = ι₀ ≫ t := by
    refine (cancel_mono (underlying q).ι).1 ((Category.assoc _ _ _).trans
      ((congrArg (ι₀ ≫ ·) hd).trans ((h.ι₀_cocone F).trans ?_)))
    rw [ht₀]
    exact (Subcomplex.lift_ι _ _).symm
  obtain ⟨u, hu⟩ := FurtherNotions.GluedExcision.exists_isFollowedBy ht hdt
    (ι₁_eq_const_of_comp_eq_cocone (hF := hF.1) h hd)
  obtain ⟨R, c, -, -, hR, -⟩ := exists_isPreimageFunctor_of_isCollarGluing (q := q)
    h.isCollarGluing h.left h.right h.collar
  refine ⟨u, R, c, hR, E, S, ?_, hS, b, t, d, ⟨hb₀, (key b hb₀ hb₁ hb).1 ht⟩, ⟨ht.1, hb⟩,
    ⟨?_, hdt⟩, hu⟩ <;> obtain ⟨-, -, -, -, hM, hf, rfl, rfl⟩ := hR
  · exact hE
  · exact hd.trans (congrArg (· ≫ F) (preimageCocone_eq_preimageCone hM hf)).symm

/-- **⊗-excision, as Ayala and Francis define it.**  A symmetric monoidal functor `F` from finitary
manifolds to `V` satisfies ⊗-excision exactly when for every collar-gluing `f : M → [-1, 1]`, with
finitary pieces `M'` and `M''` and finitary collar `M₀ × ℝ`, the canonical morphism
`F(M') ⊗_{F(M₀ × ℝ)} F(M'') ≃ ∫_{[-1,1]} F ∘ f⁻¹ ⟶ F(M)` is an equivalence.  Its source is the
geometric realisation of the two-sided bar construction.  No colimits are asked of `V`, so that the
existence of the relative tensor product is a part of the condition; a canonical morphism exists as
soon as it does, by `FurtherTheory.exists_isExcisionMorphism`. -/
theorem isGluedExcisive_iff_isExcisionMorphism :
    IsGluedExcisive n q F ↔ ∀ (M : GluedMfld.{u} n) (f : C(M, ℝ)), IsCollarGluing n f →
      IsGluedManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1) →
      IsGluedManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1) →
      IsGluedManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ) →
        (∃ X, ∃ u : Edge X _, IsExcisionMorphism hF.1 f u) ∧
          ∀ X (u : Edge X _), IsExcisionMorphism hF.1 f u → IsInvertibleEdge u := by
  refine ((FurtherNotions.GluedExcision.isExcisive_iff (P := gluedClass n) (q := q) (F := F)).trans
    (and_iff_right hF)).trans (forall₂_congr fun M f =>
      ⟨fun H hf left right collar => ?_, fun H h => ?_⟩)
  · let h : IsMemberGluing (P := gluedClass n) (M := M) f := ⟨hf, left, right, collar⟩
    refine ⟨?_, fun X u hu => (hu.isInvertibleEdge_iff hF h).2 (H h)⟩
    obtain ⟨d, X, hd, hX⟩ := h.exists_comp_eq_cocone hF.1
    have hd₀ := (congrArg (ι₀ ≫ ·) hd).trans (h.ι₀_cocone F)
    have hT := (h.isModulePair hF).2.1
    obtain ⟨E, hE, hET⟩ := ComparisonTheorems.IntervalAlgebra.exists_isOperadMap hT.2.1 hT.2.2
    exact ⟨X, exists_isExcisionMorphism hF h ⟨hE, hT.2.1, hT.2.2, hET⟩
      (((colimits_of_intervals hT hE hET).1 X).1 ⟨d, (cancel_mono (underlying q).ι).1
        ((Category.assoc _ _ _).trans (hd₀.trans (Subcomplex.lift_ι _ _).symm)),
        (FurtherNotions.GluedExcision.isRelativeTensorProduct_iff (h.isModulePair hF) hd₀ hX).1
          (hd ▸ H h)⟩)⟩
  · obtain ⟨⟨X, u, hu⟩, H'⟩ := H h.isCollarGluing h.left h.right h.collar
    exact (hu.isInvertibleEdge_iff hF h).1 (H' X u hu)

/-- **Homology theories, as Ayala and Francis define them.**  The objects of the ∞-category of
homology theories are the symmetric monoidal functors `F` from finitary manifolds to `V` that
satisfy ⊗-excision: for every collar-gluing `f : M → [-1, 1]`, with finitary pieces `M'` and `M''`
and finitary collar `M₀ × ℝ`, the canonical morphism `F(M') ⊗_{F(M₀ × ℝ)} F(M'') ⟶ F(M)` from the
two-sided bar construction is an equivalence. -/
theorem GluedHomologyTheory.exists_toHom_eq_iff_isExcisionMorphism :
    (∃ T : (GluedHomologyTheory n q).obj _⦋0⦌, GluedHomologyTheory.toHom n q T = F) ↔
      ∃ hF : IsSymMonFunctor (GluedMfldOp.{u} n).2 q F,
        ∀ (M : GluedMfld.{u} n) (f : C(M, ℝ)), IsCollarGluing n f →
          IsGluedManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1) →
          IsGluedManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1) →
          IsGluedManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ) →
            (∃ X, ∃ u : Edge X _, IsExcisionMorphism hF.1 f u) ∧
              ∀ X (u : Edge X _), IsExcisionMorphism hF.1 f u → IsInvertibleEdge u := by
  refine ⟨?_, fun ⟨hF, h⟩ => ⟨⟨⟨homVertexEquiv _ _ F, homVertexEquiv_mem_funTensor hF⟩,
    (vertex_mem_fullSubcomplex_iff _).2 ?_⟩, Equiv.symm_apply_apply _ _⟩⟩
  · rintro ⟨T, rfl⟩
    have h : IsGluedExcisive n q (GluedHomologyTheory.toHom n q T) :=
      (vertex_mem_fullSubcomplex_iff _).1 T.2
    exact ⟨h.1, (isGluedExcisive_iff_isExcisionMorphism h.1).1 h⟩
  · change IsGluedExcisive n q ((homVertexEquiv _ _).symm (homVertexEquiv _ _ F))
    rw [Equiv.symm_apply_apply]
    exact (isGluedExcisive_iff_isExcisionMorphism hF).2 h

/-- **⊗-excision when relative tensor products exist**, as they do in the source, where all colimits
exist in `V`.  Then every collar-gluing has a canonical morphism, and ⊗-excision says that all
canonical morphisms are equivalences. -/
theorem isGluedExcisive_iff_forall_isInvertibleEdge
    (hV : HasColimitsOfShape (nerve (AsSmall.{u + 1} SimplexCategoryᵒᵖ)) (underlying q)) :
    IsGluedExcisive n q F ↔ ∀ (M : GluedMfld.{u} n) (f : C(M, ℝ)), IsCollarGluing n f →
      IsGluedManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1) →
      IsGluedManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1) →
      IsGluedManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ) →
        ∀ X (u : Edge X _), IsExcisionMorphism hF.1 f u → IsInvertibleEdge u := by
  refine (isGluedExcisive_iff_isExcisionMorphism hF).trans (forall₂_congr fun M f =>
    forall₄_congr fun hf left right collar => and_iff_right ?_)
  let h : IsMemberGluing (P := gluedClass n) (M := M) f := ⟨hf, left, right, collar⟩
  have hT := (h.isModulePair hF).2.1
  obtain ⟨E, hE, hET⟩ := ComparisonTheorems.IntervalAlgebra.exists_isOperadMap hT.2.1 hT.2.2
  obtain ⟨S, hS⟩ := exists_isBarConstruction hT.1 hE
  obtain ⟨b, X, hb⟩ := hV S
  exact ⟨X, exists_isExcisionMorphism hF h ⟨hE, hT.2.1, hT.2.2, hET⟩ ⟨S, hS, b, hb⟩⟩

end FurtherTheory
