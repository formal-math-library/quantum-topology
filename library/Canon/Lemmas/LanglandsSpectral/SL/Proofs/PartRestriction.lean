import Canon.Lemmas.DerivedGeometry.MappingPrestack.CoverDescent
import Canon.Lemmas.DerivedGeometry.ProperPushforward.DiagonalAffine
import Canon.Lemmas.DerivedGeometry.Sieves.Basic
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RestrictionBaseChange
import Canon.Lemmas.LanglandsSpectral.SL.SieveExtension

/-!
# Affineness of restriction to a part is tested on slices of the base

Restriction of mapping objects to a full part is affine as soon as it is after pulling the part
back along an equivalence of bases, or to the slices under all vertices.  For a left fibration
`v : S ⟶ B` these slices map by trivial fibrations to the slices of `B`, so the parts that are
inverse images of parts there may be tested in `B`.

See more: Lurie, *Higher topos theory*, Proposition 2.1.2.9.

## Main results

* `LanglandsSpectral.isAffineMorphism_partInclusion_of_slices`: it is enough to test on slices.
* `LanglandsSpectral.isAffineMorphism_partInclusion_of_rlp`: inverse images along trivial
  fibrations.
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization DerivedGeometry
open SSet (leftFibrations leftHornInclusions Quasicategory)

noncomputable section

namespace LanglandsSpectral

variable {S S' : SSet.{u}} [Quasicategory S] [Quasicategory S'] (s : S' ⟶ S) {P : Set (S _⦋0⦌)}

omit [Quasicategory S] [Quasicategory S'] in
/-- A full part pulls back to the full part on the inverse image, compatibly with the
inclusions. -/
theorem exists_part_square (P : Set (S _⦋0⦌)) :
    ∃ (g : (Over.map s).obj (Over.mk (fullSubcomplex S' (s.app _ ⁻¹' P)).ι) ⟶
        Over.mk (fullSubcomplex S P).ι)
      (g' : (Over.map s).obj (Over.mk (𝟙 S')) ⟶ Over.mk (𝟙 S)),
      IsPullback g.left (fullSubcomplex S' (s.app _ ⁻¹' P)).ι (fullSubcomplex S P).ι s ∧
      IsPullback g'.left (𝟙 S') (𝟙 S) s ∧
      g.left ≫ (partInclusion (fullSubcomplex S P)).left =
        (partInclusion (fullSubcomplex S' (s.app _ ⁻¹' P))).left ≫ g'.left := by
  have e : (fullSubcomplex S P).preimage s = fullSubcomplex S' (s.app _ ⁻¹' P) :=
    (preimage_fullSubcomplex_eq s (𝟙 S') (Q := s.app _ ⁻¹' P) fun _ => Iff.rfl).trans
      (Subfunctor.ext rfl)
  rw [← e]
  have hb := isPullback_fromPreimage s (fullSubcomplex S P)
  have : IsIso (𝟙 S') := ⟨𝟙 S', Category.id_comp _, Category.id_comp _⟩
  have : IsIso (𝟙 S) := ⟨𝟙 S, Category.id_comp _, Category.id_comp _⟩
  exact ⟨Over.homMk _ hb.w.symm,
    Over.homMk s ((Category.comp_id s).trans (Category.id_comp s).symm),
    hb.flip, IsPullback.of_vert_isIso ⟨(Category.comp_id s).trans (Category.id_comp s).symm⟩,
    hb.w.symm⟩

/-- **Restriction to a part is affine if it is on an equivalent base.** -/
theorem isAffineMorphism_partInclusion_of_isEquivalence (hs : InfinityCat.IsEquivalence s)
    (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P) {W : Over S} (hW : leftFibrations W.hom)
    (h : IsAffineMorphism (precomp (partInclusion (fullSubcomplex S' (s.app _ ⁻¹' P)))
      ((Over.pullback s).obj W)).left) :
    IsAffineMorphism (precomp (partInclusion (fullSubcomplex S P)) W).left := by
  obtain ⟨g, g', hg, hg', hj⟩ := exists_part_square s P
  exact isAffineMorphism_precomp_of_isEquivalence _ _ hs hj
    (leftFibrations_fullSubcomplex_ι P hP)
    (MorphismProperty.of_isIso leftHornInclusions.{u}.rlp (𝟙 S)) hW hg hg' h

omit [Quasicategory S'] s S' in
/-- **Restriction to a part into an affine left fibration is affine if it is on the slices under
all vertices.** -/
theorem isAffineMorphism_partInclusion_of_slices (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P)
    {W : Over S} (hW : leftFibrations W.hom) (hWa : IsAffineMorphism W.hom)
    (h : ∀ (y : S _⦋0⦌) (W' : Over (slice y)), leftFibrations W'.hom →
      IsAffineMorphism W'.hom → IsAffineMorphism (precomp
        (partInclusion (fullSubcomplex (slice y) ((sliceEnd y).app _ ⁻¹' P))) W').left) :
    IsAffineMorphism (precomp (partInclusion (fullSubcomplex S P)) W).left := by
  refine isAffineMorphism_precomp_of_leftFibrations (partInclusion (fullSubcomplex S P))
    (leftFibrations_fullSubcomplex_ι P hP)
    (MorphismProperty.of_isIso leftHornInclusions.{u}.rlp (𝟙 S)) hW fun y => ?_
  let c : (slice y) _⦋0⦌ := SSet.yonedaEquiv (pullback.lift (𝟙 _)
    ((SSet.const y : (Δ[0] : SSet.{u}) ⟶ S) ≫ constantArrows S)
    (by rw [Category.assoc, constantArrows_arrowSource, Category.id_comp, Category.comp_id]))
  have hc : (sliceEnd y).app _ c = y := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd_assoc, Category.assoc,
      constantArrows_arrowTarget, Category.comp_id, SSet.yonedaEquiv_const]
  obtain ⟨g, g', hg, hg', hj⟩ := exists_part_square (sliceEnd y) P
  exact ⟨slice y, quasicategory_slice y, sliceEnd y, _, _, g, g', _, c, leftFibrations_sliceEnd y,
    hc, hg, hg', hj, h y _ (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (isPullback_left (sliceEnd y) W) hW)
      (have := quasicategory_slice y
      hWa.of_isPullback (isPullback_left (sliceEnd y) W) (leftFibrations_sliceEnd y))⟩

/-- **Inverse images along trivial fibrations.**  If restriction to a part of `S` is affine into
every affine left fibration, so is restriction to its inverse image under a trivial fibration. -/
theorem isAffineMorphism_partInclusion_of_rlp
    (hs : (MorphismProperty.monomorphisms SSet.{u}).rlp s)
    (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P) {W : Over S'} (hW : leftFibrations W.hom)
    (hWa : IsAffineMorphism W.hom)
    (h : ∀ W' : Over S, leftFibrations W'.hom → IsAffineMorphism W'.hom →
      IsAffineMorphism (precomp (partInclusion (fullSubcomplex S P)) W').left) :
    IsAffineMorphism (precomp (partInclusion (fullSubcomplex S' (s.app _ ⁻¹' P))) W).left := by
  have he : InfinityCat.IsEquivalence s :=
    isEquivalence_of_trivialFibration s
      fun n => hs _ (MorphismProperty.monomorphisms.infer_property _)
  obtain ⟨σ, -, hσ⟩ := exists_lift_of_rlp_mono hs (⊥ : S.Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to S') (𝟙 S) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  refine isAffineMorphism_partInclusion_of_isEquivalence σ (P := s.app _ ⁻¹' P)
    (IsEquivalence.of_comp_right he (hσ.symm ▸ isEquivalence_identity S))
    (fun x y e hx => hP _ _ (e.map s) hx) hW ?_
  have e : σ.app _ ⁻¹' (s.app _ ⁻¹' P) = P := Set.ext fun x => by
    change s.app _ (σ.app _ x) ∈ P ↔ x ∈ P
    rw [← NatTrans.comp_app_apply σ s, hσ]
    rfl
  rw [e]
  exact h _ (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_left σ W) hW)
    (hWa.of_isPullback_equivalence hW
      (IsEquivalence.of_comp_right he (hσ.symm ▸ isEquivalence_identity S)) (isPullback_left σ W))

end LanglandsSpectral

end
