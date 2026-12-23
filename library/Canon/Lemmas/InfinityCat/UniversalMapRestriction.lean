import Canon.DerivedGeometry.Descent
import Canon.Lemmas.InfinityCat.LeftStraighten.MappingComplex
import Canon.Lemmas.InfinityCat.ReflectiveRestriction

/-!
# Universal maps restrict to a reflective part of the base

Restriction of mapping complexes over a base agrees with precomposition, so locality along a map
can be checked on the simplicial sets of maps over the base.  Along a deformation retraction of
the base onto a simplicial subset `A` that inverts its tracks, the part over `A` of a map universal
for a property is universal among maps to the left fibrations over `A` whose base change along the
retraction has the property.

## Main results

* `SSet.isLocalAlong_iff_isEquivalence_precomp`, `SSet.isLocalAlong_of_restricts`.
* `SSet.isLocalAlong_of_leftAnodyne`: left fibrations are local along left anodyne maps.
* `SSet.IsLocalAlong.preimage`: universal maps restrict.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open InfinityCat

noncomputable section

namespace SSet

variable {B : SSet.{u}}

/-- Restriction of mapping complexes is precomposition. -/
theorem overSHomPrecomp_comp_iso {T T' : Over B} (g : T ⟶ T') (W : Over B) :
    overSHomPrecomp g W ≫ (overSHomIsoMapOver T W).hom =
      (overSHomIsoMapOver T' W).hom ≫ mapOver.precomp g.left (Over.w g) W.hom := by
  ext n a
  refine Subtype.ext ?_
  ext m z
  rfl

/-- Locality along a map, on the simplicial sets of maps over the base. -/
theorem isLocalAlong_iff_isEquivalence_precomp {T T' : Over B} (g : T ⟶ T') (W : Over B) :
    IsLocalAlong g W ↔ IsEquivalence (mapOver.precomp g.left (Over.w g) W.hom) := by
  constructor
  · intro h
    have e := h.iso_comp_iso (overSHomIsoMapOver T' W).symm (overSHomIsoMapOver T W)
    rwa [Iso.symm_hom, overSHomPrecomp_comp_iso, Iso.inv_hom_id_assoc] at e
  · intro h
    have e := h.iso_comp_iso (overSHomIsoMapOver T' W) (overSHomIsoMapOver T W).symm
    rwa [Iso.symm_hom, ← reassoc_of% (overSHomPrecomp_comp_iso g W), Iso.hom_inv_id,
      Category.comp_id] at e

/-- A left fibration along which restriction is a trivial fibration is local. -/
theorem isLocalAlong_of_restricts {T T' : Over B} {g : T ⟶ T'} {W : Over B}
    (hW : leftFibrations W.hom) (h : LeftLocalization.Restricts g W) : IsLocalAlong g W := by
  have := leftFibrations.kanComplex_mapOver hW T.hom
  have := leftFibrations.kanComplex_mapOver hW T'.hom
  rw [isLocalAlong_iff_isEquivalence_precomp]
  exact isEquivalence_of_trivialFibration _
    fun n => h _ (MorphismProperty.monomorphisms.infer_property _)

/-- Left fibrations are local along left anodyne maps. -/
theorem isLocalAlong_of_leftAnodyne {T T' : Over B} (g : T ⟶ T') (hg : leftAnodyne g.left)
    {W : Over B} (hW : leftFibrations W.hom) : IsLocalAlong g W :=
  isLocalAlong_of_restricts hW (LeftLocalization.restricts_of_leftAnodyne g hg hW)

section retraction

variable (A : B.Subcomplex) [Quasicategory (A : SSet.{u})]
  (r : B ⟶ (A : SSet.{u})) (H : Δ[1] ⊗ B ⟶ B)
  (h₀ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H = 𝟙 _)
  (h₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H = r ≫ A.ι)
  (hA : Δ[1] ◁ A.ι ≫ H = snd _ _ ≫ A.ι)
  (hinv : ∀ s : B _⦋0⦌, (A : SSet.{u}).IsInvertibleEdge
    (yonedaEquiv (lift (𝟙 Δ[1]) (const s) ≫ H ≫ r)))

include h₀ h₁ hA hinv in
/-- If the base change of a left fibration `G` over `A` is local along a map from a simplicial set
over `A` to a left fibration over the whole base, then `G` is local along the part of that map
over `A`. -/
theorem IsLocalAlong.preimage {P : Over (A : SSet.{u})} {W : Over B} (hW : leftFibrations W.hom)
    {η : (Over.map A.ι).obj P ⟶ W} (η₀ : P ⟶ Over.mk (A.fromPreimage W.hom))
    (hη₀ : η₀.left ≫ (A.preimage W.hom).ι = η.left) {G : Over (A : SSet.{u})}
    (hG : leftFibrations G.hom) (h : IsLocalAlong η ((Over.pullback r).obj G)) :
    IsLocalAlong η₀ G := by
  rw [isLocalAlong_iff_isEquivalence_precomp] at h ⊢
  exact LeftLocalization.isEquivalence_precomp_preimage A r H h₀ h₁ hA hinv hW hG
    (IsPullback.of_hasPullback G.hom r) η₀.left hη₀ (Over.w η₀) (Over.w η) h

end retraction

end SSet
