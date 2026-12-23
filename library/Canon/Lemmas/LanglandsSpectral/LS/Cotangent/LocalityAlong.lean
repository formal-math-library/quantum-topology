import Canon.Lemmas.DerivedGeometry.PerfectStacks.FibreProduct.Stack
import Canon.Lemmas.InfinityCat.MonoLocal
import Canon.Lemmas.InfinityCat.ReflectiveRestriction
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.LoopsPullback

/-!
# Locality of pulled back loops

The pullback of a left fibration along a map of bases is local along a map over the new base when
the left fibration is local along the same map over the old one.  The base is local along every
map, so loops at a section are local wherever the left fibration is.

## Main results

* `LanglandsSpectral.isLocalAlong_pullbackOver`.
* `LanglandsSpectral.isLocalAlong_loops`.
-/

noncomputable section

universe u

open CategoryTheory Limits SSet InfinityCat

namespace LanglandsSpectral

variable {A B : SSet.{u}}

/-- A base change is local along a map as soon as the left fibration is along its image. -/
theorem isLocalAlong_pullbackOver (w : A ⟶ B) {T T' : Over A} (g : T ⟶ T') (D : Over B)
    (h : IsLocalAlong ((Over.map w).map g) D) : IsLocalAlong g (pullbackOver w D) := by
  have sq := IsPullback.of_hasPullback D.hom w
  rw [isLocalAlong_iff_isEquivalence_precomp] at h ⊢
  have e := InfinityCat.IsEquivalence.iso_comp_iso h (mapOverIsoOfIsPullback sq T'.hom)
    (mapOverIsoOfIsPullback sq T.hom).symm
  refine (congrArg InfinityCat.IsEquivalence ?_).mp e
  rw [Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq]
  exact (mapOverIsoOfIsPullback_precomp sq g.left (Over.w g)).symm

/-- The base is local along every map. -/
theorem isLocalAlong_base {T T' : Over B} (g : T ⟶ T') : IsLocalAlong g (Over.mk (𝟙 B)) := by
  have : Mono (Over.mk (𝟙 B)).hom := inferInstanceAs (Mono (𝟙 B))
  exact isLocalAlong_of_mono g (MorphismProperty.rlp_of_isIso _ (𝟙 _))
    fun _ => ⟨Over.homMk T'.hom⟩

/-- **The loops at a section are local along a monomorphism along which the left fibration is.** -/
theorem isLocalAlong_loops {D : Over B} (s : Over.mk (𝟙 B) ⟶ D) (hD : leftFibrations D.hom)
    {T T' : Over B} (g : T ⟶ T') [Mono g.left] (h : IsLocalAlong g D) :
    IsLocalAlong g (pathFibreProduct s s) :=
  have hid : leftFibrations (Over.mk (𝟙 B)).hom :=
    MorphismProperty.id_mem SSet.leftHornInclusions.{u}.rlp _
  DerivedGeometry.isLocalAlong_pathFibreProduct g s s hid hid hD (isLocalAlong_base g)
    (isLocalAlong_base g) h

/-- **Pulled back loops are local along a monomorphism along whose image the left fibration is.** -/
theorem isLocalAlong_pullbackOver_loops (w : A ⟶ B) {D : Over B} (s : Over.mk (𝟙 B) ⟶ D)
    (hD : leftFibrations D.hom) {T T' : Over A} (g : T ⟶ T') [Mono g.left]
    (h : IsLocalAlong ((Over.map w).map g) D) :
    IsLocalAlong g (pullbackOver w (pathFibreProduct s s)) := by
  have : Mono ((Over.map w).map g).left := inferInstanceAs (Mono g.left)
  exact isLocalAlong_pullbackOver w g _ (isLocalAlong_loops s hD _ h)

end LanglandsSpectral

end
