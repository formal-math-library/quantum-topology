import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.AdjunctionUnit
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Comparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.ShriekComposition
import Canon.Lemmas.LanglandsSatake.ClosedDual.ClosedImmersion
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Costalks of complexes given locally as direct images from a closed subvariety

Costalks do not change under restriction to an open, nor under the direct image along a closed
immersion, whose unit is invertible by Kashiwara's equivalence; and the latter commutes with
duality. So bounds on the costalks of a complex and of its dual pass to the direct image.

## Main results

* `LanglandsSatake.isGE_costalk_closedPush`, `LanglandsSatake.isGE_costalk_dual_closedPush`
-/

universe w u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison

noncomputable section

namespace LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) {X Y : SmoothVariety k} (g : X ⟶ Y)

omit [IsAlgClosed k] in
/-- Extraordinary inverse images of holonomic complexes compose. -/
theorem nonempty_shriekPullback_comp {Z : SmoothVariety k} (f : X ⟶ Y) (g : Y ⟶ Z)
    {M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))}
    (hM : holonomicComplexes Z.obj M) :
    Nonempty ((shriekPullback f.hom).obj ((shriekPullback g.hom).obj M) ≅
      (shriekPullback (f ≫ g).hom).obj M) := by
  have := X.property.1
  have := X.property.2.2
  have := Y.property.1
  have := Y.property.2.2
  have := Z.property.1
  exact ⟨(shriekPullbackCompIso f.hom g.hom).app ⟨M, hM.1⟩⟩

include P in
/-- Kashiwara: a holonomic complex is the restriction of its direct image along a closed
immersion. -/
theorem nonempty_shriekPullback_closedPush [IsClosedImmersion g.hom.left]
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X.obj))}
    (hK : holonomicComplexes X.obj K) :
    Nonempty ((shriekPullback g.hom).obj ((directImage g.hom).obj K) ≅ K) := by
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Y.obj)
  obtain ⟨adj, hu⟩ :=
    P.exists_holPush_adjunction_of_comparison g (nonempty_rightComparison g ‹_›)
  exact ⟨((holonomicComplexes X.obj).ι.mapIso ((asIso adj.unit).app ⟨K, hK⟩)).symm⟩

include P in
/-- **Costalks of a direct image along a closed immersion.** A bound on the costalk of `K` at a
point is one on the costalk of `g_* K` at its image. -/
theorem isGE_costalk_closedPush [IsClosedImmersion g.hom.left]
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X.obj))}
    (hK : holonomicComplexes X.obj K) (x : point (k := k) ⟶ X) {a : ℤ}
    (h : ((shriekPullback x.hom).obj K).IsGE a) :
    ((shriekPullback (x ≫ g).hom).obj ((directImage g.hom).obj K)).IsGE a := by
  obtain ⟨e⟩ := nonempty_shriekPullback_comp x g (P.push g K hK)
  obtain ⟨e'⟩ := nonempty_shriekPullback_closedPush P g hK
  exact DerivedCategory.TStructure.t.isGE_of_iso ((shriekPullback x.hom).mapIso e'.symm ≪≫ e) a

include P in
/-- **Costalks of the dual of a direct image along a closed immersion.** A bound on the costalk of
the dual of `K` at a point is one on the costalk of the dual of `g_* K` at its image. -/
theorem isGE_costalk_dual_closedPush [IsClosedImmersion g.hom.left]
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X.obj))}
    (hK : holonomicComplexes X.obj K) (x : point (k := k) ⟶ X) {a : ℤ}
    (h : ((shriekPullback x.hom).obj ((duality X.obj).obj (.op K))).IsGE a) :
    ((shriekPullback (x ≫ g).hom).obj
      ((duality Y.obj).obj (.op ((directImage g.hom).obj K)))).IsGE a := by
  obtain ⟨e⟩ := nonempty_holDual_comp_holPush_iso_of_isClosedImmersion P g ‹IsClosedImmersion g.hom.left›
  have : DerivedCategory.TStructure.t.IsGE ((shriekPullback (x ≫ g).hom).obj
      ((holonomicComplexes Y.obj).ι.obj ((P.holDual X ⋙ P.holPush g).obj (.op ⟨K, hK⟩)))) a :=
    isGE_costalk_closedPush P g (P.dual X K hK) x h
  exact DerivedCategory.TStructure.t.isGE_of_iso ((shriekPullback (x ≫ g).hom).mapIso
    ((holonomicComplexes Y.obj).ι.mapIso (e.app (.op ⟨K, hK⟩)))) a

end LanglandsSatake

end
