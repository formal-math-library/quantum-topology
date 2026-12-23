import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.MapsToKeptPoints
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.LinePoints
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.Classify

/-!
# Maps to the stack of lines are lines

The points over ordinary algebras of the derived stack of lines are the invertible modules.  So the
maps to it from a prestack in groupoids on ordinary algebras are the lines on the prestack.

## Main results

* `LanglandsStatement.StackLine.nonempty_iso_of_toLines_hom`: lines with isomorphic morphisms to the
  prestack of lines.
* `LanglandsStatement.StackLine.exists_classify`: the line of a map to the stack of lines.
* `LanglandsStatement.StackLine.nonempty_iso_of_classify`: its uniqueness up to isomorphism.
-/

noncomputable section

universe u

open CategoryTheory SSet DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat

namespace LanglandsStatement.StackLine

/-- Lines with isomorphic morphisms to the prestack of lines are isomorphic. -/
theorem nonempty_iso_of_toLines_hom {k : Type u} [CommRing k] {V : ClassicalPrestack k}
    {M N : StackLine V} (α : M.toLines ⟶ N.toLines) : Nonempty (M.Iso N) := by
  let f (a : V.obj) : LinePoint.Hom (M.toLines.obj a) (N.toLines.obj a) := α.app a
  have hf (a : V.obj) : 𝟙 (V.p.obj a) = (f a).base :=
    @IsHomLift.eq_of_isHomLift _ _ _ _ (linePrestack k).p (M.toLines.obj a) (N.toLines.obj a)
      (𝟙 (V.p.obj a)) (α.app a) (α.isHomLift' a)
  let g (a : V.obj) : M.module a →ₗ[V.p.obj a] N.module a :=
    { toFun := (f a).map
      map_add' := (f a).map.map_add
      map_smul' := fun r x => ((f a).map.map_smulₛₗ r x).trans
        (congrArg (fun h : V.p.obj a ⟶ V.p.obj a => h.hom r • (show N.module a from (f a).map x))
          (hf a).symm) }
  have hg (a : V.obj) : Function.Bijective (g a) :=
    Module.Invertible.bijective_of_surjective (LinearMap.range_eq_top.1
      ((Submodule.span_eq _).symm.trans (f a).span_range))
  exact ⟨⟨fun a => .ofBijective (g a) (hg a), fun {a b} φ x =>
    congrArg (fun h : LinePoint.Hom (M.toLines.obj a) (N.toLines.obj b) => h.map x)
      (α.naturality φ)⟩⟩

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k} {V : ClassicalPrestack k}
  {j : (linePrestack k).toPrestack ⟶ Z} (hj : IsUniversalMapTo IsDerivedStack j.hom)

include hj

/-- **Every map to the stack of lines is a line.** -/
theorem exists_classify (g : V.toPrestack ⟶ Z) :
    ∃ M : StackLine V, AreNaturallyEquivalentOver Z.proj (Prestack.Hom.points (M.classify j))
      (Prestack.Hom.points g) := by
  have h : KeepsPoints j := isEquivalence_toClassicalPoints_lines hj
  obtain ⟨F, hF⟩ := h.exists_toPrestackMap_comp g
  refine ⟨(tautologicalLine k).pullback F, CatTransfer.areNaturallyEquivalentOver_trans
    Z.property.isCoCartesianFibration (areNaturallyEquivalentOver_classify_pullback j F _) ?_⟩
  rwa [classify_tautologicalLine]

/-- **Lines with homotopic maps to the stack of lines are isomorphic.** -/
theorem nonempty_iso_of_classify {M N : StackLine V}
    (h : AreNaturallyEquivalentOver Z.proj (Prestack.Hom.points (M.classify j))
      (Prestack.Hom.points (N.classify j))) : Nonempty (M.Iso N) := by
  have hk : KeepsPoints j := isEquivalence_toClassicalPoints_lines hj
  obtain ⟨α⟩ := hk.nonempty_hom h
  exact nonempty_iso_of_toLines_hom α

end LanglandsStatement.StackLine

end
