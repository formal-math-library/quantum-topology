import Canon.LanglandsStatement.RankOne.Transform
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.InfinityCat.RightAdjointValueRetract
import Canon.Lemmas.InfinityCat.UnitVertexUnique
import Canon.Lemmas.LanglandsTheory.RankOne.PointValueUnit
import Canon.Lemmas.LanglandsStatement.RankOne.BasePoint

/-!
# Skyscrapers are determined by their universal property

A skyscraper at `σ` represents `M ↦ Hom(σ^* M, O)`, so any two are isomorphic on every prestack.
As `σ` is a section of `Y ⟶ pt`, its global sections, the value at it of a right adjoint of
pullback along `Y ⟶ pt`, are the structure sheaf of the point.

## Main results

* `LanglandsTheory.RankOne.nonempty_representableBy_skyscraper`: the universal property;
* `LanglandsTheory.RankOne.nonempty_iso_skyscraper`: uniqueness up to isomorphism;
* `LanglandsTheory.RankOne.nonempty_iso_structureSheaf_globalSections`: the global sections.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory.RankOne

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k} {σ : point k ⟶ Y}
  {s s' : (QCoh Y : SSet.{u + 1}) _⦋0⦌}

/-- A tensor product of no sheaves is isomorphic to the structure sheaf. -/
theorem nonempty_iso_structureSheaf_of_isTensorOf_nil {t : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (ht : InfinityCat.IsTensorOf (qcohProj Y) ![] t.1) :
    Nonempty (hoObj t ≅ hoObj (structureSheaf Y)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨w, -, e, hc, he⟩ := ht
  exact IsUnitVertex.nonempty_iso
    (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y)
    ⟨e.edge, he, hc, e.tgt_eq⟩ (isUnitVertex_structureSheaf Y)

/-- **The universal property**: maps to the skyscraper at `σ` are maps from the restriction to
`σ` to the structure sheaf of the point. -/
theorem nonempty_representableBy_skyscraper (h : IsSkyscraper σ s) :
    Nonempty (((hoFunctor.map (underlyingPullback σ)).toFunctor.op ⋙
      yoneda.obj (hoObj (structureSheaf (point k)))).RepresentableBy (hoObj s)) := by
  have := quasicategory_sheaves Y
  have := quasicategory_sheaves (point k)
  obtain ⟨o, ho, hs⟩ := h
  obtain ⟨e⟩ := hs.nonempty_representableBy
  obtain ⟨i⟩ := nonempty_iso_structureSheaf_of_isTensorOf_nil ho
  exact ⟨e.ofIso (Functor.isoWhiskerLeft _ (yoneda.mapIso i))⟩

/-- **Skyscrapers at a point are unique up to isomorphism.** -/
theorem nonempty_iso_skyscraper (h : IsSkyscraper σ s) (h' : IsSkyscraper σ s') :
    Nonempty (hoObj s ≅ hoObj s') := by
  obtain ⟨e⟩ := nonempty_representableBy_skyscraper h
  obtain ⟨e'⟩ := nonempty_representableBy_skyscraper h'
  exact ⟨e.uniqueUpToIso e'⟩

/-- **The global sections of a skyscraper are `k`.** -/
theorem nonempty_iso_structureSheaf_globalSections (h : IsSkyscraper σ s)
    {d : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    (hd : IsRightAdjointValueAt (underlyingPullback (toPoint Y)) s d) :
    Nonempty (hoObj d ≅ hoObj (structureSheaf (point k))) := by
  have := quasicategory_sheaves Y
  have := quasicategory_sheaves (point k)
  obtain ⟨o, ho, hs⟩ := h
  obtain ⟨j⟩ := nonempty_iso_structureSheaf_of_isTensorOf_nil ho
  have hcomp : underlyingPullback (toPoint Y) ≫ underlyingPullback σ = 𝟙 _ := by
    rw [← underlyingPullback_comp, show σ ≫ toPoint Y = 𝟙 (point k) from ?_,
      underlyingPullback_id]
    ext1
    ext1
    exact ((Category.comp_id _).symm.trans (Prestack.Hom.points_proj (σ ≫ toPoint Y))).trans
      ((Category.comp_id _).symm.trans (Prestack.Hom.points_proj (𝟙 (point k)))).symm
  obtain ⟨i⟩ := nonempty_iso_of_isRightAdjointValueAt_retraction hcomp hs hd
  exact ⟨i ≪≫ j⟩

end LanglandsTheory.RankOne

end
