import Canon.Lemmas.HigherCat.SquareLoopsSum
import Canon.Lemmas.InfinityCat.RigidCospanComap

/-!
# Sums of points of relative fibres on rigidified cospans

The components of the relative fibre of a rigidified cospan are, at a point, classes of loops of
that at the end, so they have sums. These depend only on the component of the point, which is a
unit, exist uniquely, and are preserved by maps of left fibrations and of diagrams.

## Main definitions and results

* `InfinityCat.CospanShape.IsLoopSum`, with `InfinityCat.CospanShape.isLoopSum_iff`.
* `InfinityCat.CospanShape.isLoopSum_congr`, `InfinityCat.CospanShape.isLoopSum_point_left`,
  `InfinityCat.CospanShape.isLoopSum_point_right`,
  `InfinityCat.CospanShape.existsUnique_isLoopSum`.
* `InfinityCat.CospanShape.isLoopSum_restrict`, `InfinityCat.CospanShape.isLoopSum_restrict_iff`,
  `InfinityCat.CospanShape.isLoopSum_map`.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat

namespace CospanShape

variable {I : Type} [SmallCategory I] [Quiver.IsThin I] (c : CospanShape I) {B : SSet.{u}}
  {d : nerve (AsSmall.{u} I) ⟶ B} {b : B _⦋0⦌}
  (hb : d.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj c.star)) = b) {F F' : Over B}
  (x : Δ[0] ⟶ pullback F.hom (SSet.const (X := Δ[0]) b)) (hF : SSet.leftFibrations F.hom)
  (hc : c.toCospanLegs.IsLocal d F)
  (hl : HigherCat.IsWeakEquivalence (mapOver.evalTo F.hom
    (p := (objectSubcomplex.{u} c.P).ι ≫ d) (v := objectVertex c.star_mem.1) hb))
  (hr : HigherCat.IsWeakEquivalence (mapOver.evalTo F.hom
    (p := (objectSubcomplex.{u} c.Q).ι ≫ d) (v := objectVertex c.star_mem.2) hb))

/-- Components of the relative fibre add by composition of the loops that they give at the
end. -/
def IsLoopSum (z : Δ[0] ⟶ relFibre hb F x) (r s t : π₀ (relFibre hb F x)) : Prop :=
  haveI : KanComplex (c.pieceFibre hb c.star_mem.1 F x) := relFibre.kanComplex _ x hF
  haveI : KanComplex (c.pieceFibre hb c.star_mem.2 F x) := relFibre.kanComplex _ x hF
  haveI : KanComplex (c.pieceFibre hb c.star_mem_E F x) := relFibre.kanComplex _ x hF
  HigherCat.IsLoopSum (c.square_w hb x) (c.isWeakEquivalence_lift hb x hF hc)
    (relFibre.isWeakEquivalence_toUnit _ x hF hl) (relFibre.isWeakEquivalence_toUnit _ x hF hr)
    z r s t

/-- Sums in terms of the bijection at the part at the apex. -/
theorem isLoopSum_iff {z : Δ[0] ⟶ relFibre hb F x} {r s t : π₀ (relFibre hb F x)} :
    c.IsLoopSum hb x hF hc hl hr z r s t ↔
      HigherCat.π₀LoopClass _ _
          (c.loopsEquiv hb x hF hc hl hr z (mapπ₀ (c.toPiece hb x c.star_mem_A) t)) =
        HigherCat.π₀LoopClass _ _
            (c.loopsEquiv hb x hF hc hl hr z (mapπ₀ (c.toPiece hb x c.star_mem_A) r)) ≫
          HigherCat.π₀LoopClass _ _
            (c.loopsEquiv hb x hF hc hl hr z (mapπ₀ (c.toPiece hb x c.star_mem_A) s)) := by
  have : KanComplex (c.pieceFibre hb c.star_mem.1 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem.2 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem_E F x) := relFibre.kanComplex _ x hF
  rw [loopsEquiv_toPiece, loopsEquiv_toPiece, loopsEquiv_toPiece]
  exact HigherCat.isLoopSum_iff _ _ _ _ _

/-- **Sums depend only on the component of the point.** -/
theorem isLoopSum_congr {z z' : Δ[0] ⟶ relFibre hb F x}
    (h : π₀.mk (yonedaEquiv z) = π₀.mk (yonedaEquiv z')) {r s t : π₀ (relFibre hb F x)} :
    c.IsLoopSum hb x hF hc hl hr z r s t ↔ c.IsLoopSum hb x hF hc hl hr z' r s t := by
  have : KanComplex (relFibre hb F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem.1 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem.2 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem_E F x) := relFibre.kanComplex _ x hF
  exact HigherCat.isLoopSum_congr _ _ _ _ h

/-- The component of the point is a left unit. -/
theorem isLoopSum_point_left (z : Δ[0] ⟶ relFibre hb F x) (s : π₀ (relFibre hb F x)) :
    c.IsLoopSum hb x hF hc hl hr z (π₀.mk (yonedaEquiv z)) s s := by
  have : KanComplex (c.pieceFibre hb c.star_mem.1 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem.2 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem_E F x) := relFibre.kanComplex _ x hF
  exact HigherCat.isLoopSum_point_left _ _ _ _ z s

/-- The component of the point is a right unit. -/
theorem isLoopSum_point_right (z : Δ[0] ⟶ relFibre hb F x) (r : π₀ (relFibre hb F x)) :
    c.IsLoopSum hb x hF hc hl hr z r (π₀.mk (yonedaEquiv z)) r := by
  have : KanComplex (c.pieceFibre hb c.star_mem.1 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem.2 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem_E F x) := relFibre.kanComplex _ x hF
  exact HigherCat.isLoopSum_point_right _ _ _ _ z r

/-- **Sums exist and are unique.** -/
theorem existsUnique_isLoopSum (z : Δ[0] ⟶ relFibre hb F x) (r s : π₀ (relFibre hb F x)) :
    ∃! t, c.IsLoopSum hb x hF hc hl hr z r s t := by
  have : KanComplex (c.pieceFibre hb c.star_mem.1 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem.2 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem_E F x) := relFibre.kanComplex _ x hF
  exact HigherCat.existsUnique_isLoopSum _ _ _ _ z r s

/-- **Maps of left fibrations carry sums to sums.** -/
theorem isLoopSum_map (hF' : SSet.leftFibrations F'.hom) (hc' : c.toCospanLegs.IsLocal d F')
    (hl' : HigherCat.IsWeakEquivalence (mapOver.evalTo F'.hom
      (p := (objectSubcomplex.{u} c.P).ι ≫ d) (v := objectVertex c.star_mem.1) hb))
    (hr' : HigherCat.IsWeakEquivalence (mapOver.evalTo F'.hom
      (p := (objectSubcomplex.{u} c.Q).ι ≫ d) (v := objectVertex c.star_mem.2) hb))
    (f : F ⟶ F') {z : Δ[0] ⟶ relFibre hb F x} {r s t : π₀ (relFibre hb F x)}
    (h : c.IsLoopSum hb x hF hc hl hr z r s t) :
    c.IsLoopSum hb (x ≫ overFibreMap f b) hF' hc' hl' hr' (z ≫ relFibre.map hb x f)
      (mapπ₀ (relFibre.map hb x f) r) (mapπ₀ (relFibre.map hb x f) s)
      (mapπ₀ (relFibre.map hb x f) t) := by
  have : KanComplex (c.pieceFibre hb c.star_mem.1 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem.2 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem_E F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem.1 F' (x ≫ overFibreMap f b)) :=
    relFibre.kanComplex _ _ hF'
  have : KanComplex (c.pieceFibre hb c.star_mem.2 F' (x ≫ overFibreMap f b)) :=
    relFibre.kanComplex _ _ hF'
  have : KanComplex (c.pieceFibre hb c.star_mem_E F' (x ≫ overFibreMap f b)) :=
    relFibre.kanComplex _ _ hF'
  exact HigherCat.isLoopSum_map _ _ _ _ _ _ _ _ (relFibre.map_restrict hb x f _ _ _ _)
    (relFibre.map_restrict hb x f _ _ _ _) (relFibre.map_restrict _ x f _ _ _ _).symm
    (relFibre.map_restrict _ x f _ _ _ _).symm h

variable {J : Type} [SmallCategory J] [Quiver.IsThin J] (c' : CospanShape J) (φ : J ⥤ I)
  (hstar : φ.obj c'.star = c.star) (hb' : (smallMap.{u} φ ≫ d).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (AsSmall.up.obj c'.star)) = b)
  (hc' : c'.toCospanLegs.IsLocal (smallMap φ ≫ d) F)
  (hl' : HigherCat.IsWeakEquivalence (mapOver.evalTo F.hom
    (p := (objectSubcomplex.{u} c'.P).ι ≫ smallMap φ ≫ d)
    (v := objectVertex c'.star_mem.1) hb'))
  (hr' : HigherCat.IsWeakEquivalence (mapOver.evalTo F.hom
    (p := (objectSubcomplex.{u} c'.Q).ι ≫ smallMap φ ≫ d)
    (v := objectVertex c'.star_mem.2) hb'))
  (hP : ∀ j ∈ c'.P, φ.obj j ∈ c.P) (hQ : ∀ j ∈ c'.Q, φ.obj j ∈ c.Q)
  (hE : ∀ j ∈ c'.E, φ.obj j ∈ c.E)

/-- The restriction of relative fibres along a functor. -/
abbrev restrictAlong : relFibre hb F x ⟶ relFibre hb' F x :=
  relFibre.restrict hb x (smallMap.{u} φ) rfl (smallMap_star c c' φ hstar) hb'

include hP hQ hE

/-- **Maps of diagrams carry sums to sums.** -/
theorem isLoopSum_restrict {z : Δ[0] ⟶ relFibre hb F x} {r s t : π₀ (relFibre hb F x)}
    (h : c.IsLoopSum hb x hF hc hl hr z r s t) :
    c'.IsLoopSum hb' x hF hc' hl' hr' (z ≫ c.restrictAlong hb x c' φ hstar hb')
      (mapπ₀ (c.restrictAlong hb x c' φ hstar hb') r)
      (mapπ₀ (c.restrictAlong hb x c' φ hstar hb') s)
      (mapπ₀ (c.restrictAlong hb x c' φ hstar hb') t) := by
  have : KanComplex (c.pieceFibre hb c.star_mem.1 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem.2 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem_E F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c'.pieceFibre hb' c'.star_mem.1 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c'.pieceFibre hb' c'.star_mem.2 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c'.pieceFibre hb' c'.star_mem_E F x) := relFibre.kanComplex _ x hF
  exact HigherCat.isLoopSum_map _ _ _ _ _ _ _ _
    (c.toPiece_pieceRestrict hb x c' φ hstar hb' c.star_mem.1 c'.star_mem.1 hP)
    (c.toPiece_pieceRestrict hb x c' φ hstar hb' c.star_mem.2 c'.star_mem.2 hQ)
    (c.pieceIncl_pieceRestrict hb x c' φ hstar hb' _ _ _ _ hE hP)
    (c.pieceIncl_pieceRestrict hb x c' φ hstar hb' _ _ _ _ hE hQ) h

/-- Maps of diagrams with matching least objects of the parts at the end reflect sums. -/
theorem isLoopSum_restrict_iff {m : J} (hm : m ∈ c'.E) (hle : ∀ j ∈ c'.E, Nonempty (m ⟶ j))
    (hle' : ∀ i ∈ c.E, Nonempty (φ.obj m ⟶ i)) {z : Δ[0] ⟶ relFibre hb F x}
    {r s t : π₀ (relFibre hb F x)} :
    c'.IsLoopSum hb' x hF hc' hl' hr' (z ≫ c.restrictAlong hb x c' φ hstar hb')
        (mapπ₀ (c.restrictAlong hb x c' φ hstar hb') r)
        (mapπ₀ (c.restrictAlong hb x c' φ hstar hb') s)
        (mapπ₀ (c.restrictAlong hb x c' φ hstar hb') t) ↔
      c.IsLoopSum hb x hF hc hl hr z r s t := by
  have : KanComplex (c.pieceFibre hb c.star_mem.1 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem.2 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem_E F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c'.pieceFibre hb' c'.star_mem.1 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c'.pieceFibre hb' c'.star_mem.2 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c'.pieceFibre hb' c'.star_mem_E F x) := relFibre.kanComplex _ x hF
  exact HigherCat.isLoopSum_map_iff _ _ _ _ _ _ _ _
    (c.toPiece_pieceRestrict hb x c' φ hstar hb' c.star_mem.1 c'.star_mem.1 hP)
    (c.toPiece_pieceRestrict hb x c' φ hstar hb' c.star_mem.2 c'.star_mem.2 hQ)
    (c.pieceIncl_pieceRestrict hb x c' φ hstar hb' _ _ _ _ hE hP)
    (c.pieceIncl_pieceRestrict hb x c' φ hstar hb' _ _ _ _ hE hQ)
    (c.isWeakEquivalence_pieceRestrict hb x hF c' φ hstar hb' c.star_mem_E c'.star_mem_E hE hm
      hle hle')

end CospanShape

end InfinityCat

end
