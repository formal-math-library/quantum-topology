import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.Basepoint
import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.PointedSpaces
import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.SmashProductStructure
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.PointedObjectsZero
import Canon.Lemmas.SSet.FunctorComplexHo
import Canon.Lemmas.Quasicategory.SliceUnderApex

/-!
# The base point absorbs the smash product

A smash product of pointed spaces preserves small colimits in each variable, in particular the
colimit of the empty diagram, which is the base point.  So the smash product of any pointed space
with the base point, on either side, is the base point.

## Main results

* `FoundationalLemmas.SmashProduct.vertexIso_app_basepoint`,
  `FoundationalLemmas.SmashProduct.vertexIso_basepoint_app`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace FoundationalLemmas.SmashProduct

/-- Two initial objects of a quasicategory are isomorphic. -/
theorem vertexIso_of_isHomInitial {X : SSet.{u}} [Quasicategory X] {a b : X _⦋0⦌}
    (ha : IsHomInitial X a) (hb : IsHomInitial X b) : VertexIso X a b := by
  obtain ⟨e⟩ := ha.nonempty_edge b
  exact nonempty_hoIso_of_edge e
    ((InfinityCat.isStronglyInitial_of_isHomInitial ha).isInvertibleEdge
      (InfinityCat.isStronglyInitial_of_isHomInitial hb) e)

/-- A functor of two variables that preserves small colimits separately sends a pair with an
initial second entry to an initial object. -/
theorem isHomInitial_app_left {C D E : SSet.{u}} {G : C ⊗ D ⟶ E}
    (h : PreservesSmallColimitsSeparately.{w} G) (c : C _⦋0⦌) {z : D _⦋0⦌}
    (hz : IsHomInitial D z) : IsHomInitial E (G.app _ (c, z)) := by
  have h' := InfinityCat.isHomInitial_app_of_preservesSmallColimits (h.2 c) hz
  rw [show (lift (SSet.const c) (𝟙 D) ≫ G).app _ z = G.app _ (c, z) from
    congrArg (G.app _) (Prod.ext (SSet.const_app_vertex c z) rfl)] at h'
  exact h'

/-- A functor of two variables that preserves small colimits separately sends a pair with an
initial first entry to an initial object. -/
theorem isHomInitial_app_right {C D E : SSet.{u}} {G : C ⊗ D ⟶ E}
    (h : PreservesSmallColimitsSeparately.{w} G) {z : C _⦋0⦌} (hz : IsHomInitial C z)
    (d : D _⦋0⦌) : IsHomInitial E (G.app _ (z, d)) := by
  have h' := InfinityCat.isHomInitial_app_of_preservesSmallColimits (h.1 d) hz
  rw [show (lift (𝟙 C) (SSet.const d) ≫ G).app _ z = G.app _ (z, d) from
    congrArg (G.app _) (Prod.ext rfl (SSet.const_app_vertex d z))] at h'
  exact h'

variable {m : infinityCategoryOfPointedSpaces.{u} ⊗ infinityCategoryOfPointedSpaces.{u} ⟶
  infinityCategoryOfPointedSpaces.{u}}

/-- The base point of pointed spaces is a zero object. -/
theorem isZeroVertex_basepoint (hb : BasepointMem.{u}) :
    IsZeroVertex infinityCategoryOfPointedSpaces.{u} (basepoint hb) :=
  have := quasicategory_infinityCategoryOfSpaces.{u}
  InfinityCat.isZeroVertex_constPointedObject isHomTerminal_pt

/-- The smash product of any pointed space with the base point is the base point. -/
theorem vertexIso_app_basepoint (h : IsSmashProduct m) (hb : BasepointMem.{u})
    (X : infinityCategoryOfPointedSpaces.{u} _⦋0⦌) :
    VertexIso infinityCategoryOfPointedSpaces.{u} (m.app _ (X, basepoint hb)) (basepoint hb) :=
  have := quasicategory_infinityCategoryOfPointedSpaces.{u}
  vertexIso_of_isHomInitial (isHomInitial_app_left h.1 X (isZeroVertex_basepoint hb).1)
    (isZeroVertex_basepoint hb).1

/-- The smash product of the base point with any pointed space is the base point. -/
theorem vertexIso_basepoint_app (h : IsSmashProduct m) (hb : BasepointMem.{u})
    (X : infinityCategoryOfPointedSpaces.{u} _⦋0⦌) :
    VertexIso infinityCategoryOfPointedSpaces.{u} (m.app _ (basepoint hb, X)) (basepoint hb) :=
  have := quasicategory_infinityCategoryOfPointedSpaces.{u}
  vertexIso_of_isHomInitial (isHomInitial_app_right h.1 (isZeroVertex_basepoint hb).1 X)
    (isZeroVertex_basepoint hb).1

end FoundationalLemmas.SmashProduct
