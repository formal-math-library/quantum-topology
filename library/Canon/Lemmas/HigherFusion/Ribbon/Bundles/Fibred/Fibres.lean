import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.Basic
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LinkedBundles

/-!
# Framed manifolds with walls as fibres of constructible bundles

The constructible bundles over the `n`-simplex that lie in the products of framed manifolds with
walls and cubes form a simplicial set, for given manifolds over the vertices.

## Main definitions

* `HigherFusion.WalledFibre`: the framed manifolds with walls, and their constant families.
* `HigherFusion.FibredBundle.space`: the simplicial set of the bundles with given fibres over the
  vertices whose link maps are constructible bundles.
-/

open CategoryTheory Opposite Simplicial Set HigherBord

noncomputable section

namespace HigherFusion

open ParameterSpace (simplex IsSmooth)
open Region (simplexMap isSmooth_simplexMap simplexMap_id simplexMap_comp)
open ConstructibleBundle (linkedBundles)

/-- The framed manifolds with walls, as fibres of constructible bundles. -/
def WalledFibre : Type :=
  {V : FramedFamily (simplex 0) // V.IsManifold univ ∧ V.IsFibreBundle univ}

namespace WalledFibre

/-- The constant family. -/
abbrev const (V : WalledFibre) (P : ParameterSpace) : FramedFamily P :=
  V.1.pull fun _ => ExtSimplex.vertex 0

variable (V : WalledFibre) (P : ParameterSpace)

/-- Constant families are families of manifolds with walls. -/
theorem isManifold_const : (V.const P).IsManifold univ :=
  V.2.1.pull contDiff_const

/-- Constant families are fibre bundles. -/
theorem isFibreBundle_const : (V.const P).IsFibreBundle univ :=
  V.2.2.pull contDiff_const

end WalledFibre

namespace FibredBundle

variable {n : ℕ} (D : Fin (n + 1) → WalledFibre)

/-- The families over `P` of constructible bundles in products of constant families. -/
abbrev Family (P : ParameterSpace) : Type :=
  FibredBundle fun j => (D j).const P

variable {D} {P Q : ParameterSpace}

/-- The constructible bundle. -/
abbrev Family.toConstructible (b : Family D P) : ConstructibleBundle P n :=
  FibredBundle.toConstructible b (fun j => (D j).isManifold_const P)
    fun j => (D j).isFibreBundle_const P

/-- The family over the parameters `P` given by one over `Q`. -/
abbrev Family.pull (b : Family D Q) (g : P.Point → Q.Point) (hg : IsSmooth g) : Family D P :=
  FibredBundle.pull b g hg

/-- Equal maps of the parameters give equal families. -/
theorem Family.pull_congr (b : Family D Q) {g g' : P.Point → Q.Point} (h : g = g')
    (hg : IsSmooth g) (hg' : IsSmooth g') : b.pull g hg = b.pull g' hg' := by
  subst h
  rfl

variable (D) in
/-- The simplicial set of the constructible bundles with the fibres `D` over the vertices, in
products with them, whose link maps are constructible bundles. -/
def space : SSet.{0} where
  obj L := {b : Family D (simplex L.unop.len) // linkedBundles.holds b.toConstructible}
  map α := TypeCat.ofHom fun b =>
    ⟨b.1.pull (simplexMap α.unop.toOrderHom) (isSmooth_simplexMap _), linkedBundles.pull _ b.2⟩
  map_id L := by
    ext b : 3
    exact Subtype.ext (b.1.pull_congr (simplexMap_id _) (isSmooth_simplexMap _)
      (ParameterSpace.contDiff_vec_retract _))
  map_comp α β := by
    ext b : 3
    exact Subtype.ext (b.1.pull_congr (simplexMap_comp α.unop.toOrderHom β.unop.toOrderHom)
      (isSmooth_simplexMap _) ((isSmooth_simplexMap _).comp (isSmooth_simplexMap _)))

end FibredBundle

end HigherFusion

end
