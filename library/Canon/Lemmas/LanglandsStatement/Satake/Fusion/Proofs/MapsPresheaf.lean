import Canon.Lemmas.CategoryTheory.Linear.HomFunctor
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.RootBaseChange
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.GrassmannianPrestack
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The maps between two crystals over open parts

The maps between the restrictions of two crystals to the open parts of a functor of points form a
presheaf of vector spaces on its rational points.

## Main definition

* `LanglandsStatement.mapsPresheaf`: the presheaf of maps between two crystals, with
  `LanglandsStatement.mapsPresheafIso` for isomorphic ones.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace DerivedGeometry Opposite
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPointsLift)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory (hoPullback_comp hoPullback_eq_id)
open SatakeTheory (StableHomotopy)
open SatakeTheory.CoarseFunctor (hoPull)

namespace LanglandsStatement

variable {k : Type u} [Field k] {F : CommAlgCat.{u} k ⥤ Type (u + 1)}

attribute [local instance] zariskiTopologyPoints

/-- Points that avoid a set avoid its subsets. -/
theorem avoids.mono {Z Z' : Set (F.obj (CommAlgCat.of k k))} (h : Z ⊆ Z')
    {a : (setPrestack F).obj} (ha : avoids F Z' a) : avoids F Z a := fun R f hf =>
  ha f (pointsClosure_le (isClosedSubfunctor_pointsClosure Z') (h.trans (subset_pointsClosure Z'))
    R hf)

/-- The inclusion of an open part into a larger one. -/
def openPartLift {V W : Set (F.obj (CommAlgCat.of k k))} (h : V ⊆ W) :
    (openPart V).toBasedCategory ⥤ᵇ (openPart W).toBasedCategory :=
  restrictPointsLift (hP := avoids.map) (openPartι V) fun b =>
    b.property.mono (Set.compl_subset_compl.2 h)

variable [CharZero k]

/-- Restriction of crystals to an open part in two steps. -/
theorem hoPull_openPartι_comp {V W : Set (F.obj (CommAlgCat.of k k))} (h : V ⊆ W) :
    hoPull (deRhamMap (openPartι W)) ⋙ hoPull (deRhamMap (openPartLift h)) =
      hoPull (deRhamMap (openPartι V)) :=
  hoPullback_comp (openPartLift h) (openPartι W)

/-- Restriction between three open parts. -/
theorem hoPull_openPartLift_comp {U V W : Set (F.obj (CommAlgCat.of k k))} (h : U ⊆ V)
    (h' : V ⊆ W) :
    hoPull (deRhamMap (openPartLift h')) ⋙ hoPull (deRhamMap (openPartLift h)) =
      hoPull (deRhamMap (openPartLift (h.trans h'))) :=
  hoPullback_comp (openPartLift h) (openPartLift h')

/-- Restriction from an open part to itself. -/
theorem hoPull_openPartLift_refl {V : Set (F.obj (CommAlgCat.of k k))} :
    hoPull (deRhamMap (openPartLift (subset_refl V))) = 𝟭 _ :=
  hoPullback_eq_id rfl

/-- The **presheaf of the maps** between two crystals `N` and `J` on a functor `F`: over an open set
`V` of rational points its sections are the maps from `N` to `J` on the open part of `F` with these
points, and they are restricted by pullback. -/
def mapsPresheaf (N J : StableHomotopy (isStableCategory_qcoh (setPrestack F).deRham)) :
    TopCat.Presheaf (ModuleCat.{u + 1} k) (TopCat.of (F.obj (CommAlgCat.of k k))) :=
  homFunctor k (I := (Opens (F.obj (CommAlgCat.of k k)))ᵒᵖ)
    (R := fun V => hoPull (deRhamMap (openPartι (V.unop : Set (F.obj (CommAlgCat.of k k))))))
    (T := fun i => hoPull (deRhamMap (openPartLift i.unop.le)))
    (fun i => hoPull_openPartι_comp i.unop.le) (fun _ => hoPull_openPartLift_refl)
    (fun i j => hoPull_openPartLift_comp j.unop.le i.unop.le) N J

/-- Isomorphic crystals have isomorphic presheaves of maps. -/
def mapsPresheafIso {N N' J J' : StableHomotopy (isStableCategory_qcoh (setPrestack F).deRham)}
    (e : N ≅ N') (e' : J ≅ J') : mapsPresheaf N J ≅ mapsPresheaf N' J' :=
  homFunctorIso (k := k) (I := (Opens (F.obj (CommAlgCat.of k k)))ᵒᵖ)
    (R := fun V => hoPull (deRhamMap (openPartι (V.unop : Set (F.obj (CommAlgCat.of k k))))))
    (T := fun i => hoPull (deRhamMap (openPartLift i.unop.le)))
    (fun i => hoPull_openPartι_comp i.unop.le) (fun _ => hoPull_openPartLift_refl)
    (fun i j => hoPull_openPartLift_comp j.unop.le i.unop.le) e e'

/-- Restriction from the whole is pullback of maps. -/
theorem mapsPresheaf_map_top {N J : StableHomotopy (isStableCategory_qcoh (setPrestack F).deRham)}
    (V : Opens (F.obj (CommAlgCat.of k k))) (f : N ⟶ J) :
    ((mapsPresheaf N J).map (homOfLE (le_top : V ≤ ⊤)).op).hom
      ((hoPull (deRhamMap (openPartι ((⊤ : Opens (F.obj (CommAlgCat.of k k))) :
        Set (F.obj (CommAlgCat.of k k)))))).map f) =
      (hoPull (deRhamMap (openPartι (V : Set (F.obj (CommAlgCat.of k k)))))).map f :=
  mapOfComp_map (hoPull_openPartι_comp (homOfLE (le_top : V ≤ ⊤)).le) f

end LanglandsStatement

end
