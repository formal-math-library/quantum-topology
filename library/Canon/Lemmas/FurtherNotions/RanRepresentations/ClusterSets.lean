import Canon.Lemmas.LanglandsTheory.RanTuples.FiniteSubsets
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ModuleColour

/-!
# The Hecke colours with several clusters and their diagonals

The sets of labels with a surjection onto a fixed set of clusters, and the surjections of labels
over the clusters, give the Hecke colours with these clusters and the diagonals between them.  The
families of pairwise disjoint finite subsets of a curve are the colimit of the disjoint loci of its
powers along these diagonals.

## Main definitions

* `FurtherNotions.ClusterSet`: the category of the sets of labels over the clusters.
* `FurtherNotions.ClusterSet.toColour`: the Hecke colours with these labels and clusters.
-/

universe u

open CategoryTheory LanglandsStatement SatakeTheory

noncomputable section

namespace FurtherNotions

/-- The sets `{0, …, n}` of labels with a surjection onto the set `{0, …, m}` of clusters. -/
structure ClusterSet (m : ℕ) : Type (u + 1) where
  /-- The last label. -/
  last : ℕ
  /-- The cluster of a label. -/
  cluster : Fin (last + 1) → Fin (m + 1)
  surjective : Function.Surjective cluster

namespace ClusterSet

variable {m : ℕ}

/-- The maps are the surjections of labels over the clusters. -/
instance : Category.{0} (ClusterSet.{u} m) where
  Hom I J := {φ : Fin (I.last + 1) → Fin (J.last + 1) //
    Function.Surjective φ ∧ J.cluster ∘ φ = I.cluster}
  id _ := ⟨id, Function.surjective_id, rfl⟩
  comp φ ψ := ⟨ψ.1 ∘ φ.1, ψ.2.1.comp φ.2.1, (congrArg (· ∘ φ.1) ψ.2.2).trans φ.2.2⟩

/-- The Hecke colour with the labels and clusters of a set. -/
abbrev colour (I : ClusterSet.{u} m) : FactorisationOperad.{u + 1} :=
  ⟨InfinityCat.FinPtd.of 1, fun _ => ⟨I.last, Setoid.ker I.cluster, true⟩⟩

/-- A surjection of labels over the clusters, as a map of colours. -/
def diagonal {I J : ClusterSet.{u} m} (φ : I ⟶ J) : I.colour ⟶ J.colour where
  index := 𝟙 _
  label _ _ _ := φ.1
  reflects _ _ _ i j h := (congrFun φ.2.2 i).symm.trans
    ((show J.cluster (φ.1 i) = J.cluster (φ.1 j) from h).trans (congrFun φ.2.2 j))
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j :=
    have ⟨i, hi⟩ := φ.2.1 j
    ⟨b, rfl, i, rfl, hi⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.choose_spec.choose_spec
  before_trans _ _ _ _ _ h := h.elim
  before_total _ _ a a' _ _ h := absurd (Subsingleton.elim (α := Fin 1) a a') h

/-- **The Hecke colours with given clusters**, with their diagonals. -/
def toColour : ClusterSet.{u} m ⥤ FactorisationOperad.{u + 1} where
  obj I := I.colour
  map φ := diagonal φ
  map_id _ := factorisation_hom_ext rfl (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ _ h => h.elim
  map_comp φ ψ := factorisation_hom_ext rfl (fun _ _ _ _ i =>
    (FactorisationOperad.compLabel_eq (diagonal φ) (diagonal ψ) rfl rfl i).symm)
      fun _ _ _ _ _ _ h => h.elim

end ClusterSet

end FurtherNotions

end
