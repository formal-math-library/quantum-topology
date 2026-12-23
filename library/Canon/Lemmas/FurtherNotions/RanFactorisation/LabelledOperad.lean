import Canon.Lemmas.FurtherNotions.RanFactorisation.ClusterOperad
import Canon.Lemmas.FurtherNotions.RanRepresentations.ClusterSets

/-!
# Labels for the operators on families of disjoint subsets

The tuples of sets of labels over finite sets of clusters are colours of the factorisation operad.
Its operations in which no two inputs meet one cluster of the output are those on the clusters, with
maps of labels.

## Main definitions

* `FurtherNotions.LabelledOperad`: the category of operators.
* `FurtherNotions.LabelledOperad.toColours`, `FurtherNotions.LabelledOperad.toClusters`: its functors to the
  factorisation operad and to the operators on clusters.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement
open FactorisationOperad (Meets comp_eq_some exists_of_comp_eq_some meets_comp_iff)

noncomputable section

namespace FurtherNotions

/-- The finite tuples of sets of labels over finite sets of clusters. -/
structure LabelledOperad : Type (u + 1) where
  /-- The pointed set of positions. -/
  index : FinPtd.{u + 1}
  /-- The last cluster at each position. -/
  last : Fin index.card → ℕ
  /-- The labels over the clusters. -/
  labels : ∀ a, ClusterSet.{u} (last a)

namespace LabelledOperad

variable {X Y Z : LabelledOperad.{u}}

/-- The Hecke colours with these labels and clusters. -/
abbrev colours (X : LabelledOperad.{u}) : FactorisationOperad.{u + 1} :=
  ⟨X.index, fun a => ⟨(X.labels a).last, Setoid.ker (X.labels a).cluster, true⟩⟩

/-- No two inputs of an operation meet one cluster of the output. -/
def IsSplit (f : FactorisationOperad.Hom X.colours Y.colours) : Prop :=
  ∀ b j a a', Meets f.index f.label b j a → Meets f.index f.label b j a' → a = a'

/-- The maps are the operations in which no two inputs meet one cluster. -/
instance : Category.{0} LabelledOperad.{u} where
  Hom X Y := {f : FactorisationOperad.Hom X.colours Y.colours // IsSplit f}
  id X := ⟨FactorisationOperad.Hom.id X.colours, by
    rintro b j a a' ⟨-, h, -⟩ ⟨-, h', -⟩
    exact (Option.some_injective _ h).trans (Option.some_injective _ h').symm⟩
  comp f g := ⟨f.1.comp g.1, by
    rintro c j a a' ha ha'
    obtain ⟨hk, b, hb, hc, i, hi⟩ := (meets_comp_iff f.1 g.1).1 ha
    obtain ⟨hk', b', hb', hc', i', hi'⟩ := (meets_comp_iff f.1 g.1).1 ha'
    obtain rfl : b = b' := g.2 c j b b' ⟨rfl, hc, _, hi⟩ ⟨rfl, hc', _, hi'⟩
    exact f.2 b (f.1.label a b hb i) a a' ⟨hk, hb, i, rfl⟩
      ⟨hk', hb', i', g.1.reflects b c hc _ _ (hi'.trans hi.symm)⟩⟩
  id_comp f := Subtype.ext (FactorisationOperad.Hom.id_comp f.1)
  comp_id f := Subtype.ext (FactorisationOperad.Hom.comp_id f.1)
  assoc f g h := Subtype.ext (FactorisationOperad.Hom.assoc f.1 g.1 h.1)

/-- The colours of the factorisation operad. -/
def toColours : LabelledOperad.{u} ⥤ FactorisationOperad.{u + 1} where
  obj X := X.colours
  map f := f.1

/-- The clusters. -/
abbrev clusters (X : LabelledOperad.{u}) : ClusterOperad.{u} :=
  ⟨X.index, X.last⟩

/-- The labels at all positions. -/
abbrev Label (X : LabelledOperad.{u}) : Type :=
  Σ a, Fin ((X.labels a).last + 1)

/-- The cluster of a label. -/
def cluster (i : X.Label) : X.clusters.Cluster :=
  ⟨i.1, (X.labels i.1).cluster i.2⟩

/-- Every cluster has a label. -/
theorem exists_cluster_eq (c : X.clusters.Cluster) : ∃ i, cluster i = c :=
  have ⟨i, hi⟩ := (X.labels c.1).surjective c.2
  ⟨⟨c.1, i⟩, congrArg (Sigma.mk c.1) hi⟩

/-- A label goes to another one. -/
def GoesTo (f : X ⟶ Y) (i : X.Label) (j : Y.Label) : Prop :=
  ∃ h, f.1.label i.1 j.1 h i.2 = j.2

/-- Every label of the output comes from an input. -/
theorem exists_goesTo (f : X ⟶ Y) (j : Y.Label) : ∃ i, GoesTo f i j :=
  have ⟨a, h, i, _, hi⟩ := f.1.exists_eq_label j.1 rfl j.2
  ⟨⟨a, i⟩, h, hi⟩

/-- Labels that go to one cluster come from one cluster. -/
theorem GoesTo.cluster_eq {f : X ⟶ Y} {i i' : X.Label} {j j' : Y.Label} (h : GoesTo f i j)
    (h' : GoesTo f i' j') (hj : cluster j = cluster j') : cluster i = cluster i' := by
  obtain ⟨a, i⟩ := i
  obtain ⟨a', i'⟩ := i'
  obtain ⟨b, j⟩ := j
  obtain ⟨b', j'⟩ := j'
  obtain ⟨h, hi⟩ : ∃ h, f.1.label a b h i = j := h
  obtain ⟨h', hi'⟩ : ∃ h, f.1.label a' b' h i' = j' := h'
  subst hi hi'
  obtain rfl : b = b' := congrArg Sigma.fst hj
  have hj := eq_of_heq (Sigma.mk.inj hj).2
  obtain rfl : a = a' := f.2 b (f.1.label a b h i) a a' ⟨rfl, h, i, rfl⟩ ⟨rfl, h', i', hj.symm⟩
  exact congrArg (Sigma.mk a) (f.1.reflects a b h i i' hj)

/-- Labels move along composites. -/
theorem GoesTo.comp {f : X ⟶ Y} {g : Y ⟶ Z} {i : X.Label} {j : Y.Label} {l : Z.Label}
    (h : GoesTo f i j) (h' : GoesTo g j l) : GoesTo (f ≫ g) i l := by
  obtain ⟨h, hi⟩ := h
  obtain ⟨h', hj⟩ := h'
  refine ⟨comp_eq_some h h', (FactorisationOperad.compLabel_eq f.1 g.1 h h' i.2).trans ?_⟩
  exact (congrArg (g.1.label j.1 l.1 h') hi).trans hj

/-- The cluster from which the labels of a cluster come. -/
def origin (f : X ⟶ Y) (c : Y.clusters.Cluster) : X.clusters.Cluster :=
  cluster (exists_goesTo f (exists_cluster_eq c).choose).choose

theorem origin_cluster {f : X ⟶ Y} {i : X.Label} {j : Y.Label} (h : GoesTo f i j) :
    origin f (cluster j) = cluster i :=
  (exists_goesTo f _).choose_spec.cluster_eq h (exists_cluster_eq (cluster j)).choose_spec

/-- The maps of clusters. -/
def toClusters : LabelledOperad.{u} ⥤ ClusterOperad.{u} where
  obj X := X.clusters
  map {X Y} f :=
    { index := f.1.index
      origin := origin f
      index_origin c := by
        obtain ⟨j, rfl⟩ := exists_cluster_eq c
        obtain ⟨i, hi⟩ := exists_goesTo f j
        rw [origin_cluster hi]
        exact hi.choose
      exists_origin_eq {d b} h := by
        obtain ⟨i, rfl⟩ := exists_cluster_eq d
        exact ⟨_, origin_cluster (j := ⟨b, f.1.label i.1 b h i.2⟩) ⟨h, rfl⟩⟩ }
  map_id X := ClusterOperad.Hom.ext rfl (funext fun c => by
    obtain ⟨j, rfl⟩ := exists_cluster_eq c
    exact origin_cluster ⟨rfl, rfl⟩)
  map_comp f g := ClusterOperad.Hom.ext rfl (funext fun c => by
    obtain ⟨l, rfl⟩ := exists_cluster_eq c
    obtain ⟨j, hj⟩ := exists_goesTo g l
    obtain ⟨i, hi⟩ := exists_goesTo f j
    exact (origin_cluster (hi.comp hj)).trans
      ((congrArg (origin f) (origin_cluster hj)).trans (origin_cluster hi)).symm)

end LabelledOperad

end FurtherNotions

end
