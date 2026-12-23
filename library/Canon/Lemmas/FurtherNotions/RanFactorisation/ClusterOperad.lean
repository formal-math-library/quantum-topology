import Canon.InfinityCat.CorrespondenceFamily

/-!
# The operators on families of disjoint subsets

Families of pairwise disjoint finite subsets, indexed by a finite non-empty set of clusters,
restrict and join: along a partial surjection of clusters the subset of a cluster is the union of
those that go to it.  The operations of the category of operators of this file divide the clusters
of an output among its inputs and join some of them, so a family for the output gives one for each
input.

## Main definitions

* `FurtherNotions.ClusterNumber`: the finite sets of clusters, with the partial surjections.
* `FurtherNotions.ClusterOperad`: the category of operators, with `FurtherNotions.ClusterOperad.toFinPtd`.
* `FurtherNotions.ClusterOperad.output`: the clusters of the output of an operation.
-/

universe u

open CategoryTheory InfinityCat

noncomputable section

namespace FurtherNotions

/-- The finite sets `{0, …, m}` of clusters. -/
structure ClusterNumber : Type (u + 1) where
  /-- The last cluster. -/
  last : ℕ

namespace ClusterNumber

/-- A partial surjection of clusters. -/
@[ext]
structure Hom (m n : ClusterNumber.{u}) : Type (u + 1) where
  /-- A cluster goes to another one. -/
  GoesTo : Fin (m.last + 1) → Fin (n.last + 1) → Prop
  eq_of_goesTo {c : Fin (m.last + 1)} {d d' : Fin (n.last + 1)} : GoesTo c d → GoesTo c d' → d = d'
  exists_goesTo (d : Fin (n.last + 1)) : ∃ c, GoesTo c d

instance : SmallCategory ClusterNumber.{u} where
  Hom := Hom
  id _ := ⟨Eq, fun h h' => h.symm.trans h', fun d => ⟨d, rfl⟩⟩
  comp p q := ⟨fun c e => ∃ d, p.GoesTo c d ∧ q.GoesTo d e, fun ⟨_, h₁, h₂⟩ ⟨_, h₁', h₂'⟩ =>
      q.eq_of_goesTo (p.eq_of_goesTo h₁ h₁' ▸ h₂) h₂', fun e =>
        have ⟨d, hd⟩ := q.exists_goesTo e
        have ⟨c, hc⟩ := p.exists_goesTo d
        ⟨c, d, hc, hd⟩⟩
  id_comp _ := Hom.ext (funext fun _ => funext fun _ => propext exists_eq_left')
  comp_id _ := Hom.ext (funext fun _ => funext fun _ => propext exists_eq_right)
  assoc _ _ _ := Hom.ext (funext fun _ => funext fun _ => propext
    ⟨fun ⟨e, ⟨d, h₁, h₂⟩, h₃⟩ => ⟨d, h₁, e, h₂, h₃⟩, fun ⟨d, h₁, e, h₂, h₃⟩ =>
      ⟨e, ⟨d, h₁, h₂⟩, h₃⟩⟩)

end ClusterNumber

/-- The finite tuples of finite non-empty sets of clusters. -/
structure ClusterOperad : Type (u + 1) where
  /-- The pointed set of positions. -/
  index : FinPtd.{u + 1}
  /-- The last cluster at each position. -/
  last : Fin index.card → ℕ

namespace ClusterOperad

/-- The clusters at all positions. -/
abbrev Cluster (X : ClusterOperad.{u}) : Type :=
  Σ a, Fin (X.last a + 1)

/-- An operator: the clusters at each position of the target are divided among the positions of the
source that go there, each of which has unions of its share as clusters. -/
@[ext]
structure Hom (X Y : ClusterOperad.{u}) : Type where
  /-- The map of positions. -/
  index : X.index ⟶ Y.index
  /-- The cluster of the source to which a cluster of the target contributes. -/
  origin : Y.Cluster → X.Cluster
  index_origin (c : Y.Cluster) : index (origin c).1 = some c.1
  exists_origin_eq {d : X.Cluster} {b : Fin Y.index.card} : index d.1 = some b →
    ∃ c, origin c = d

instance : Category.{0} ClusterOperad.{u} where
  Hom := Hom
  id _ := ⟨𝟙 _, id, fun _ => rfl, fun {d _} _ => ⟨d, rfl⟩⟩
  comp f g := ⟨f.index ≫ g.index, f.origin ∘ g.origin, fun c =>
      Option.bind_eq_some_iff.2 ⟨_, f.index_origin _, g.index_origin c⟩, fun {d b} h => by
        obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨e, rfl⟩ := f.exists_origin_eq ha
        obtain rfl := Option.some_injective _ ((f.index_origin e).symm.trans ha)
        obtain ⟨c, rfl⟩ := g.exists_origin_eq hb
        exact ⟨c, rfl⟩⟩
  id_comp f := Hom.ext (Category.id_comp _) rfl
  comp_id f := Hom.ext (Category.comp_id _) rfl
  assoc f g h := Hom.ext (Category.assoc _ _ _) rfl

/-- The positions of the operators. -/
def toFinPtd : ClusterOperad.{u} ⥤ FinPtd.{u + 1} where
  obj X := X.index
  map f := Hom.index f

/-- One set of clusters. -/
abbrev single (m : ℕ) : ClusterOperad.{u} :=
  ⟨FinPtd.of 1, fun _ => m⟩

/-- Its only position. -/
theorem eq_zero (m : ℕ) (s : Fin (toFinPtd.obj (single.{u} m)).card) : s = (0 : Fin 1) :=
  Subsingleton.elim (α := Fin 1) _ _

/-- **The clusters of the output** of an operation. -/
def output : Operation toFinPtd.{u} ⥤ ClusterNumber.{u} where
  obj ρ := ⟨ρ.tgt.last ρ.root⟩
  map {ρ ρ'} f := ⟨fun c d => Hom.origin f.post ⟨ρ.root, c⟩ = ⟨ρ'.root, d⟩, fun h h' =>
      eq_of_heq (Sigma.mk.inj (h.symm.trans h')).2, fun d => by
        obtain ⟨⟨b, c⟩, h⟩ := Hom.exists_origin_eq f.post (d := ⟨ρ'.root, d⟩) f.map_root
        obtain rfl : b = ρ.root := Option.some_injective _
          ((Hom.index_origin f.post ⟨b, c⟩).symm.trans ((congrArg (fun e : Cluster _ =>
            Hom.index f.post e.1) h).trans f.map_root))
        exact ⟨c, h⟩⟩
  map_id ρ := ClusterNumber.Hom.ext (funext fun c => funext fun d => propext
    ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => congrArg (Sigma.mk ρ.root) h⟩)
  map_comp {ρ ρ' ρ''} f g := ClusterNumber.Hom.ext (funext fun c => funext fun e => propext
    ⟨fun h => by
      obtain ⟨⟨b, d⟩, hd⟩ : ∃ d, Hom.origin f.post ⟨ρ.root, c⟩ = d := ⟨_, rfl⟩
      have he : Hom.origin g.post ⟨b, d⟩ = ⟨ρ''.root, e⟩ := hd ▸ h
      obtain rfl : b = ρ'.root := Option.some_injective _
        ((Hom.index_origin g.post ⟨b, d⟩).symm.trans ((congrArg (fun e : Cluster _ =>
          Hom.index g.post e.1) he).trans g.map_root))
      exact ⟨d, hd, he⟩, fun ⟨d, hd, he⟩ => (congrArg (Hom.origin g.post) hd).trans he⟩)

end ClusterOperad

end FurtherNotions

end
