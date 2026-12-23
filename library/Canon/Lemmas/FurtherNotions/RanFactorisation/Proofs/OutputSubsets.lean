import Canon.Lemmas.FurtherNotions.RanFactorisation.LabelledOperad
import Canon.Lemmas.FurtherNotions.RanFactorisation.DisjointFamily
import Canon.Lemmas.FurtherNotions.RanFactorisation.Proofs.RestrictedPoints
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.ColourReadings
import Canon.Lemmas.SatakeTheory.Tori.Localisation.MarkedSystems

/-!
# The disjoint subsets of the outputs of operations

A tuple over an operation with labels and clusters has the sets of its entries in the clusters of
the output, which are pairwise disjoint.

## Main definitions

* `FurtherNotions.LabelledOperad.positions`: the positions of the colours are those of the clusters.
* `FurtherNotions.LabelledOperad.readSubsets`: the disjoint subsets, joined along a map of clusters.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits CartesianMonoidalCategory DerivedGeometry InfinityCat
  LanglandsStatement SatakeTheory ClassicalLanglands
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace FurtherNotions.LabelledOperad

/-- The positions do not change. -/
def positions : PositionEmbedding toColours.{u} (toClusters.{u} ⋙ ClusterOperad.toFinPtd.{u})
    FactorisationOperad.toFinPtd where
  toFun _ := id
  strictMono _ := strictMono_id
  map_eq_some _ _ _ := ⟨fun h => ⟨_, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩

/-- The clusters of the output of an operation. -/
abbrev output : KeptOperation positions.{u} ⥤ ClusterNumber.{u} :=
  (KeptOperation.toWhole positions ⋙ InfinityCat.Operation.along toClusters
    ClusterOperad.toFinPtd) ⋙ ClusterOperad.output

/-- The operations of the colours beside the module without labels. -/
abbrev toHecke : KeptOperation positions.{u} ⥤ HeckeOperation.{u} :=
  KeptOperation.toKept positions ⋙ besideModule

/-- The labels of the output, beside the module. -/
abbrev labelAt (v : KeptOperation positions.{u}) :
    Fin (outputSlot (toHecke.obj v)).labels ≃ Fin ((v.tgt.labels v.root).last + 1) :=
  (besideOperation.obj ((KeptOperation.toKept positions).obj v)).labelEquiv

/-- The cluster of a label of the output. -/
abbrev clusterAt (v : KeptOperation positions.{u}) (i : Fin (outputSlot (toHecke.obj v)).labels) :
    Fin ((output.obj v).last + 1) :=
  (v.tgt.labels v.root).cluster (labelAt v i)

variable {v v' : KeptOperation positions.{u}} (f : v ⟶ v')

/-- The labels of the output of a part go to those of the output. -/
theorem goesTo_outputSlotLabel (i : Fin (outputSlot (toHecke.obj v')).labels) :
    GoesTo f.post ⟨v'.root, labelAt v' i⟩
      ⟨v.root, labelAt v (outputSlotLabel (toHecke.map f) i)⟩ := by
  refine ⟨f.map_root, ?_⟩
  exact (ColourOperation.labelEquiv_outputSlotLabel
    (besideOperation.map ((KeptOperation.toKept positions).map f)) i).symm

/-- Their clusters go the other way. -/
theorem goesTo_clusterAt (i : Fin (outputSlot (toHecke.obj v')).labels) :
    (output.map f).GoesTo (clusterAt v (outputSlotLabel (toHecke.map f) i)) (clusterAt v' i) :=
  origin_cluster (goesTo_outputSlotLabel f i)

/-- All labels of the clusters that are kept come from the part. -/
theorem exists_outputSlotLabel {i : Fin (outputSlot (toHecke.obj v)).labels} {c}
    (h : (output.map f).GoesTo (clusterAt v i) c) :
    ∃ i', outputSlotLabel (toHecke.map f) i' = i ∧ clusterAt v' i' = c := by
  obtain ⟨⟨a, j⟩, hj⟩ := exists_goesTo f.post ⟨v.root, labelAt v i⟩
  have e : cluster (⟨a, j⟩ : Label v'.tgt) = ⟨v'.root, c⟩ := (origin_cluster hj).symm.trans h
  obtain rfl : a = v'.root := congrArg Sigma.fst e
  refine ⟨(labelAt v').symm j, (labelAt v).injective ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := goesTo_outputSlotLabel f ((labelAt v').symm j)
    refine h₂.symm.trans (Eq.trans ?_ hj.choose_spec)
    exact congrArg (f.post.1.label v'.root v.root h₁) ((labelAt v').apply_symm_apply j)
  · exact (congrArg (v'.tgt.labels v'.root).cluster ((labelAt v').apply_symm_apply j)).trans
      (eq_of_heq (Sigma.mk.inj e).2)

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- **The subsets of entries of the clusters of outputs that go to the same cluster.** -/
def readSubsets (m : ClusterNumber.{u}) :
    operationOver k (CostructuredArrow.proj output m ⋙ toHecke) ⋙ heckeTupleFunctor X ⟶
      pointsOver _ (disjointSubsets X m.last).toFunctor where
  app p := ↾fun x => ⟨⟨fun d => ⟨x.down.1 '' {i | p.1.hom.GoesTo (clusterAt p.1.left i) d.down},
    (Set.toFinite _).image _, by
      obtain ⟨c, hc⟩ := p.1.hom.exists_goesTo d.down
      obtain ⟨i, rfl⟩ := (p.1.left.tgt.labels p.1.left.root).surjective c
      obtain ⟨j, rfl⟩ := (labelAt p.1.left).surjective i
      exact ⟨_, j, hc, rfl⟩⟩, by
    rintro d d' h _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    refine x.down.2 i j fun h' => h (ULift.ext _ _ (p.1.hom.eq_of_goesTo hi (Eq.mpr
      (congrArg (p.1.hom.GoesTo · d'.down) ?_) hj)))
    exact ((besideOperation.obj _).sameCluster_iff i j).1 h'⟩⟩
  naturality p p' f := by
    ext x
    refine congrArg ULift.up (Subtype.ext (funext fun d => Subtype.ext ?_))
    have hf (c) : p.1.hom.GoesTo c d.down ↔
        ∃ c', (output.map f.1.left).GoesTo c c' ∧ p'.1.hom.GoesTo c' d.down :=
      iff_of_eq (congrArg (fun g : output.obj p.1.left ⟶ m => g.GoesTo c d.down)
        (CostructuredArrow.w f.1).symm)
    refine (Set.Subset.antisymm ?_ ?_ : _ '' _ = _ '' (_ '' _))
    · rintro _ ⟨j, hj, rfl⟩
      exact ⟨_, ⟨outputSlotLabel (toHecke.map f.1.left) j,
        (hf _).2 ⟨_, goesTo_clusterAt f.1.left j, hj⟩, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      obtain ⟨c, h, hc⟩ := (hf _).1 hi
      obtain ⟨j, rfl, rfl⟩ := exists_outputSlotLabel f.1.left h
      exact ⟨j, hc, rfl⟩

end FurtherNotions.LabelledOperad

end
