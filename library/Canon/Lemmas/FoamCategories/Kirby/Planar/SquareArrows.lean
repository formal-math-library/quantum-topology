/-
Pairs of stages as maps of arrows between numbers of points.
-/
import Canon.Lemmas.FoamCategories.Kirby.BlockExtension
import Canon.Lemmas.FoamCategories.Kirby.Planar.LayerSquares

/-!
# Squares as arrows

Two stages are the composite of their arrows, so maps of two stages are maps of composites of
arrows in the bicategory of complexes of tangles.  A cabled crossing is an invertible arrow:
whiskering with an invertible arrow is bijective on maps.

## Main results

* `FoamCat.towerArrow_pair`: two stages as a composite.
* `FoamCat.bijective_whiskerLeft`: whiskering with an invertible arrow.
* `FoamCat.isCrossingWord_layerStage`: a cabled crossing is a word of crossings.
-/

open CategoryTheory Bicategory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

variable {k : Type} [CommRing k] {r a b c : ℕ}

/-- Two stages are the composite of their arrows. -/
theorem towerArrow_pair (x y : TowerStage) (hx : towerAfter a [x] = b)
    (hy : towerAfter b [y] = c) (h : towerAfter a [x, y] = c) :
    towerArrow k a [x] hx ≫ towerArrow k b [y] hy = towerArrow k a [x, y] h := by
  subst hx
  exact (castTop_stack hy _ _).symm

/-- Whiskering with an arrow that has an inverse for stacking is bijective. -/
theorem bijective_whiskerLeft {P P' : (⟨b⟩ : TangleBicat k) ⟶ ⟨c⟩}
    (C : (⟨a⟩ : TangleBicat k) ⟶ ⟨b⟩) (C' : TangleKom k (b + a))
    (e : HomotopyEquiv (TangleKom.stack C C').1 (straightKom k b).1)
    (e' : HomotopyEquiv (TangleKom.stack C' C).1 (straightKom k a).1) :
    Function.Bijective fun η : P ⟶ P' => C ◁ η := by
  refine ⟨fun η η' h => ?_, fun g => ?_⟩
  · obtain ⟨f, rfl⟩ := toHtpy.map_surjective η
    obtain ⟨f', rfl⟩ := toHtpy.map_surjective η'
    refine stackBelow_injective C C' e ?_
    have h' : stackClass (toHtpy.map f) (𝟙 (toHtpy.obj C.1)) =
        stackClass (toHtpy.map f') (𝟙 (toHtpy.obj C.1)) := h
    rw [classId_eq, stackClass_map, stackClass_map] at h'
    exact h'
  · obtain ⟨f, hf, -⟩ := stackBelow_bijective (X := P) (X' := P') C C' e e' g
    refine ⟨toHtpy.map f, ?_⟩
    show stackClass (toHtpy.map f) (𝟙 (toHtpy.obj C.1)) = g
    rw [classId_eq, stackClass_map, hf]

variable {β : Option (Fin r) → ℕ} {l : TangleLayer r} {j n : ℕ} {ν : ℕ × ℕ → ℕ}
  {pw qw : List (TangleStrand r)} {x y : TangleStrand r} {o : Bool}
  (hl : l = (pw, .inr (.inr (.inr (x, y, o))), qw))

include hl in
/-- A cabled crossing is a word of crossings on the strands below it. -/
theorem isCrossingWord_layerStage_bottom :
    IsCrossingWord ((bottomSlots l).map fun t => ν (j, t)).sum (layerStage ν l j).word := by
  have he : ∀ t < segmentCount l, (((layerSegments l j)[t]?).elim [] fun σ =>
      parallelStrands (ν (j, t)) σ.strand).length = ν (j, t) := fun t ht =>
    length_layerParallels (μ := ν) (by
      rcases l with ⟨pw', (e | z | z | ⟨z, z', o'⟩), qw'⟩
      · exact e.elim
      all_goals simpa [segmentCount, layerSegments] using ht)
  have hw : (layerStage ν l j).word = (cableLayer (fun t => ((layerSegments l j)[t]?).elim []
      fun σ => parallelStrands (ν (j, t)) σ.strand) l).map PlanarPiece.ofLayer := rfl
  subst hl
  have hc : segmentCount ((pw, .inr (.inr (.inr (x, y, o))), qw) : TangleLayer r) =
      pw.length + 2 + qw.length := by simp [segmentCount, layerSegments]; omega
  rw [hw, map_ofLayer_cableLayer_cross,
    leftCount_eq (n := pw.length + 2 + qw.length) (by omega) (hc ▸ he),
    he _ (by omega), he _ (by omega)]
  have h := (isCrossingWord_grid o (ν (j, pw.length)) (ν (j, pw.length + 1))).move
    ((List.range pw.length).map fun t => ν (j, t)).sum
    ((List.range' (pw.length + 2) qw.length).map fun t => ν (j, t)).sum
  convert h using 1
  simp [bottomSlots, List.sum_append]
  omega

variable (hν : ∀ t σ, (layerSegments l j)[t]? = some σ → ν (j, t) = β σ.strand.1)
  (hn : ((l.dom TangleStrand.reverse PEmpty.elim).map fun z => β z.1).sum = n)

include hl hν hn

/-- A cabled crossing is a word of crossings. -/
theorem isCrossingWord_layerStage : IsCrossingWord n (layerStage ν l j).word := by
  rw [← hn, ← map_slots_base (μ := fun t => ν (j, t)) (map_bottomSlots l j) hν]
  exact isCrossingWord_layerStage_bottom hl

end FoamCat

end
