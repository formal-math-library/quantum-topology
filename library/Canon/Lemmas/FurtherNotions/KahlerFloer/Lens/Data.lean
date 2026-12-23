/-
Floer data of two exact circles in the plane without two points.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.Degrees
import Canon.Lemmas.FurtherNotions.KahlerFloer.Lens.Pair
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Constant

/-!
# Floer data of the two circles

The circles with the centres `-1` and `1` through `i` and `-i` are transverse and the complex
structure is regular for them, so they have Floer data without an isotopy.  The generators are the
corners: `i` of degree zero and `-i` of degree one, with one rigid strip from `-i` at `-∞` to `i` at
`+∞`.

## Main definitions

* `FurtherNotions.KahlerFloer.Lens.data`, with its generators `FurtherNotions.KahlerFloer.Lens.bottomCorner`
  and `FurtherNotions.KahlerFloer.Lens.topCorner`.

## Main results

* `FurtherNotions.KahlerFloer.Lens.hasDegree_topCorner`,
  `FurtherNotions.KahlerFloer.Lens.hasDegree_bottomCorner`
* `FurtherNotions.KahlerFloer.Lens.ncard_rigidStrips_corners`,
  `FurtherNotions.KahlerFloer.Lens.rigidStrips_data_eq_empty`
-/

open Complex Set EmbeddedKahler HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KahlerFloer.Lens

/-- Floer data of the circles with the centres `-1` and `1`: the isotopy rests, and the almost
complex structure is the complex one. -/
def data : FloerData (range embedding) volume (lagrangian (-1)) (grading (-1)) (lagrangian 1)
    (grading 1) where
  M := plane
  ι := embedding
  isKahlerEmbedding := isKahlerEmbedding_embedding
  range_eq := rfl
  isVolumeFormOn := isVolumeFormOn_volume
  isGradedLagrangian_fst := isGradedLagrangian_lagrangian (.inr rfl)
  isGradedLagrangian_snd := isGradedLagrangian_lagrangian (.inl rfl)
  isCompact_fst := isCompact_lagrangian (.inr rfl)
  isCompact_snd := isCompact_lagrangian (.inl rfl)
  hamiltonian _ _ := 0
  flow _ y := y
  isHamiltonianFlow := SeidelSmith.isHamiltonianFlow_id
    (isSymplecticSubmanifold_range isKahlerEmbedding_embedding)
  grading y _ := grading 1 y
  continuousOn_grading := (isGradedLagrangian_lagrangian (.inl rfl)).2.2.2.2.1.comp continuousOn_fst
    fun _ h => h.1
  grading_zero _ _ := rfl
  hasSquaredPhase y hy _ _ := by
    simpa using (isGradedLagrangian_lagrangian (.inl rfl)).2.2.2.2.2 y hy
  J := complexStructurePath plane
  isRegularPath := by
    rw [image_id']
    exact isRegularPath_complexStructurePath

theorem firstSet_data : data.firstSet = circle (-1) := preimage_lagrangian _

theorem secondSet_data : data.secondSet = circle 1 :=
  (congrArg (embedding ⁻¹' ·) (image_id' _)).trans (preimage_lagrangian _)

theorem inter_data : data.firstSet ∩ data.secondSet = {bottom, top} := by
  rw [firstSet_data, secondSet_data]
  exact circle_inter_circle

/-- The generator `-i`. -/
def bottomCorner : data.Generator := ⟨bottom, inter_data.ge (.inl rfl)⟩

/-- The generator `i`. -/
def topCorner : data.Generator := ⟨top, inter_data.ge (.inr rfl)⟩

theorem eq_corner (x : data.Generator) : x = bottomCorner ∨ x = topCorner :=
  (inter_data.le x.2).imp Subtype.ext Subtype.ext

theorem bottomCorner_ne_topCorner : bottomCorner ≠ topCorner := fun h =>
  bottom_ne_top (congrArg Subtype.val h)

/-- The degree of a corner, from the Maslov degree there. -/
theorem hasDegree_corner {x : data.Generator} {ζ : plane} (hζ : x.1 = ζ) {n : ℤ}
    (h : HasMaslovDegree (range embedding) (embedding ζ) (tangent (lagrangian (-1)) (embedding ζ))
      (grading (-1) (embedding ζ)) (tangent (lagrangian 1) (embedding ζ))
      (grading 1 (embedding ζ)) n) (k : ℤ) : data.HasDegree x k ↔ k = n := by
  have h1 : data.HasDegree x n := by
    obtain ⟨y, hy, hx⟩ := x.2.2
    have hx' : data.ι x.1 = embedding ζ := congrArg embedding hζ
    refine ⟨y, hy, hx, ?_⟩
    rw [show y = data.ι x.1 from hx, hx', show data.flow 1 '' lagrangian 1 = _ from image_id' _]
    exact h
  exact ⟨fun hk => (existsUnique_hasDegree data x).unique hk h1, fun hk => hk ▸ h1⟩

/-- **The corner `i` has degree zero.** -/
theorem hasDegree_topCorner (k : ℤ) : data.HasDegree topCorner k ↔ k = 0 :=
  hasDegree_corner (x := topCorner) (ζ := top) rfl hasMaslovDegree_top k

/-- **The corner `-i` has degree one.** -/
theorem hasDegree_bottomCorner (k : ℤ) : data.HasDegree bottomCorner k ↔ k = 1 :=
  hasDegree_corner (x := bottomCorner) (ζ := bottom) rfl hasMaslovDegree_bottom k

/-- The rigid strips of the data are those between the circles. -/
theorem rigidStrips_data (x y : plane) : rigidStrips data.J data.firstSet data.secondSet x y =
    rigidStrips (d := 1) (complexStructurePath plane) (circle (-1)) (circle 1) x y := by
  rw [firstSet_data, secondSet_data]
  rfl

/-- **There is one rigid strip**, from `-i` at `-∞` to `i` at `+∞`. -/
theorem ncard_rigidStrips_corners : (rigidStrips data.J data.firstSet data.secondSet bottomCorner.1
    topCorner.1).ncard = 1 :=
  (congrArg ncard ((rigidStrips_data bottom top).trans rigidStrips_bottom_top)).trans
    (ncard_singleton _)

/-- There are no others. -/
theorem rigidStrips_data_eq_empty {x y : data.Generator}
    (h : ¬ (x = bottomCorner ∧ y = topCorner)) :
    rigidStrips data.J data.firstSet data.secondSet x.1 y.1 = ∅ := by
  have hg : ∀ x : data.Generator, x.1 ∈ circle (-1) ∩ circle 1 := fun x =>
    circle_inter_circle.ge (inter_data.le x.2)
  exact (rigidStrips_data x.1 y.1).trans (rigidStrips_eq_empty (hg x) (hg y) fun h1 =>
    h ⟨Subtype.ext h1.1, Subtype.ext h1.2⟩)

end FurtherNotions.KahlerFloer.Lens
