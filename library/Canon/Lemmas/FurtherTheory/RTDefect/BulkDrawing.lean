/-
The sphere around a point in the interior of a region.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.Equator
import Canon.Lemmas.FurtherTheory.RTDefect.HigherData
import Canon.Lemmas.Supplements.RTDefect.Punctured

/-!
# Points in a region

The tetrahedral sphere in one region has no line and no wall, so there are no punctures.

## Main definitions

* `FurtherTheory.RTDefect.bulkDrawing P E r`: this sphere.
-/

open CategoryTheory MonoidalCategory TensorCat Finset DefectTQFT.StratifiedComplex

noncomputable section

universe v

namespace FurtherTheory.RTDefect

open DefectTQFT DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- The sphere in the region `r` without lines and punctures. -/
def bulkDrawing (r : ι) : EquatorialSphere P E where
  sphere := tetrahedronComplex (higherRegion P E r)
  mem_defectSpheres := ⟨_, rfl, isDefectSphere_tetrahedron P E r⟩
  regions := {r}
  mem_regions i := by
    refine ⟨fun h => ⟨{0}, ?_⟩, fun ⟨s, hs⟩ => ?_⟩
    · obtain rfl := Finset.mem_singleton.1 h
      exact (label_tetrahedron (higherRegion P E i) {0}).trans (if_pos (by decide))
    · exact Finset.mem_singleton.2 (eq_of_heq (Sigma.mk.inj_iff.1 (eq_region_of_label P E hs)).2)
  marks _ := []
  nodup_marks := by decide
  mem_marks v x h := absurd (congrArg (fun p : Σ i, HigherLabel P E i => (p.1 : ℕ))
    (eq_region_of_label P E h)) (by norm_num)
  exists_mark u w h := absurd (congrArg (fun p : Σ i, HigherLabel P E i => (p.1 : ℕ))
    (eq_region_of_label P E h.2.choose_spec)) (by norm_num)
  strand _ i := i.elim0
  tangent _ i := i.elim0
  around _ i := i.elim0
  isPuncture _ i := i.elim0
  surface := (Supplements.isRealisable_tetrahedron (higherRegion P E r)).punctured
    (marks := fun _ => []) (by decide) (fun _ i => StrandLabel.obj i.elim0) fun _ i => i.elim0
  isPunctured := Supplements.IsRealisable.isPunctured_punctured ..
  left := 0
  right := 2
  left_ne_right := by decide
  label_ends v hv := by
    refine ⟨r, (label_tetrahedron (higherRegion P E r) {v}).trans (if_pos ?_)⟩
    revert v
    decide
  chain_circle := by
    have h (s : Finset ℕ) (hs : s.Nonempty ∧ s ⊂ ({0, 2, 4, 6} : Finset ℕ)) :
        ∃ c, (tetrahedronComplex (higherRegion P E r)).label s = some ⟨3, c⟩ :=
      ⟨_, (label_tetrahedron (higherRegion P E r) s).trans (if_pos hs)⟩
    simpa using ⟨h {0, 2} (by decide), h {2, 0} (by decide)⟩
  next _ i := i.elim0
  next_append _ i := i.elim0
  isAround _ i := i.elim0

/-- There are no walls. -/
theorem hasArcs_bulkDrawing (r : ι) : (bulkDrawing P E r).HasArcs := fun _ _ h =>
  absurd (congrArg (fun p : Σ i, HigherLabel P E i => (p.1 : ℕ))
    (eq_region_of_label P E h.2.choose_spec)) (by norm_num)

end FurtherTheory.RTDefect

end
