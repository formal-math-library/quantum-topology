/-
The labels of regions, walls and lines as defect data.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.SphereModel
import Canon.Lemmas.FurtherTheory.RTDefect.LineCircle

/-!
# The data of regions, walls and lines

Without labels of points the spheres of regions, walls and lines are defect data, and the plain
sphere in a region is decorated as they ask for.

## Main definitions

* `FurtherTheory.RTDefect.higherData P E`: these data.

## Main results

* `FurtherTheory.RTDefect.isDefectSphere_tetrahedron`: the plain sphere.
-/

open CategoryTheory MonoidalCategory TensorCat Finset DefectTQFT.StratifiedComplex

noncomputable section

universe v

namespace FurtherTheory.RTDefect

open DefectTQFT DefectTQFT.RTDefect

/-- Reversing twice gives the complex back. -/
theorem reverse_reverse {L : Fin 4 → Type v} {c : ℕ}
    (K : StratifiedComplex L c) : K.reverse.reverse = K := by
  refine StratifiedComplex.ext rfl (funext fun s => ?_)
  by_cases h : K.IsTop s
  · rw [orient_reverse (isTop_reverse.2 h), orient_reverse h, neg_neg]
  · exact ((K.reverse.reverse.orient_eq_one s fun x hx hc => h ⟨x, hx, hc⟩).trans
      (K.orient_eq_one s fun x hx hc => h ⟨x, hx, hc⟩).symm)

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- The data of regions, walls and lines alone. -/
def higherData : DefectData.{v + 1} 3 where
  Label := rtLabels P E PEmpty.{v + 2}
  adjacency := rtAdjacency P E fun x : PEmpty.{v + 2} => x.elim
  adjacency_neg i x := by
    match i, x with
    | 0, x => exact x.elim
    | 1, x => exact congrArg Class.mk (reverse_reverse _).symm
    | 2, x => rfl
  exists_isDefectSphere i x ε := by
    match i, x with
    | 0, x => exact x.elim
    | 1, x =>
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨_, rfl, (isDefectSphere_lineCircle P E (fun q : PEmpty.{v + 2} => q.elim) x).reverse⟩
      · exact ⟨_, rfl, isDefectSphere_lineCircle P E (fun q : PEmpty.{v + 2} => q.elim) x⟩
    | 2, x =>
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨_, rfl, isDefectSphere_twoPointSphere (L := rtLabels P E PEmpty.{v + 2}) _ _ _⟩
      · exact ⟨_, rfl,
          (isDefectSphere_twoPointSphere (L := rtLabels P E PEmpty.{v + 2}) _ _ _).reverse⟩

/-- The label of the region `r` in these data. -/
def higherRegion (r : ι) : (higherData P E).Label 3 :=
  r

/-- The tetrahedral sphere in one region is a decorated sphere. -/
theorem isDefectSphere_tetrahedron (r : ι) :
    IsDefectSphere (rtAdjacency P E fun x : PEmpty.{v + 2} => x.elim) (i := 0)
      (tetrahedronComplex (higherRegion P E r)) := by
  refine ⟨fun v hv => (sphereObj (higherRegion P E r)).isModelled v hv, 1, ⟨?_⟩⟩
  have h : (tetrahedronComplex (higherRegion P E r)).underlying =
      joinSphere 1 ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩ 1
        (StratifiedComplex.empty (bulkLabels.{v + 1} 3) 4) := by
    let b : (DefectData.closed.{v + 1} 3).Label 3 := ⟨⟨⟩, rfl⟩
    have hl : ∀ u, (tetrahedronComplex (higherRegion P E r)).underlying.label u =
        (tetrahedronComplex b).label u := fun u => by
      refine (congrArg (Option.map _) (label_tetrahedron _ u)).trans
        (Eq.trans ?_ (label_tetrahedron b u).symm)
      split_ifs <;> rfl
    change _ = tetrahedronComplex b
    ext1
    · exact funext hl
    · funext u
      by_cases hu : (tetrahedronComplex b).IsTop u
      · obtain ⟨x, hx, hc⟩ := hu
        have hb := label_tetrahedron b u
        rw [hx] at hb
        split_ifs at hb with hu'
        obtain rfl := Option.some.inj hb
        have hy : (tetrahedronComplex (higherRegion P E r)).label u =
            some ⟨3, higherRegion P E r⟩ :=
          (label_tetrahedron _ u).trans (if_pos hu')
        refine (if_pos ⟨_, (hl u).trans hx, hc⟩).trans ?_
        exact (orient_joinSphere_empty (higherRegion P E r) (c := 1) (by norm_num) hu' hc).trans
          (orient_joinSphere_empty b (c := 1) (by norm_num) hu' hc).symm
      · rw [StratifiedComplex.orient_eq_one _ u fun x hx hc => hu ⟨x, (hl u).symm.trans hx, hc⟩,
          StratifiedComplex.orient_eq_one _ u fun x hx hc => hu ⟨x, hx, hc⟩]
  exact (congrArg (fun K => Iso (tetrahedronComplex (higherRegion P E r)).underlying K) h).mp
    (Iso.refl _)

/-- Every simplex of the sphere is in the region. -/
theorem eq_region_of_label {r : ι} {s : Finset ℕ} {x : Σ i, rtLabels P E PEmpty.{v + 2} i}
    (h : (tetrahedronComplex (higherRegion P E r)).label s = some x) :
    x = (⟨3, higherRegion P E r⟩ : Σ i, (higherData P E).Label i) := by
  rw [label_tetrahedron] at h
  split_ifs at h
  exact (Option.some.inj h).symm

end FurtherTheory.RTDefect

end
