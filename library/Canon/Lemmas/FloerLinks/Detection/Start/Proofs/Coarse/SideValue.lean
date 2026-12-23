/-
Lemmas only: the smoothed indicator of a two-sided set of cubes in space.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Overlap
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedTopology
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.LayeredSigns

/-!
# The value of a side

The weights of the cubes of a finite set add up to a smooth function of space with compact
support.  If the set is two-sided it is the share of the sector of the set at every vertex, and
one less it that of the other cubes, so the rounding of the outside is where it is at most one
sixteenth.

## Main definitions

* `FloerLinks.Lattice.sideValue`

## Main results

* `FloerLinks.Lattice.sideValue_eq_sum`, `FloerLinks.Lattice.contDiff_sideValue`
* `FloerLinks.Lattice.IsTwoSided.mem_roundedPart_iff_sideValue`
-/

noncomputable section

open Set Filter Topology Grid.Cubical Finset
open FloerLinks.Detection (outerFaces mem_outerFaces)
open scoped ContDiff

namespace FloerLinks.Lattice

/-- The smoothed indicator of a set of cubes of mesh `1 / N` with overlap `κ`. -/
def sideValue (N : ℕ) (κ : ℝ) (P : Finset Vertex) (y : Space) : ℝ :=
  ∑ c ∈ P, cubeWeight c (shrinkPoint κ (latticeCoords N y))

variable {N : ℕ} {κ : ℝ} {P : Finset Vertex} {v : Vertex} {o : Octant} {y : Space} {c₀ : Vertex}

/-- The cubes outside a set are a region of its boundary squares. -/
theorem isRegion_compl (P : Finset Vertex) :
    IsRegion (↑(outerFaces P) : Set Square) (↑P : Set Vertex)ᶜ := fun s hs => by
  simp only [Set.mem_compl_iff, Finset.mem_coe, mem_outerFaces] at hs ⊢
  tauto

/-- The magnified coordinates of space. -/
theorem magnified_eq_magnifyAt (N : ℕ) (κ : ℝ) (v : Vertex) (y : Space) :
    magnified N κ v y = magnifyAt κ v (latticeCoords N y) := rfl

/-- **Near a vertex** only the octants there count. -/
theorem sideValue_eq_sum (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hv : IsNear v (latticeCoords N y)) :
    sideValue N κ P y = ∑ o ∈ univ.filter (fun o => octantCube v o ∈ P),
      octantWeight v o (magnified N κ v y) := by
  classical
  have hs := isNear_shrinkPoint hκ hκ₁ hv
  rw [magnified_eq_magnifyAt, sideValue]
  have e : ∑ o ∈ univ.filter (fun o => octantCube v o ∈ P),
      octantWeight v o (magnifyAt κ v (latticeCoords N y)) =
      ∑ c ∈ (univ.filter (fun o => octantCube v o ∈ P)).image (octantCube v),
        cubeWeight c (shrinkPoint κ (latticeCoords N y)) := by
    rw [sum_image fun a _ b _ h => octantCube_injective v h]
    exact sum_congr rfl fun o _ => by
      rw [cubeWeight_octantCube hs, octantWeight_shrinkPoint hκ hκ₁ hv]
  rw [e]
  refine (sum_subset (fun c hc => ?_) fun c hcP hc => by_contra fun h0 => hc ?_).symm
  · obtain ⟨o, ho, rfl⟩ := mem_image.1 hc
    exact (mem_filter.1 ho).2
  · obtain ⟨o, rfl⟩ := exists_eq_octantCube_of_cubeWeight_ne_zero hs h0
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ o, hcP⟩)

/-- The value is the local sum near the point. -/
theorem eventually_sideValue_eq_sum (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hv : IsNear v (latticeCoords N y)) :
    ∀ᶠ z in 𝓝 y, sideValue N κ P z = ∑ o ∈ univ.filter (fun o => octantCube v o ∈ P),
      octantWeight v o (magnified N κ v z) :=
  (eventually_isNear_latticeCoords hv).mono fun _ hz => sideValue_eq_sum hκ hκ₁ hz

/-- **The value is smooth.** -/
theorem contDiff_sideValue (hκ : 0 < κ) (hκ₁ : κ ≤ 1) : ContDiff ℝ ∞ (sideValue N κ P) := by
  classical
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  set v := vertexNear N y
  refine ContDiffAt.congr_of_eventuallyEq ?_
    (eventually_sideValue_eq_sum hκ hκ₁ (isNear_nearestVertex _))
  obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
  have hm : ContDiff ℝ ∞ fun z : Space => magnifyAt κ v (T z) :=
    (contDiff_magnifyAt κ v).comp T.contDiff
  have hsum : ContDiff ℝ ∞ fun z : Space =>
      ∑ o ∈ univ.filter (fun o => octantCube v o ∈ P), octantWeight v o (magnifyAt κ v (T z)) :=
    ContDiff.sum fun o _ => (contDiff_octantWeight v o).comp hm
  simp only [hT] at hsum
  exact hsum.contDiffAt

/-- The value lies between zero and one. -/
theorem sideValue_mem_Icc (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (y : Space) :
    sideValue N κ P y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [sideValue_eq_sum hκ hκ₁ (isNear_nearestVertex _)]
  exact ⟨sum_nonneg fun o _ => octantWeight_nonneg _ _ _,
    (sum_le_univ_sum_of_nonneg fun o => octantWeight_nonneg _ _ _).trans_eq
      (sum_octantWeight _ _)⟩

/-- The value vanishes where no octant of the nearest vertex is in the set. -/
theorem sideValue_eq_zero (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (h : ∀ o, octantCube (vertexNear N y) o ∉ P) : sideValue N κ P y = 0 := by
  rw [sideValue_eq_sum (v := vertexNear N y) hκ hκ₁ (isNear_nearestVertex _)]
  simp [h]

/-- The value is one where all octants of the nearest vertex are in the set. -/
theorem sideValue_eq_one (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (h : ∀ o, octantCube (vertexNear N y) o ∈ P) : sideValue N κ P y = 1 := by
  rw [sideValue_eq_sum (v := vertexNear N y) hκ hκ₁ (isNear_nearestVertex _),
    Finset.filter_true_of_mem fun o _ => h o, sum_octantWeight]

/-- The value vanishes off a bounded part of space. -/
theorem exists_radius_sideValue_eq_zero (hN : 0 < N) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∃ r : ℝ, ∀ y : Space, r < ‖y‖ → sideValue N κ P y = 0 := by
  refine ⟨∑ c ∈ P, (|(c.x : ℝ)| + |(c.y : ℝ)| + |(c.z : ℝ)| + 6), fun y hy =>
    sideValue_eq_zero hκ hκ₁ fun o ho => hy.not_ge ?_⟩
  refine le_trans ?_ (single_le_sum
    (f := fun c : Vertex => |(c.x : ℝ)| + |(c.y : ℝ)| + |(c.z : ℝ)| + 6)
    (fun c _ => by positivity) ho)
  have key : ∀ q : Plane,
      |y (axisIndex q)| ≤ |(normalCoord q (octantCube (vertexNear N y) o) : ℝ)| + 2 := by
    intro q
    have h : |y (axisIndex q) * N - normalCoord q (vertexNear N y)| ≤ 1 / 2 :=
      pointCoord_latticeCoords q y ▸ abs_sub_nearestVertex (latticeCoords N y) q
    have h1 := abs_sub_abs_le_abs_sub (y (axisIndex q) * N) (normalCoord q (vertexNear N y) : ℝ)
    have h2 : |(normalCoord q (vertexNear N y) : ℝ)| ≤
        |(normalCoord q (octantCube (vertexNear N y) o) : ℝ)| + 1 := by
      rw [normalCoord_octantCube]
      have h3 := abs_sub_abs_le_abs_sub (normalCoord q (vertexNear N y) : ℝ)
        ((normalCoord q (vertexNear N y) - if o.side q then 0 else 1 : ℤ) : ℝ)
      cases hs : o.side q <;> simp [hs] at h3 ⊢
      linarith
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [abs_mul, Nat.abs_cast] at h1
    nlinarith [abs_nonneg (y (axisIndex q))]
  have k₁ := key .yz
  have k₂ := key .xz
  have k₃ := key .xy
  simp only [axisIndex, normalCoord] at k₁ k₂ k₃
  have hnorm : ‖y‖ ≤ |y 0| + |y 1| + |y 2| := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2)]
  linarith

namespace IsTwoSided

variable (hP : IsTwoSided P)

include hP

/-- The share of a sector is the value of the set or one less it. -/
theorem sectorValue_eq (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hv : IsNear v (latticeCoords N y))
    (o : Octant) : sectorValue N κ (↑(outerFaces P) : Set Square) v o y =
      if octantCube v o ∈ P then sideValue N κ P y else 1 - sideValue N κ P y := by
  classical
  rw [sideValue_eq_sum hκ hκ₁ hv, sectorValue, sectorFun]
  have e : sector (↑(outerFaces P) : Set Square) v o =
      univ.filter fun a => (octantCube v o ∈ P ↔ octantCube v a ∈ P) := by
    ext a
    simp [mem_sector, hP.sameSector]
  rw [e]
  split_ifs with h
  · exact sum_congr (Finset.filter_congr fun a _ => by simp [h]) fun _ _ => rfl
  · have hsum := sum_filter_add_sum_filter_not univ
      (fun a => octantCube v a ∈ P) (fun a => octantWeight v a (magnified N κ v y))
    rw [sum_octantWeight] at hsum
    rw [sum_congr (Finset.filter_congr (q := fun a => ¬octantCube v a ∈ P) fun a _ => by
      simp [h]) fun _ _ => rfl]
    linarith

/-- **The rounding of the outside** is where the value is at most one sixteenth. -/
theorem mem_roundedPart_iff_sideValue (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hc₀ : c₀ ∉ P)
    (hout : ∀ c ∉ P, SameRegion (↑(outerFaces P) : Set Square) c₀ c) :
    y ∈ roundedPart N κ (↑(outerFaces P) : Set Square) c₀ ↔ sideValue N κ P y ≤ 1 / 16 := by
  have hv : IsNear (vertexNear N y) (latticeCoords N y) := isNear_nearestVertex _
  have hcube : cubeOf N y = octantCube (vertexNear N y) (octantOf N y) := rfl
  have hval := hP.sectorValue_eq hκ hκ₁ hv (octantOf N y)
  refine ⟨fun ⟨hr, h⟩ => ?_, fun h => ?_⟩
  · rw [hval, if_neg (hcube ▸ fun hm => hc₀ ((mem_iff_of_sameRegion hr).2 hm))] at h
    linarith
  · have hm : cubeOf N y ∉ P := fun hm => by
      obtain ⟨a, ha, h8⟩ := exists_octantCube_eq_of_mem_closedCube (κ := κ) hκ hκ₁ hv
        (mem_closedCube_cubeOf N y)
      have hle : octantWeight (vertexNear N y) a (magnified N κ (vertexNear N y) y) ≤
          sideValue N κ P y := by
        rw [sideValue_eq_sum hκ hκ₁ hv]
        exact single_le_sum (f := fun b => octantWeight (vertexNear N y) b
            (magnified N κ (vertexNear N y) y)) (fun b _ => octantWeight_nonneg _ _ _)
          ((mem_filter (s := univ) (p := fun b => octantCube (vertexNear N y) b ∈ P)).2
            ⟨mem_univ a, by rwa [ha]⟩)
      linarith
    refine ⟨hout _ hm, ?_⟩
    rw [hval, if_neg (hcube ▸ hm)]
    linarith

end IsTwoSided

end FloerLinks.Lattice

end
