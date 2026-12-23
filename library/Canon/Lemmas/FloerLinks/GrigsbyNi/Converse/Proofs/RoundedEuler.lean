/-
Lemmas only: the Euler characteristic of the edge of a rounded two-sided set of cubes.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedTopology
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.RoundedEulerCount

/-!
# The Euler characteristic of a rounded interface

The edge of the rounded outside of a two-sided set of cubes is the level one sixteenth of the
value of the set.  Cut into open boxes round the lattice cells, it meets each cut cell in a
contractible set and no other, so its Euler characteristic is the alternating count of the cut
cells: the vertices of the boundary squares less the squares.

## Main results

* `FloerLinks.Lattice.IsTwoSided.hasEulerChar_level`
* `FloerLinks.Lattice.IsTwoSided.hasEulerChar_frontier_roundedSide`
-/

noncomputable section

open Set Topology Grid.Cubical
open FloerLinks.Detection (outerFaces squareVertices)
open FloerLinks.GrigsbyNi (slab overlapSlab hasEulerChar_of_slabs)
open Canon (HasEulerChar)

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {P : Finset Vertex} {c₀ : Vertex}

/-- The vertex near a point of the level one sixteenth is on the boundary squares. -/
theorem vertexNear_mem_of_level (hκ : 0 < κ) (hκ₁ : κ ≤ 1) {y : Space}
    (hy : sideValue N κ P y = 1 / 16) :
    vertexNear N y ∈ (outerFaces P).biUnion squareVertices := by
  rw [← isCutCell_vertex_iff]
  obtain ⟨o, ho⟩ : ∃ o, octantCube (vertexNear N y) o ∈ P := by
    by_contra! h
    rw [sideValue_eq_zero hκ hκ₁ h] at hy
    norm_num at hy
  obtain ⟨o', ho'⟩ : ∃ o, octantCube (vertexNear N y) o ∉ P := by
    by_contra! h
    rw [sideValue_eq_one hκ hκ₁ h] at hy
    norm_num at hy
  exact ⟨o, o', fun q hq => by cases q <;> simp [Octant.side] at hq,
    fun q hq => by cases q <;> simp [Octant.side] at hq, ho, ho'⟩

namespace IsTwoSided

variable (hP : IsTwoSided P)
include hP

open Classical in
/-- **The Euler characteristic of the level** one sixteenth. -/
theorem hasEulerChar_level (hN : 0 < N) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    HasEulerChar ↥{y | sideValue N κ P y = 1 / 16}
      ((((outerFaces P).biUnion squareVertices).card : ℤ) - (outerFaces P).card) := by
  set M := {y : Space | sideValue N κ P y = 1 / 16}
  set V := (outerFaces P).biUnion squareVertices with hV
  set R : ℤ := ∑ v ∈ V, (|v.x| + |v.y| + |v.z|) + 2
  have hR : ∀ v ∈ V, |v.x| ≤ R - 2 ∧ |v.y| ≤ R - 2 ∧ |v.z| ≤ R - 2 := fun v hv => by
    have := Finset.single_le_sum (f := fun v : Vertex => |v.x| + |v.y| + |v.z|)
      (fun v _ => by positivity) hv
    have h₁ := abs_nonneg v.x
    have h₂ := abs_nonneg v.y
    have h₃ := abs_nonneg v.z
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have hR0 : -R ≤ R := by
    have : 0 ≤ ∑ v ∈ V, (|v.x| + |v.y| + |v.z|) := Finset.sum_nonneg fun v _ => by positivity
    omega
  let φ : Plane → Space → ℝ := fun q y => pointCoord q (latticeCoords N y)
  have hφ : ∀ q, Continuous (φ q) := fun q =>
    (contDiff_pointCoord q).continuous.comp (by
      obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
      exact hT ▸ T.continuous)
  have hbound : ∀ q, M ⊆ φ q ⁻¹' Ioo (((-R : ℤ) : ℝ) - 5 / 8) ((R : ℝ) + 3 / 8) := fun q y hy => by
    have hv := vertexNear_mem_of_level (P := P) hκ hκ₁ hy
    have hq : |normalCoord q (vertexNear N y)| ≤ R - 2 := by
      obtain ⟨h₁, h₂, h₃⟩ := hR _ hv
      cases q <;> assumption
    have hq' : |(normalCoord q (vertexNear N y) : ℝ)| ≤ (R : ℝ) - 2 := by exact_mod_cast hq
    obtain ⟨a₁, a₂⟩ := abs_le.1 hq'
    obtain ⟨b₁, b₂⟩ := abs_le.1 (abs_sub_nearestVertex (latticeCoords N y) q)
    simp only [vertexNear] at a₁ a₂ b₁ b₂
    simp only [φ, Set.mem_preimage, Set.mem_Ioo]
    push_cast
    constructor <;> linarith
  let part : Bool → ℤ → Set ℝ := fun b k => if b then overlapSlab k else slab k
  let cut : ℤ → ℤ → ℤ → Bool → Bool → Bool → ℤ := fun i j k u v w =>
    if IsCutCell P ⟨i, j, k⟩ (Octant.side (u, v, w)) then 1 else 0
  have h₃ : ∀ i j k u v w, HasEulerChar
      ↥(((M ∩ φ .yz ⁻¹' part u i) ∩ φ .xz ⁻¹' part v j) ∩ φ .xy ⁻¹' part w k)
      (cut i j k u v w) := fun i j k u v w => by
    refine (hP.hasEulerChar_cellBox hN hκ hκ₁ ⟨i, j, k⟩ (Octant.side (u, v, w))).of_homeomorph
      (Homeomorph.setCongr (Set.ext fun y => ?_))
    simp only [cellBox, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, φ, part]
    exact ⟨fun h => ⟨⟨⟨h.1, h.2 .yz⟩, h.2 .xz⟩, h.2 .xy⟩,
      fun h => ⟨h.1.1.1, fun q => by cases q <;> first | exact h.2 | exact h.1.2 | exact h.1.1.2⟩⟩
  have h₂ : ∀ i j u v, HasEulerChar ↥((M ∩ φ .yz ⁻¹' part u i) ∩ φ .xz ⁻¹' part v j)
      (∑ k ∈ Finset.Icc (-R) R, (cut i j k u v false - cut i j k u v true)) := fun i j u v =>
    hasEulerChar_of_slabs (hφ .xy) hR0 ((inter_subset_left.trans inter_subset_left).trans
      (hbound .xy)) (fun k => h₃ i j k u v false) (fun k => h₃ i j k u v true)
  have h₁ : ∀ i u, HasEulerChar ↥(M ∩ φ .yz ⁻¹' part u i)
      (∑ j ∈ Finset.Icc (-R) R,
        (∑ k ∈ Finset.Icc (-R) R, (cut i j k u false false - cut i j k u false true) -
          ∑ k ∈ Finset.Icc (-R) R, (cut i j k u true false - cut i j k u true true))) := fun i u =>
    hasEulerChar_of_slabs (hφ .xz) hR0 (inter_subset_left.trans (hbound .xz))
      (fun j => h₂ i j u false) (fun j => h₂ i j u true)
  have h₀ := hasEulerChar_of_slabs (hφ .yz) hR0 (hbound .yz) (fun i => h₁ i false)
    (fun i => h₁ i true)
  let S : Finset Vertex := (Finset.Icc (-R) R ×ˢ (Finset.Icc (-R) R ×ˢ Finset.Icc (-R) R)).image
    fun p => ⟨p.1, p.2.1, p.2.2⟩
  have hS : V ⊆ S := fun v hv => by
    obtain ⟨h₁, h₂, h₃⟩ := hR v hv
    rw [abs_le] at h₁ h₂ h₃
    simp only [S, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
    exact ⟨(v.x, v.y, v.z), ⟨⟨by omega, by omega⟩, ⟨show -R ≤ v.y by omega,
      show v.y ≤ R by omega⟩, show -R ≤ v.z by omega, show v.z ≤ R by omega⟩, rfl⟩
  rw [← hP.sum_cells hS]
  convert h₀ using 1
  rw [show ∑ a ∈ S, ∑ t : Octant, cellSign P a t = _ from Finset.sum_image fun p _ p' _ h => by
    simp only [Vertex.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)]
  simp only [Finset.sum_product, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, cellSign, cut,
    if_true, Bool.false_eq_true, if_false]
  ring

/-- **The edge of the rounded outside** is the level one sixteenth in the sphere. -/
theorem frontier_roundedSide_eq_image (hN : 0 < N) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hc₀ : c₀ ∉ P)
    (hout : ∀ c ∉ P, SameRegion (↑(outerFaces P) : Set Square) c₀ c) :
    frontier (roundedSide N κ (↑(outerFaces P) : Set Square) c₀) =
      Canon.toSphereThree '' {y | sideValue N κ P y = 1 / 16} := by
  have key : ∀ y, Canon.toSphereThree y ∈ frontier (roundedSide N κ (↑(outerFaces P) : Set Square)
      c₀) ↔ sideValue N κ P y = 1 / 16 := fun y => by
    rw [toSphereThree_mem_frontier_roundedSide_iff hP.acute hκ hκ₁,
      mem_frontier_roundedPart_iff hN hP.acute hκ hκ₁,
      hP.mem_roundedPart_iff_sideValue hκ hκ₁ hc₀ hout]
    have hval : cubeOf N y ∉ P → sectorValue N κ (↑(outerFaces P) : Set Square) (vertexNear N y)
        (octantOf N y) y = 1 - sideValue N κ P y := fun h => by
      exact (hP.sectorValue_eq hκ hκ₁ (isNear_nearestVertex _) _).trans (if_neg h)
    have hm : sideValue N κ P y ≤ 1 / 16 → cubeOf N y ∉ P := fun h hm =>
      hc₀ ((mem_iff_of_sameRegion ((hP.mem_roundedPart_iff_sideValue hκ hκ₁ hc₀ hout).2 h).1).2 hm)
    refine ⟨fun ⟨h, e⟩ => ?_, fun e => ⟨e.le, ?_⟩⟩
    · rw [hval (hm h)] at e
      linarith
    · rw [hval (hm e.le), e]
      norm_num
  refine Subset.antisymm (fun x hx => ?_) (image_subset_iff.2 fun y hy => (key y).2 hy)
  obtain ⟨y, rfl⟩ : x ∈ range Canon.toSphereThree := by
    rw [Canon.range_toSphereThree]
    exact fun h => northPole_notMem_frontier_roundedSide hN hP.acute hκ hκ₁
      (Finset.finite_toSet _) (h ▸ hx)
  exact ⟨y, (key y).1 hx, rfl⟩

/-- **The Euler characteristic of the edge of the rounded outside** of a two-sided set is the
vertices of its boundary squares less the squares. -/
theorem hasEulerChar_frontier_roundedSide (hN : 0 < N) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hc₀ : c₀ ∉ P)
    (hout : ∀ c ∉ P, SameRegion (↑(outerFaces P) : Set Square) c₀ c) :
    HasEulerChar ↥(frontier (roundedSide N κ (↑(outerFaces P) : Set Square) c₀))
      ((((outerFaces P).biUnion squareVertices).card : ℤ) - (outerFaces P).card) := by
  rw [hP.frontier_roundedSide_eq_image hN hκ hκ₁ hc₀ hout]
  exact (hP.hasEulerChar_level hN hκ hκ₁).of_homeomorph
    (Canon.isOpenEmbedding_toSphereThree.isEmbedding.homeomorphImage _)

end IsTwoSided

end FloerLinks.Lattice

end
