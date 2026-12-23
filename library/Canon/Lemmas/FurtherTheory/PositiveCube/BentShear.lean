/-
A bent square in a triangle of the plane, for the tests of positive cubes.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.EuclideanOrientation
import Canon.Lemmas.Topology.PiecewiseLinear.PolytopeCut
import Canon.Lemmas.Topology.PiecewiseLinear.SimpleModels
import Canon.Lemmas.Topology.PiecewiseLinear.SignedVolume

/-!
# The bent shear of a square

* `FurtherTheory.PositiveCube.triangle`: the triangle with the corners `(-10, -10)`, `(20, -10)`
  and `(-10, 20)`, with its faces; it contains the square `[-3, 3]²`.
* `FurtherTheory.PositiveCube.bentShear`: the map `(x, y) ↦ (x, y + |x|)` of the plane, affine on
  each half plane and on no neighbourhood of the line `x = 0`.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex

namespace FurtherTheory.PositiveCube

/-- The corners of the triangle, listed anticlockwise. -/
def corners : Fin 3 → Fin 2 → ℝ :=
  ![![-10, -10], ![20, -10], ![-10, 20]]

/-- A planar point preceded by the coordinate `1`. -/
theorem cons_one (x : Fin 2 → ℝ) : (Fin.cons 1 x : Fin 3 → ℝ) = ![1, x 0, x 1] := by
  funext l; fin_cases l <;> rfl

/-- The determinant of three planar points. -/
theorem rowsDet_plane (p : Fin 3 → Fin 2 → ℝ) : rowsDet p =
    (p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0) := by
  simp [rowsDet, Matrix.det_fin_three, cons_one]
  ring

/-- The corners span a triangle of positive area. -/
theorem rowsDet_corners : rowsDet corners = 900 := by
  simp [rowsDet_plane, corners]
  norm_num

/-- The corners are affinely independent. -/
theorem affineIndependent_corners : AffineIndependent ℝ corners := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hsum i
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hsum
  have h0 := congrFun hsum 0
  have h1 := congrFun hsum 1
  simp [Fin.sum_univ_three, corners] at hw h0 h1
  fin_cases i <;> simp <;> linarith

/-- The set of the corners. -/
def cornerSet : Finset (Fin 2 → ℝ) :=
  Finset.univ.image corners

theorem affineIndependent_of_subset_cornerSet {s : Finset (Fin 2 → ℝ)} (hs : s ⊆ cornerSet) :
    AffineIndependent ℝ ((↑) : s → Fin 2 → ℝ) :=
  affineIndependent_corners.range.mono fun x hx => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hs (Finset.mem_coe.1 hx))
    exact mem_range_self i

/-- The triangle with its faces. -/
def triangle : SimplicialComplex ℝ (Fin 2 → ℝ) where
  faces := {s | s.Nonempty ∧ s ⊆ cornerSet}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht, hts.trans hs.2⟩⟩
  indep := fun hs => affineIndependent_of_subset_cornerSet hs.2
  inter_subset_convexHull := fun hs ht =>
    (AffineIndependent.convexHull_inter (R := ℝ)
      (affineIndependent_of_subset_cornerSet (Finset.Subset.refl _)) hs.2 ht.2).ge

theorem finite_faces_triangle : triangle.faces.Finite :=
  cornerSet.powerset.finite_toSet.subset fun _ hs => Finset.mem_powerset.2 hs.2

/-- The corners list the triangle. -/
theorem isOrderedFace_corners : triangle.IsOrderedFace corners :=
  ⟨affineIndependent_corners.injective, Finset.univ_nonempty.image _, subset_rfl⟩

/-- The anticlockwise listing has sign `1`. -/
theorem toFun_corners : (euclideanOrientation triangle).toFun corners = 1 := by
  have h := euclideanOrientation_apply isOrderedFace_corners
  rcases (euclideanOrientation triangle).toFun_eq_one_or _ isOrderedFace_corners with h' | h'
  · exact h'
  · rw [h', rowsDet_corners] at h
    norm_num at h

/-- The weights of a point with respect to the corners. -/
def weights (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![(10 - x 0 - x 1) / 30, (x 0 + 10) / 30, (x 1 + 10) / 30]

theorem sum_weights (x : Fin 2 → ℝ) : ∑ i, weights x i = 1 := by
  simp [Fin.sum_univ_three, weights]
  ring

theorem sum_weights_smul (x : Fin 2 → ℝ) : x = ∑ i, weights x i • corners i := by
  funext l
  fin_cases l <;> simp [Fin.sum_univ_three, weights, corners] <;> ring

/-- The square `[-3, 3]²` lies in the triangle. -/
theorem square_subset_triangle : Icc (-3 : Fin 2 → ℝ) 3 ⊆ triangle.space := fun x hx => by
  have h0 := hx.1 0; have h1 := hx.1 1; have h2 := hx.2 0; have h3 := hx.2 1
  simp at h0 h1 h2 h3
  refine triangle.convexHull_subset_space isOrderedFace_corners.2 ?_
  rw [sum_weights_smul x]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) (sum_weights x)
    fun i _ => subset_convexHull ℝ _ ?_
  · fin_cases i <;> simp [weights] <;> linarith
  · simp

/-- The map `(x, y) ↦ (x, y + |x|)`. -/
def bentShear (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p 0, p 1 + |p 0|]

theorem bentShear_injective : Function.Injective bentShear := fun p q h => by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [bentShear] at h0 h1
  rw [h0] at h1
  funext l
  fin_cases l
  · exact h0
  · simpa using h1

/-- The shear by a multiple of the first coordinate. -/
def shear (s : ℝ) : (Fin 2 → ℝ) →ᵃ[ℝ] Fin 2 → ℝ :=
  (LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1 + s • LinearMap.proj 0]).toAffineMap

/-- The bent shear is a PL embedding of the square. -/
theorem isPLEmbeddingOn_bentShear : IsPLEmbeddingOn (Icc (-1) 1) bentShear := by
  obtain ⟨T, hT, hsp, hsign⟩ := exists_space_eq_Icc (-1 : Fin 2 → ℝ) 1
    (L := {(LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).toAffineMap}) (finite_singleton _)
  refine isPLEmbeddingOn_of_cells T hT hsp bentShear_injective.injOn fun σ hσ => ?_
  rcases hsign σ hσ _ rfl with h | h
  · refine ⟨shear 1, fun x hx => ?_⟩
    funext l
    fin_cases l <;> simp [bentShear, shear, abs_of_nonneg (show 0 ≤ x 0 from h x hx)]
  · refine ⟨shear (-1), fun x hx => ?_⟩
    funext l
    fin_cases l <;> simp [bentShear, shear, abs_of_nonpos (show x 0 ≤ 0 from h x hx)]

/-- The bent square lies in the triangle. -/
theorem bentShear_mem_triangle {p : Fin 2 → ℝ} (hp : p ∈ Icc (-1) 1) :
    bentShear p ∈ triangle.space := by
  refine square_subset_triangle ?_
  have h0 := hp.1 0; have h1 := hp.1 1; have h2 := hp.2 0; have h3 := hp.2 1
  simp at h0 h1 h2 h3
  have := abs_le.2 ⟨h0, h2⟩
  have := abs_nonneg (p 0)
  constructor <;> intro l <;> fin_cases l <;> simp [bentShear] <;> linarith

/-- Where the bent shear is affine on the convex hull of three points it multiplies their
determinant by `1`. -/
theorem rowsDet_bentShear {p : Fin 3 → Fin 2 → ℝ}
    (h : ∀ w ∈ _root_.stdSimplex ℝ (Fin 3),
      bentShear (∑ i, w i • p i) = ∑ i, w i • bentShear (p i)) :
    rowsDet (fun i => bentShear (p i)) = rowsDet p := by
  have hside : ∀ i j, ¬(p i 0 < 0 ∧ 0 < p j 0) := fun i j ⟨hi, hj⟩ => by
    have hw : Pi.single i (1 / 2 : ℝ) + Pi.single j (1 / 2) ∈ _root_.stdSimplex ℝ (Fin 3) := by
      refine ⟨fun k => add_nonneg ?_ ?_, ?_⟩
      · by_cases hk : k = i <;> simp [hk]
      · by_cases hk : k = j <;> simp [hk]
      · simp [Finset.sum_add_distrib]
        norm_num
    have key : ∀ f : Fin 3 → Fin 2 → ℝ,
        ∑ k, (Pi.single i (1 / 2 : ℝ) + Pi.single j (1 / 2) : Fin 3 → ℝ) k • f k =
          (1 / 2 : ℝ) • f i + (1 / 2 : ℝ) • f j := fun f => by
      simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul]
    have e := congrFun (h _ hw) 1
    rw [key, key] at e
    simp [bentShear] at e
    rw [abs_of_neg hi, abs_of_pos hj] at e
    rcases abs_cases ((2 : ℝ)⁻¹ * p i 0 + (2 : ℝ)⁻¹ * p j 0) with ⟨hm, -⟩ | ⟨hm, -⟩ <;>
      rw [hm] at e <;> linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ∀ i, |p i 0| = s * p i 0 := by
    by_cases hn : ∃ i, p i 0 < 0
    · obtain ⟨i, hi⟩ := hn
      exact ⟨-1, fun j => by
        rw [abs_of_nonpos (not_lt.1 fun hj => hside i j ⟨hi, hj⟩)]; ring⟩
    · exact ⟨1, fun j => by rw [abs_of_nonneg (not_lt.1 fun hj => hn ⟨j, hj⟩)]; ring⟩
  simp [rowsDet_plane, bentShear, hs]
  ring

/-- Three points of the square, anticlockwise. -/
def probe : Fin 3 → Fin 2 → ℝ :=
  ![![-1, 0], ![1, 0], ![0, 1 / 10]]

theorem probe_mem (i : Fin 3) : probe i ∈ Icc (-1 : Fin 2 → ℝ) 1 := by
  constructor <;> intro l <;> fin_cases i <;> fin_cases l <;> simp [probe] <;> norm_num

theorem rowsDet_probe : rowsDet probe = 1 / 5 := by
  simp [rowsDet_plane, probe]
  norm_num

/-- The images of the probe go round the other way: their weights have determinant `-1 / 500`. -/
theorem det_weights_probe :
    (Matrix.of fun i => weights (bentShear (probe i))).det = -(1 / 500) := by
  simp [Matrix.det_fin_three, weights, bentShear, probe]
  norm_num

theorem weights_probe_nonneg (i j : Fin 3) : 0 ≤ weights (bentShear (probe i)) j := by
  fin_cases i <;> fin_cases j <;> simp [weights, bentShear, probe] <;> norm_num

end FurtherTheory.PositiveCube
