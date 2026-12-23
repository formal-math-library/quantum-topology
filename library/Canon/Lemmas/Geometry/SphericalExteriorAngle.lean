/-
The exterior dihedral angles of a spherical tetrahedron are the angles between outer normals.
-/
import Canon.Geometry.Tetrahedron
import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation

/-!
# Exterior dihedral angles of spherical tetrahedra

An outer normal of a face of a spherical tetrahedron is a vector of `ℝ⁴` that is orthogonal to the
face and points away from the opposite vertex.  The exterior dihedral angle at an edge is the angle
between outer normals of the two faces that meet in the edge.

## Main results

* `Tetrahedron.exists_outerNormals`: the faces of a spherical tetrahedron have outer normals.
* `Tetrahedron.sphericalExteriorAngle_eq_angle`: the angle between them.
-/

open InnerProductGeometry Real
open scoped RealInnerProductSpace

namespace Tetrahedron

/-- In a plane let `n` be orthogonal to `c` and `m` to `d`, with obtuse angles between `n` and `d`
and between `m` and `c`.  Then `n` and `m` make the complementary angle of `c` and `d`. -/
theorem angle_eq_pi_sub_angle_of_finrank_eq_two {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (hV : Module.finrank ℝ V = 2) {c d n m : V} (hcn : ⟪c, n⟫ = 0)
    (hnd : ⟪n, d⟫ < 0) (hdm : ⟪d, m⟫ = 0) (hmc : ⟪m, c⟫ < 0) : angle n m = π - angle c d := by
  have : Fact (Module.finrank ℝ V = 2) := ⟨hV⟩
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 1
  let o : Orientation ℝ V (Fin 2) := (Module.finBasisOfFinrankEq ℝ V hV).orientation
  obtain rfl | ⟨s, rfl⟩ := o.inner_eq_zero_iff_eq_zero_or_eq_smul_rotation_pi_div_two.1 hcn
  · simp at hmc
  obtain rfl | ⟨t, rfl⟩ := o.inner_eq_zero_iff_eq_zero_or_eq_smul_rotation_pi_div_two.1 hdm
  · simp at hnd
  rw [o.rotation_pi_div_two] at hnd hmc ⊢
  rw [real_inner_smul_left, o.inner_rightAngleRotation_left] at hnd hmc
  rw [o.areaForm_swap] at hmc
  have h : angle (o.rightAngleRotation c) (o.rightAngleRotation d) = angle c d :=
    o.rightAngleRotation.toLinearIsometry.angle_map c d
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have ht : 0 < t := by
      by_contra ht
      nlinarith [pos_of_mul_neg_right hnd hs.le]
    rw [angle_smul_left_of_neg _ _ hs, angle_smul_right_of_pos _ _ ht, angle_neg_left, h]
  · simp at hnd
  · have ht : t < 0 := by
      by_contra ht
      nlinarith [neg_of_mul_neg_right hnd hs.le]
    rw [angle_smul_left_of_pos _ _ hs, angle_smul_right_of_neg _ _ ht, angle_neg_right, h]

variable {p : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The faces of a spherical tetrahedron have outer normals: the `i`-th one is orthogonal to the
face opposite to the vertex `i` and points away from this vertex. -/
theorem exists_outerNormals
    (hp : LinearIndependent ℝ fun i => (p i : EuclideanSpace ℝ (Fin 4))) :
    ∃ n : Fin 4 → EuclideanSpace ℝ (Fin 4),
      (∀ i j, i ≠ j → ⟪n i, (p j : EuclideanSpace ℝ (Fin 4))⟫ = 0) ∧
        ∀ i, ⟪n i, (p i : EuclideanSpace ℝ (Fin 4))⟫ < 0 := by
  let b := basisOfLinearIndependentOfCardEqFinrank hp (by simp)
  have hb : ∀ i, (p i : EuclideanSpace ℝ (Fin 4)) = b i := fun i => by simp [b]
  refine ⟨fun i => -(InnerProductSpace.toDual ℝ _).symm (b.coord i).toContinuousLinearMap,
    fun i j hij => ?_, fun i => ?_⟩
  · rw [inner_neg_left, InnerProductSpace.toDual_symm_apply, hb]
    simp [hij.symm]
  · rw [inner_neg_left, InnerProductSpace.toDual_symm_apply, hb]
    simp

/-- The dihedral angle of two faces of a spherical tetrahedron and the angle between outer normals
of the faces are complementary. -/
theorem dihedralAngle_eq_pi_sub_angle {n : Fin 4 → EuclideanSpace ℝ (Fin 4)}
    (hn : ∀ i j, i ≠ j → ⟪n i, (p j : EuclideanSpace ℝ (Fin 4))⟫ = 0)
    (hp : ∀ i, ⟪n i, (p i : EuclideanSpace ℝ (Fin 4))⟫ < 0) {a b i j : Fin 4} (hab : a ≠ b)
    (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) (hij : i ≠ j) :
    dihedralAngle (Submodule.span ℝ {(p a : EuclideanSpace ℝ (Fin 4)), ↑(p b)}) (p i) (p j) =
      π - angle (n i) (n j) := by
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
    Submodule.span ℝ {(p a : EuclideanSpace ℝ (Fin 4)), ↑(p b)} with hW
  have hli : LinearIndependent ℝ ![(p a : EuclideanSpace ℝ (Fin 4)), p b] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ⟨?_, ?_⟩
    · have := congrArg (fun v => ⟪n a, v⟫) hst
      simpa [inner_add_right, real_inner_smul_right, hn a b hab, (hp a).ne] using this
    · have := congrArg (fun v => ⟪n b, v⟫) hst
      simpa [inner_add_right, real_inner_smul_right, hn b a hab.symm, (hp b).ne] using this
  have hfin : Module.finrank ℝ Wᗮ = 2 := by
    have h2 := finrank_span_eq_card hli
    rw [Matrix.range_cons_cons_empty, Fintype.card_fin, ← hW] at h2
    have := W.finrank_add_finrank_orthogonal
    rw [h2, finrank_euclideanSpace_fin] at this
    omega
  have hmem : ∀ k, k ≠ a → k ≠ b → n k ∈ Wᗮ := fun k ha hb => by
    rw [hW, Submodule.mem_orthogonal']
    intro u hu
    obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hu
    simp [inner_add_right, real_inner_smul_right, hn k a ha, hn k b hb]
  have hin : ∀ k (hk : n k ∈ Wᗮ) x,
      ⟪(⟨n k, hk⟩ : Wᗮ), Wᗮ.orthogonalProjectionOnto x⟫ = ⟪n k, x⟫ := fun k hk x =>
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨n k, hk⟩ x
  have := angle_eq_pi_sub_angle_of_finrank_eq_two hfin
    (c := Wᗮ.orthogonalProjectionOnto (p i : EuclideanSpace ℝ (Fin 4)))
    (d := Wᗮ.orthogonalProjectionOnto (p j : EuclideanSpace ℝ (Fin 4)))
    (n := ⟨n j, hmem j hja hjb⟩) (m := ⟨n i, hmem i hia hib⟩)
    ((real_inner_comm _ _).trans ((hin _ _ _).trans (hn j i hij.symm)))
    ((hin _ _ _).trans_lt (hp j))
    ((real_inner_comm _ _).trans ((hin _ _ _).trans (hn i j hij)))
    ((hin _ _ _).trans_lt (hp i))
  rw [angle_comm (n i), eq_sub_iff_add_eq', ← eq_sub_iff_add_eq]
  exact this

/-- **The exterior dihedral angle** at an edge of a spherical tetrahedron is the angle between outer
normals of the two faces that meet there, which are opposite to the two ends of the opposite
edge. -/
theorem sphericalExteriorAngle_eq_angle {n : Fin 4 → EuclideanSpace ℝ (Fin 4)}
    (hn : ∀ i j, i ≠ j → ⟪n i, (p j : EuclideanSpace ℝ (Fin 4))⟫ = 0)
    (hp : ∀ i, ⟪n i, (p i : EuclideanSpace ℝ (Fin 4))⟫ < 0) (e : Fin 6) :
    sphericalExteriorAngle p e = angle (n (edgeEnds (e + 3)).1) (n (edgeEnds (e + 3)).2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ : (edgeEnds e).1 ≠ (edgeEnds e).2 ∧
      (edgeEnds (e + 3)).1 ≠ (edgeEnds e).1 ∧ (edgeEnds (e + 3)).1 ≠ (edgeEnds e).2 ∧
      (edgeEnds (e + 3)).2 ≠ (edgeEnds e).1 ∧ (edgeEnds (e + 3)).2 ≠ (edgeEnds e).2 ∧
      (edgeEnds (e + 3)).1 ≠ (edgeEnds (e + 3)).2 := by
    decide +revert
  rw [sphericalExteriorAngle, dihedralAngle_eq_pi_sub_angle hn hp h1 h2 h3 h4 h5 h6,
    sub_sub_cancel]

end Tetrahedron
