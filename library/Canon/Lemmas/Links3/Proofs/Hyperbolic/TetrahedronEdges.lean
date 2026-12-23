import Canon.Lemmas.SharedLemmasB.UpperHalfSpaceIsometries
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Normals
import Canon.Published3.Hyperbolic.DihedralGram
import Canon.Published3.Hyperbolic.EdgeLength

/-!
# The Gram matrix and the edge lengths of a truncated tetrahedron

The proofs have the same Gram matrix of six dihedral angles as the official version.  They compute
the length of an edge of a truncated tetrahedron from cofactors of this matrix, while the official
length is the greatest distance of two points of the edge.  Both agree: the edge is the part of a
geodesic between two planes perpendicular to it, the polar planes of two vertices, and the
hyperbolic cosine of its length is the normalised pairing of these vertices.

## Main results

* `Published3.Links.TetrahedronEdges.gramMatrix_eq`
* `Published3.Links.TetrahedronEdges.edgeLength_eq`
-/

noncomputable section

open Real UpperHalfSpace UpperHalfSpace.TruncatedTetrahedron

namespace Published3.Links.TetrahedronEdges

/-- **The Gram matrices** of six dihedral angles are equal. -/
theorem gramMatrix_eq (α : Fin 6 → ℝ) : gramMatrix α = dihedralGram α := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The hyperbolic cosine of the distance is the pairing of the vectors. -/
theorem cosh_hyperbolicDist (p q : UpperHalfSpace) :
    cosh (hyperbolicDist p q) = minkowskiPairing (toMinkowski p) (toMinkowski q) := by
  rw [← SharedLemmasB.HalfSpaceIsometries.dist_toCoord, cosh_dist_toCoord]

section Curve

variable {v w : Fin 4 → ℝ} {r s L : ℝ} (hv : minkowskiPairing v v = -r ^ 2)
  (hw : minkowskiPairing w w = -s ^ 2) (hvw : minkowskiPairing v w = r * s * cosh L)
include hv hw hvw

/-- The pairing of two combinations of the vectors `v` and `w`. -/
theorem pairing_combination (a b c d : ℝ) :
    minkowskiPairing (a • v + b • w) (c • v + d • w) =
      r * s * cosh L * (a * d + b * c) - r ^ 2 * a * c - s ^ 2 * b * d := by
  rw [minkowskiPairing_add_left, minkowskiPairing_add_right, minkowskiPairing_add_right]
  simp only [minkowskiPairing_smul_left, minkowskiPairing_smul_right, minkowskiPairing_comm w v, hv,
    hw, hvw]
  ring

/-- The points of the geodesic in the plane of `v` and `w`, by the distance from its
perpendicular plane at `v`. -/
theorem pairing_curve (hr : r ≠ 0) (hs : s ≠ 0) (hL : sinh L ≠ 0) (t u : ℝ) :
    minkowskiPairing ((cosh (L - t) / (r * sinh L)) • v + (cosh t / (s * sinh L)) • w)
      ((cosh (L - u) / (r * sinh L)) • v + (cosh u / (s * sinh L)) • w) = cosh (t - u) := by
  rw [pairing_combination hv hw hvw, cosh_sub, cosh_sub, cosh_sub]
  field_simp
  linear_combination (cosh t * cosh u) * cosh_sq L

/-- The pairings of the points of the geodesic with `v` and `w`. -/
theorem pairing_curve_ends (hr : r ≠ 0) (hs : s ≠ 0) (hL : sinh L ≠ 0) (t : ℝ) :
    minkowskiPairing ((cosh (L - t) / (r * sinh L)) • v + (cosh t / (s * sinh L)) • w) v =
        r * sinh t ∧
      minkowskiPairing ((cosh (L - t) / (r * sinh L)) • v + (cosh t / (s * sinh L)) • w) w =
        s * sinh (L - t) := by
  simp only [minkowskiPairing_add_left, minkowskiPairing_smul_left, minkowskiPairing_comm w v, hv,
    hw, hvw, cosh_sub, sinh_sub]
  constructor
  · field_simp
    ring
  · field_simp
    linear_combination cosh t * cosh_sq L

/-- A point of the geodesic between the two perpendicular planes is at a distance `t` between `0`
and `L` from the first of them. -/
theorem exists_eq_curve (hr : 0 < r) (hs : 0 < s) (hL : 0 < L) {a b : ℝ} (hb : 0 ≤ b)
    (h : minkowskiPairing (a • v + b • w) (a • v + b • w) = 1)
    (h₁ : 0 ≤ minkowskiPairing (a • v + b • w) v) (h₂ : 0 ≤ minkowskiPairing (a • v + b • w) w) :
    ∃ t, 0 ≤ t ∧ t ≤ L ∧ a = cosh (L - t) / (r * sinh L) ∧ b = cosh t / (s * sinh L) := by
  have hL' : 0 < sinh L := sinh_pos_iff.2 hL
  have e₁ := pairing_combination hv hw hvw a b 1 0
  have e₂ := pairing_combination hv hw hvw a b 0 1
  rw [one_smul, zero_smul, add_zero] at e₁
  rw [one_smul, zero_smul, zero_add] at e₂
  rw [pairing_combination hv hw hvw] at h
  rw [e₁, show r * s * cosh L * (a * 0 + b * 1) - r ^ 2 * a * 1 - s ^ 2 * b * 0 =
    r * (s * b * cosh L - r * a) by ring, mul_nonneg_iff_of_pos_left hr] at h₁
  rw [e₂, show r * s * cosh L * (a * 1 + b * 0) - r ^ 2 * a * 0 - s ^ 2 * b * 1 =
    s * (r * a * cosh L - s * b) by ring, mul_nonneg_iff_of_pos_left hs] at h₂
  have ht := sinh_arsinh (s * b * cosh L - r * a)
  set t := arsinh (s * b * cosh L - r * a)
  have hc : cosh t = s * b * sinh L := by
    refine (pow_left_inj₀ (cosh_pos t).le (by positivity) two_ne_zero).1 ?_
    rw [cosh_sq, ht]
    linear_combination -h + (s * b) ^ 2 * cosh_sq L
  refine ⟨t, sinh_nonneg_iff.1 (ht ▸ h₁), sub_nonneg.1 (sinh_nonneg_iff.1 ?_), ?_, ?_⟩
  · rw [sinh_sub, ht, hc]
    linear_combination h₂ + (s * b) * cosh_sq L
  · rw [cosh_sub, ht, hc, eq_div_iff (by positivity)]
    ring
  · rw [hc, eq_div_iff (by positivity)]
    ring

end Curve

variable (T : UpperHalfSpace.TruncatedTetrahedron)

/-- A point of an edge is a combination of the two vertices on its line. -/
theorem exists_combination (e : Equiv.Perm (Fin 4)) {p : UpperHalfSpace}
    (hp : p ∈ T.edge (e 0) (e 1)) : ∃ a b : ℝ, 0 ≤ b ∧
      toMinkowski p = a • T.dualVertex (e 2) + b • T.dualVertex (e 3) ∧
        0 ≤ minkowskiPairing (toMinkowski p) (T.dualVertex (e 2)) ∧
          0 ≤ minkowskiPairing (toMinkowski p) (T.dualVertex (e 3)) := by
  obtain ⟨⟨hp, h₀⟩, -, h₁⟩ := hp
  rw [T.toSet_eq, Set.mem_ofPred_eq] at hp
  refine ⟨minkowskiPairing (toMinkowski p) (T.unitNormal (e 2)), _, (hp (e 3)).1, ?_, (hp _).2,
    (hp _).2⟩
  conv_lhs => rw [← T.sum_pairing_smul_dualVertex (toMinkowski p)]
  rw [← Equiv.sum_comp e, Fin.sum_univ_four]
  simp [unitNormal, minkowskiPairing_smul_right, h₀, h₁]

/-- A positive combination of two vertices that is on the right sides of their polar planes is the
vector of a point of the edge. -/
theorem exists_mem_edge (e : Equiv.Perm (Fin 4)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {X : Fin 4 → ℝ} (hX : X = a • T.dualVertex (e 2) + b • T.dualVertex (e 3))
    (h : minkowskiPairing X X = 1) (h₂ : 0 ≤ minkowskiPairing X (T.dualVertex (e 2)))
    (h₃ : 0 ≤ minkowskiPairing X (T.dualVertex (e 3))) :
    ∃ p ∈ T.edge (e 0) (e 1), toMinkowski p = X := by
  obtain ⟨p, rfl⟩ := exists_toMinkowski_eq h
    ((minkowskiPairing_pos_iff T.axis_self_pos (h ▸ one_pos) T.axis_zero_pos).1 (by
      rw [hX, minkowskiPairing_add_right, minkowskiPairing_smul_right, minkowskiPairing_smul_right]
      have := T.axis_dualVertex_pos (e 2)
      have := T.axis_dualVertex_pos (e 3)
      positivity))
  have hp : p ∈ T.toSet := by
    rw [T.toSet_eq, Set.mem_ofPred_eq]
    refine fun i => ⟨?_, ?_⟩
    · rw [hX, minkowskiPairing_add_left, minkowskiPairing_smul_left, minkowskiPairing_smul_left,
        T.minkowskiPairing_dualVertex_unitNormal, T.minkowskiPairing_dualVertex_unitNormal]
      positivity
    · rcases eq_or_ne (e 2) i with rfl | i₂
      · exact h₂
      rcases eq_or_ne (e 3) i with rfl | i₃
      · exact h₃
      have := (T.dualVertex_pairing_bounds i₂).1
      have := (T.dualVertex_pairing_bounds i₃).1
      rw [hX, minkowskiPairing_add_left, minkowskiPairing_smul_left, minkowskiPairing_smul_left]
      positivity
  have hn (i : Fin 4) (i₂ : i ≠ 2) (i₃ : i ≠ 3) :
      minkowskiPairing (toMinkowski p) (T.normal (e i)) = 0 := by
    rw [hX, dualVertex, dualVertex]
    simp only [minkowskiPairing_add_left, minkowskiPairing_smul_left,
      T.vertex_orthogonal _ _ (e.injective.ne i₂), T.vertex_orthogonal _ _ (e.injective.ne i₃),
      mul_zero, add_zero]
  exact ⟨p, ⟨⟨hp, hn 0 (by decide) (by decide)⟩, hp, hn 1 (by decide) (by decide)⟩, rfl⟩

/-- The length of an edge whose two vertices have the normalised pairing `cosh L` is `L`. -/
theorem edgeLength_eq_of_pairing (e : Equiv.Perm (Fin 4)) {r s L : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hL : 0 ≤ L) (hv : minkowskiPairing (T.dualVertex (e 2)) (T.dualVertex (e 2)) = -r ^ 2)
    (hw : minkowskiPairing (T.dualVertex (e 3)) (T.dualVertex (e 3)) = -s ^ 2)
    (hvw : minkowskiPairing (T.dualVertex (e 2)) (T.dualVertex (e 3)) = r * s * cosh L) :
    TruncatedTetrahedron.edgeLength T (e 0) (e 1) = L := by
  obtain rfl | hL := hL.eq_or_lt
  · have he : T.edge (e 0) (e 1) = ∅ := Set.eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨a, b, -, h, -⟩ := exists_combination T e hp
      have h' := toMinkowski_self p
      rw [h, pairing_combination hv hw hvw, cosh_zero] at h'
      nlinarith [sq_nonneg (r * a - s * b)]
    rw [TruncatedTetrahedron.edgeLength, he]
    simp
  have hL' : 0 < sinh L := sinh_pos_iff.2 hL
  have hex (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ L) : ∃ p ∈ T.edge (e 0) (e 1), toMinkowski p =
      (cosh (L - t) / (r * sinh L)) • T.dualVertex (e 2) +
        (cosh t / (s * sinh L)) • T.dualVertex (e 3) := by
    refine exists_mem_edge T e (by positivity) (by positivity) rfl ?_ ?_ ?_
    · rw [pairing_curve hv hw hvw hr.ne' hs.ne' hL'.ne', sub_self, cosh_zero]
    · rw [(pairing_curve_ends hv hw hvw hr.ne' hs.ne' hL'.ne' t).1]
      exact mul_nonneg hr.le (sinh_nonneg_iff.2 h₀)
    · rw [(pairing_curve_ends hv hw hvw hr.ne' hs.ne' hL'.ne' t).2]
      exact mul_nonneg hs.le (sinh_nonneg_iff.2 (sub_nonneg.2 h₁))
  have hd (p q : UpperHalfSpace) : 0 ≤ hyperbolicDist p q :=
    SharedLemmasB.HalfSpaceIsometries.dist_toCoord p q ▸ dist_nonneg
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hex 0 le_rfl hL.le
    obtain ⟨q, hq, hq'⟩ := hex L hL.le le_rfl
    refine ⟨p, hp, q, hq, cosh_injOn (hd p q) hL.le ?_⟩
    rw [cosh_hyperbolicDist, hp', hq', pairing_curve hv hw hvw hr.ne' hs.ne' hL'.ne', zero_sub,
      cosh_neg]
  · rintro _ ⟨p, hp, q, hq, rfl⟩
    obtain ⟨a, b, hb, hp, h₁, h₂⟩ := exists_combination T e hp
    obtain ⟨c, d, hd', hq, h₃, h₄⟩ := exists_combination T e hq
    obtain ⟨t, ht₀, ht, rfl, rfl⟩ := exists_eq_curve hv hw hvw hr hs hL hb
      (hp ▸ toMinkowski_self p) (hp ▸ h₁) (hp ▸ h₂)
    obtain ⟨u, hu₀, hu, rfl, rfl⟩ := exists_eq_curve hv hw hvw hr hs hL hd'
      (hq ▸ toMinkowski_self q) (hq ▸ h₃) (hq ▸ h₄)
    have h : cosh (hyperbolicDist p q) = cosh (t - u) := by
      rw [cosh_hyperbolicDist, hp, hq, pairing_curve hv hw hvw hr.ne' hs.ne' hL'.ne']
    exact (le_abs_self _).trans
      ((cosh_le_cosh.1 h.le).trans (abs_le.2 ⟨by linarith, by linarith⟩))

/-- **The length of an edge**: the greatest distance of two points of the edge in which the faces
`i` and `j` meet is the length that the proofs compute from the dihedral angles. -/
theorem edgeLength_eq {i j : Fin 4} (hij : i ≠ j) :
    TruncatedTetrahedron.edgeLength T i j =
      UpperHalfSpace.TruncatedTetrahedron.edgeLength T.angles (edgeIndex i j) := by
  have h : i ≠ (edgeEnds (edgeIndex i j)).1 ∧ j ≠ (edgeEnds (edgeIndex i j)).1 ∧
      ∀ l, i ≠ l → j ≠ l → (edgeEnds (edgeIndex i j)).1 ≠ l →
        l = (edgeEnds (edgeIndex i j)).2 := by
    revert i j
    decide
  obtain ⟨e, rfl, rfl, h₂⟩ := exists_perm_apply_zero_one_two hij h.1 h.2.1
  have h₃ := h.2.2 (e 3) (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (h₂ ▸ e.injective.ne (by decide))
  have hdet : 0 < -(gramMatrix T.angles).det := by
    rw [gramMatrix_angles]
    exact neg_pos.2 T.det_normalGram_neg
  have hadj (t u : Fin 4) : (gramMatrix T.angles).adjugate t u =
      -(gramMatrix T.angles).det * minkowskiPairing (T.dualVertex t) (T.dualVertex u) := by
    rw [T.minkowskiPairing_dualVertex, mul_div_cancel₀ _ hdet.ne']
  rw [UpperHalfSpace.TruncatedTetrahedron.edgeLength, ← h₂, ← h₃, hadj, hadj, hadj,
    mul_mul_mul_comm, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hdet.le,
    mul_div_mul_left _ _ hdet.ne']
  have hA := T.minkowskiPairing_dualVertex_self_neg (e 2)
  have hB := T.minkowskiPairing_dualVertex_self_neg (e 3)
  have hAB := Real.sqrt_pos.2 (mul_pos_of_neg_of_neg hA hB)
  obtain ⟨hC, hCAB⟩ := T.dualVertex_pairing_bounds (e.injective.ne (by decide : (2 : Fin 4) ≠ 3))
  have h1 := (one_le_div hAB).2 (Real.sqrt_le_iff.2 ⟨hC.le, hCAB⟩)
  refine edgeLength_eq_of_pairing T e (Real.sqrt_pos.2 (neg_pos.2 hA))
    (Real.sqrt_pos.2 (neg_pos.2 hB)) (arcosh_nonneg h1) ?_ ?_ ?_
  · rw [Real.sq_sqrt (neg_pos.2 hA).le, neg_neg]
  · rw [Real.sq_sqrt (neg_pos.2 hB).le, neg_neg]
  · rw [cosh_arcosh h1, ← Real.sqrt_mul (neg_pos.2 hA).le, neg_mul_neg, mul_div_cancel₀ _ hAB.ne']

end Published3.Links.TetrahedronEdges

end
