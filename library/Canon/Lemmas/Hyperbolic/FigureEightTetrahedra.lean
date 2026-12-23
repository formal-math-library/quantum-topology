/-
Lemmas on the regular ideal tetrahedron in Klein coordinates and on the gluing of two copies of it
along their faces.
-/
import Canon.Hyperbolic.FigureEightStructure
import Canon.Lemmas.Hyperbolic.Borromean.KleinCoord
import Canon.Lemmas.Hyperbolic.GlideReflection

/-!
# The regular ideal tetrahedron and the gluing of the figure-eight knot complement

The four vertices of `Hyperbolic.IsFigureEightStructure.vertex` are unit vectors with the scalar
products `-1/3`.  A point `k` of `ℝ³` has the weights `(1 + 3 ⟨vertex i, k⟩) / 4` with respect to
them, and the tetrahedron is the set of the points with weights that are not negative.  The
pairing of the face opposite the vertex `c` is the restriction of a linear isometry of `ℝ³` that
permutes the coordinates and changes signs, hence of an isometry of hyperbolic 3-space.

## Main results

* `Hyperbolic.IsFigureEightStructure.mem_tetrahedron_iff`: the tetrahedron in terms of weights.
* `Hyperbolic.IsFigureEightStructure.gluing_iff`: the gluing in terms of weights.
* `Hyperbolic.IsFigureEightStructure.faceIsometry`: the isometries of hyperbolic 3-space that
  extend the four face pairings, and `gluing_iff_faceIsometry`.
* `Hyperbolic.IsFigureEightStructure.eqvGen_gluing_eq_of_pos`: a point in the interior of the
  tetrahedron is glued to no other point.
-/

noncomputable section

namespace Hyperbolic.IsFigureEightStructure

open Complex ComplexConjugate Borromean
open IsBorromeanStructure (kleinCoord)

/-! ### The vertices -/

/-- The square of `√3`. -/
theorem sqrt_three_mul_self : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- The number `√3` is positive. -/
theorem sqrt_three_pos : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)

/-- The scalar product of two vertices: `1` for a vertex with itself, `-1/3` for two different
vertices. -/
theorem sum_vertex_mul_vertex (i i' : Fin 4) :
    ∑ j, vertex i j * vertex i' j = if i = i' then 1 else -1 / 3 := by
  have h := sqrt_three_mul_self
  have h0 := sqrt_three_pos.ne'
  fin_cases i <;> fin_cases i' <;> simp [vertex, Fin.sum_univ_three] <;> field_simp <;>
    nlinarith

/-- The four vertices add up to `0`. -/
theorem sum_vertex (j : Fin 3) : ∑ i, vertex i j = 0 := by
  fin_cases j <;> simp [vertex, Fin.sum_univ_four] <;> ring

/-- The second moments of the vertices: the sum of the products of two coordinates over the four
vertices is `4/3` for a coordinate with itself and `0` for two different coordinates. -/
theorem sum_vertex_mul (j j' : Fin 3) :
    ∑ i, vertex i j * vertex i j' = if j = j' then 4 / 3 else 0 := by
  have h := sqrt_three_mul_self
  have h0 := sqrt_three_pos.ne'
  fin_cases j <;> fin_cases j' <;> simp [vertex, Fin.sum_univ_four] <;> field_simp <;>
    nlinarith

/-! ### Weights -/

/-- The weight at the vertex `i` of a point `k` of `ℝ³` with respect to the four vertices: its
barycentric coordinate `(1 + 3 ⟨vertex i, k⟩) / 4`. -/
def weight (k : Fin 3 → ℝ) (i : Fin 4) : ℝ :=
  (1 + 3 * ∑ j, vertex i j * k j) / 4

/-- The weights of a point add up to `1`. -/
theorem sum_weight (k : Fin 3 → ℝ) : ∑ i, weight k i = 1 := by
  have h0 := sum_vertex 0
  have h1 := sum_vertex 1
  have h2 := sum_vertex 2
  simp only [Fin.sum_univ_four] at h0 h1 h2
  simp only [weight, Fin.sum_univ_four, Fin.sum_univ_three]
  linear_combination (3 / 4 * k 0) * h0 + (3 / 4 * k 1) * h1 + (3 / 4 * k 2) * h2

/-- A point is the combination of the vertices with its weights. -/
theorem sum_weight_smul_vertex (k : Fin 3 → ℝ) : ∑ i, weight k i • vertex i = k := by
  funext j'
  have e : ∀ j, ∑ i, vertex i j * vertex i j' = if j = j' then 4 / 3 else 0 :=
    fun j => sum_vertex_mul j j'
  have h0 := e 0
  have h1 := e 1
  have h2 := e 2
  have hs := sum_vertex j'
  simp only [Fin.sum_univ_four] at h0 h1 h2 hs
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, weight, Fin.sum_univ_four,
    Fin.sum_univ_three]
  fin_cases j' <;> simp at h0 h1 h2 hs ⊢ <;>
    linear_combination (3 / 4 * k 0) * h0 + (3 / 4 * k 1) * h1 + (3 / 4 * k 2) * h2 + (1 / 4) * hs

/-- The weights of a combination of the vertices with coefficients of sum `1` are the
coefficients. -/
theorem weight_sum_smul_vertex {w : Fin 4 → ℝ} (hw : ∑ i, w i = 1) :
    weight (∑ i, w i • vertex i) = w := by
  funext i'
  have e : ∀ i, ∑ j, vertex i' j * vertex i j = if i' = i then 1 else -1 / 3 :=
    fun i => sum_vertex_mul_vertex i' i
  have h0 := e 0
  have h1 := e 1
  have h2 := e 2
  have h3 := e 3
  simp only [Fin.sum_univ_three] at h0 h1 h2 h3
  simp only [Fin.sum_univ_four] at hw
  simp only [weight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four,
    Fin.sum_univ_three]
  fin_cases i' <;> simp at h0 h1 h2 h3 ⊢ <;>
    linear_combination (3 / 4 * w 0) * h0 + (3 / 4 * w 1) * h1 + (3 / 4 * w 2) * h2 +
      (3 / 4 * w 3) * h3 + (-1 / 4) * hw

/-- The weights of a vertex: `1` at itself and `0` at the other vertices. -/
theorem weight_vertex (i i' : Fin 4) : weight (vertex i) i' = if i' = i then 1 else 0 := by
  rw [weight, sum_vertex_mul_vertex]
  split_ifs <;> norm_num

/-- The Euclidean tetrahedron with the four vertices is the set of the points with weights that
are not negative. -/
theorem mem_convexHull_range_vertex_iff (k : Fin 3 → ℝ) :
    k ∈ convexHull ℝ (Set.range vertex) ↔ ∀ i, 0 ≤ weight k i := by
  constructor
  · intro hk
    have hconv : Convex ℝ {k : Fin 3 → ℝ | ∀ i, 0 ≤ weight k i} := by
      intro x hx y hy a b ha hb hab i
      have : weight (a • x + b • y) i = a * weight x i + b * weight y i := by
        simp only [weight, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
        linear_combination (-1 / 4 : ℝ) * hab
      rw [this]
      exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
    refine convexHull_min ?_ hconv hk
    rintro _ ⟨i, rfl⟩ i'
    rw [weight_vertex]
    split_ifs <;> norm_num
  · intro h
    rw [← sum_weight_smul_vertex k]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => h i) (sum_weight k)
      (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))

/-- A point lies in the regular ideal tetrahedron exactly when the weights of its Klein
coordinates are not negative. -/
theorem mem_tetrahedron_iff (p : UpperHalfSpace) :
    p ∈ tetrahedron ↔ ∀ i, 0 ≤ weight (kleinCoord p) i :=
  mem_convexHull_range_vertex_iff _

/-- The square of the norm of a combination of the vertices with coefficients of sum `1`. -/
theorem sum_sq_sum_smul_vertex {w : Fin 4 → ℝ} (hw : ∑ i, w i = 1) :
    ∑ j, (∑ i, w i • vertex i) j ^ 2 = (4 * ∑ i, w i ^ 2 - 1) / 3 := by
  have e : ∀ i i', ∑ j, vertex i j * vertex i' j = if i = i' then 1 else -1 / 3 :=
    sum_vertex_mul_vertex
  have h00 := e 0 0
  have h01 := e 0 1
  have h02 := e 0 2
  have h03 := e 0 3
  have h11 := e 1 1
  have h12 := e 1 2
  have h13 := e 1 3
  have h22 := e 2 2
  have h23 := e 2 3
  have h33 := e 3 3
  simp only [Fin.sum_univ_three] at h00 h01 h02 h03 h11 h12 h13 h22 h23 h33
  simp only [Fin.sum_univ_four] at hw
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four,
    Fin.sum_univ_three]
  simp at h00 h01 h02 h03 h11 h12 h13 h22 h23 h33
  linear_combination (w 0 ^ 2) * h00 + (2 * w 0 * w 1) * h01 + (2 * w 0 * w 2) * h02 +
    (2 * w 0 * w 3) * h03 + (w 1 ^ 2) * h11 + (2 * w 1 * w 2) * h12 + (2 * w 1 * w 3) * h13 +
    (w 2 ^ 2) * h22 + (2 * w 2 * w 3) * h23 + (w 3 ^ 2) * h33 +
    (-(1 / 3) * (w 0 + w 1 + w 2 + w 3 + 1)) * hw

/-- A combination of the vertices with coefficients that are not negative, add up to `1` and
are less than `1` is the vector of Klein coordinates of a point of the tetrahedron. -/
theorem exists_mem_tetrahedron_kleinCoord_eq {w : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (hlt : ∀ i, w i < 1) :
    ∃ p ∈ tetrahedron, kleinCoord p = ∑ i, w i • vertex i := by
  have hsq : ∑ i, w i ^ 2 < 1 := by
    rw [← h1]
    have hex : ∃ i, 0 < w i := by
      by_contra hne
      push Not at hne
      have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hne i) (h0 i)
      rw [this] at h1
      exact zero_ne_one h1
    obtain ⟨i, hi⟩ := hex
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · nlinarith [h0 i, hlt i]
    · nlinarith [hlt i]
  have hk : ∑ j, (∑ i, w i • vertex i) j ^ 2 < 1 := by
    rw [sum_sq_sum_smul_vertex h1]
    linarith
  obtain ⟨p, hp⟩ := exists_kleinCoord_eq hk
  refine ⟨p, ?_, hp⟩
  rw [mem_tetrahedron_iff, hp, weight_sum_smul_vertex h1]
  exact h0

/-- No point of hyperbolic 3-space has the Klein coordinates of a vertex. -/
theorem kleinCoord_ne_vertex (p : UpperHalfSpace) (i : Fin 4) : kleinCoord p ≠ vertex i := by
  intro h
  have h1 := sum_sq_kleinCoord_lt_one p
  have h2 := sum_vertex_mul_vertex i i
  rw [h] at h1
  simp only [if_true] at h2
  have : ∑ j, vertex i j ^ 2 = 1 := by
    rw [← h2]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

/-! ### The gluing in terms of weights -/

/-- The weights of a combination of the vertices permuted by a face pairing. -/
theorem weight_sum_smul_vertex_pairing {w : Fin 4 → ℝ} (hw : ∑ i, w i = 1) (c i : Fin 4) :
    weight (∑ i, w i • vertex (pairing c i)) (pairing c i) = w i := by
  have e : ∑ i, w i • vertex (pairing c i) = ∑ i, w ((pairing c).symm i) • vertex i := by
    rw [← Equiv.sum_comp (pairing c) fun i => w ((pairing c).symm i) • vertex i]
    simp
  have hw' : ∑ i, w ((pairing c).symm i) = 1 := by
    rw [Equiv.sum_comp (pairing c).symm w, hw]
  rw [e, weight_sum_smul_vertex hw']
  simp

/-- **The gluing in terms of weights**: a point `a` of the first tetrahedron is glued to a point
`b` of the second exactly when, for a vertex `c`, the weight of `a` at `c` is `0` and the weight
of `b` at each vertex `pairing c i` is the weight of `a` at `i`. -/
theorem gluing_iff (a b : ↥tetrahedron × Fin 2) :
    Gluing a b ↔ a.2 = 0 ∧ b.2 = 1 ∧ ∃ c, weight (kleinCoord a.1) c = 0 ∧
      ∀ i, weight (kleinCoord b.1) (pairing c i) = weight (kleinCoord a.1) i := by
  constructor
  · rintro ⟨h0, h1, c, w, -, hw1, hwc, ha, hb⟩
    refine ⟨h0, h1, c, ?_, fun i => ?_⟩
    · rw [ha, weight_sum_smul_vertex hw1, hwc]
    · rw [ha, hb, weight_sum_smul_vertex hw1, weight_sum_smul_vertex_pairing hw1]
  · rintro ⟨h0, h1, c, hc, h⟩
    refine ⟨h0, h1, c, weight (kleinCoord a.1), (mem_tetrahedron_iff _).1 a.1.2, sum_weight _,
      hc, (sum_weight_smul_vertex _).symm, ?_⟩
    rw [← sum_weight_smul_vertex (kleinCoord b.1),
      ← Equiv.sum_comp (pairing c) fun i => weight (kleinCoord b.1) i • vertex i]
    exact Finset.sum_congr rfl fun i _ => by rw [h i]

/-- A point of the first tetrahedron that is glued to a point lies on a face. -/
theorem Gluing.exists_weight_left_eq_zero {a b : ↥tetrahedron × Fin 2} (h : Gluing a b) :
    ∃ c, weight (kleinCoord a.1) c = 0 := by
  obtain ⟨-, -, c, hc, -⟩ := (gluing_iff a b).1 h
  exact ⟨c, hc⟩

/-- A point of the second tetrahedron to which a point is glued lies on a face. -/
theorem Gluing.exists_weight_right_eq_zero {a b : ↥tetrahedron × Fin 2} (h : Gluing a b) :
    ∃ c, weight (kleinCoord b.1) c = 0 := by
  obtain ⟨-, -, c, hc, hb⟩ := (gluing_iff a b).1 h
  exact ⟨pairing c c, by rw [hb c, hc]⟩

/-- **A point in the interior of the tetrahedron is glued to no other point**: if the weights of
`a` or those of `b` are all positive and the equivalence relation generated by the gluing
identifies `a` and `b`, then `a = b`. -/
theorem eqvGen_gluing_eq_of_pos {a b : ↥tetrahedron × Fin 2}
    (h : Relation.EqvGen Gluing a b)
    (hab : (∀ i, 0 < weight (kleinCoord a.1) i) ∨ ∀ i, 0 < weight (kleinCoord b.1) i) :
    a = b := by
  induction h with
  | rel x y hxy =>
    exfalso
    rcases hab with hx | hy
    · obtain ⟨c, hc⟩ := hxy.exists_weight_left_eq_zero
      exact (hx c).ne' hc
    · obtain ⟨c, hc⟩ := hxy.exists_weight_right_eq_zero
      exact (hy c).ne' hc
  | refl x => rfl
  | symm x y _ ih => exact (ih hab.symm).symm
  | trans x y z _ _ ih1 ih2 =>
    rcases hab with hx | hz
    · have hxy := ih1 (Or.inl hx)
      subst hxy
      exact ih2 (Or.inl hx)
    · have hyz := ih2 (Or.inr hz)
      subst hyz
      exact ih1 (Or.inr hz)

/-! ### The face pairings as isometries of hyperbolic space -/

/-- The reflection of the plane `ℂ` in the line `Re z = Im z`. -/
def diagReflPlane : ℂ ≃ᵢ ℂ where
  toFun z := I * conj z
  invFun z := I * conj z
  left_inv z := by
    apply Complex.ext <;> simp
  right_inv z := by
    apply Complex.ext <;> simp
  isometry_toFun := Isometry.of_dist_eq fun z w => by
    rw [Complex.dist_eq, Complex.dist_eq, ← mul_sub, ← map_sub, norm_mul, norm_I, one_mul,
      norm_conj]

/-- The reflection of hyperbolic 3-space in the vertical plane over the line `Re z = Im z`. -/
def diagRefl : UpperHalfSpace ≃ᵢ UpperHalfSpace := planar diagReflPlane

/-- The reflection in the vertical plane over the line `Re z = Im z` exchanges the first two
Klein coordinates. -/
theorem kleinCoord_diagRefl (p : UpperHalfSpace) :
    kleinCoord (diagRefl p) = ![kleinCoord p 1, kleinCoord p 0, kleinCoord p 2] := by
  have hz : (diagRefl p).z = I * conj p.z := rfl
  have ht : (diagRefl p).t = p.t := rfl
  have hn : normSq (diagRefl p).z = normSq p.z := by
    rw [hz, normSq_mul, normSq_I, one_mul, normSq_conj]
  funext j
  fin_cases j
  · change kleinCoord (diagRefl p) 0 = kleinCoord p 1
    rw [kleinCoord_zero, kleinCoord_one, hn, ht, hz]
    simp
  · change kleinCoord (diagRefl p) 1 = kleinCoord p 0
    rw [kleinCoord_one, kleinCoord_zero, hn, ht, hz]
    simp
  · change kleinCoord (diagRefl p) 2 = kleinCoord p 2
    rw [kleinCoord_two, kleinCoord_two, hn, ht]

/-- The isometries of hyperbolic 3-space that extend the four face pairings: in Klein coordinates
they are the linear isometries `(k₀, k₁, k₂) ↦ (k₁, k₀, k₂)`, `(-k₂, k₁, -k₀)`, `(k₂, -k₁, -k₀)`
and `(k₁, -k₀, -k₂)` of `ℝ³`. -/
def faceIsometry : Fin 4 → UpperHalfSpace ≃ᵢ UpperHalfSpace :=
  ![diagRefl, refl 0 * refl 4 * diagRefl * turn, refl 2 * refl 4 * diagRefl * turn,
    refl 2 * refl 4 * diagRefl]

/-- The Klein coordinates of the image of a point under the isometry of a face pairing. -/
theorem kleinCoord_faceIsometry (c : Fin 4) (p : UpperHalfSpace) :
    kleinCoord (faceIsometry c p) =
      ![![kleinCoord p 1, kleinCoord p 0, kleinCoord p 2],
        ![-kleinCoord p 2, kleinCoord p 1, -kleinCoord p 0],
        ![kleinCoord p 2, -kleinCoord p 1, -kleinCoord p 0],
        ![kleinCoord p 1, -kleinCoord p 0, -kleinCoord p 2]] c := by
  fin_cases c
  · exact kleinCoord_diagRefl p
  · change kleinCoord (refl 0 (refl 4 (diagRefl (turn p)))) = _
    rw [kleinCoord_refl_zero, kleinCoord_refl_four, kleinCoord_diagRefl]
    simp [kleinCoord_turn]
  · change kleinCoord (refl 2 (refl 4 (diagRefl (turn p)))) = _
    rw [kleinCoord_refl_two, kleinCoord_refl_four, kleinCoord_diagRefl]
    simp [kleinCoord_turn]
  · change kleinCoord (refl 2 (refl 4 (diagRefl p))) = _
    rw [kleinCoord_refl_two, kleinCoord_refl_four, kleinCoord_diagRefl]
    simp

/-- The isometry of the face pairing `c` carries the weight at the vertex `i` to the weight at
the vertex `pairing c i`. -/
theorem weight_kleinCoord_faceIsometry (c i : Fin 4) (p : UpperHalfSpace) :
    weight (kleinCoord (faceIsometry c p)) (pairing c i) = weight (kleinCoord p) i := by
  rw [kleinCoord_faceIsometry]
  fin_cases c <;> fin_cases i <;>
    simp [weight, vertex, pairing, Fin.sum_univ_three] <;> ring

/-- The weight at a vertex is not negative exactly when the scalar product with the vertex is at
least `-1/3`. -/
theorem weight_nonneg_iff (k : Fin 3 → ℝ) (i : Fin 4) :
    0 ≤ weight k i ↔ -1 / 3 ≤ ∑ j, vertex i j * k j := by
  rw [weight]
  constructor <;> intro h <;> linarith

/-- The weight at a vertex is positive exactly when the scalar product with the vertex is greater
than `-1/3`. -/
theorem weight_pos_iff (k : Fin 3 → ℝ) (i : Fin 4) :
    0 < weight k i ↔ -1 / 3 < ∑ j, vertex i j * k j := by
  rw [weight]
  constructor <;> intro h <;> linarith

/-- The weight at a vertex is `0` exactly when the scalar product with the vertex is `-1/3`. -/
theorem weight_eq_zero_iff (k : Fin 3 → ℝ) (i : Fin 4) :
    weight k i = 0 ↔ ∑ j, vertex i j * k j = -1 / 3 := by
  rw [weight]
  constructor <;> intro h <;> linarith

/-- The isometry of a face pairing maps the tetrahedron onto itself. -/
theorem faceIsometry_mem_tetrahedron_iff (c : Fin 4) (p : UpperHalfSpace) :
    faceIsometry c p ∈ tetrahedron ↔ p ∈ tetrahedron := by
  rw [mem_tetrahedron_iff, mem_tetrahedron_iff]
  constructor
  · intro h i
    rw [← weight_kleinCoord_faceIsometry c i p]
    exact h _
  · intro h i
    obtain ⟨i', rfl⟩ := (pairing c).surjective i
    rw [weight_kleinCoord_faceIsometry c i' p]
    exact h _

/-- The image of the tetrahedron under the isometry of a face pairing is the tetrahedron. -/
theorem faceIsometry_image_tetrahedron (c : Fin 4) :
    faceIsometry c '' tetrahedron = tetrahedron := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (faceIsometry_mem_tetrahedron_iff c p).2 hp
  · intro hq
    refine ⟨(faceIsometry c).symm q, ?_, (faceIsometry c).apply_symm_apply q⟩
    rw [← faceIsometry_mem_tetrahedron_iff c, (faceIsometry c).apply_symm_apply]
    exact hq

/-- **The gluing by isometries**: a point `a` of the first tetrahedron is glued to a point `b` of
the second exactly when, for a vertex `c`, the point `a` lies on the face opposite `c` and `b` is
its image under the isometry of the face pairing `c`. -/
theorem gluing_iff_faceIsometry (a b : ↥tetrahedron × Fin 2) :
    Gluing a b ↔ a.2 = 0 ∧ b.2 = 1 ∧ ∃ c, weight (kleinCoord a.1) c = 0 ∧
      (b.1 : UpperHalfSpace) = faceIsometry c a.1 := by
  rw [gluing_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun c =>
    and_congr_right fun _ => ?_
  constructor
  · intro h
    apply kleinCoord_injective
    rw [← sum_weight_smul_vertex (kleinCoord (b.1 : UpperHalfSpace)),
      ← sum_weight_smul_vertex (kleinCoord (faceIsometry c a.1))]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨i', rfl⟩ := (pairing c).surjective i
    rw [h i', weight_kleinCoord_faceIsometry]
  · intro h i
    rw [h, weight_kleinCoord_faceIsometry]

/-- The isometry of a face pairing is a Euclidean isometry in Klein coordinates. -/
theorem sum_sq_kleinCoord_faceIsometry_sub (c : Fin 4) (p q : UpperHalfSpace) :
    ∑ j, (kleinCoord (faceIsometry c p) j - kleinCoord (faceIsometry c q) j) ^ 2 =
      ∑ j, (kleinCoord p j - kleinCoord q j) ^ 2 := by
  rw [kleinCoord_faceIsometry, kleinCoord_faceIsometry]
  fin_cases c <;> simp [Fin.sum_univ_three] <;> ring

/-- The weights of the centre of the face opposite the vertex `c`, the point `-1/3` times that
vertex: `0` at the vertex `c` and `1/3` at the three other vertices. -/
theorem weight_face_centre (c i : Fin 4) :
    weight ((-1 / 3 : ℝ) • vertex c) i = if i = c then 0 else 1 / 3 := by
  have e : ∑ j, vertex i j * ((-1 / 3 : ℝ) • vertex c) j =
      -1 / 3 * ∑ j, vertex i j * vertex c j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [weight, e, sum_vertex_mul_vertex]
  split_ifs <;> norm_num

end Hyperbolic.IsFigureEightStructure

end
