/-
Planes of the complexified tangent plane of the sphere with turned lines, and their Maslov indices.
-/
import Canon.KnotContact.ChordGrading
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Unique
import Canon.Lemmas.KnotContact.ChordGrading.ChordPlanes

/-!
# The Maslov index of a chord between a fibre sphere and a conormal torus

At a chord between the conormal torus of a knot and the fibre sphere over a point, the tangent
planes of the Lagrangian projection are spanned by lines in the direction of the knot and in the
direction normal to the knot and to the chord, each turned by some angle.  So their Maslov index is
seen from the angles: it is given by the index of the distance from the point at the chord.

## Main definitions

* `KnotContact.turnedPlane p T a b`: the plane with the lines turned by the angles `a` and `b`.

## Main results

* `KnotContact.hasMaslovDegree_toKnot_iff`, `KnotContact.hasMaslovDegree_fromKnot_iff`: the Maslov
  index at a chord to the torus and at a chord from it.
-/

open EmbeddedKahler Module Set Complex
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- The Lagrangian plane of the complexified tangent plane of the sphere at `p` whose lines in the
directions of the unit vector `T` and of `T × p` are turned by the angles `a` and `b`. -/
def turnedPlane (p T : Space) (a b : ℝ) : Submodule ℝ (EuclideanSpace ℂ (Fin 3)) :=
  Submodule.span ℝ (range ![exp (a * I) • realVector T, exp (b * I) • realVector (cross T p)])

variable {p T : Space}

/-- Multiplying spanning vectors by real numbers other than zero does not change the span. -/
theorem span_pair_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {u v u' v' : E} {r s : ℝ}
    (hr : r ≠ 0) (hs : s ≠ 0) (hu : u' = r • u) (hv : v' = s • v) :
    Submodule.span ℝ (range ![u', v']) = Submodule.span ℝ (range ![u, v]) := by
  subst hu hv
  simp only [Matrix.range_cons, Matrix.range_empty, union_empty, Submodule.span_union,
    Submodule.span_singleton_smul_eq (IsUnit.mk0 r hr), Submodule.span_singleton_smul_eq
      (IsUnit.mk0 s hs)]

theorem turnedPlane_eq_of_eq_smul {a b r s : ℝ} {c d : ℂ} (hr : r ≠ 0) (hs : s ≠ 0)
    (hc : c = r * exp (a * I)) (hd : d = s * exp (b * I)) :
    Submodule.span ℝ (range ![c • realVector T, d • realVector (cross T p)]) =
      turnedPlane p T a b :=
  span_pair_smul hr hs (by rw [hc, mul_smul]; rfl) (by rw [hd, mul_smul]; rfl)

/-- Half turns of the lines do not change the plane. -/
theorem turnedPlane_add_int_mul_pi (a b : ℝ) (m n : ℤ) :
    turnedPlane p T (a + m * Real.pi) (b + n * Real.pi) = turnedPlane p T a b := by
  have h (x : ℝ) (k : ℤ) : exp ((x + k * Real.pi : ℝ) * I) = ((-1 : ℝ) ^ k : ℝ) * exp (x * I) := by
    push_cast
    rw [add_mul, exp_add, mul_comm, mul_assoc (k : ℂ), exp_int_mul, exp_pi_mul_I]
  exact turnedPlane_eq_of_eq_smul (zpow_ne_zero m (by norm_num)) (zpow_ne_zero n (by norm_num))
    (h a m) (h b n)

theorem sphereTangent_eq (p : Space) :
    sphereTangent p = ((Submodule.span ℂ {realVector p})ᗮ : Submodule ℂ _) := by
  ext ζ
  rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [sphereTangent, realVector, PiLp.inner_apply, mul_comm]

/-- The Maslov index of two planes in the same lines. -/
theorem hasMaslovDegree_turnedPlane (hp : ‖p‖ = 1) (hT : ‖T‖ = 1) (hpT : ⟪p, T⟫ = 0)
    {a b a' b' s s' : ℝ} {α : Fin 2 → ℝ} (hα : ∀ j, α j ∈ Ioo (0 : ℝ) 1) {m n k : ℤ}
    (ha : a' = a + Real.pi * α 0 + m * Real.pi) (hb : b' = b + Real.pi * α 1 + n * Real.pi)
    (hk : (k : ℝ) = s' - s + 2 - (α 0 + α 1)) :
    HasMaslovDegree (sphereTangent p) 0 (turnedPlane p T a b) s (turnedPlane p T a' b') s' k := by
  have hB : ‖cross T p‖ = 1 := by
    have h := (ChordGrading.inner_tangents hp hT hpT hT hpT).1
    rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hT,
      sq_eq_sq₀ (norm_nonneg _) zero_le_one] at h
  have hexp (x : ℝ) : ‖exp (x * I)‖ = 1 := norm_exp_ofReal_mul_I x
  have hTB := (inner_self_cross T p).1
  have he : Orthonormal ℂ ![exp (a * I) • realVector T, exp (b * I) • realVector (cross T p)] := by
    have hn {v : Space} (hv : ‖v‖ = 1) : ‖realVector v‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← inner_self_eq_norm_sq (𝕜 := ℂ),
        inner_realVector, real_inner_self_eq_norm_sq, hv]
      simp
    refine ⟨?_, ?_⟩
    · rw [Fin.forall_fin_two]
      simp [norm_smul, hexp, hn hT, hn hB]
    · intro i j hij
      have h1 : inner ℂ (realVector T) (realVector (cross T p)) = 0 := by
        rw [inner_realVector, hTB, ofReal_zero]
      have h2 : inner ℂ (realVector (cross T p)) (realVector T) = 0 := by
        rw [inner_realVector, real_inner_comm, hTB, ofReal_zero]
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | simp [inner_smul_left, inner_smul_right, h1, h2]
  refine ⟨2, _, α, he, ?_, hα, rfl, ?_, by rw [hk, Fin.sum_univ_two]; push_cast; ring⟩
  · have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    rw [sphereTangent_eq, ← tangent_submodule]
    congr 1
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      fin_cases i
      · simp [inner_smul_right, inner_realVector, hpT]
      · simp [inner_smul_right, inner_realVector, (inner_self_cross T p).2]
    · rw [finrank_span_eq_card he.linearIndependent,
        Submodule.finrank_orthogonal_span_singleton (n := 2) (realVector_ne_zero hp),
        Fintype.card_fin]
  · rw [ha, hb, turnedPlane_add_int_mul_pi, turnedPlane]
    congr 2
    ext i : 1
    have h (x y : ℝ) (v : EuclideanSpace ℂ (Fin 3)) : exp ((x + Real.pi * y : ℝ) * I) • v =
        (Circle.exp (Real.pi * y) : ℂ) • exp (x * I) • v := by
      rw [smul_smul, Circle.coe_exp, ← exp_add]
      push_cast
      ring_nf
    fin_cases i
    exacts [h _ _ _, h _ _ _]

/-- Planes with a Maslov index are transverse. -/
theorem inf_eq_bot_of_hasMaslovDegree {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Y : Set E} {y : E} {Λ₀ Λ₁ : Submodule ℝ E} {a₀ a₁ : ℝ} {k : ℤ}
    (h : HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ k) : Λ₀ ⊓ Λ₁ = ⊥ := by
  obtain ⟨d, e, α, he, -, hα, rfl, rfl, -⟩ := h
  refine (Submodule.eq_bot_iff _).2 fun v ⟨hv, hv'⟩ => ?_
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv'
  have h1 (j : Fin d) : (y j : ℂ) * Circle.exp (Real.pi * α j) = x j := by
    refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1 he.linearIndependent (fun j =>
      (y j : ℂ) * Circle.exp (Real.pi * α j) - x j) ?_ j)
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, Complex.coe_smul]
    exact sub_eq_zero.2 hy
  refine Finset.sum_eq_zero fun j _ => ?_
  have h2 : y j * Real.sin (Real.pi * α j) = 0 := by
    have h3 := congrArg Complex.im (h1 j)
    rwa [Circle.coe_exp, im_ofReal_mul, exp_ofReal_mul_I_im, ofReal_im] at h3
  have h3 : Real.sin (Real.pi * α j) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (hα j).1) (mul_lt_of_lt_one_right Real.pi_pos (hα j).2)).ne'
  have h4 := h1 j
  rw [(mul_eq_zero.1 h2).resolve_right h3, ofReal_zero, zero_mul, eq_comm, ofReal_eq_zero] at h4
  rw [h4, zero_smul]

/-- The angle of the tangent line in the plane at a point of the torus. -/
def tangentAngle (κ z : ℝ) : ℝ :=
  arg (1 + (z + I) * κ) + Real.pi / 2

theorem tangentAngle_eq (κ z : ℝ) : ∃ N : ℝ, 0 < N ∧ N * Real.cos (tangentAngle κ z) = -κ ∧
    N * Real.sin (tangentAngle κ z) = 1 + κ * z ∧
    tangentAngle κ z ∈ Ioo (-(Real.pi / 2)) (3 * Real.pi / 2) := by
  obtain ⟨h0, h1, h2, h3⟩ := ChordGrading.norm_mul_angle z κ
  refine ⟨_, h0, ?_, ?_, ?_, ?_⟩
  · rw [tangentAngle, Real.cos_add_pi_div_two, mul_neg, h3]
  · rw [tangentAngle, Real.sin_add_pi_div_two, h2]
  · rw [tangentAngle]
    linarith [h1.1]
  · rw [tangentAngle]
    linarith [h1.2]

theorem spherePhase_eq (κ z : ℝ) :
    spherePhase κ z = (tangentAngle κ z - Real.arctan z) / Real.pi := by
  have := Real.pi_ne_zero
  rw [spherePhase, tangentAngle]
  field_simp
  ring

/-- The sine of the angle between the tangent line and a turned real line. -/
theorem sin_tangentAngle_add (κ z w : ℝ) : ∃ r : ℝ, 0 < r ∧
    r * Real.sin (tangentAngle κ z + Real.arctan w) = 1 + κ * (z - w) := by
  obtain ⟨N, hN, h1, h2, -⟩ := tangentAngle_eq κ z
  refine ⟨N * √(1 + w ^ 2), by positivity, ?_⟩
  have h3 : √(1 + w ^ 2) * Real.cos (Real.arctan w) = 1 := by
    rw [Real.cos_arctan]
    field_simp
  have h4 : √(1 + w ^ 2) * Real.sin (Real.arctan w) = w := by
    rw [Real.sin_arctan]
    field_simp
  rw [Real.sin_add]
  linear_combination (√(1 + w ^ 2) * Real.cos (Real.arctan w)) * h2 + (1 + κ * z) * h3 +
    (√(1 + w ^ 2) * Real.sin (Real.arctan w)) * h1 - κ * h4

theorem tangentAngle_add_arctan_mem (κ z : ℝ) :
    tangentAngle κ z + Real.arctan z ∈ Ioo 0 Real.pi := by
  obtain ⟨r, hr, h⟩ := sin_tangentAngle_add κ z z
  obtain ⟨-, -, -, -, h1, h2⟩ := tangentAngle_eq κ z
  have h3 := Real.neg_pi_div_two_lt_arctan z
  have h4 := Real.arctan_lt_pi_div_two z
  have h5 : 0 < Real.sin (tangentAngle κ z + Real.arctan z) := by
    rw [sub_self, mul_zero, add_zero] at h
    exact pos_of_mul_pos_right (h ▸ one_pos) hr.le
  refine ⟨?_, ?_⟩
  · by_contra! h6
    exact h5.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le h6 (by linarith))
  · by_contra! h6
    have h7 := Real.sin_nonneg_of_nonneg_of_le_pi (x := tangentAngle κ z + Real.arctan z - Real.pi)
      (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h7
    linarith

/-- The factor by which the tangent plane of the sphere is turned at the height `z`. -/
theorem one_sub_mul_I (z : ℝ) :
    (1 - z * I : ℂ) = (√(1 + z ^ 2) : ℝ) * exp ((-Real.arctan z : ℝ) * I) := by
  have h : √(1 + z ^ 2) ≠ 0 := by positivity
  apply Complex.ext
  · rw [re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_arctan]
    simp [mul_inv_cancel₀ h]
  · rw [im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_arctan]
    simp [mul_div_cancel₀ _ h]

/-- The tangent plane at a point of the torus. -/
theorem spherePlane_eq (κ z : ℝ) :
    spherePlane p T κ z = turnedPlane p T (tangentAngle κ z) (-Real.arctan z) := by
  obtain ⟨N, hN, h1, h2, -⟩ := tangentAngle_eq κ z
  refine turnedPlane_eq_of_eq_smul hN.ne' (by positivity) ?_ (one_sub_mul_I z)
  apply Complex.ext
  · rw [re_ofReal_mul, exp_ofReal_mul_I_re, h1]
    simp
  · rw [im_ofReal_mul, exp_ofReal_mul_I_im, h2]
    simp [mul_comm]

/-- The squared phase of a plane with two turned lines. -/
theorem hasSquaredPhase_turnedPlane (hp : ‖p‖ = 1) (hT : ‖T‖ = 1) (hpT : ⟪p, T⟫ = 0) (a b : ℝ) :
    HasSquaredPhase (sphereVolume p) (turnedPlane p T a b)
      (Circle.exp (2 * Real.pi * ((a + b) / Real.pi))) := by
  have hη : sphereVolume p ![exp (a * I) • realVector T, exp (b * I) • realVector (cross T p)] =
      -exp ((a + b : ℝ) * I) := by
    have h1 := ofReal_inner p p
    have h2 := ofReal_inner T T
    have h3 := ofReal_inner p T
    rw [real_inner_self_eq_norm_sq, hp] at h1
    rw [real_inner_self_eq_norm_sq, hT] at h2
    rw [hpT] at h3
    have h4 : exp ((a + b : ℝ) * I) = exp (a * I) * exp (b * I) := by
      rw [← exp_add]
      push_cast
      ring_nf
    rw [sphereVolume, AlternatingMap.curryLeft_apply_apply, Basis.det_apply, Matrix.det_fin_three,
      h4]
    generalize exp (a * I) = x
    generalize exp (b * I) = y
    simp [Basis.toMatrix_apply, realVector, cross, crossProduct] at h1 h2 h3 ⊢
    linear_combination (x * y) * ((T 0 * T 0 + T 1 * T 1 + T 2 * T 2) * h1 + h2 -
      (p 0 * T 0 + p 1 * T 1 + p 2 * T 2) * h3)
  have hn : ‖exp ((a + b : ℝ) * I)‖ = 1 := norm_exp_ofReal_mul_I _
  have h0 : sphereVolume p ![exp (a * I) • realVector T, exp (b * I) • realVector (cross T p)] ≠
      0 := by
    rw [hη]
    exact neg_ne_zero.2 (exp_ne_zero _)
  have hl : LinearIndependent ℝ
      ![exp (a * I) • realVector T, exp (b * I) • realVector (cross T p)] :=
    LinearIndependent.restrict_scalars' ℝ (K := ℂ) (not_not.1 fun hd =>
      h0 (AlternatingMap.map_linearDependent _ _ hd))
  obtain ⟨z, hz, hz'⟩ := FurtherTheory.SymplecticKhovanov.exists_phase hl h0
  rw [turnedPlane]
  convert hz
  refine Circle.ext ?_
  have h5 : 2 * Real.pi * ((a + b) / Real.pi) = (a + b) + (a + b) := by
    field_simp
    ring
  rw [hz', hη, norm_neg, hn, h5, Circle.exp_add, Circle.coe_mul, Circle.coe_exp]
  push_cast
  ring

/-- The Maslov index of the planes at the ends of a chord from the fibre sphere to the torus. -/
theorem hasMaslovDegree_toKnot_iff (hp : ‖p‖ = 1) (hT : ‖T‖ = 1) (hpT : ⟪p, T⟫ = 0) {κ z l : ℝ}
    (hl : 0 < l) (m n k : ℤ) :
    HasMaslovDegree (sphereTangent p) 0 (spherePlane p T κ (z + l)) (spherePhase κ (z + l) + m)
        (turnedPlane p T (-Real.arctan z) (-Real.arctan z)) (-2 * Real.arctan z / Real.pi + n)
        (k + 1) ↔
      1 + κ * l ≠ 0 ∧ k = (if 1 + κ * l < 0 then 1 else 0) + (n - m) := by
  have hπ := Real.pi_pos
  have hπ' := Real.pi_ne_zero
  obtain ⟨r, hr, hs⟩ := sin_tangentAngle_add κ (z + l) z
  rw [add_sub_cancel_left] at hs
  obtain ⟨h1, h2⟩ := tangentAngle_add_arctan_mem κ (z + l)
  have h3 : Real.arctan z < Real.arctan (z + l) := Real.arctan_strictMono (by linarith)
  have h4 := Real.neg_pi_div_two_lt_arctan z
  have h5 := Real.arctan_lt_pi_div_two (z + l)
  rw [spherePlane_eq, spherePhase_eq]
  set θ := tangentAngle κ (z + l)
  have key {ε : ℤ} (hε : (-(θ + Real.arctan z) + ε * Real.pi) / Real.pi ∈ Ioo (0 : ℝ) 1) :
      HasMaslovDegree (sphereTangent p) 0 (turnedPlane p T θ (-Real.arctan (z + l)))
        ((θ - Real.arctan (z + l)) / Real.pi + m)
        (turnedPlane p T (-Real.arctan z) (-Real.arctan z)) (-2 * Real.arctan z / Real.pi + n)
        (1 - ε + (n - m) + 1) := by
    refine hasMaslovDegree_turnedPlane hp hT hpT (α := ![(-(θ + Real.arctan z) + ε * Real.pi) /
      Real.pi, (Real.arctan (z + l) - Real.arctan z) / Real.pi]) ?_ (m := -ε) (n := 0) ?_ ?_ ?_
    · rw [Fin.forall_fin_two]
      refine ⟨hε, ?_, ?_⟩
      · exact div_pos (by linarith) hπ
      · exact (div_lt_one hπ).2 (by linarith)
    · simp only [Matrix.cons_val_zero]
      push_cast
      field_simp
      ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      push_cast
      field_simp
      ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      push_cast
      field_simp
      ring
  rcases lt_trichotomy (1 + κ * l) 0 with h | h | h
  · have h6 : Real.sin (θ + Real.arctan z) < 0 := by
      by_contra! h6
      linarith [mul_nonneg hr.le h6]
    have h7 : θ + Real.arctan z < 0 := by
      by_contra! h7
      exact h6.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi h7 (by linarith))
    have := key (ε := 0) ⟨div_pos (by push_cast; linarith) hπ,
      (div_lt_one hπ).2 (by push_cast; linarith)⟩
    rw [if_pos h, and_iff_right h.ne]
    refine ⟨fun h8 => ?_, fun h8 => h8 ▸ by simpa using this⟩
    have := FurtherTheory.SymplecticKhovanov.hasMaslovDegree_unique h8 this
    omega
  · refine iff_of_false (fun h6 => ?_) fun h6 => h6.1 h
    have h7 : θ + Real.arctan z = 0 := by
      rw [h, mul_eq_zero] at hs
      exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1
        (hs.resolve_left hr.ne')
    have h8 := inf_eq_bot_of_hasMaslovDegree h6
    rw [eq_neg_of_add_eq_zero_left h7] at h8
    have h9 : exp ((-Real.arctan z : ℝ) * I) • realVector T ∈ (⊥ : Submodule ℝ _) :=
      h8 ▸ ⟨Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨0, rfl⟩⟩
    exact smul_ne_zero (exp_ne_zero _) (realVector_ne_zero hT) ((Submodule.mem_bot ℝ).1 h9)
  · have h6 : 0 < Real.sin (θ + Real.arctan z) := pos_of_mul_pos_right (hs ▸ h) hr.le
    have h7 : 0 < θ + Real.arctan z := by
      by_contra! h7
      exact h6.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le h7 (by linarith))
    have := key (ε := 1) ⟨div_pos (by push_cast; linarith) hπ,
      (div_lt_one hπ).2 (by push_cast; linarith)⟩
    rw [if_neg h.not_gt, and_iff_right h.ne']
    refine ⟨fun h8 => ?_, fun h8 => h8 ▸ by simpa using this⟩
    have := FurtherTheory.SymplecticKhovanov.hasMaslovDegree_unique h8 this
    omega

/-- The Maslov index of the planes at the ends of a chord from the torus to the fibre sphere. -/
theorem hasMaslovDegree_fromKnot_iff (hp : ‖p‖ = 1) (hT : ‖T‖ = 1) (hpT : ⟪p, T⟫ = 0) {κ z l : ℝ}
    (hl : 0 < l) (m n k : ℤ) :
    HasMaslovDegree (sphereTangent p) 0
        (turnedPlane p T (-Real.arctan (z + l)) (-Real.arctan (z + l)))
        (-2 * Real.arctan (z + l) / Real.pi + n) (spherePlane p T κ z) (spherePhase κ z + m)
        (k + 1) ↔
      1 - κ * l ≠ 0 ∧ k = (if 1 - κ * l < 0 then 2 else 1) - (n - m) := by
  have hπ := Real.pi_pos
  have hπ' := Real.pi_ne_zero
  obtain ⟨r, hr, hs⟩ := sin_tangentAngle_add κ z (z + l)
  rw [sub_add_cancel_left, mul_neg, ← sub_eq_add_neg] at hs
  obtain ⟨h1, h2⟩ := tangentAngle_add_arctan_mem κ z
  have h3 : Real.arctan z < Real.arctan (z + l) := Real.arctan_strictMono (by linarith)
  have h4 := Real.neg_pi_div_two_lt_arctan z
  have h5 := Real.arctan_lt_pi_div_two (z + l)
  rw [spherePlane_eq, spherePhase_eq]
  set θ := tangentAngle κ z
  have key {ε : ℤ} (hε : (θ + Real.arctan (z + l) - ε * Real.pi) / Real.pi ∈ Ioo (0 : ℝ) 1) :
      HasMaslovDegree (sphereTangent p) 0
        (turnedPlane p T (-Real.arctan (z + l)) (-Real.arctan (z + l)))
        (-2 * Real.arctan (z + l) / Real.pi + n) (turnedPlane p T θ (-Real.arctan z))
        ((θ - Real.arctan z) / Real.pi + m) (1 + ε - (n - m) + 1) := by
    refine hasMaslovDegree_turnedPlane hp hT hpT (α := ![(θ + Real.arctan (z + l) - ε * Real.pi) /
      Real.pi, (Real.arctan (z + l) - Real.arctan z) / Real.pi]) ?_ (m := ε) (n := 0) ?_ ?_ ?_
    · rw [Fin.forall_fin_two]
      refine ⟨hε, ?_, ?_⟩
      · exact div_pos (by linarith) hπ
      · exact (div_lt_one hπ).2 (by linarith)
    · simp only [Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      push_cast
      field_simp
      ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      push_cast
      field_simp
      ring
  rcases lt_trichotomy (1 - κ * l) 0 with h | h | h
  · have h6 : Real.sin (θ + Real.arctan (z + l)) < 0 := by
      by_contra! h6
      linarith [mul_nonneg hr.le h6]
    have h7 : Real.pi < θ + Real.arctan (z + l) := by
      by_contra! h7
      exact h6.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) h7)
    have := key (ε := 1) ⟨div_pos (by push_cast; linarith) hπ,
      (div_lt_one hπ).2 (by push_cast; linarith)⟩
    rw [if_pos h, and_iff_right h.ne]
    refine ⟨fun h8 => ?_, fun h8 => h8 ▸ by simpa using this⟩
    have := FurtherTheory.SymplecticKhovanov.hasMaslovDegree_unique h8 this
    omega
  · refine iff_of_false (fun h6 => ?_) fun h6 => h6.1 h
    have h7 : θ + Real.arctan (z + l) - Real.pi = 0 := by
      rw [h, mul_eq_zero] at hs
      refine (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 ?_
      rw [Real.sin_sub_pi, hs.resolve_left hr.ne', neg_zero]
    have h8 := inf_eq_bot_of_hasMaslovDegree h6
    have h9 : turnedPlane p T θ (-Real.arctan z) =
        turnedPlane p T (-Real.arctan (z + l)) (-Real.arctan z) := by
      rw [← turnedPlane_add_int_mul_pi (-Real.arctan (z + l)) _ 1 0]
      congr 1
      · push_cast
        linarith
      · simp
    rw [h9] at h8
    have h10 : exp ((-Real.arctan (z + l) : ℝ) * I) • realVector T ∈ (⊥ : Submodule ℝ _) :=
      h8 ▸ ⟨Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨0, rfl⟩⟩
    exact smul_ne_zero (exp_ne_zero _) (realVector_ne_zero hT) ((Submodule.mem_bot ℝ).1 h10)
  · have h6 : 0 < Real.sin (θ + Real.arctan (z + l)) := pos_of_mul_pos_right (hs ▸ h) hr.le
    have h7 : θ + Real.arctan (z + l) < Real.pi := by
      by_contra! h7
      have h8 := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ + Real.arctan (z + l) - Real.pi)
        (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at h8
      linarith
    have := key (ε := 0) ⟨div_pos (by push_cast; linarith) hπ,
      (div_lt_one hπ).2 (by push_cast; linarith)⟩
    rw [if_neg h.not_gt, and_iff_right h.ne']
    refine ⟨fun h8 => ?_, fun h8 => h8 ▸ by simpa using this⟩
    have := FurtherTheory.SymplecticKhovanov.hasMaslovDegree_unique h8 this
    omega

end KnotContact

end
