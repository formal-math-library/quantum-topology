/-
Hyperbolic convex hulls in coordinates of the upper half-space.
-/
import Canon.Hyperbolic.PoincareExtension
import Canon.Lemmas.Hyperbolic.IdealSimplex
import Canon.Published2.Hyperbolic.Hull

/-!
# Hyperbolic convex hulls in the paraboloid model

The map `(z, t) ↦ (z, |z|² + t²)` embeds the upper half-space into `ℂ × ℝ` as the region above the
paraboloid `{(v, |v|²)}` of the points at infinity other than `∞`. It carries hyperbolic convex
hulls to Euclidean ones, and the point `∞` is the direction upwards.

## Main results

* `Published2.Hyperbolic.mem_hull_iff`, `Published2.Hyperbolic.mem_hull_infty_iff`
-/

open Hyperbolic
open scoped OnePoint

noncomputable section

namespace Published2.Hyperbolic

/-- The point of the paraboloid model: `(z, |z|² + t²)` for a point `(z, t)` of the upper
half-space, and `(v, |v|²)` for a point `v` of the plane at infinity. -/
def lift : UpperHalfSpace ⊕ ℂ → ℂ × ℝ :=
  Sum.elim (fun p => (p.z, Complex.normSq p.z + p.t ^ 2)) fun v => (v, Complex.normSq v)

/-- The points of hyperbolic space and of the plane at infinity. -/
def finitePoint : UpperHalfSpace ⊕ ℂ → UpperHalfSpace ⊕ OnePoint ℂ :=
  Sum.map id (↑)

/-- The Hermitian matrix `(A, z; conj z, 1)` of the point `(z, A)`. -/
def matrixOf (q : ℂ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(q.2 : ℂ), q.1; starRingEnd ℂ q.1, 1]

/-- The matrix is an affine function of the point. -/
theorem matrixOf_combination (q q' : ℂ × ℝ) {a b : ℝ} (h : a + b = 1) :
    matrixOf (a • q + b • q') = a • matrixOf q + b • matrixOf q' := by
  have h1 : (a : ℂ) + b = 1 := by exact_mod_cast h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixOf, h1]

/-- The Hermitian matrix of a point is a positive multiple of that of its lift. -/
theorem exists_smul_matrixOf (x : UpperHalfSpace ⊕ ℂ) :
    ∃ κ : ℝ, 0 < κ ∧ Sum.elim HermitianModel.toHermitian idealPointMatrix (finitePoint x) =
      κ • matrixOf (lift x) := by
  rcases x with p | v
  · refine ⟨p.t⁻¹, inv_pos.2 p.t_pos, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [finitePoint, lift, matrixOf, HermitianModel.toHermitian, mul_add]
  · exact ⟨1, one_pos, (one_smul ℝ _).symm⟩

/-- The cone over the Hermitian matrices of a set of points consists of the multiples of the
matrices over the Euclidean convex hull of their lifts. -/
theorem mem_cone_iff {S : Set (UpperHalfSpace ⊕ ℂ)} (hS : S.Nonempty)
    {M : Matrix (Fin 2) (Fin 2) ℂ} :
    M ∈ PointedCone.hull ℝ
        (Sum.elim HermitianModel.toHermitian idealPointMatrix '' (finitePoint '' S)) ↔
      ∃ r : ℝ, 0 ≤ r ∧ ∃ q ∈ convexHull ℝ (lift '' S), M = r • matrixOf q := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hM
      obtain ⟨κ, hκ, h⟩ := exists_smul_matrixOf x
      exact ⟨κ, hκ.le, _, subset_convexHull ℝ _ ⟨x, hx, rfl⟩, h⟩
    | zero =>
      obtain ⟨x, hx⟩ := hS
      exact ⟨0, le_rfl, _, subset_convexHull ℝ _ ⟨x, hx, rfl⟩, (zero_smul ℝ _).symm⟩
    | add M N _ _ hM hN =>
      obtain ⟨r, hr, q, hq, rfl⟩ := hM
      obtain ⟨r', hr', q', hq', rfl⟩ := hN
      rcases (add_nonneg hr hr').eq_or_lt with h | h
      · have h1 : r = 0 := by linarith
        have h2 : r' = 0 := by linarith
        exact ⟨0, le_rfl, q, hq, by simp [h1, h2]⟩
      · refine ⟨r + r', h.le, (r / (r + r')) • q + (r' / (r + r')) • q',
          convex_convexHull ℝ _ hq hq' (by positivity) (by positivity) (by field_simp), ?_⟩
        rw [matrixOf_combination _ _ (by field_simp), smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne']
    | smul c M _ hM =>
      obtain ⟨r, hr, q, hq, rfl⟩ := hM
      exact ⟨c * r, mul_nonneg c.2 hr, q, hq, (mul_smul (c : ℝ) r _).symm⟩
  · rintro ⟨r, hr, q, hq, rfl⟩
    refine Submodule.smul_mem _ (⟨r, hr⟩ : NNReal) ?_
    refine convexHull_min (t := {q | matrixOf q ∈ PointedCone.hull ℝ
        (Sum.elim HermitianModel.toHermitian idealPointMatrix '' (finitePoint '' S))}) ?_ ?_ hq
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨κ, hκ, h⟩ := exists_smul_matrixOf x
      rw [Set.mem_ofPred_eq, ← inv_smul_smul₀ hκ.ne' (matrixOf (lift x)), ← h]
      exact Submodule.smul_mem _ (⟨κ⁻¹, by positivity⟩ : NNReal)
        (Submodule.subset_span ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
    · intro q hq q' hq' a b ha hb hab
      rw [Set.mem_ofPred_eq, matrixOf_combination q q' hab]
      exact add_mem (Submodule.smul_mem _ (⟨a, ha⟩ : NNReal) hq)
        (Submodule.smul_mem _ (⟨b, hb⟩ : NNReal) hq')

/-- The entries of an equation between multiples of matrices. -/
theorem eq_of_smul_matrixOf_eq {κ a r : ℝ} (hκ : 0 < κ) {q q' : ℂ × ℝ}
    (h : κ • matrixOf q = a • idealPointMatrix ∞ + r • matrixOf q') :
    q'.1 = q.1 ∧ κ * (q.2 - q'.2) = a := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  have hκ' : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ.ne'
  simp [matrixOf] at h00 h01 h11
  subst h11
  refine ⟨(mul_left_cancel₀ hκ' h01).symm, ?_⟩
  have : (κ : ℂ) * (q.2 - q'.2) = a := by rw [mul_sub, h00, add_sub_cancel_right]
  exact_mod_cast this

/-- The hull of a set of points together with `∞` consists of the points above the Euclidean convex
hull in the paraboloid model. -/
theorem mem_hull_infty_iff {S : Set (UpperHalfSpace ⊕ ℂ)} {p : UpperHalfSpace} :
    p ∈ hull (insert (Sum.inr ∞) (finitePoint '' S)) ↔
      ∃ A ≤ Complex.normSq p.z + p.t ^ 2, (p.z, A) ∈ convexHull ℝ (lift '' S) := by
  obtain ⟨κ, hκ, hp⟩ := exists_smul_matrixOf (Sum.inl p)
  replace hp : HermitianModel.toHermitian p = κ • matrixOf (lift (Sum.inl p)) := hp
  rw [hull, Set.mem_ofPred_eq, Set.image_insert_eq, PointedCone.hull, Submodule.mem_span_insert, hp]
  constructor
  · rintro ⟨⟨a, ha⟩, N, hN, h⟩
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp only [Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hN
      have := congrFun (congrFun h 1) 1
      simp [hN, matrixOf, hκ.ne'] at this
    · obtain ⟨r, hr, q, hq, rfl⟩ := (mem_cone_iff hS).1 hN
      obtain ⟨h1, h2⟩ := eq_of_smul_matrixOf_eq (a := a) hκ h
      have h3 : (p.z, q.2) = q := Prod.ext h1.symm rfl
      exact ⟨q.2, sub_nonneg.1 (nonneg_of_mul_nonneg_right (h2 ▸ ha) hκ), h3 ▸ hq⟩
  · rintro ⟨A, hA, h⟩
    have hS : S.Nonempty := by
      by_contra hS
      rw [Set.not_nonempty_iff_eq_empty.1 hS] at h
      simp at h
    refine ⟨⟨κ * (Complex.normSq p.z + p.t ^ 2 - A), mul_nonneg hκ.le (sub_nonneg.2 hA)⟩, _,
      (mem_cone_iff hS).2 ⟨κ, hκ.le, _, h, rfl⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lift, matrixOf]
    ring

/-- **Hyperbolic convex hulls are Euclidean convex hulls in the paraboloid model.** -/
theorem mem_hull_iff {S : Set (UpperHalfSpace ⊕ ℂ)} {p : UpperHalfSpace} :
    p ∈ hull (finitePoint '' S) ↔ lift (Sum.inl p) ∈ convexHull ℝ (lift '' S) := by
  obtain ⟨κ, hκ, hp⟩ := exists_smul_matrixOf (Sum.inl p)
  replace hp : HermitianModel.toHermitian p = κ • matrixOf (lift (Sum.inl p)) := hp
  rw [hull, Set.mem_ofPred_eq, hp]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [Set.image_empty, convexHull_empty, Set.mem_empty_iff_false, iff_false]
    intro h
    have h1 : κ • matrixOf (lift (Sum.inl p)) = 0 := by simpa [PointedCone.hull] using h
    simpa [matrixOf, hκ.ne'] using congrFun (congrFun h1 1) 1
  rw [mem_cone_iff hS]
  constructor
  · rintro ⟨r, hr, q, hq, h⟩
    obtain ⟨h1, h2⟩ := eq_of_smul_matrixOf_eq (a := 0) (r := r) (q' := q) hκ
      (by rw [h, zero_smul, zero_add])
    have h3 : lift (Sum.inl p) = q := Prod.ext h1.symm
      (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hκ.ne'))
    rwa [h3]
  · exact fun h => ⟨κ, hκ.le, _, h, rfl⟩

/-- The frustum between a plane figure at the height one and its multiple by `ρ` at the height
`ρ²`. -/
theorem mem_convexHull_frustum_iff {V : Set ℂ} {ρ : ℝ} (hρ : 1 < ρ) {z : ℂ} {A : ℝ} :
    (z, A) ∈ convexHull ℝ (V ×ˢ {1} ∪ (((ρ : ℂ) * ·) '' V) ×ˢ {ρ ^ 2}) ↔
      (1 ≤ A ∧ A ≤ ρ ^ 2) ∧ ∃ w ∈ convexHull ℝ V, z = ((A + ρ) / (1 + ρ) : ℝ) * w := by
  constructor
  · intro h
    refine convexHull_min (t := {q : ℂ × ℝ | (1 ≤ q.2 ∧ q.2 ≤ ρ ^ 2) ∧
      ∃ w ∈ convexHull ℝ V, q.1 = ((q.2 + ρ) / (1 + ρ) : ℝ) * w}) ?_ ?_ h
    · rintro ⟨q, _⟩ (⟨hq, rfl⟩ | ⟨⟨w, hw, rfl⟩, rfl⟩)
      · exact ⟨⟨le_rfl, by nlinarith⟩, q, subset_convexHull ℝ _ hq, by
          rw [div_self (by linarith)]; simp⟩
      · refine ⟨⟨by nlinarith, le_rfl⟩, w, subset_convexHull ℝ _ hw, ?_⟩
        have : (ρ ^ 2 + ρ) / (1 + ρ) = ρ := by field_simp; ring
        rw [this]
    · rintro ⟨q, A⟩ ⟨⟨h1, h2⟩, w, hw, h3⟩ ⟨q', A'⟩ ⟨⟨h1', h2'⟩, w', hw', h3'⟩ a b ha hb hab
      simp only at h1 h2 h3 h1' h2' h3'
      have h4 : 0 < a * (A + ρ) + b * (A' + ρ) := by nlinarith
      refine ⟨⟨?_, ?_⟩, (a * (A + ρ) / (a * (A + ρ) + b * (A' + ρ))) • w +
        (b * (A' + ρ) / (a * (A + ρ) + b * (A' + ρ))) • w',
        convex_convexHull ℝ V hw hw' (by positivity) (by positivity) (by field_simp), ?_⟩
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        nlinarith
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        nlinarith
      · have h5 : a * A + b * A' + ρ = a * (A + ρ) + b * (A' + ρ) := by
          linear_combination -ρ * hab
        simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, h5, h3,
          h3', Complex.real_smul]
        set D := a * (A + ρ) + b * (A' + ρ)
        have h6 : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h4.ne'
        push_cast
        field_simp
  · rintro ⟨⟨h1, h2⟩, w, hw, rfl⟩
    have h3 : 0 < ρ ^ 2 - 1 := by nlinarith
    have h4 := convex_convexHull ℝ (V ×ˢ {1} ∪ (((ρ : ℂ) * ·) '' V) ×ˢ {ρ ^ 2})
      (x := (w, 1)) (y := (ρ * w, ρ ^ 2)) ?_ ?_ (a := (ρ ^ 2 - A) / (ρ ^ 2 - 1))
      (b := (A - 1) / (ρ ^ 2 - 1)) (div_nonneg (by linarith) h3.le)
      (div_nonneg (by linarith) h3.le) (by field_simp; ring)
    · convert h4 using 1
      have h5 : (A + ρ) / (1 + ρ) = (ρ ^ 2 - A) / (ρ ^ 2 - 1) + (A - 1) / (ρ ^ 2 - 1) * ρ := by
        have : 0 < 1 + ρ := by linarith
        field_simp
        ring
      refine Prod.ext ?_ ?_
      · rw [h5]
        simp only [Prod.fst_add, Prod.smul_fst, Complex.real_smul]
        push_cast
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp
        ring
    · refine convexHull_mono Set.subset_union_left ?_
      rw [convexHull_prod, convexHull_singleton]
      exact ⟨hw, rfl⟩
    · refine convexHull_mono Set.subset_union_right ?_
      rw [convexHull_prod, convexHull_singleton]
      exact ⟨(LinearMap.mulLeft ℝ (ρ : ℂ)).image_convexHull V ▸ ⟨w, hw, rfl⟩, rfl⟩

end Published2.Hyperbolic
