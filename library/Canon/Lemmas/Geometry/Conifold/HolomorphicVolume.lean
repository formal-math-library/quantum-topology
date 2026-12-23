/-
The holomorphic volume form of the resolved conifold in the coordinates of the quadric.
-/
import Canon.Lemmas.Geometry.Conifold.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The holomorphic volume form in quadric coordinates

Off the zero section the resolved conifold is the cone `∑ zₖ² = 0` without its vertex.  In these
coordinates `Ω` is `-2 det (w, ζ₀, ζ₁, ζ₂)` for any `w` with `∑ wₖ zₖ = 1`, a residue of
`dz₀ ∧ dz₁ ∧ dz₂ ∧ dz₃ / ∑ zₖ²`.  A tangent vector is determined by three coefficients along the
line, and `Ω` is their determinant, so it does not vanish on totally real frames.

## Main results

* `ConifoldTransition.holomorphicVolume_eq_det`: the residue formula.
* `ConifoldTransition.holomorphicVolume_ne_zero`: `Ω` does not vanish on Lagrangian frames.
* `ConifoldTransition.continuous_holomorphicVolume`, `ConifoldTransition.holomorphicVolume_scale`.
* `ConifoldTransition.holomorphicVolume_conifoldMap_frame`: the value on a conormal frame.
-/

open scoped RealInnerProductSpace ContDiff Matrix
open Real

noncomputable section

namespace ConifoldTransition

/-- The sum over the six permutations of three indices. -/
theorem sum_perm_fin_three (f : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) * f (σ 0) (σ 1) (σ 2) =
      f 0 1 2 - f 0 2 1 - f 1 0 2 + f 1 2 0 + f 2 0 1 - f 2 1 0 := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, Equiv.swap 1 2, Equiv.swap 0 1,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 2} := by
    decide
  rw [h]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp [Equiv.swap_apply_def]
  ring

/-- The determinant of four rows. -/
theorem det_four_rows {R : Type*} [CommRing R] (a b c d : Fin 4 → R) :
    Matrix.det (Matrix.of ![a, b, c, d]) =
      a 0 * (b 1 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 1 * d 3 - c 3 * d 1) +
          b 3 * (c 1 * d 2 - c 2 * d 1)) -
        a 1 * (b 0 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 0 * d 3 - c 3 * d 0) +
          b 3 * (c 0 * d 2 - c 2 * d 0)) +
        a 2 * (b 0 * (c 1 * d 3 - c 3 * d 1) - b 1 * (c 0 * d 3 - c 3 * d 0) +
          b 3 * (c 0 * d 1 - c 1 * d 0)) -
        a 3 * (b 0 * (c 1 * d 2 - c 2 * d 1) - b 1 * (c 0 * d 2 - c 2 * d 0) +
          b 2 * (c 0 * d 1 - c 1 * d 0)) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- A unit vector gives a projection `e ⊗ α` of rank one, `α e = 1`. -/
theorem exists_lineProjection_eq {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    ∃ e α : Fin 2 → ℂ, α 0 * e 0 + α 1 * e 1 = 1 ∧ ∀ i k, lineProjection n i k = e i * α k := by
  have hdet : lineProjection n 0 0 * lineProjection n 1 1 =
      lineProjection n 0 1 * lineProjection n 1 0 := by
    have h : ((n ⬝ᵥ n : ℝ) : ℂ) = 1 := by rw [hn]; simp
    simp [dotProduct, Fin.sum_univ_three] at h
    simp [lineProjection]
    linear_combination (-(1 : ℂ) / 4) * h + (n 1 : ℂ) ^ 2 / 4 * Complex.I_sq
  have hsum : lineProjection n 0 0 + lineProjection n 1 1 = 1 := by
    simp [lineProjection]; ring
  by_cases h0 : lineProjection n 0 0 = 0
  · have h1 : lineProjection n 1 1 = 1 := by linear_combination hsum - h0
    refine ⟨![lineProjection n 0 1, 1], ![lineProjection n 1 0, 1], ?_, fun i k => ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      linear_combination -hdet + lineProjection n 1 1 * h0
    · fin_cases i <;> fin_cases k <;> simp [h0, h1]
      exact mul_eq_zero.1 (by linear_combination -hdet + lineProjection n 1 1 * h0)
  · refine ⟨![lineProjection n 0 0, lineProjection n 1 0],
      ![1, lineProjection n 0 1 / lineProjection n 0 0], ?_, fun i k => ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      field_simp
      linear_combination lineProjection n 0 0 * hsum - hdet
    · fin_cases i <;> fin_cases k <;> simp
      · field_simp
      · field_simp
        linear_combination hdet

/-- At a point off the zero section the tangent vectors have three coefficients: `Ω` is their
determinant, and the three directions span the orthogonal of the point. -/
theorem exists_coefficient_det {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hx : x ∈ resolvedConifold) (hx0 : x.2 ≠ 0) :
    ∃ Z : Fin 3 → Fin 4 → ℂ,
      (∀ w : Fin 4 → ℂ, Matrix.det (Matrix.of ![w, Z 0, Z 1, Z 2]) =
        -(∑ k, w k * quadricPoint x.2 k) / 2) ∧
      ∀ v : Fin 3 → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ),
        (∀ i, v i ∈ resolvedConifoldTangent x) →
          ∃ C : Matrix (Fin 3) (Fin 3) ℂ, holomorphicVolume x v = C.det ∧
            ∀ i k, quadricPoint (v i).2 k = C i 0 * Z 0 k + C i 1 * Z 1 k + C i 2 * Z 2 k := by
  obtain ⟨e, α, hαe, hP⟩ := exists_lineProjection_eq hx.1
  obtain ⟨r, hr⟩ : ∃ r : Fin 2 → ℂ, r = fun j => α 0 * x.2 0 j + α 1 * x.2 1 j := ⟨_, rfl⟩
  have hW : ∀ i j, x.2 i j = e i * r j := fun i j => by
    have := congrFun (congrFun hx.2 i) j
    simp [Matrix.mul_apply, Fin.sum_univ_two, hP] at this
    rw [hr]
    linear_combination -this
  have hr0 : ∃ j, r j ≠ 0 := by
    by_contra! h
    exact hx0 (funext fun i => funext fun j => by rw [hW, h]; simp)
  refine ⟨![quadricPoint fun i j => ![-α 1, α 0] i * r j,
    quadricPoint fun i j => e i * ![1, 0] j, quadricPoint fun i j => e i * ![0, 1] j],
    fun w => ?_, fun v hv => ?_⟩
  · have hz : quadricPoint x.2 = quadricPoint fun i j => e i * r j :=
      congrArg _ (funext fun i => funext fun j => hW i j)
    rw [hz]
    refine Eq.trans (?_ : _ = (α 0 * e 0 + α 1 * e 1) *
      (-(∑ k, w k * quadricPoint (fun i j => e i * r j) k) / 2)) (by rw [hαe, one_mul])
    rw [det_four_rows, Fin.sum_univ_four]
    simp [quadricPoint]
    ring_nf
    simp [Complex.I_sq]
    ring
  · obtain ⟨u, hu⟩ : ∃ u : Fin 3 → Fin 2 → ℂ,
        u = fun i => lineProjectionDeriv (v i).1 *ᵥ e := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A : Fin 3 → Fin 2 → ℂ,
        A = fun i j => α 0 * (v i).2 0 j + α 1 * (v i).2 1 j := ⟨_, rfl⟩
    have hV : ∀ i l j, (v i).2 l j = u i l * r j + e l * A i j := fun i l j => by
      have := congrFun (congrFun (hv i).2.2 l) j
      simp [Matrix.mul_apply, Fin.sum_univ_two, hP, hW] at this
      simp [hu, hA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -this
    have hαu : ∀ i, α 0 * u i 0 + α 1 * u i 1 = 0 := fun i => by
      obtain ⟨j, hj⟩ := hr0
      refine (mul_eq_zero.1 (?_ : (α 0 * u i 0 + α 1 * u i 1) * r j = 0)).resolve_right hj
      have hAij : A i j = α 0 * (v i).2 0 j + α 1 * (v i).2 1 j := by rw [hA]
      rw [hV i 0 j, hV i 1 j] at hAij
      linear_combination -hAij - A i j * hαe
    obtain ⟨g, hg⟩ : ∃ g : Fin 3 → ℂ, g = fun i => e 0 * u i 1 - e 1 * u i 0 := ⟨_, rfl⟩
    have hu' : ∀ i, u i 0 = -α 1 * g i ∧ u i 1 = α 0 * g i := fun i => by
      rw [hg]
      exact ⟨by linear_combination e 0 * hαu i - u i 0 * hαe,
        by linear_combination e 1 * hαu i - u i 1 * hαe⟩
    refine ⟨Matrix.of fun i => ![g i, A i 0, A i 1], ?_, fun i k => ?_⟩
    · have hterm : ∀ a b c, ((lineProjection x.1) *ᵥ fun i => (v b).2 i 0) ⬝ᵥ
          ((!![0, 1; -1, 0] * lineProjectionDeriv (v a).1) *ᵥ
            ((lineProjection x.1) *ᵥ fun i => (v c).2 i 1)) = g a * A b 0 * A c 1 := by
        intro a b c
        simp [hg, hu, hA, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hP]
        ring
      simp only [holomorphicVolume, hterm]
      rw [sum_perm_fin_three fun a b c => g a * A b 0 * A c 1, Matrix.det_fin_three]
      simp
      ring
    · fin_cases k <;> simp [quadricPoint, hV, (hu' i).1, (hu' i).2] <;> ring

/-- **`Ω` as a residue.**  At the point over `z` the value on tangent vectors with quadric
coordinates `ζᵢ` is `-2 det (w, ζ₀, ζ₁, ζ₂)` for every `w` with `∑ wₖ zₖ = 1`. -/
theorem holomorphicVolume_eq_det {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} {z w : Fin 4 → ℂ}
    (hx : x ∈ resolvedConifold) (hxz : x.2 = quadricMatrix z) (hw : ∑ k, w k * z k = 1)
    {v : Fin 3 → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hv : ∀ i, v i ∈ resolvedConifoldTangent x)
    {ζ : Fin 3 → Fin 4 → ℂ} (hζ : ∀ i, (v i).2 = quadricMatrix (ζ i)) :
    holomorphicVolume x v = -2 * Matrix.det (Matrix.of ![w, ζ 0, ζ 1, ζ 2]) := by
  have hz : quadricPoint x.2 = z := by rw [hxz, quadricPoint_quadricMatrix]
  have hx0 : x.2 ≠ 0 := fun h => by
    have : z = 0 := by rw [← hz, h]; funext k; fin_cases k <;> simp [quadricPoint]
    simp [this] at hw
  obtain ⟨Z, hdet, hC⟩ := exists_coefficient_det hx hx0
  obtain ⟨C, hΩ, hζC⟩ := hC v hv
  have hζ' : ∀ i, ζ i = fun k => C i 0 * Z 0 k + C i 1 * Z 1 k + C i 2 * Z 2 k := fun i =>
    funext fun k => by rw [← hζC, hζ, quadricPoint_quadricMatrix]
  have h := hdet w
  rw [hz, hw] at h
  have key : Matrix.det (Matrix.of ![w, ζ 0, ζ 1, ζ 2]) =
      C.det * Matrix.det (Matrix.of ![w, Z 0, Z 1, Z 2]) := by
    rw [hζ' 0, hζ' 1, hζ' 2, det_four_rows, det_four_rows, Matrix.det_fin_three]
    ring
  rw [hΩ, key, h]
  ring

/-- The quarter turn of the sphere turns the derivative of the projection by `i` on the line. -/
theorem lineProjectionDeriv_cross {n u : Fin 3 → ℝ} (h : n ⬝ᵥ u = 0) :
    lineProjectionDeriv (n ⨯₃ u) =
      Complex.I • (lineProjectionDeriv u * (2 • lineProjection n - 1)) := by
  have h' : ((n ⬝ᵥ u : ℝ) : ℂ) = 0 := by rw [h]; simp
  simp [dotProduct, Fin.sum_univ_three] at h'
  simp [dotProduct, Fin.sum_univ_three] at h
  ext i k
  rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, two_smul]
  fin_cases i <;> fin_cases k <;>
    simp [lineProjectionDeriv, lineProjection, cross_apply] <;>
    apply Complex.ext <;> simp <;>
    first | ring1 | linear_combination (1 / 2 : ℝ) * h | linear_combination (-1 / 2 : ℝ) * h

/-- Tangent vectors are closed under `u + J v`. -/
theorem add_complexStructure_mem_tangent {x u v : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hx : x ∈ resolvedConifold) (hu : u ∈ resolvedConifoldTangent x)
    (hv : v ∈ resolvedConifoldTangent x) :
    u + complexStructure x v ∈ resolvedConifoldTangent x := by
  refine ⟨hx, ?_, ?_⟩
  · simp [complexStructure, dot_self_cross, hu.2.1]
  · have hline : lineProjectionDeriv (u + complexStructure x v).1 =
        lineProjectionDeriv u.1 + lineProjectionDeriv (x.1 ⨯₃ v.1) := by
      ext i k
      fin_cases i <;> fin_cases k <;> simp [complexStructure, lineProjectionDeriv] <;> ring
    have hof : Matrix.of (u + complexStructure x v).2 =
        Matrix.of u.2 + Complex.I • Matrix.of v.2 := rfl
    have hJ : lineProjectionDeriv (x.1 ⨯₃ v.1) * Matrix.of x.2 =
        Complex.I • (lineProjectionDeriv v.1 * Matrix.of x.2) := by
      rw [lineProjectionDeriv_cross hv.2.1, Matrix.smul_mul, Matrix.mul_assoc, Matrix.sub_mul,
        Matrix.smul_mul, hx.2, Matrix.one_mul, two_smul, add_sub_cancel_right]
    rw [hline, hof, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, hJ,
      add_add_add_comm, ← smul_add, hu.2.2, hv.2.2]

/-- A tangent vector off the zero section is determined by its matrix. -/
theorem eq_zero_of_snd_eq_zero {x v : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hx0 : x.2 ≠ 0)
    (hv : v ∈ resolvedConifoldTangent x) (h : v.2 = 0) : v = 0 := by
  have h0 : lineProjectionDeriv v.1 * Matrix.of x.2 = 0 := by
    have := hv.2.2
    rw [h] at this
    simpa using this
  have hsq : lineProjectionDeriv v.1 * lineProjectionDeriv v.1 =
      (((v.1 ⬝ᵥ v.1 : ℝ) : ℂ) / 4) • 1 := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [lineProjectionDeriv, dotProduct, Fin.sum_univ_three, Matrix.mul_apply] <;>
      apply Complex.ext <;> simp <;> ring
  have h1 : (((v.1 ⬝ᵥ v.1 : ℝ) : ℂ) / 4) • Matrix.of x.2 = 0 := by
    rw [← Matrix.one_mul (Matrix.of x.2), ← Matrix.smul_mul, ← hsq, Matrix.mul_assoc, h0,
      Matrix.mul_zero]
  have h2 : ((v.1 ⬝ᵥ v.1 : ℝ) : ℂ) / 4 = 0 :=
    (smul_eq_zero.1 h1).resolve_right fun e => hx0 e
  have h3 : v.1 ⬝ᵥ v.1 = 0 := by
    exact_mod_cast (div_eq_zero_iff.1 h2).resolve_right (by norm_num)
  exact Prod.ext (dotProduct_self_eq_zero.1 h3) h

/-- Linear combinations of tangent vectors are tangent. -/
theorem sum_smul_mem_resolvedConifoldTangent {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    {ι : Type*} [Fintype ι] {v : ι → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hx : x ∈ resolvedConifold) (hv : ∀ i, v i ∈ resolvedConifoldTangent x) (a : ι → ℝ) :
    ∑ i, a i • v i ∈ resolvedConifoldTangent x := by
  classical
  refine Finset.sum_induction _ (· ∈ resolvedConifoldTangent x) (fun p q hp hq => ?_) ?_
    fun i _ => ?_
  · refine ⟨hx, by simp [dotProduct_add, hp.2.1, hq.2.1], ?_⟩
    have hline : lineProjectionDeriv (p + q).1 =
        lineProjectionDeriv p.1 + lineProjectionDeriv q.1 := by
      ext i k
      fin_cases i <;> fin_cases k <;> simp [lineProjectionDeriv] <;> ring
    rw [hline, show Matrix.of (p + q).2 = Matrix.of p.2 + Matrix.of q.2 from rfl,
      Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hp.2.2, hq.2.2]
  · refine ⟨hx, by simp, ?_⟩
    ext i k
    simp [lineProjectionDeriv]
    fin_cases i <;> simp
  · refine ⟨hx, by simp [dotProduct_smul, (hv i).2.1], ?_⟩
    have hline : lineProjectionDeriv (a i • v i).1 = a i • lineProjectionDeriv (v i).1 := by
      ext j k
      fin_cases j <;> fin_cases k <;> simp [lineProjectionDeriv] <;> ring
    rw [hline, show Matrix.of (a i • v i).2 = a i • Matrix.of (v i).2 from rfl,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_add, (hv i).2.2]

/-- **`Ω` on a Lagrangian frame is not zero**: the frame is totally real as the form is Kähler. -/
theorem holomorphicVolume_ne_zero
    {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : IsKahlerForm η) {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hx : x ∈ resolvedConifold \ zeroSection) {v : Fin 3 → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hv : ∀ i, v i ∈ resolvedConifoldTangent x) (hind : LinearIndependent ℝ v)
    (hL : ∀ i j, η x ![v i, v j] = 0) : holomorphicVolume x v ≠ 0 := by
  have hx0 : x.2 ≠ 0 := fun h => hx.2 ⟨hx.1, h⟩
  obtain ⟨Z, -, hC⟩ := exists_coefficient_det hx.1 hx0
  obtain ⟨C, hΩ, hζ⟩ := hC v hv
  intro h0
  obtain ⟨c, hc, hc0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 (hΩ.symm.trans h0)
  obtain ⟨p, hp⟩ : ∃ p, p = ∑ i, (c i).re • v i := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ i, (c i).im • v i := ⟨_, rfl⟩
  have hpm : p ∈ resolvedConifoldTangent x := hp ▸ sum_smul_mem_resolvedConifoldTangent hx.1 hv _
  have hqm : q ∈ resolvedConifoldTangent x := hq ▸ sum_smul_mem_resolvedConifoldTangent hx.1 hv _
  have hzero : p + complexStructure x q = 0 := by
    refine eq_zero_of_snd_eq_zero hx0
      (add_complexStructure_mem_tangent hx.1 hpm hqm) ?_
    have hpt : quadricPoint (p + complexStructure x q).2 = 0 := by
      funext k
      have hsum : quadricPoint (p + complexStructure x q).2 k =
          ∑ i, c i * quadricPoint (v i).2 k := by
        rw [hp, hq]
        fin_cases k <;> simp [quadricPoint, complexStructure, Fin.sum_univ_three,
          Complex.real_smul] <;> apply Complex.ext <;> simp <;> ring
      have e0 := congrFun hc0 0
      have e1 := congrFun hc0 1
      have e2 := congrFun hc0 2
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three] at e0 e1 e2
      rw [hsum, Fin.sum_univ_three, hζ, hζ, hζ]
      simp only [Pi.zero_apply]
      linear_combination Z 0 k * e0 + Z 1 k * e1 + Z 2 k * e2
    rw [← quadricMatrix_quadricPoint (p + complexStructure x q).2, hpt]
    funext i j
    fin_cases i <;> fin_cases j <;> simp [quadricMatrix]
  have hq0 : q = 0 := by
    by_contra hne
    have hJ : complexStructure x q = -p := eq_neg_of_add_eq_zero_right hzero
    refine ((hη.2 x hx.1).2.2 q hqm hne).ne' ?_
    rw [hJ, hp, hq, show (-∑ i, (c i).re • v i) = ∑ i, (-(c i).re) • v i by
      simp [Finset.sum_neg_distrib]]
    let B := (η x).toContinuousMultilinearMap
    change B ![_, _] = 0
    have hsum := B.map_sum (g := fun k i => ![fun i => (c i).im, fun i => -(c i).re] k i • v i)
    have hvec : ![∑ i, (c i).im • v i, ∑ i, -(c i).re • v i] =
        fun k => ∑ i, ![fun i => (c i).im, fun i => -(c i).re] k i • v i :=
      funext fun k => by fin_cases k <;> rfl
    rw [hvec, hsum]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [B.map_smul_univ, show (fun k => v (s k)) = ![v (s 0), v (s 1)] from
      funext fun k => by fin_cases k <;> rfl]
    exact smul_eq_zero_of_right _ (hL _ _)
  have hp0 : p = 0 := by
    rw [hq0] at hzero
    simpa [complexStructure, Prod.mk_zero_zero] using hzero
  have hre := Fintype.linearIndependent_iff.1 hind _ (hp.symm.trans hp0)
  have him := Fintype.linearIndependent_iff.1 hind _ (hq.symm.trans hq0)
  exact hc (funext fun i => Complex.ext (hre i) (him i))

/-- `Ω` is continuous in the point and the three vectors. -/
theorem continuous_holomorphicVolume :
    Continuous fun p : ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ×
      (Fin 3 → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) => holomorphicVolume p.1 p.2 := by
  unfold holomorphicVolume lineProjection lineProjectionDeriv
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]
  simp
  fun_prop

/-- A scaling of the matrices by a real number multiplies `Ω` by its square. -/
theorem holomorphicVolume_scale (c : ℝ) (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    (v : Fin 3 → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    holomorphicVolume (x.1, c • x.2) (fun i => ((v i).1, c • (v i).2)) =
      (c : ℂ) ^ 2 * holomorphicVolume x v := by
  simp only [holomorphicVolume, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]
  ring

/-- The matrix part of the differential of the formula of the transition at a unit covector
`(q, T)`, in a
direction `(a, b)` with `⟪T, b⟫ = 0`, has the coordinates `aₖ - i bₖ`. -/
theorem fderiv_coneLift_snd {q T a b : EuclideanSpace ℝ (Fin 4)} (hT : ‖T‖ = 1)
    (hb : ⟪T, b⟫ = 0) :
    (fderiv ℝ coneLift (q, T) (a, b)).2 =
      quadricMatrix fun k => (a k : ℂ) - (b k : ℂ) * Complex.I := by
  have hT0 : T ≠ 0 := fun h => by simp [h] at hT
  have hc : HasDerivAt (fun t : ℝ => (q, T) + t • (a, b)) (a, b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (a, b)).const_add (q, T)
  have h₁ := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4))).hasFDerivAt.comp_hasDerivAt 0 hc
  have h₂ := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4))).hasFDerivAt.comp_hasDerivAt 0 hc
  have hn : HasDerivAt (fun t : ℝ => √(√(‖((q, T) + t • (a, b)).2‖ ^ 2))) 0 0 := by
    simpa [Function.comp_def, hb, hT] using
      ((h₂.norm_sq).sqrt (by simp [hT])).sqrt (by simp [hT])
  have hn' : HasDerivAt (fun t : ℝ => √‖((q, T) + t • (a, b)).2‖) 0 0 := by
    simpa [Real.sqrt_sq] using hn
  have hq : ∀ k, HasDerivAt (fun t : ℝ => ((q, T) + t • (a, b)).1 k) (a k) 0 := fun k => by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt 0 h₁
  have hp : ∀ k, HasDerivAt (fun t : ℝ => ((q, T) + t • (a, b)).2 k) (b k) 0 := fun k => by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt 0 h₂
  have hz : ∀ k, HasDerivAt (fun t : ℝ => conePoint ((q, T) + t • (a, b)) k)
      ((a k : ℂ) - (b k : ℂ) * Complex.I) 0 := fun k => by
    simpa [conePoint, hT] using (hn'.fun_mul (hq k)).ofReal_comp.fun_sub
      (((hp k).fun_div hn' (by simp [hT])).ofReal_comp.mul_const Complex.I)
  have hd := ((contDiffAt_coneLift (a := (q, T)) hT0).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp)
  have hW := (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ)
    (Fin 2 → Fin 2 → ℂ)).hasFDerivAt.comp_hasDerivAt 0 hd
  refine hW.unique (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_)
  simp only [Function.comp_def, ContinuousLinearMap.coe_snd', coneLift]
  fin_cases i <;> fin_cases j <;> simp only [quadricMatrix, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  exacts [(hz 0).add ((hz 1).const_mul _), (hz 2).add ((hz 3).const_mul _),
    (hz 2).neg.add ((hz 3).const_mul _), (hz 0).sub ((hz 1).const_mul _)]

/-- **`Ω` on a conormal frame** at a unit covector `(q, T)`: for orthonormal `q, T, e₁, e₂` the
value on the images of `(c T, b)`, `(0, e₁)`, `(0, e₂)` is `2 c det (q, T, e₁, e₂)`, a real number
which is not zero for `c ≠ 0`. -/
theorem holomorphicVolume_conifoldMap_frame {q T e₁ e₂ b : EuclideanSpace ℝ (Fin 4)} {c : ℝ}
    (ho : Orthonormal ℝ ![q, T, e₁, e₂]) (hu : (c • T, b) ∈ cotangentSphereTangent (q, T))
    (hb : ⟪T, b⟫ = 0) :
    holomorphicVolume (conifoldMap (q, T))
        (fderiv ℝ conifoldMap (q, T) ∘ ![(c • T, b), (0, e₁), (0, e₂)]) =
      ((2 * c * Matrix.det (Matrix.of ![⇑q, ⇑T, ⇑e₁, ⇑e₂]) : ℝ) : ℂ) ∧
    Matrix.det (Matrix.of ![⇑q, ⇑T, ⇑e₁, ⇑e₂]) ≠ 0 := by
  have o := orthonormal_iff_ite.1 ho
  have hq : ‖q‖ = 1 := ho.1 0
  have hT : ‖T‖ = 1 := ho.1 1
  have hqT : ⟪q, T⟫ = 0 := by simpa using o 0 1
  have hq1 : ⟪q, e₁⟫ = 0 := by simpa using o 0 2
  have hq2 : ⟪q, e₂⟫ = 0 := by simpa using o 0 3
  have hT1 : ⟪T, e₁⟫ = 0 := by simpa using o 1 2
  have hT2 : ⟪T, e₂⟫ = 0 := by simpa using o 1 3
  have ha : (q, T) ∈ cotangentSphere := ⟨hq, hqT⟩
  have hT0 : (q, T).2 ≠ 0 := fun h => by simp_all
  have hv : ∀ i, (![(c • T, b), (0, e₁), (0, e₂)] i) ∈ cotangentSphereTangent (q, T) := by
    intro i
    fin_cases i
    exacts [hu, ⟨by simp, by simp [hq1]⟩, ⟨by simp, by simp [hq2]⟩]
  have hw : ∑ k, (q k : ℂ) * conePoint (q, T) k = 1 := by
    have h1 : ∑ k, q k * q k = 1 := by
      have h := real_inner_self_eq_norm_sq q
      rw [hq, one_pow, PiLp.inner_apply] at h
      simpa [← sq] using h
    have h2 : ∑ k, q k * T k = 0 := by simpa [PiLp.inner_apply, mul_comm] using hqT
    simp [Fin.sum_univ_four] at h1 h2
    apply Complex.ext <;> simp [conePoint, hT, Fin.sum_univ_four]
    · linarith
    · linarith
  have hsnd : ∀ i, (fderiv ℝ conifoldMap (q, T) (![(c • T, b), (0, e₁), (0, e₂)] i)).2 =
      quadricMatrix (![fun k => ((c * T k : ℝ) : ℂ) - (b k : ℂ) * Complex.I,
        fun k => -((e₁ k : ℂ) * Complex.I), fun k => -((e₂ k : ℂ) * Complex.I)] i) := by
    intro i
    rw [fderiv_conifoldMap_eq ha hT0 (hv i)]
    fin_cases i
    · simpa using fderiv_coneLift_snd (q := q) (a := c • T) hT hb
    · simpa using fderiv_coneLift_snd (q := q) (a := 0) hT hT1
    · simpa using fderiv_coneLift_snd (q := q) (a := 0) hT hT2
  rw [show ⇑(fderiv ℝ conifoldMap (q, T)) ∘ ![(c • T, b), (0, e₁), (0, e₂)] = fun i =>
      fderiv ℝ conifoldMap (q, T) (![(c • T, b), (0, e₁), (0, e₂)] i) from rfl,
    holomorphicVolume_eq_det (conifoldMap_mem ha hT0).1 (by rw [conifoldMap_eq ha hT0]; rfl) hw
    (fun i => fderiv_conifoldMap_mem ha hT0 (hv i)) hsnd]
  obtain ⟨B, hB⟩ : ∃ B : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)),
      ⇑B = ![q, T, e₁, e₂] :=
    ⟨OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge,
      OrthonormalBasis.coe_mk _ _⟩
  constructor
  · have hqb : ⟪q, b⟫ = -c := by
      have := hu.2
      simp [inner_smul_left, hT] at this
      linarith
    have hbk : ∀ k, b k = -c * q k + ⟪e₁, b⟫ * e₁ k + ⟪e₂, b⟫ * e₂ k := fun k => by
      conv_lhs => rw [← B.sum_repr' b]
      simp [Fin.sum_univ_four, hB, hb, hqb]
    obtain ⟨m₁, hm₁⟩ : ∃ m, m = ⟪e₁, b⟫ := ⟨_, rfl⟩
    obtain ⟨m₂, hm₂⟩ : ∃ m, m = ⟪e₂, b⟫ := ⟨_, rfl⟩
    rw [← hm₁, ← hm₂] at hbk
    simp [det_four_rows]
    rw [hbk 0, hbk 1, hbk 2, hbk 3]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  · intro hdet
    have hM : Matrix.of ![⇑q, ⇑T, ⇑e₁, ⇑e₂] * (Matrix.of ![⇑q, ⇑T, ⇑e₁, ⇑e₂]).transpose = 1 := by
      ext i j
      rw [Matrix.one_apply, ← o i j, Matrix.mul_apply]
      fin_cases i <;> fin_cases j <;>
        simp [PiLp.inner_apply, mul_comm, ← sq, EuclideanSpace.real_norm_sq_eq]
    have h := congrArg Matrix.det hM
    rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at h
    exact zero_ne_one h

end ConifoldTransition
