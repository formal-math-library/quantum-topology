import Canon.Lemmas.Links2.Proofs.Hyperbolic.ConvexHull
import Canon.Published2.Hyperbolic.IdealPrism
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Ideal prisms

The polyhedron `N_{α, β}` between two regular ideal `n`-gons, one of its sectors and the infinite
cone that replaces the sector are, in the coordinates `(x, y, t)` of hyperbolic 3-space, the sets
`UpperHalfSpace.parallelIdealPolygons`, `UpperHalfSpace.sectorOfParallelPolygons` and
`UpperHalfSpace.quadrilateralCone`.  They are the official ones for the angles of these polyhedra.
Only the distance of the two polygons is written differently.

* `prismHeight_eq`: the distances agree.
* `image_parallelIdealPolygons`: the polyhedra agree.
* `image_sectorOfParallelPolygons`, `image_quadrilateralCone`: the sectors and the cones agree.
-/

noncomputable section

open Published2.HermitianModel (toHermitian)
open Real Set
open UpperHalfSpace (hyperbolicHull parallelIdealPolygons parallelPolygonsHeight
  parallelPolygonsVertex sectorCone sectorOfParallelPolygons)
open scoped OnePoint

namespace Published2.Links.IdealPrism

open HyperbolicHull (toPair toHermitian_toPair idealPointMatrix_eq image_hyperbolicHull)

variable {n : ℕ} {α : ℝ}

/-- **The distances of the two polygons agree**, for the angles `α` between `π / n` and `π / 2`. -/
theorem prismHeight_eq (h1 : π / n < α) (h2 : α < π / 2) :
    Hyperbolic.prismHeight n α = parallelPolygonsHeight n α := by
  have hp : 0 ≤ π / n := by positivity
  set p := π / n with hp'
  have hA : 0 < sin (α + p) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hB : 0 < sin (α - p) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h3 : cos p ^ 2 - cos α ^ 2 = sin (α + p) * sin (α - p) := by
    rw [sin_add, sin_sub]
    linear_combination cos α ^ 2 * sin_sq_add_cos_sq p - cos p ^ 2 * sin_sq_add_cos_sq α
  have h4 : sin p * cos α = (sin (α + p) - sin (α - p)) / 2 := by
    rw [sin_add, sin_sub]
    ring
  have h5 : sinh (log (√(sin (α + p)) / √(sin (α - p)))) =
      sin p * cos α / √(cos p ^ 2 - cos α ^ 2) := by
    have hA' := sqrt_pos.2 hA
    have hB' := sqrt_pos.2 hB
    rw [sinh_log (div_pos hA' hB'), h3, h4, sqrt_mul hA.le, inv_div]
    field_simp
    rw [sq_sqrt hA.le, sq_sqrt hB.le]
  rw [parallelPolygonsHeight, ← hp', ← h5, arsinh_sinh, ← sqrt_div hA.le,
    log_sqrt (div_pos hA hB).le, mul_div_cancel₀ _ two_ne_zero, Hyperbolic.prismHeight]

/-- The hull of finitely many points, written in the official coordinates. -/
theorem image_hull {ι : Type*} [Fintype ι] {m : ι → Matrix (Fin 2) (Fin 2) ℂ}
    (y : ι → Hyperbolic.UpperHalfSpace ⊕ OnePoint ℂ)
    (h : ∀ i, m i = Sum.elim toHermitian Hyperbolic.idealPointMatrix (y i)) :
    toPair '' hyperbolicHull m = Hyperbolic.hull (range y) := by
  have h1 := image_hyperbolicHull fun i => Sum.map toPair.symm id (y i)
  have h2 : (fun i => Sum.elim UpperHalfSpace.hermitianMatrix UpperHalfSpace.idealPointMatrix
      (Sum.map toPair.symm id (y i))) = m := funext fun i => by
    rw [h]
    rcases y i with p | v
    · exact (toHermitian_toPair _).symm.trans (congrArg _ (toPair.apply_symm_apply p))
    · exact congrFun idealPointMatrix_eq v
  rw [← h2, h1]
  refine congrArg _ (congrArg range (funext fun i => ?_))
  rcases y i with p | v
  exacts [congrArg Sum.inl (toPair.apply_symm_apply p), rfl]

/-- **The polyhedra `N_{α, β}` agree**: the polyhedron between two regular ideal `n`-gons of the
proofs is the official one, for all `n` and all angles `α` between `π / n` and `π / 2`. -/
theorem image_parallelIdealPolygons (hn : n ≠ 0) (h1 : π / n < α) (h2 : α < π / 2) :
    toPair '' parallelIdealPolygons n α = Hyperbolic.idealPrism n α := by
  rw [parallelIdealPolygons, image_hull (fun i => .inr (parallelPolygonsVertex n α i.1 i.2 : ℂ))
    fun i => congrFun idealPointMatrix_eq _, Hyperbolic.idealPrism, prismHeight_eq h1 h2]
  have hω := Complex.isPrimitiveRoot_exp n hn
  refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨⟨l, j⟩, rfl⟩
    refine ⟨Complex.exp (2 * π * Complex.I / n) ^ (j : ℕ), ?_, ?_⟩
    · rw [pow_right_comm, hω.pow_eq_one, one_pow]
    · fin_cases l
      · exact .inl (by simp [parallelPolygonsVertex])
      · exact .inr (by simp [parallelPolygonsVertex])
  · rintro ⟨v, hv, h⟩
    have : NeZero n := ⟨hn⟩
    obtain ⟨j, hj, rfl⟩ := hω.eq_pow_of_pow_eq_one hv
    rcases h with rfl | rfl
    · exact ⟨(0, ⟨j, hj⟩), by simp [parallelPolygonsVertex]⟩
    · exact ⟨(1, ⟨j, hj⟩), by simp [parallelPolygonsVertex]⟩

/-- The Hermitian matrix of a point over `0`. -/
theorem toHermitian_mk {t : ℝ} (ht : 0 < t) :
    toHermitian (.mk 0 t ht) = !![(t : ℂ), 0; 0, ((t⁻¹ : ℝ) : ℂ)] := by
  have h := Complex.ofReal_ne_zero.2 ht.ne'
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toHermitian, sq, h]

/-- **The sectors `S_{α, β}` agree**, for all `n` and all angles `α` between `π / n` and `π / 2`. -/
theorem image_sectorOfParallelPolygons (h1 : π / n < α) (h2 : α < π / 2) :
    toPair '' sectorOfParallelPolygons n α = Hyperbolic.prismSector n α := by
  rw [Hyperbolic.prismSector, prismHeight_eq h1 h2]
  set t := parallelPolygonsHeight n α with ht
  set ω := Complex.exp (2 * π * Complex.I / n) with hω
  refine (image_hull ![.inl (.mk 0 (exp 0) (exp_pos 0)), .inl (.mk 0 (exp t) (exp_pos t)),
    .inr ((exp 0 : ℂ) : OnePoint ℂ), .inr ((exp 0 * ω : ℂ) : OnePoint ℂ),
    .inr ((exp t : ℂ) : OnePoint ℂ), .inr ((exp t * ω : ℂ) : OnePoint ℂ)] fun i => ?_).trans
      (congrArg _ ?_)
  · fin_cases i
    · simpa using (toHermitian_mk (exp_pos 0)).symm
    · exact (toHermitian_mk (exp_pos t)).symm
    · simpa using congrFun idealPointMatrix_eq ((1 : ℂ) : OnePoint ℂ)
    · simpa using congrFun idealPointMatrix_eq (ω : OnePoint ℂ)
    · exact congrFun idealPointMatrix_eq ((exp t : ℂ) : OnePoint ℂ)
    · exact congrFun idealPointMatrix_eq ((exp t * ω : ℂ) : OnePoint ℂ)
  · ext x
    simp only [Hyperbolic.sectorTriangle, Matrix.range_cons, Matrix.range_empty, union_empty,
      mem_union, mem_singleton_iff, mem_insert_iff, ← hω]
    tauto

/-- The infinite cones over the triangles that bound a sector agree. -/
theorem image_sectorCone (n : ℕ) (s : ℝ) : toPair '' sectorCone n (exp s) =
    Hyperbolic.hull (insert (.inr ∞) (Hyperbolic.sectorTriangle n s)) := by
  refine (image_hull ![.inr ∞, .inl (.mk 0 (exp s) (exp_pos s)), .inr ((exp s : ℂ) : OnePoint ℂ),
    .inr ((exp s * Complex.exp (2 * π * Complex.I / n) : ℂ) : OnePoint ℂ)] fun i => ?_).trans
      (congrArg _ ?_)
  · fin_cases i
    · exact congrFun idealPointMatrix_eq ∞
    · exact (toHermitian_mk (exp_pos s)).symm
    · exact congrFun idealPointMatrix_eq ((exp s : ℂ) : OnePoint ℂ)
    · exact congrFun idealPointMatrix_eq
        ((exp s * Complex.exp (2 * π * Complex.I / n) : ℂ) : OnePoint ℂ)
  · simp only [Hyperbolic.sectorTriangle, Matrix.range_cons, Matrix.range_empty, union_empty,
      singleton_union]

/-- **The cones `Q` that replace the sectors agree**, for all `n` and all angles `α` between `π / n`
and `π / 2`. -/
theorem image_quadrilateralCone (h1 : π / n < α) (h2 : α < π / 2) :
    toPair '' UpperHalfSpace.quadrilateralCone n α = Hyperbolic.quadrilateralCone n α := by
  rw [UpperHalfSpace.quadrilateralCone, image_sdiff toPair.injective, image_union,
    image_sectorOfParallelPolygons h1 h2, image_sectorCone, ← exp_zero, image_sectorCone,
    ← prismHeight_eq h1 h2, Hyperbolic.quadrilateralCone]

end Published2.Links.IdealPrism

end
