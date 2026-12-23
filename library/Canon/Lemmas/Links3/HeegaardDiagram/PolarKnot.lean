/-
The height of the three-sphere and a great circle through its poles.
-/
import Canon.Lemmas.Links3.HeegaardDiagram.PairGradientLike
import Canon.Lemmas.Links3.HeegaardDiagram.PolarMorse

/-!
# The height of the three-sphere and a great circle through its poles

The height of the sphere and the polar field are a Heegaard flow without critical points of index
one and two.  Two of its trajectories from the south pole to the north pole make up a great circle,
which meets the equator at two points.
-/

open FloerAnalysis Manifold Set
open scoped Manifold

noncomputable section

namespace Published3.Links.PolarFlow

/-- The height and the polar field are a Heegaard flow. -/
theorem isHeegaardFlow_height :
    Published2.Morse.IsHeegaardFlow height (SphereVectorField.field V) :=
  HeegaardDiagram.isHeegaardFlow_of_pair (isSelfIndexingPair_height Fin.elim0 Fin.elim0)

/-- The critical points of the height are the two poles. -/
theorem setOf_isCriticalPoint_height :
    {p | IsCriticalPoint (𝓡 3) height p ∧ morseIndexB (𝓡 3) height p = 0} =
        {point 0 (-1) (by norm_num)} ∧
      {p | IsCriticalPoint (𝓡 3) height p ∧ morseIndexB (𝓡 3) height p = 1} = ∅ ∧
      {p | IsCriticalPoint (𝓡 3) height p ∧ morseIndexB (𝓡 3) height p = 2} = ∅ ∧
      {p | IsCriticalPoint (𝓡 3) height p ∧ morseIndexB (𝓡 3) height p = 3} =
        {point 0 1 (by norm_num)} := by
  have h := HeegaardDiagram.setOf_isCriticalPoint_of_pair
    (isSelfIndexingPair_height Fin.elim0 Fin.elim0)
  rwa [range_eq_empty] at h

/-- The level `3 / 2` of the height is the equator. -/
theorem height_eq_iff (x : S3) : height x = 3 / 2 ↔ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by
  rw [le_antisymm_iff, le_antisymm_iff]
  exact and_congr (profile_le_iff (coord_mem x)).1 (profile_le_iff (coord_mem x)).2

/-- The trajectory through `(s, 0, 0, 0)` meets the equator there alone. -/
theorem height_curve_eq_iff {s : ℝ} (hs : s ^ 2 = 1) {t : ℝ} :
    height (curve s hs t) = 3 / 2 ↔ t = 0 := by
  rw [height_eq_iff, show (curve s hs t : EuclideanSpace ℝ (Fin 4)) 3 = Real.tanh t from rfl,
    Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff, or_iff_left (Real.cosh_pos t).ne',
    Real.sinh_eq_zero]

/-- The poles do not lie on the equator. -/
theorem height_pole_ne : height (point 0 (-1) (by norm_num)) ≠ 3 / 2 ∧
    height (point 0 1 (by norm_num)) ≠ 3 / 2 :=
  ⟨fun h => neg_ne_zero.2 one_ne_zero ((height_eq_iff _).1 h),
    fun h => one_ne_zero ((height_eq_iff _).1 h)⟩

/-- The numbers `1` and `-1` have the square one. -/
theorem sq_eq_one (i : Fin 2) : (![1, -1] i : ℝ) ^ 2 = 1 := by fin_cases i <;> norm_num

/-- The poles and the two trajectories through `(± 1, 0, 0, 0)` meet the equator at these points. -/
theorem greatCircle_inter : ({point 0 (-1) (by norm_num), point 0 1 (by norm_num)} ∪
    ⋃ i, range (curve _ (sq_eq_one i))) ∩ {x | height x = 3 / 2} =
      {curve _ (sq_eq_one 0) 0, curve _ (sq_eq_one 1) 0} := by
  ext x
  constructor
  · rintro ⟨(rfl | rfl) | hx, h⟩
    · exact absurd h height_pole_ne.1
    · exact absurd h height_pole_ne.2
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      rw [(height_curve_eq_iff _).1 h]
      fin_cases i
      exacts [Or.inl rfl, Or.inr rfl]
  · rintro (rfl | rfl)
    exacts [⟨Or.inr (mem_iUnion.2 ⟨0, 0, rfl⟩), (height_curve_eq_iff _).2 rfl⟩,
      ⟨Or.inr (mem_iUnion.2 ⟨1, 0, rfl⟩), (height_curve_eq_iff _).2 rfl⟩]

/-- The two points are different. -/
theorem curve_zero_ne : curve _ (sq_eq_one 0) 0 ≠ curve _ (sq_eq_one 1) 0 := fun h => by
  have h0 := congrArg (fun x : S3 => (x : EuclideanSpace ℝ (Fin 4)) 0) h
  norm_num [curve, point] at h0

end Published3.Links.PolarFlow
