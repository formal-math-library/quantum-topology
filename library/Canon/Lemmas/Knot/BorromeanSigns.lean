/-
The complement of the Borromean rings in the 3-sphere as eight closed copies of an octant.
-/
import Canon.Lemmas.Knot.BorromeanRings
import Canon.Knot.Complement

/-!
# Eight copies of an octant cover the complement of the Borromean rings

The three curves of the Borromean rings on the unit sphere of `ℝ⁴` are invariant under the eight
changes of sign of the first three coordinates, and every point of the sphere is carried into
the octant, where these coordinates are not negative, by one of them.  So the octant without the
link is mapped onto the complement of the link by the eight changes of sign; each of these maps
is continuous and closed, and two of them send two points to the same point exactly when the
points are equal and lie on the great spheres `x_i = 0` for the signs in which the two maps
differ.

* `Knot.signFlipVec_apply_castSucc`, `Knot.signFlipVec_signFlipVec`,
  `Knot.continuous_signFlipVec`: coordinates of the change of signs; it is a continuous
  involution.
* `Knot.isClosed_octant`: the octant is closed in the sphere.
* `Knot.exists_closed_cover_complement`: the eight closed maps from the octant without the link
  onto the complement of the link, and their coincidences.
-/

open Metric

namespace Knot

/-- At each of the first three places, `signFlipVec ε` multiplies the coordinate by the sign
`ε i`. -/
theorem signFlipVec_apply_castSucc (ε : Fin 3 → ℤˣ) (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    signFlipVec ε y i.castSucc = ((ε i : ℤ) : ℝ) * y i.castSucc := by
  fin_cases i <;> rfl

/-- Two points of `ℝ⁴` are equal when their first three coordinates and their last coordinates
agree. -/
theorem euclideanSpace_four_ext {y y' : EuclideanSpace ℝ (Fin 4)}
    (h : ∀ i : Fin 3, y i.castSucc = y' i.castSucc) (h3 : y 3 = y' 3) : y = y' := by
  ext j
  exact Fin.lastCases h3 h j

/-- Changing the signs twice by the same vector of signs gives the point back. -/
theorem signFlipVec_signFlipVec (ε : Fin 3 → ℤˣ) (y : EuclideanSpace ℝ (Fin 4)) :
    signFlipVec ε (signFlipVec ε y) = y := by
  refine euclideanSpace_four_ext (fun i => ?_) rfl
  rw [signFlipVec_apply_castSucc, signFlipVec_apply_castSucc, ← mul_assoc, ← Int.cast_mul,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]

/-- The change of signs is continuous. -/
theorem continuous_signFlipVec (ε : Fin 3 → ℤˣ) : Continuous (signFlipVec ε) := by
  unfold signFlipVec
  fun_prop

/-- The octant is a closed subset of the sphere. -/
theorem isClosed_octant : IsClosed octant := by
  have h : octant = ⋂ i : Fin 3, {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      0 ≤ (y : EuclideanSpace ℝ (Fin 4)) i.castSucc} := by
    ext y
    simp [octant]
  rw [h]
  exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)

/-- **The complement of the Borromean rings is covered by eight closed copies of an octant.**
For each vector `ε` of three signs, changing the signs of the first three coordinates by `ε` maps
the octant without the link continuously onto a closed part of the complement of the link, by a
closed map; the eight images cover the complement; and the images of `p` under `ε` and of `p'`
under `ε'` agree exactly when `p = p'` and each coordinate of `p` at which `ε` and `ε'` differ
vanishes. -/
theorem exists_closed_cover_complement :
    ∃ h : (Fin 3 → ℤˣ) → ↥(octant \ borromeanRings.carrier) → ↥borromeanRings.complement,
      (∀ ε, Continuous (h ε)) ∧ (∀ ε, IsClosedMap (h ε)) ∧ (∀ y, ∃ ε p, h ε p = y) ∧
      ∀ ε ε' p p', h ε p = h ε' p' ↔
        (p = p' ∧ ∀ i : Fin 3, ε i ≠ ε' i →
          ((p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) i.castSucc
            = 0) := by
  -- the change of signs as a map of the sphere
  let S : (Fin 3 → ℤˣ) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun ε y =>
    ⟨signFlipVec ε y, by
      rw [mem_sphere_zero_iff_norm, norm_signFlipVec]
      exact mem_sphere_zero_iff_norm.1 y.2⟩
  have hSS : ∀ ε y, S ε (S ε y) = y := fun ε y => Subtype.ext (signFlipVec_signFlipVec ε y)
  have hScont : ∀ ε, Continuous (S ε) := fun ε =>
    ((continuous_signFlipVec ε).comp continuous_subtype_val).subtype_mk _
  -- the link is invariant
  have hScar : ∀ ε y, y ∈ borromeanRings.carrier → S ε y ∈ borromeanRings.carrier := by
    intro ε y hy
    rw [mem_carrier_borromeanRings_iff] at hy ⊢
    obtain ⟨i, θ, hθ⟩ := hy
    obtain ⟨θ', hθ'⟩ := exists_signFlipVec_borromeanCurve ε i θ
    refine ⟨i, θ', ?_⟩
    show signFlipVec ε (y : EuclideanSpace ℝ (Fin 4)) = _
    rw [hθ, hθ']
  have hScar' : ∀ ε y, y ∉ borromeanRings.carrier → S ε y ∉ borromeanRings.carrier :=
    fun ε y hy h => hy (hSS ε y ▸ hScar ε _ h)
  refine ⟨fun ε p => ⟨S ε p.1, hScar' ε p.1 p.2.2⟩, fun ε => ?_, fun ε => ?_, fun y => ?_,
    fun ε ε' p p' => ?_⟩
  · exact ((hScont ε).comp continuous_subtype_val).subtype_mk _
  · intro K hK
    obtain ⟨K₀, hK₀, rfl⟩ := isClosed_induced_iff.1 hK
    have himg : (fun p : ↥(octant \ borromeanRings.carrier) =>
        (⟨S ε p.1, hScar' ε p.1 p.2.2⟩ : ↥borromeanRings.complement)) '' (Subtype.val ⁻¹' K₀) =
        (fun y : ↥borromeanRings.complement => S ε y.1) ⁻¹' (K₀ ∩ octant) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        show S ε (S ε p.1) ∈ K₀ ∩ octant
        rw [hSS]
        exact ⟨hp, p.2.1⟩
      · intro hy
        exact ⟨⟨S ε y.1, hy.2, hScar' ε y.1 y.2⟩, hy.1, Subtype.ext (hSS ε y.1)⟩
    rw [himg]
    exact (hK₀.inter isClosed_octant).preimage ((hScont ε).comp continuous_subtype_val)
  · classical
    let ε : Fin 3 → ℤˣ := fun i =>
      if 0 ≤ (y.1 : EuclideanSpace ℝ (Fin 4)) i.castSucc then 1 else -1
    refine ⟨ε, ⟨S ε y.1, fun i => ?_, hScar' ε y.1 y.2⟩, Subtype.ext (hSS ε y.1)⟩
    show 0 ≤ signFlipVec ε (y.1 : EuclideanSpace ℝ (Fin 4)) i.castSucc
    rw [signFlipVec_apply_castSucc]
    by_cases hi : 0 ≤ (y.1 : EuclideanSpace ℝ (Fin 4)) i.castSucc
    · simp [ε, hi]
    · simpa [ε, hi] using (not_le.1 hi).le
  · constructor
    · intro heq
      have hv : signFlipVec ε (p.1 : EuclideanSpace ℝ (Fin 4)) =
          signFlipVec ε' (p'.1 : EuclideanSpace ℝ (Fin 4)) :=
        congrArg (fun y : ↥borromeanRings.complement =>
          ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) heq
      have hc : ∀ i : Fin 3, ((ε i : ℤ) : ℝ) * (p.1 : EuclideanSpace ℝ (Fin 4)) i.castSucc =
          ((ε' i : ℤ) : ℝ) * (p'.1 : EuclideanSpace ℝ (Fin 4)) i.castSucc := fun i => by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i.castSucc) hv
        simpa only [signFlipVec_apply_castSucc] using h
      have h3 : (p.1 : EuclideanSpace ℝ (Fin 4)) 3 = (p'.1 : EuclideanSpace ℝ (Fin 4)) 3 := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) hv
        exact h
      have hpp : ∀ i : Fin 3, (p.1 : EuclideanSpace ℝ (Fin 4)) i.castSucc =
          (p'.1 : EuclideanSpace ℝ (Fin 4)) i.castSucc := fun i => by
        have h0 := p.2.1 i
        have h0' := p'.2.1 i
        have h := hc i
        rcases Int.units_eq_one_or (ε i) with h1 | h1 <;>
          rcases Int.units_eq_one_or (ε' i) with h2 | h2 <;>
          simp only [h1, h2, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul,
            neg_mul] at h <;> linarith
      refine ⟨Subtype.ext (Subtype.ext (euclideanSpace_four_ext hpp h3)), fun i hi => ?_⟩
      have h := hc i
      rw [← hpp i] at h
      rcases Int.units_eq_one_or (ε i) with h1 | h1 <;>
        rcases Int.units_eq_one_or (ε' i) with h2 | h2
      · exact absurd (h1.trans h2.symm) hi
      · simp only [h1, h2, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul,
          neg_mul] at h
        linarith
      · simp only [h1, h2, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul,
          neg_mul] at h
        linarith
      · exact absurd (h1.trans h2.symm) hi
    · rintro ⟨rfl, hi⟩
      refine Subtype.ext (Subtype.ext (euclideanSpace_four_ext (fun i => ?_) rfl))
      show signFlipVec ε _ i.castSucc = signFlipVec ε' _ i.castSucc
      rw [signFlipVec_apply_castSucc, signFlipVec_apply_castSucc]
      by_cases h : ε i = ε' i
      · rw [h]
      · rw [hi i h, mul_zero, mul_zero]

end Knot
