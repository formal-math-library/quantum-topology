/-
Three links whose vertical projections fail to be regular, each for one reason only.
-/
import Canon.Diagram.Projection
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.StandardCurves
import Canon.Published2.LinkProjection.Crossings

/-!
# Links without a regular vertical projection

* `Published3.LinkProjection.cuspKnot`: a knot over an embedded plane curve with two cusps.
* `Published3.LinkProjection.tangentLink`: two horizontal circles at different heights over two
  circles of the plane that touch from outside.
* `Published3.LinkProjection.roseKnot`: a knot over the rose with three petals, whose only multiple
  point is a triple point.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3.LinkProjection

/-- The velocity of a plane curve with differentiable coordinates. -/
theorem deriv_vertProj_mk {f : ℝ → EuclideanSpace ℝ (Fin 3)} {t x y z : ℝ}
    (h : HasDerivAt f (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) t) :
    deriv (fun s => Diagram.vertProj (f s)) t = !₂[x, y] := by
  rw [Diagram.deriv_vertProj_comp h.differentiableAt, h.deriv]
  rfl

/-- Two points of the plane are equal when their coordinates are. -/
theorem mk_eq_mk_iff {a b c d : ℝ} :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) = !₂[c, d] ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h,
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The origin of the plane. -/
theorem mk_zero_zero : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
  ext i
  fin_cases i <;> rfl

/-- Two vectors of the plane with nonzero determinant are linearly independent. -/
theorem linearIndependent_of_det_ne_zero {a b c d : ℝ} (h : a * d - b * c ≠ 0) :
    LinearIndependent ℝ ![(!₂[a, b] : EuclideanSpace ℝ (Fin 2)), !₂[c, d]] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 : s * a + t * c = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hst
  have h1 : s * b + t * d = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hst
  constructor
  · refine (mul_eq_zero.1 ?_).resolve_right h
    linear_combination d * h0 - c * h1
  · refine (mul_eq_zero.1 ?_).resolve_right h
    linear_combination a * h1 - b * h0

/-- A link has two different points over the point `p` of the plane exactly if two of its branches
meet there. -/
theorem nontrivial_over_iff {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {p : EuclideanSpace ℝ (Fin 2)} :
    {x ∈ L.carrier | Diagram.vertProj x = p}.Nontrivial ↔
      ∃ i j s t, Diagram.vertProj (L i s) = p ∧ Diagram.vertProj (L j t) = p ∧ L i s ≠ L j t := by
  constructor
  · rintro ⟨x, ⟨hx, hs⟩, y, ⟨hy, ht⟩, hne⟩
    obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hx
    obtain ⟨j, t, rfl⟩ := Set.mem_iUnion.1 hy
    exact ⟨i, j, s, t, hs, ht, hne⟩
  · rintro ⟨i, j, s, t, hs, ht, hne⟩
    exact ⟨L i s, ⟨Set.mem_iUnion.2 ⟨i, s, rfl⟩, hs⟩, L j t, ⟨Set.mem_iUnion.2 ⟨j, t, rfl⟩, ht⟩, hne⟩

/-- The crossing points of a projection are the points over which the projected set has several
points. -/
theorem mem_crossings_iff {M F : Type*} {f : M → F} {K : Set M} {p : F} :
    p ∈ Published2.LinkProjection.crossings f K ↔ {x ∈ K | f x = p}.Nontrivial :=
  ⟨fun ⟨x, hx, y, hy, hne, hs, ht⟩ => ⟨x, ⟨hx, hs⟩, y, ⟨hy, ht⟩, hne⟩,
    fun ⟨x, ⟨hx, hs⟩, y, ⟨hy, ht⟩, hne⟩ => ⟨x, hx, y, hy, hne, hs, ht⟩⟩

/-- The crossing points of the vertical projection of a link are the points where two of its
branches meet. -/
theorem mem_crossings_vertProj_iff {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ Published2.LinkProjection.crossings Diagram.vertProj L.carrier ↔
      ∃ i j s t, Diagram.vertProj (L i s) = p ∧ Diagram.vertProj (L j t) = p ∧ L i s ≠ L j t :=
  mem_crossings_iff.trans nontrivial_over_iff

/-! ### A knot with cusps -/

/-- The curve `t ↦ (cos t, sin³ t, sin t)`. -/
def cuspCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos t, Real.sin t ^ 3, Real.sin t]

theorem contDiff_cuspCurve : ContDiff ℝ ∞ cuspCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin.pow 3
  · exact Real.contDiff_sin

theorem periodic_cuspCurve : Function.Periodic cuspCurve (2 * Real.pi) := by
  intro t
  simp only [cuspCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem hasDerivAt_cuspCurve (t : ℝ) : HasDerivAt cuspCurve
    (!₂[-Real.sin t, 3 * Real.sin t ^ 2 * Real.cos t, Real.cos t] : EuclideanSpace ℝ (Fin 3))
    t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · have h := (Real.hasDerivAt_sin t).fun_pow 3
    norm_num at h
    exact h
  · exact Real.hasDerivAt_sin t

theorem deriv_cuspCurve_ne_zero (t : ℝ) : deriv cuspCurve t ≠ 0 := by
  rw [(hasDerivAt_cuspCurve t).deriv]
  intro h
  have h0 : -Real.sin t = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h2 : Real.cos t = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- Points of the cusped curve with the same vertical projection have the same parameter, up to the
period. -/
theorem exists_int_of_vertProj_cuspCurve_eq {s t : ℝ}
    (h : Diagram.vertProj (cuspCurve s) = Diagram.vertProj (cuspCurve t)) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨h0, h1⟩ : Real.cos s = Real.cos t ∧ Real.sin s ^ 3 = Real.sin t ^ 3 := mk_eq_mk_iff.1 h
  have h2 : Real.sin s = Real.sin t := (Odd.strictMono_pow (by decide : Odd 3)).injective h1
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h2

/-- The knot `t ↦ (cos t, sin³ t, sin t)`.  Its vertical projection is injective and has a cusp
at each of the points `(1, 0)` and `(-1, 0)`. -/
def cuspKnot : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => cuspCurve) (fun _ => contDiff_cuspCurve)
    (fun _ => periodic_cuspCurve) (fun _ => deriv_cuspCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j,
      exists_int_of_vertProj_cuspCurve_eq (congrArg Diagram.vertProj h)⟩)

theorem cuspKnot_apply (i : Fin 1) (t : ℝ) : cuspKnot i t = cuspCurve t := rfl

/-- No two points of the cusped knot have the same vertical projection. -/
theorem not_nontrivial_over_cuspKnot (p : EuclideanSpace ℝ (Fin 2)) :
    ¬ {x ∈ cuspKnot.carrier | Diagram.vertProj x = p}.Nontrivial := by
  intro hp
  obtain ⟨i, j, s, t, h1, h2, h3⟩ := nontrivial_over_iff.1 hp
  exact h3 (Diagram.PlaneDiagram.link_apply_eq_of_sameParam cuspKnot ⟨Subsingleton.elim i j,
    exists_int_of_vertProj_cuspCurve_eq (h1.trans h2.symm)⟩)

/-! ### Two circles that touch in the projection -/

/-- The circle `t ↦ (cos t, sin t, 0)`, for `i = 0`, and the circle `t ↦ (2 + cos t, sin t, 1)`,
for `i = 1`. -/
def tangentCurve (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * (i : ℕ) + Real.cos t, Real.sin t, (i : ℕ)]

theorem contDiff_tangentCurve (i : Fin 2) : ContDiff ℝ ∞ (tangentCurve i) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact contDiff_const.add Real.contDiff_cos
  · exact Real.contDiff_sin
  · exact contDiff_const

theorem periodic_tangentCurve (i : Fin 2) :
    Function.Periodic (tangentCurve i) (2 * Real.pi) := by
  intro t
  simp only [tangentCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem hasDerivAt_tangentCurve (i : Fin 2) (t : ℝ) : HasDerivAt (tangentCurve i)
    (!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro k
  fin_cases k
  · exact (Real.hasDerivAt_cos t).const_add _
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_const t _

theorem deriv_tangentCurve_ne_zero (i : Fin 2) (t : ℝ) : deriv (tangentCurve i) t ≠ 0 := by
  rw [(hasDerivAt_tangentCurve i t).deriv]
  intro h
  have h0 : -Real.sin t = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 : Real.cos t = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem tangentCurve_injective {i j : Fin 2} {s t : ℝ} (h : tangentCurve i s = tangentCurve j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : 2 * ((i : ℕ) : ℝ) + Real.cos s = 2 * ((j : ℕ) : ℝ) + Real.cos t :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 : Real.sin s = Real.sin t := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  have h3 : i = j := Fin.ext (Nat.cast_injective h2)
  rw [h2] at h0
  exact ⟨h3, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) h1⟩

/-- The link of the two circles `t ↦ (cos t, sin t, 0)` and `t ↦ (2 + cos t, sin t, 1)`.  Their
vertical projections touch at the point `(1, 0)` and have no other common point. -/
def tangentLink : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Knot.Link.ofContDiff tangentCurve contDiff_tangentCurve periodic_tangentCurve
    deriv_tangentCurve_ne_zero fun _ _ _ _ h => tangentCurve_injective h

theorem tangentLink_apply (i : Fin 2) (t : ℝ) : tangentLink i t = tangentCurve i t := rfl

/-- The two circles have points over `(1, 0)`, these are different, and the velocities of the
projections there are linearly dependent. -/
theorem tangentLink_touch :
    Diagram.vertProj (tangentLink 0 0) = !₂[1, 0] ∧
      Diagram.vertProj (tangentLink 1 Real.pi) = !₂[1, 0] ∧
      tangentLink 0 0 ≠ tangentLink 1 Real.pi ∧
      ¬ LinearIndependent ℝ ![deriv (fun t => Diagram.vertProj (tangentLink 0 t)) 0,
        deriv (fun t => Diagram.vertProj (tangentLink 1 t)) Real.pi] := by
  refine ⟨mk_eq_mk_iff.2 ⟨?_, Real.sin_zero⟩, mk_eq_mk_iff.2 ⟨?_, Real.sin_pi⟩, fun h => ?_, ?_⟩
  · show 2 * (((0 : Fin 2) : ℕ) : ℝ) + Real.cos 0 = 1
    rw [Real.cos_zero]
    norm_num
  · show 2 * (((1 : Fin 2) : ℕ) : ℝ) + Real.cos Real.pi = 1
    rw [Real.cos_pi]
    norm_num
  · exact absurd (tangentCurve_injective h).1 (by decide)
  · show ¬ LinearIndependent ℝ ![deriv (fun t => Diagram.vertProj (tangentCurve 0 t)) 0,
        deriv (fun t => Diagram.vertProj (tangentCurve 1 t)) Real.pi]
    rw [deriv_vertProj_mk (hasDerivAt_tangentCurve 0 0),
      deriv_vertProj_mk (hasDerivAt_tangentCurve 1 Real.pi), LinearIndependent.pair_iff]
    intro h
    have h1 := (h 1 1 (by
      ext i
      fin_cases i
      · simp
      · simp)).1
    exact one_ne_zero h1

/-- The circles have no common point in the projection except `(1, 0)`, over which lie exactly two
points of the link. -/
theorem tangentLink_over {p : EuclideanSpace ℝ (Fin 2)}
    (hp : {x ∈ tangentLink.carrier | Diagram.vertProj x = p}.Nontrivial) :
    p = !₂[1, 0] ∧ {x ∈ tangentLink.carrier | Diagram.vertProj x = p} =
      {!₂[1, 0, 0], !₂[1, 0, 1]} := by
  have key : ∀ {i j : Fin 2} {s t : ℝ}, i ≠ j →
      Diagram.vertProj (tangentLink i s) = Diagram.vertProj (tangentLink j t) →
      tangentLink i s = !₂[1, 0, ((i : ℕ) : ℝ)] := by
    intro i j s t hij h
    obtain ⟨h0, h1⟩ : 2 * ((i : ℕ) : ℝ) + Real.cos s = 2 * ((j : ℕ) : ℝ) + Real.cos t ∧
      Real.sin s = Real.sin t := mk_eq_mk_iff.1 h
    have h2 : 2 * ((i : ℕ) : ℝ) + Real.cos s = 1 := by
      have hs := Real.cos_le_one s
      have hs' := Real.neg_one_le_cos s
      have ht := Real.cos_le_one t
      have ht' := Real.neg_one_le_cos t
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · norm_num at h0 ⊢
        linarith
      · norm_num at h0 ⊢
        linarith
      · exact absurd rfl hij
    have h3 : Real.sin s = 0 := by
      have h4 := Real.sin_sq_add_cos_sq s
      have h5 : Real.cos s ^ 2 = 1 := by
        fin_cases i
        · norm_num at h2
          rw [h2]
          norm_num
        · norm_num at h2
          rw [show Real.cos s = -1 by linarith]
          norm_num
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    rw [tangentLink_apply, tangentCurve, h2, h3]
  obtain ⟨i, j, s, t, h1, h2, h3⟩ := nontrivial_over_iff.1 hp
  have hij : i ≠ j := by
    rintro rfl
    exact h3 (Diagram.eq_of_vertProj_eq_of_apply_two_eq (h1.trans h2.symm) rfl)
  have h6 : p = !₂[1, 0] := by
    rw [← h1, key hij (h1.trans h2.symm)]
    rfl
  refine ⟨h6, ?_⟩
  have ht : ∀ (k : Fin 2) (u : ℝ), Diagram.vertProj (tangentLink k u) = p →
      tangentLink k u = !₂[1, 0, ((k : ℕ) : ℝ)] := by
    intro k u hu
    by_cases hk : k = i
    · exact key (hk ▸ hij) (hu.trans h2.symm)
    · exact key hk (hu.trans h1.symm)
  ext x
  constructor
  · rintro ⟨hx, hxp⟩
    obtain ⟨k, u, rfl⟩ := Set.mem_iUnion.1 hx
    have h7 := ht k u hxp
    show tangentLink k u ∈ _
    rw [h7]
    fin_cases k
    · exact Or.inl (by norm_num)
    · exact Or.inr (by norm_num)
  · have h8 := ht 0 0 (h6 ▸ tangentLink_touch.1)
    have h9 := ht 1 Real.pi (h6 ▸ tangentLink_touch.2.1)
    norm_num at h8 h9
    rintro (rfl | rfl)
    · exact ⟨Set.mem_iUnion.2 ⟨0, 0, h8⟩, h6 ▸ rfl⟩
    · exact ⟨Set.mem_iUnion.2 ⟨1, Real.pi, h9⟩, h6 ▸ rfl⟩

/-! ### A knot with a triple point -/

/-- The curve `t ↦ (cos 2t + cos t, sin 2t - sin t, sin t)`, written with `cos t` and `sin t`. -/
def roseCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * Real.cos t ^ 2 - 1 + Real.cos t, 2 * Real.sin t * Real.cos t - Real.sin t, Real.sin t]

theorem contDiff_roseCurve : ContDiff ℝ ∞ roseCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact ((contDiff_const.mul (Real.contDiff_cos.pow 2)).sub contDiff_const).add Real.contDiff_cos
  · exact ((contDiff_const.mul Real.contDiff_sin).mul Real.contDiff_cos).sub Real.contDiff_sin
  · exact Real.contDiff_sin

theorem periodic_roseCurve : Function.Periodic roseCurve (2 * Real.pi) := by
  intro t
  simp only [roseCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem hasDerivAt_roseCurve (t : ℝ) : HasDerivAt roseCurve
    (!₂[-(4 * Real.cos t * Real.sin t) - Real.sin t,
      2 * Real.cos t ^ 2 - 2 * Real.sin t ^ 2 - Real.cos t, Real.cos t] :
      EuclideanSpace ℝ (Fin 3)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · have h := ((((Real.hasDerivAt_cos t).fun_pow 2).const_mul 2).sub_const 1).add
      (Real.hasDerivAt_cos t)
    refine h.congr_deriv ?_
    norm_num
    ring
  · have h := (((Real.hasDerivAt_sin t).const_mul 2).mul (Real.hasDerivAt_cos t)).sub
      (Real.hasDerivAt_sin t)
    refine h.congr_deriv ?_
    norm_num
    ring
  · exact Real.hasDerivAt_sin t

/-- The planar part of the velocity of the rose vanishes nowhere. -/
theorem planar_velocity_roseCurve_ne_zero (t : ℝ) :
    ¬ (-(4 * Real.cos t * Real.sin t) - Real.sin t = 0 ∧
      2 * Real.cos t ^ 2 - 2 * Real.sin t ^ 2 - Real.cos t = 0) := by
  rintro ⟨h0, h1⟩
  have h := Real.sin_sq_add_cos_sq t
  have h3 : Real.sin t * (4 * Real.cos t + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · rw [h4] at h h1
    nlinarith
  · have h5 : Real.cos t = -1 / 4 := by linarith
    rw [h5] at h h1
    nlinarith

theorem deriv_roseCurve_ne_zero (t : ℝ) : deriv roseCurve t ≠ 0 := by
  rw [(hasDerivAt_roseCurve t).deriv]
  intro h
  exact planar_velocity_roseCurve_ne_zero t
    ⟨congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h,
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h⟩

/-- The parameters over a multiple point of the rose: `cos t = -1`, or `cos t = 1 / 2`. -/
def IsRoseCentre (t : ℝ) : Prop :=
  (Real.cos t = -1 ∧ Real.sin t = 0) ∨ (Real.cos t = 1 / 2 ∧ Real.sin t ^ 2 = 3 / 4)

/-- The algebra behind the multiple points of the rose, with `(a, b)` and `(c, d)` for the cosine
and the sine of the two parameters. -/
theorem rose_algebra {a b c d : ℝ} (hs : b ^ 2 + a ^ 2 = 1) (ht : d ^ 2 + c ^ 2 = 1)
    (h0 : 2 * a ^ 2 - 1 + a = 2 * c ^ 2 - 1 + c) (h1 : 2 * b * a - b = 2 * d * c - d)
    (hne : b ≠ d ∨ a ≠ c) : (a = -1 ∧ b = 0) ∨ (a = 1 / 2 ∧ b ^ 2 = 3 / 4) := by
  have key : a = c → (a = -1 ∧ b = 0) ∨ (a = 1 / 2 ∧ b ^ 2 = 3 / 4) := by
    rintro rfl
    have hbd : b ≠ d := hne.resolve_right fun h => h rfl
    have h2 : b + d = 0 := by
      have h3 : (b - d) * (b + d) = 0 := by linarith [hs, ht, (by ring : (b - d) * (b + d) = b ^ 2 - d ^ 2)]
      exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hbd)
    have h4 : b * (2 * a - 1) = 0 := by
      have h5 : d = -b := by linarith
      rw [h5] at h1
      linarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact absurd (by linarith : b = d) hbd
    · have h6 : a = 1 / 2 := by linarith
      refine Or.inr ⟨h6, ?_⟩
      rw [h6] at hs
      linarith
  have h2 : (a - c) * (2 * a + 2 * c + 1) = 0 := by linear_combination h0
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact key (by linarith)
  · have hc : c = -1 / 2 - a := by linarith
    have h4 : (1 + a) * ((1 - 2 * a) * (2 + 8 * a)) = 0 := by
      have h5 : (b * (2 * a - 1)) ^ 2 = (d * (2 * c - 1)) ^ 2 := by
        congr 1
        linarith
      have hb : b ^ 2 = 1 - a ^ 2 := by linarith
      have hd : d ^ 2 = 1 - c ^ 2 := by linarith
      rw [mul_pow, mul_pow, hb, hd, hc] at h5
      linear_combination -h5
    rcases mul_eq_zero.1 h4 with h5 | h5
    · have ha : a = -1 := by linarith
      refine Or.inl ⟨ha, ?_⟩
      rw [ha] at hs
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
    · rcases mul_eq_zero.1 h5 with h6 | h6
      · have ha : a = 1 / 2 := by linarith
        refine Or.inr ⟨ha, ?_⟩
        rw [ha] at hs
        linarith
      · exact key (by linarith)

/-- Two different points of the rose with the same vertical projection lie over the origin: both
have a parameter with `cos = -1`, or with `cos = 1 / 2`. -/
theorem isRoseCentre_of_vertProj_eq {s t : ℝ}
    (h : Diagram.vertProj (roseCurve s) = Diagram.vertProj (roseCurve t))
    (hne : Real.sin s ≠ Real.sin t ∨ Real.cos s ≠ Real.cos t) :
    IsRoseCentre s ∧ IsRoseCentre t := by
  obtain ⟨h0, h1⟩ := mk_eq_mk_iff.1 h
  exact ⟨rose_algebra (Real.sin_sq_add_cos_sq s) (Real.sin_sq_add_cos_sq t) h0 h1 hne,
    rose_algebra (Real.sin_sq_add_cos_sq t) (Real.sin_sq_add_cos_sq s) h0.symm h1.symm
      (hne.imp Ne.symm Ne.symm)⟩

/-- The points of the rose with such a parameter lie over the origin. -/
theorem IsRoseCentre.vertProj_eq {t : ℝ} (h : IsRoseCentre t) :
    Diagram.vertProj (roseCurve t) = !₂[0, 0] := by
  refine mk_eq_mk_iff.2 ?_
  show 2 * Real.cos t ^ 2 - 1 + Real.cos t = 0 ∧ 2 * Real.sin t * Real.cos t - Real.sin t = 0
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]
    norm_num
  · rw [h0]
    constructor
    · norm_num
    · ring

/-- Two such points with the same height have the same cosine. -/
theorem IsRoseCentre.cos_eq {s t : ℝ} (hs : IsRoseCentre s) (ht : IsRoseCentre t)
    (h : Real.sin s = Real.sin t) : Real.cos s = Real.cos t := by
  rcases hs with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases ht with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h0, h2]
  · rw [← h, h1] at h3
    norm_num at h3
  · rw [h, h3] at h1
    norm_num at h1
  · rw [h0, h2]

theorem roseCurve_injective {s t : ℝ} (h : roseCurve s = roseCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h2 : Real.sin s = Real.sin t := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  by_cases h3 : Real.cos s = Real.cos t
  · exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h3 h2
  · obtain ⟨hs, ht⟩ := isRoseCentre_of_vertProj_eq (congrArg Diagram.vertProj h) (Or.inr h3)
    exact absurd (hs.cos_eq ht h2) h3

/-- The knot `t ↦ (cos 2t + cos t, sin 2t - sin t, sin t)`.  Its vertical projection is the rose
with three petals, which passes through the origin three times, in three different directions, and
has no other multiple point. -/
def roseKnot : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => roseCurve) (fun _ => contDiff_roseCurve)
    (fun _ => periodic_roseCurve) (fun _ => deriv_roseCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, roseCurve_injective h⟩)

theorem roseKnot_apply (i : Fin 1) (t : ℝ) : roseKnot i t = roseCurve t := rfl

/-- Two different points of the rose with the same vertical projection lie over the origin. -/
theorem vertProj_roseCurve_eq_of_ne {s t : ℝ}
    (h : Diagram.vertProj (roseCurve s) = Diagram.vertProj (roseCurve t))
    (hne : roseCurve s ≠ roseCurve t) : Diagram.vertProj (roseCurve s) = !₂[0, 0] := by
  refine (isRoseCentre_of_vertProj_eq h ?_).1.vertProj_eq
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  exact hne (by rw [roseCurve, roseCurve, hcon.1, hcon.2])

/-- The knot over the rose has three different points over the origin. -/
theorem roseKnot_triple :
    Diagram.vertProj (roseKnot 0 Real.pi) = !₂[0, 0] ∧
      Diagram.vertProj (roseKnot 0 (Real.pi / 3)) = !₂[0, 0] ∧
      Diagram.vertProj (roseKnot 0 (-(Real.pi / 3))) = !₂[0, 0] ∧
      roseKnot 0 Real.pi ≠ roseKnot 0 (Real.pi / 3) ∧
      roseKnot 0 Real.pi ≠ roseKnot 0 (-(Real.pi / 3)) ∧
      roseKnot 0 (Real.pi / 3) ≠ roseKnot 0 (-(Real.pi / 3)) := by
  have h3 : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hz : ∀ t, roseKnot 0 t 2 = Real.sin t := fun _ => rfl
  have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨IsRoseCentre.vertProj_eq (Or.inl ⟨Real.cos_pi, Real.sin_pi⟩),
    IsRoseCentre.vertProj_eq (Or.inr ⟨Real.cos_pi_div_three, by rw [Real.sin_pi_div_three, hsq]⟩),
    IsRoseCentre.vertProj_eq (Or.inr ⟨by rw [Real.cos_neg, Real.cos_pi_div_three], by
      rw [Real.sin_neg, Real.sin_pi_div_three, neg_sq, hsq]⟩), fun h => ?_, fun h => ?_, fun h => ?_⟩
  all_goals
    have h4 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp only [hz, Real.sin_neg, Real.sin_pi, Real.sin_pi_div_three] at h4
    linarith

/-- The branches of the rose through the origin have different directions. -/
theorem IsRoseCentre.det_ne_zero {s t : ℝ} (hs : IsRoseCentre s) (ht : IsRoseCentre t)
    (h : Real.sin s ≠ Real.sin t) :
    (-(4 * Real.cos s * Real.sin s) - Real.sin s) *
        (2 * Real.cos t ^ 2 - 2 * Real.sin t ^ 2 - Real.cos t) -
      (2 * Real.cos s ^ 2 - 2 * Real.sin s ^ 2 - Real.cos s) *
        (-(4 * Real.cos t * Real.sin t) - Real.sin t) ≠ 0 := by
  rcases hs with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases ht with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact absurd (h1.trans h3.symm) h
  · intro h4
    rw [h0, h1, h2] at h4
    have h5 : Real.sin t = 0 := by linarith
    rw [h5] at h3
    norm_num at h3
  · intro h4
    rw [h0, h2, h3] at h4
    have h5 : Real.sin s = 0 := by linarith
    rw [h5] at h1
    norm_num at h1
  · intro h4
    rw [h0, h2, h1, h3] at h4
    exact h (by linarith)

end Published3.LinkProjection
