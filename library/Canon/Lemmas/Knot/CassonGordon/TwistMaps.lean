/-
Full twists of the two bands.
-/
import Canon.Lemmas.Knot.CassonGordon.TwistBands
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Twisting the two plumbed bands

A slab across each of the two bands is rotated about the core of the band, the angle growing from
`0` to a multiple of `2π` through the slab.  The resulting map is a diffeomorphism of an open set
that contains the bands.

## Main results

* `Knot.TwistModel.twist`: the map with `a` twists of the band with the circle at height `-1` and
  `b` twists of the other band.
* `Knot.TwistModel.contDiffOn_twist`, `Knot.TwistModel.det_twist_pos`: it is an orientation
  preserving diffeomorphism of `Knot.TwistModel.twistDomain`.
* `Knot.TwistModel.surface_subset_twistDomain`: the bands lie in that open set.
-/

open scoped ContDiff Topology
open Real Set Filter

noncomputable section

namespace Knot.TwistModel

/-- A one-parameter family of maps of an open set, the identity at parameter zero and invertible
at every parameter, preserves orientation at every parameter. -/
theorem det_fderiv_pos_of_family {G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V)
    (hG : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => G q.1 q.2) (univ ×ˢ V))
    (hmap : ∀ s, MapsTo (G s) V V) (hinv : ∀ s, ∀ p ∈ V, G (-s) (G s p) = p)
    (h0 : ∀ p ∈ V, G 0 p = p) (s : ℝ) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ V) :
    0 < (fderiv ℝ (G s) p).det := by
  set F : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q => G q.1 q.2
  have hO : IsOpen ((univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hV
  have hd : ∀ t : ℝ, ∀ q ∈ V, HasFDerivAt (G t) ((fderiv ℝ F (t, q)).comp
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) q := fun t q hq =>
    (((hG.contDiffAt (hO.mem_nhds ⟨mem_univ t, hq⟩)).differentiableAt (by simp)).hasFDerivAt).comp
      q (hasFDerivAt_prodMk_right t q)
  have hne : ∀ t, (fderiv ℝ (G t) p).det ≠ 0 := by
    intro t
    have h1 := (hd (-t) _ (hmap t hp)).comp p (hd t p hp)
    have h2 : HasFDerivAt (G (-t) ∘ G t) (ContinuousLinearMap.id ℝ _) p := by
      refine (hasFDerivAt_id p).congr_of_eventuallyEq ?_
      filter_upwards [hV.mem_nhds hp] with q hq using hinv t q hq
    have h3 := congrArg ContinuousLinearMap.det (h1.unique h2)
    rw [(hd t p hp).fderiv]
    intro h
    simp [ContinuousLinearMap.det, LinearMap.det_comp] at h3
    simp [ContinuousLinearMap.det] at h
    simp [h] at h3
  have hc : Continuous fun t => (fderiv ℝ (G t) p).det := by
    refine ContinuousLinearMap.continuous_det.comp ?_
    rw [show (fun t => fderiv ℝ (G t) p) = fun t => (fderiv ℝ F (t, p)).comp
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))) from
      funext fun t => (hd t p hp).fderiv]
    exact ((hG.continuousOn_fderiv_of_isOpen hO (by simp)).comp_continuous
      (by fun_prop) fun t => ⟨mem_univ t, hp⟩).clm_comp continuous_const
  have hone : (fderiv ℝ (G 0) p).det = 1 := by
    have : G 0 =ᶠ[𝓝 p] id := by
      filter_upwards [hV.mem_nhds hp] with q hq using h0 q hq
    rw [this.fderiv_eq, fderiv_id]
    simp [ContinuousLinearMap.det]
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨t, ht⟩ := isPreconnected_univ.intermediate_value (mem_univ s) (mem_univ (0 : ℝ))
    hc.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨hle, by rw [hone]; exact zero_le_one⟩)
  exact hne t ht.2

theorem cos_sin_int_mul_two_pi (a : ℤ) :
    cos (2 * π * a) = 1 ∧ sin (2 * π * a) = 0 := by
  rw [mul_comm (2 * π) (a : ℝ)]
  refine ⟨cos_int_mul_two_pi a, ?_⟩
  rw [← mul_assoc]
  exact_mod_cast sin_int_mul_pi (a * 2)

/-- The slab of the band with the circle at height `-1`. -/
def bottomRegion : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 < 0 ∧ (radius p - 2) ^ 2 + (p 2 + 1) ^ 2 < 1}

/-- The angle of the twist of the band with the circle at height `-1`. -/
def bottomAngle (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2 * π * s * smoothTransition (p 1 / radius p + 1 / 2)

/-- The distance to the axis after the twist. -/
def bottomRadius (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2 + (radius p - 2) * cos (bottomAngle s p) - (p 2 + 1) * sin (bottomAngle s p)

/-- The twist of the band with the circle at height `-1`, on its slab. -/
def bottomRot (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0 * (bottomRadius s p / radius p), p 1 * (bottomRadius s p / radius p),
    -1 + (radius p - 2) * sin (bottomAngle s p) + (p 2 + 1) * cos (bottomAngle s p)]

/-- The height of the upper semicircle over the first axis. -/
def sideHeight (x : ℝ) : ℝ := √(1 - (x - 2) ^ 2)

/-- The slab of the band with the circle in the plane `y = 0`. -/
def sideRegion : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0 - 2| < 1 / 2 ∧ p 1 ^ 2 + (p 2 - sideHeight (p 0)) ^ 2 < 9 / 25}

/-- The angle of the twist of the band with the circle in the plane `y = 0`. -/
def sideAngle (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2 * π * s * smoothTransition (5 * p 0 - 19 / 2)

/-- The twist of the band with the circle in the plane `y = 0`, on its slab. -/
def sideRot (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1 * cos (sideAngle s p) - (p 2 - sideHeight (p 0)) * sin (sideAngle s p),
    sideHeight (p 0) + p 1 * sin (sideAngle s p) +
      (p 2 - sideHeight (p 0)) * cos (sideAngle s p)]

theorem one_lt_radius {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ bottomRegion) : 1 < radius p := by
  obtain ⟨-, h⟩ := hp
  nlinarith [sq_nonneg (p 2 + 1)]

theorem bottomRot_dist {p : EuclideanSpace ℝ (Fin 3)} (s : ℝ) :
    (bottomRadius s p - 2) ^ 2 + (bottomRot s p 2 + 1) ^ 2 =
      (radius p - 2) ^ 2 + (p 2 + 1) ^ 2 := by
  simp only [bottomRadius, bottomRot, PiLp.toLp_apply, Matrix.cons_val]
  linear_combination ((radius p - 2) ^ 2 + (p 2 + 1) ^ 2) * sin_sq_add_cos_sq (bottomAngle s p)

theorem radius_bottomRot {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ bottomRegion) (s : ℝ) :
    radius (bottomRot s p) = bottomRadius s p := by
  have h1 := one_lt_radius hp
  have h2 : 1 < bottomRadius s p := by
    nlinarith [bottomRot_dist (p := p) s, hp.2, sq_nonneg (bottomRot s p 2 + 1)]
  have hs : bottomRot s p 0 ^ 2 + bottomRot s p 1 ^ 2 = bottomRadius s p ^ 2 := by
    have h3 := sq_radius (half_le_of_one_le_radius h1.le)
    have h4 := (radius_pos p).ne'
    simp only [bottomRot, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    linear_combination -h3
  have h5 := sq_radius (p := bottomRot s p) (by rw [hs]; nlinarith)
  rw [hs] at h5
  exact (sq_eq_sq₀ (radius_pos _).le (by linarith)).1 h5

theorem bottomRot_mem {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ bottomRegion) (s : ℝ) :
    bottomRot s p ∈ bottomRegion := by
  have h1 := one_lt_radius hp
  refine ⟨?_, ?_⟩
  · have h2 : 1 < bottomRadius s p := by
      nlinarith [bottomRot_dist (p := p) s, hp.2, sq_nonneg (bottomRot s p 2 + 1)]
    show p 0 * (bottomRadius s p / radius p) < 0
    exact mul_neg_of_neg_of_pos hp.1 (div_pos (by linarith) (radius_pos p))
  · rw [radius_bottomRot hp, bottomRot_dist]
    exact hp.2

theorem bottomAngle_bottomRot {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ bottomRegion) (s t : ℝ) :
    bottomAngle s (bottomRot t p) = bottomAngle s p := by
  rw [bottomAngle, bottomAngle, radius_bottomRot hp]
  have h1 := (radius_pos p).ne'
  have h2 : bottomRadius t p ≠ 0 := radius_bottomRot hp t ▸ (radius_pos _).ne'
  congr 3
  show p 1 * (bottomRadius t p / radius p) / bottomRadius t p = p 1 / radius p
  field_simp

theorem bottomRot_zero (p : EuclideanSpace ℝ (Fin 3)) : bottomRot 0 p = p := by
  have := (radius_pos p).ne'
  ext i
  fin_cases i <;> simp [bottomRot, bottomRadius, bottomAngle, this]

theorem bottomRot_add {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ bottomRegion) (s t : ℝ) :
    bottomRot s (bottomRot t p) = bottomRot (s + t) p := by
  have h1 := (radius_pos p).ne'
  have h2 : bottomRadius t p ≠ 0 := radius_bottomRot hp t ▸ (radius_pos _).ne'
  have hr : bottomRadius s (bottomRot t p) = bottomRadius (s + t) p := by
    rw [bottomRadius, bottomAngle_bottomRot hp, radius_bottomRot hp]
    simp only [bottomRadius, bottomRot, PiLp.toLp_apply, Matrix.cons_val]
    rw [show bottomAngle (s + t) p = bottomAngle s p + bottomAngle t p by
      simp only [bottomAngle]; ring, cos_add, sin_add]
    ring
  ext i
  fin_cases i
  · show bottomRot t p 0 * (bottomRadius s (bottomRot t p) / radius (bottomRot t p)) = _
    rw [hr, radius_bottomRot hp]
    show p 0 * _ * _ = p 0 * (bottomRadius (s + t) p / radius p)
    field_simp
  · show bottomRot t p 1 * (bottomRadius s (bottomRot t p) / radius (bottomRot t p)) = _
    rw [hr, radius_bottomRot hp]
    show p 1 * _ * _ = p 1 * (bottomRadius (s + t) p / radius p)
    field_simp
  · simp only [Fin.reduceFinMk, bottomRot, PiLp.toLp_apply, Matrix.cons_val]
    rw [← bottomRot, bottomAngle_bottomRot hp, radius_bottomRot hp]
    rw [show bottomAngle (s + t) p = bottomAngle s p + bottomAngle t p by
      simp only [bottomAngle]; ring, cos_add, sin_add]
    simp only [bottomRadius]
    ring

theorem bottomRot_eq_self {p : EuclideanSpace ℝ (Fin 3)} (a : ℤ)
    (h : radius p / 2 ≤ |p 1|) : bottomRot a p = p := by
  have hr := radius_pos p
  have hv : cos (bottomAngle a p) = 1 ∧ sin (bottomAngle a p) = 0 := by
    rw [bottomAngle]
    rcases le_abs.1 h with h | h
    · rw [smoothTransition.one_of_one_le, mul_one]
      · exact cos_sin_int_mul_two_pi a
      · have : 1 / 2 ≤ p 1 / radius p := by rw [le_div_iff₀ hr]; linarith
        linarith
    · rw [smoothTransition.zero_of_nonpos, mul_zero]
      · simp
      · have : p 1 / radius p ≤ -(1 / 2) := by rw [div_le_iff₀ hr]; linarith
        linarith
  ext i
  fin_cases i <;> simp [bottomRot, bottomRadius, hv, hr.ne']

theorem sideRot_mem {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ sideRegion) (s : ℝ) :
    sideRot s p ∈ sideRegion := by
  refine ⟨hp.1, ?_⟩
  simp only [sideRot, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [hp.2, sin_sq_add_cos_sq (sideAngle s p)]

theorem sideRot_zero (p : EuclideanSpace ℝ (Fin 3)) : sideRot 0 p = p := by
  ext i
  fin_cases i <;> simp [sideRot, sideAngle]

theorem sideRot_add (p : EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    sideRot s (sideRot t p) = sideRot (s + t) p := by
  have h : sideAngle s (sideRot t p) = sideAngle s p := by simp [sideAngle, sideRot]
  ext i
  fin_cases i
  · simp [sideRot]
  · simp only [Fin.reduceFinMk, sideRot, PiLp.toLp_apply, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [← sideRot, h, show sideAngle (s + t) p = sideAngle s p + sideAngle t p by
      simp only [sideAngle]; ring, cos_add, sin_add]
    ring
  · simp only [Fin.reduceFinMk, sideRot, PiLp.toLp_apply, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [← sideRot, h, show sideAngle (s + t) p = sideAngle s p + sideAngle t p by
      simp only [sideAngle]; ring, cos_add, sin_add]
    ring

theorem sideRot_eq_self {p : EuclideanSpace ℝ (Fin 3)} (b : ℤ) (h : 1 / 10 ≤ |p 0 - 2|) :
    sideRot b p = p := by
  have hv : cos (sideAngle b p) = 1 ∧ sin (sideAngle b p) = 0 := by
    rw [sideAngle]
    rcases le_abs.1 h with h | h
    · rw [smoothTransition.one_of_one_le (by linarith), mul_one]
      exact cos_sin_int_mul_two_pi b
    · rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero]
      simp
  ext i
  fin_cases i <;> simp [sideRot, hv]

theorem isOpen_bottomRegion : IsOpen bottomRegion := by
  rw [bottomRegion, Set.ofPred_and]
  have := contDiff_radius.continuous
  exact (isOpen_lt (f := fun p : EuclideanSpace ℝ (Fin 3) => p 0) (by fun_prop)
    continuous_const).inter (isOpen_lt (f := fun p : EuclideanSpace ℝ (Fin 3) =>
      (radius p - 2) ^ 2 + (p 2 + 1) ^ 2) (by fun_prop) continuous_const)

theorem continuous_sideHeight : Continuous sideHeight := by
  unfold sideHeight
  fun_prop

theorem isOpen_sideRegion : IsOpen sideRegion := by
  rw [sideRegion, Set.ofPred_and]
  have := continuous_sideHeight
  exact (isOpen_lt (f := fun p : EuclideanSpace ℝ (Fin 3) => |p 0 - 2|) (by fun_prop)
    continuous_const).inter (isOpen_lt (f := fun p : EuclideanSpace ℝ (Fin 3) =>
      p 1 ^ 2 + (p 2 - sideHeight (p 0)) ^ 2) (by fun_prop) continuous_const)

theorem contDiffOn_bottomRot :
    ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => bottomRot q.1 q.2)
      (univ ×ˢ bottomRegion) := by
  refine ContDiff.contDiffOn ?_
  have hx : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 i :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hr := contDiff_radius.comp (contDiff_snd (E := ℝ) (F := EuclideanSpace ℝ (Fin 3)))
  have hne : ∀ q : ℝ × EuclideanSpace ℝ (Fin 3), radius q.2 ≠ 0 := fun q => (radius_pos _).ne'
  have hA : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => bottomAngle q.1 q.2 :=
    (contDiff_const.mul contDiff_fst).mul
      (smoothTransition.contDiff.comp (((hx 1).div hr hne).add contDiff_const))
  have hR : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => bottomRadius q.1 q.2 :=
    (contDiff_const.add ((hr.sub contDiff_const).mul hA.cos)).sub
      (((hx 2).add contDiff_const).mul hA.sin)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (hx 0).mul (hR.div hr hne)
  · exact (hx 1).mul (hR.div hr hne)
  · exact (contDiff_const.add ((hr.sub contDiff_const).mul hA.sin)).add
      (((hx 2).add contDiff_const).mul hA.cos)

theorem contDiffOn_sideRot :
    ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => sideRot q.1 q.2)
      (univ ×ˢ sideRegion) := by
  have hx : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 i :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hc : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => sideHeight (q.2 0))
      (univ ×ˢ sideRegion) :=
    ((contDiff_const.sub (((hx 0).sub contDiff_const).pow 2)).contDiffOn).sqrt fun q hq => by
      nlinarith [sq_lt_sq' (abs_lt.1 hq.2.1).1 (abs_lt.1 hq.2.1).2]
  have hA : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => sideAngle q.1 q.2 :=
    (contDiff_const.mul contDiff_fst).mul
      (smoothTransition.contDiff.comp ((contDiff_const.mul (hx 0)).sub contDiff_const))
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · exact (hx 0).contDiffOn
  · exact ((hx 1).mul hA.cos).contDiffOn.sub (((hx 2).contDiffOn.sub hc).mul hA.sin.contDiffOn)
  · exact (hc.add ((hx 1).mul hA.sin).contDiffOn).add
      (((hx 2).contDiffOn.sub hc).mul hA.cos.contDiffOn)

theorem disjoint_regions {p : EuclideanSpace ℝ (Fin 3)} (h : p ∈ sideRegion) :
    p ∉ bottomRegion := fun h' => by
  linarith [(abs_lt.1 h.1).1, h'.1]

open Classical in
/-- `a` full twists of the band with the circle at height `-1` and `b` of the other band. -/
def twist (a b : ℤ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if p ∈ bottomRegion then bottomRot a p else if p ∈ sideRegion then sideRot b p else p

/-- An open set on which the twist is the identity, containing the points outside the slabs at
which the bands meet them. -/
def outerRegion : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | (0 < p 0 ∨ 1 < (radius p - 2) ^ 2 + (p 2 + 1) ^ 2 ∨ radius p / 2 < |p 1|) ∧
    (1 / 10 < |p 0 - 2| ∨ 9 / 25 < p 1 ^ 2 + (p 2 - sideHeight (p 0)) ^ 2)}

/-- The open set on which the twist is a diffeomorphism. -/
def twistDomain : Set (EuclideanSpace ℝ (Fin 3)) := bottomRegion ∪ sideRegion ∪ outerRegion

theorem isOpen_outerRegion : IsOpen outerRegion := by
  have := contDiff_radius.continuous
  have := continuous_sideHeight
  simp only [outerRegion, Set.ofPred_and, Set.ofPred_or]
  refine IsOpen.inter ?_ ?_
  · exact (isOpen_lt continuous_const (by fun_prop)).union
      ((isOpen_lt continuous_const (by fun_prop)).union (isOpen_lt (by fun_prop) (by fun_prop)))
  · exact (isOpen_lt continuous_const (by fun_prop)).union
      (isOpen_lt continuous_const (by fun_prop))

theorem twist_of_bottom {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ bottomRegion) (a b : ℤ) :
    twist a b p = bottomRot a p := if_pos hp

theorem twist_of_side {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ sideRegion) (a b : ℤ) :
    twist a b p = sideRot b p := by
  rw [twist, if_neg (disjoint_regions hp), if_pos hp]

theorem twist_neg_twist (a b : ℤ) (p : EuclideanSpace ℝ (Fin 3)) :
    twist (-a) (-b) (twist a b p) = p := by
  by_cases hA : p ∈ bottomRegion
  · rw [twist_of_bottom hA, twist_of_bottom (bottomRot_mem hA a), bottomRot_add hA]
    simpa using bottomRot_zero p
  by_cases hB : p ∈ sideRegion
  · rw [twist_of_side hB, twist_of_side (sideRot_mem hB b), sideRot_add]
    simpa using sideRot_zero p
  simp [twist, hA, hB]

theorem twist_mem (a b : ℤ) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ twistDomain) :
    twist a b p ∈ twistDomain := by
  by_cases hA : p ∈ bottomRegion
  · rw [twist_of_bottom hA]; exact Or.inl (Or.inl (bottomRot_mem hA a))
  by_cases hB : p ∈ sideRegion
  · rw [twist_of_side hB]; exact Or.inl (Or.inr (sideRot_mem hB b))
  simpa [twist, hA, hB] using hp

theorem isOpen_twistDomain : IsOpen twistDomain :=
  (isOpen_bottomRegion.union isOpen_sideRegion).union isOpen_outerRegion

/-- Near a point of the outer region the twist is the identity. -/
theorem twist_eventuallyEq_of_outer (a b : ℤ) {p : EuclideanSpace ℝ (Fin 3)}
    (hO : p ∈ outerRegion) : twist a b =ᶠ[𝓝 p] id := by
  filter_upwards [isOpen_outerRegion.mem_nhds hO] with q hq
  by_cases hA' : q ∈ bottomRegion
  · rw [twist_of_bottom hA']
    refine bottomRot_eq_self a ?_
    rcases hq.1 with h | h | h
    · exact absurd hA'.1 h.not_gt
    · exact absurd hA'.2 h.not_gt
    · exact h.le
  by_cases hB' : q ∈ sideRegion
  · rw [twist_of_side hB']
    refine sideRot_eq_self b ?_
    rcases hq.2 with h | h
    · exact h.le
    · exact absurd hB'.2 h.not_gt
  simp [twist, hA', hB']

theorem contDiffOn_twist (a b : ℤ) : ContDiffOn ℝ ∞ (twist a b) twistDomain := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hA : p ∈ bottomRegion
  · refine ((contDiffOn_bottomRot.comp ((contDiff_const (c := (a : ℝ))).prodMk contDiff_id).contDiffOn
      fun q hq => ⟨mem_univ _, hq⟩).contDiffAt
      (isOpen_bottomRegion.mem_nhds hA)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_bottomRegion.mem_nhds hA] with q hq using twist_of_bottom hq a b
  by_cases hB : p ∈ sideRegion
  · refine ((contDiffOn_sideRot.comp ((contDiff_const (c := (b : ℝ))).prodMk contDiff_id).contDiffOn
      fun q hq => ⟨mem_univ _, hq⟩).contDiffAt
      (isOpen_sideRegion.mem_nhds hB)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_sideRegion.mem_nhds hB] with q hq using twist_of_side hq a b
  exact contDiffAt_id.congr_of_eventuallyEq (twist_eventuallyEq_of_outer a b (hp.resolve_left fun h => h.elim hA hB))

theorem det_twist_pos (a b : ℤ) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ twistDomain) :
    0 < (fderiv ℝ (twist a b) p).det := by
  by_cases hA : p ∈ bottomRegion
  · have : twist a b =ᶠ[𝓝 p] bottomRot a := by
      filter_upwards [isOpen_bottomRegion.mem_nhds hA] with q hq using twist_of_bottom hq a b
    rw [this.fderiv_eq]
    exact det_fderiv_pos_of_family isOpen_bottomRegion contDiffOn_bottomRot
      (fun s q hq => bottomRot_mem hq s)
      (fun s q hq => by rw [bottomRot_add hq, neg_add_cancel, bottomRot_zero])
      (fun q _ => bottomRot_zero q) a hA
  by_cases hB : p ∈ sideRegion
  · have : twist a b =ᶠ[𝓝 p] sideRot b := by
      filter_upwards [isOpen_sideRegion.mem_nhds hB] with q hq using twist_of_side hq a b
    rw [this.fderiv_eq]
    exact det_fderiv_pos_of_family isOpen_sideRegion contDiffOn_sideRot
      (fun s q hq => sideRot_mem hq s)
      (fun s q _ => by rw [sideRot_add, neg_add_cancel, sideRot_zero])
      (fun q _ => sideRot_zero q) b hB
  rw [(twist_eventuallyEq_of_outer a b (hp.resolve_left fun h => h.elim hA hB)).fderiv_eq, fderiv_id]
  simp [ContinuousLinearMap.det]

theorem mem_bottomRegion_of_neg {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ surface)
    (hx : p 0 < 0) : p ∈ bottomRegion := by
  obtain ⟨hl, hh⟩ := hp
  obtain ⟨h1, -, hz, -, -⟩ := torus_bounds hl
  simp only [levelFun] at hl
  simp only [holeFun] at hh
  refine ⟨hx, ?_⟩
  nlinarith

theorem mem_sideRegion_of_pos {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ surface)
    (hx : |p 0 - 2| ≤ 1 / 10) (hz : 0 < p 2) : p ∈ sideRegion := by
  obtain ⟨hl, hh⟩ := hp
  obtain ⟨h1, h3, -, hz', h2⟩ := torus_bounds hl
  simp only [levelFun] at hl
  simp only [holeFun] at hh
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  refine ⟨by linarith, ?_⟩
  have e0 : p 0 ≤ radius p := by nlinarith [radius_pos p]
  have d0 : 0 ≤ radius p - p 0 := by linarith
  have e1 : radius p - p 0 ≤ 12 / 101 := by nlinarith [mul_nonneg d0 hz.le]
  have e2 : 19 / 20 ≤ p 2 := by
    have h5 : (radius p - 2) ^ 2 ≤ 1 / 20 := by nlinarith
    nlinarith
  have e3 : radius p - p 0 ≤ 23 / 500 := by
    nlinarith [mul_le_mul_of_nonneg_left (show 39 / 20 ≤ 1 + p 2 by linarith) d0]
  have e4 : p 1 ^ 2 ≤ 11 / 50 := by
    nlinarith [mul_le_mul e3 (show radius p + p 0 ≤ 433 / 100 by linarith) (by linarith)
      (by norm_num)]
  have e5 : sideHeight (p 0) ≤ 1 := sqrt_le_one.2 (by linarith [sq_nonneg (p 0 - 2)])
  have e6 : 19 / 20 ≤ sideHeight (p 0) := by
    refine le_sqrt_of_sq_le ?_
    nlinarith [sq_le_sq' hx1 hx2]
  nlinarith [sq_le_sq' (show -(1 / 20) ≤ p 2 - sideHeight (p 0) by linarith)
    (show p 2 - sideHeight (p 0) ≤ 1 / 20 by linarith)]

theorem surface_subset_twistDomain : surface ⊆ twistDomain := by
  intro p hp
  by_cases hA : p ∈ bottomRegion
  · exact Or.inl (Or.inl hA)
  by_cases hB : p ∈ sideRegion
  · exact Or.inl (Or.inr hB)
  obtain ⟨h1, -, -, -, h2⟩ := torus_bounds hp.1
  refine Or.inr ⟨?_, ?_⟩
  · rcases lt_trichotomy (p 0) 0 with h | h | h
    · exact absurd (mem_bottomRegion_of_neg hp h) hA
    · refine Or.inr (Or.inr (lt_abs.2 ?_))
      rcases le_total 0 (p 1) with h' | h'
      · left; rw [h] at h2; nlinarith
      · right; rw [h] at h2; nlinarith
    · exact Or.inl h
  · rcases le_or_gt |p 0 - 2| (1 / 10) with h | h
    · have hz : p 2 ≤ 0 := not_lt.1 fun hz => hB (mem_sideRegion_of_pos hp h hz)
      have h6 : 19 / 20 ≤ sideHeight (p 0) := by
        obtain ⟨hx1, hx2⟩ := abs_le.1 h
        refine le_sqrt_of_sq_le ?_
        nlinarith [sq_le_sq' hx1 hx2]
      right
      nlinarith [sq_nonneg (p 1)]
    · exact Or.inl h

end Knot.TwistModel
