/-
Four curves on the surface of genus two of one tunnel, for the fibres of genus one.
-/
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Manifold3.TunnelOneBridge
import Canon.Lemmas.Manifold3.TunnelOneCurve
import Canon.Lemmas.Surface.StandardSmooth

/-!
# Curves spanning the fibres of genus one

The standard surface of genus two is the double of the disc with holes about `±1/2`.  A circle
`c + r e^{it}` which touches two of the three boundary circles on the real axis, and stays in the
domain otherwise, lifts to a smooth circle `Z = ± K sin t √(A + B cos t)` of the surface.  The
circles `armA` and `armB` meet only at `(1, 0, 0)`, transversally, and span a torus with one hole:
the fibre of the trefoil if their two signs agree and of the figure eight knot otherwise.  The
circles `sideA` and `sideB` miss this fibre.

## Main results

* `FloerLinks.Greene.Fibre.exteriorMap_image`: the map of the standard handlebody onto the
  exterior of the great circle with one tunnel, and where it sends the two sides of the surface.
* `FloerLinks.Greene.Fibre.armA_mem`, `armB_mem`, `sideA_mem`, `sideB_mem`: the four circles
  are on the surface.
* `FloerLinks.Greene.Fibre.armA_eq_armB`, `armA_ne_sideA`, `armA_ne_sideB`, `armB_ne_sideA`,
  `armB_ne_sideB`: how they meet.
-/

open Set Function Manifold3 Manifold3.TunnelOne
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerLinks.Greene.Fibre

open Knot.SphereTunnel (S3)

/-! ### The map of the standard handlebody -/

/-- The map of the standard handlebody of genus two onto the exterior of the great circle with
one tunnel. -/
def exteriorMap (q : EuclideanSpace ℝ (Fin 3)) : S3 :=
  TunnelOne.torusMap (exteriorParam tunnelFactor q)

/-- Its domain. -/
def exteriorDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  planePart ⁻¹' planeDomain

/-- The standard handlebody of genus two lies in the domain of the exterior map. -/
theorem smoothHandlebody_subset_exteriorDomain : smoothHandlebody 2 ⊆ exteriorDomain :=
  fun _ hq => planeDomain_of_mem hq

/-- The parameter stays off the axis of the torus coordinates. -/
theorem planePart_exteriorParam_pos {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ exteriorDomain) :
    0 < Complex.normSq (planePart (exteriorParam tunnelFactor q)) := by
  obtain ⟨-, hv, hd⟩ := hq
  rw [exteriorParam, planePart_spacePoint, normSq_radial hv hd]
  exact level_pos hv hd

/-- The exterior map is a local diffeomorphism at each point of its domain. -/
theorem isLocalDiffeomorphAt_exteriorMap {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ exteriorDomain) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ exteriorMap q :=
  (isLocalDiffeomorphAt_exteriorParam exists_tunnelFactor.choose_spec.1
    exists_tunnelFactor.choose_spec.2.1 hq).comp _ _
      (isLocalDiffeomorphAt_torusMap (planePart_exteriorParam_pos hq))

/-- The exterior map is injective on its domain. -/
theorem injOn_exteriorMap : InjOn exteriorMap exteriorDomain := fun p hp q hq h => by
  have h' := injOn_torusMap (planePart_exteriorParam_pos hp) (planePart_exteriorParam_pos hq) h
  rw [← leftInverse_exteriorParam exists_tunnelFactor.choose_spec.2.1 hp]
  conv_rhs => rw [← leftInverse_exteriorParam exists_tunnelFactor.choose_spec.2.1 hq]
  rw [show exteriorParam exists_tunnelFactor.choose p = exteriorParam exists_tunnelFactor.choose q
    from h']

/-- The standard handlebody goes onto the second side. -/
theorem exteriorMap_image : exteriorMap '' smoothHandlebody 2 = sideTwo := by
  have hc : ContinuousOn exteriorMap (smoothHandlebody 2) := fun q hq =>
    (isLocalDiffeomorphAt_exteriorMap (smoothHandlebody_subset_exteriorDomain hq)).contMDiffAt
      |>.continuousAt.continuousWithinAt
  have hint : exteriorMap '' interior (smoothHandlebody 2) =
      TunnelOne.torusMap '' openExterior := by
    rw [← image_interior_eq exists_tunnelFactor.choose_spec.2.1
      exists_tunnelFactor.choose_spec.2.2, ← image_comp]
    rfl
  have hside : sideTwo = closure (TunnelOne.torusMap '' openExterior) := by
    rw [sideTwo, sideOne,
      show (Knot.SphereTube.tube 0).closedTube = {y : S3 | y.1 2 ^ 2 + y.1 3 ^ 2 ≤ 1 / 2} from
        Set.ext mem_closedTube_iff, compl_union_eq]
  rw [hside, ← hint]
  refine subset_antisymm ?_ (closure_minimal (image_mono interior_subset)
    ((isCompact_smoothHandlebody 2).image_of_continuousOn hc).isClosed)
  rintro _ ⟨q, hq, rfl⟩
  exact mem_closure_image
    (isLocalDiffeomorphAt_exteriorMap
      (smoothHandlebody_subset_exteriorDomain hq)).contMDiffAt.continuousAt
    (TunnelFilling.subset_closure_interior_smoothHandlebody 2 hq)

/-- The two sides near the surface. -/
theorem exteriorMap_mem_sides {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ exteriorDomain) :
    (exteriorMap q ∈ sideTwo ↔ q ∈ smoothHandlebody 2) ∧
      (exteriorMap q ∈ sideOne ↔ 0 ≤ Surface.StandardModel.defect 2 q) := by
  have h2 : exteriorMap q ∈ sideTwo ↔ q ∈ smoothHandlebody 2 := by
    rw [← exteriorMap_image]
    exact ⟨fun ⟨p, hp, e⟩ =>
        injOn_exteriorMap (smoothHandlebody_subset_exteriorDomain hp) hq e ▸ hp,
      mem_image_of_mem _⟩
  have hfr : exteriorMap q ∈ frontier sideTwo ↔ q ∈ Surface.standard 2 := by
    rw [← exteriorMap_image, Manifold3.IsSmoothHandlebody.frontier_eq
      (fun p => isLocalDiffeomorphAt_exteriorMap (smoothHandlebody_subset_exteriorDomain p.2))
      (injOn_exteriorMap.mono smoothHandlebody_subset_exteriorDomain)]
    refine ⟨fun ⟨p, hp, e⟩ => ?_, mem_image_of_mem _⟩
    exact injOn_exteriorMap (smoothHandlebody_subset_exteriorDomain (le_of_eq hp)) hq e ▸ hp
  refine ⟨h2, ?_⟩
  have hs := isSmoothHeegaardSplitting_sides
  have hreg := (Surface.isRegularLevelSet_standard 2).mem_iff q
  rw [smoothHandlebody_eq] at h2
  constructor
  · intro h1
    by_contra hd
    have hd' := not_le.1 hd
    have := hfr.1 (hs.inter_eq_frontier_snd ▸ ⟨h1, h2.2 hd'.le⟩)
    exact hd'.ne (hreg.1 this)
  · intro hd
    rcases hd.lt_or_eq with hd | hd
    · exact (hs.union_eq_univ.ge (mem_univ _)).resolve_right fun h => (h2.1 h).not_gt hd
    · exact (hs.inter_eq_frontier_snd.ge (hfr.2 (hreg.2 hd.symm))).1

/-! ### The circles -/

/-- The lifted circle with centre `c`, radius `r` and height `s K sin t √(A + B cos t)`. -/
def liftedCircle (c r K A B s : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[c + r * Real.cos t, r * Real.sin t, s * K * Real.sin t * √(A + B * Real.cos t)]

/-- The circle through the rim and the left hole. -/
def armA (s : ℝ) : ℝ → EuclideanSpace ℝ (Fin 3) := liftedCircle (1 / 6) (5 / 6) (5 / 27) 7 (-5) s

/-- The circle through the rim and the right hole. -/
def armB (s : ℝ) : ℝ → EuclideanSpace ℝ (Fin 3) := liftedCircle (2 / 3) (1 / 3) (2 / 27) 13 7 s

/-- The circle through the left hole and the far point of the rim. -/
def sideA (s : ℝ) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  liftedCircle (-2 / 3) (1 / 3) (2 / 27) 13 (-7) s

/-- The circle through the two holes. -/
def sideB (s : ℝ) : ℝ → EuclideanSpace ℝ (Fin 3) := liftedCircle (1 / 6) (1 / 2) (1 / 9) 13 (-3) s

/-- The coordinates of a lifted circle. -/
theorem liftedCircle_apply (c r K A B s t : ℝ) :
    liftedCircle c r K A B s t 0 = c + r * Real.cos t ∧
      liftedCircle c r K A B s t 1 = r * Real.sin t ∧
      liftedCircle c r K A B s t 2 = s * K * Real.sin t * √(A + B * Real.cos t) :=
  ⟨rfl, rfl, rfl⟩

/-- The radicand of the height of a lifted circle is positive when `|B| < A`. -/
theorem radicand_pos {A B : ℝ} (h : |B| < A) (t : ℝ) : 0 < A + B * Real.cos t := by
  have h1 : |B * Real.cos t| ≤ |B| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg B) (Real.abs_cos_le_one t)
  linarith [(abs_le.1 h1).1]

/-- A lifted circle with positive radicand is smooth. -/
theorem contDiff_liftedCircle (c r K s : ℝ) {A B : ℝ} (h : |B| < A) :
    ContDiff ℝ ∞ (liftedCircle c r K A B s) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul Real.contDiff_cos)
  · exact contDiff_const.mul Real.contDiff_sin
  · exact (contDiff_const.mul Real.contDiff_sin).mul
      ((contDiff_const.add (contDiff_const.mul Real.contDiff_cos)).sqrt
        fun t => (radicand_pos h t).ne')

/-- A lifted circle has period `2π`. -/
theorem periodic_liftedCircle (c r K A B s : ℝ) :
    Periodic (liftedCircle c r K A B s) (2 * π) := fun t => by
  simp [liftedCircle]

/-- The coordinates of the velocity of a lifted circle. -/
theorem deriv_liftedCircle {c r K A B s : ℝ} (h : |B| < A) (t : ℝ) :
    deriv (liftedCircle c r K A B s) t 0 = -(r * Real.sin t) ∧
      deriv (liftedCircle c r K A B s) t 1 = r * Real.cos t ∧
      deriv (liftedCircle c r K A B s) t 2 = s * K * Real.cos t * √(A + B * Real.cos t) +
        s * K * Real.sin t * (-(B * Real.sin t) / (2 * √(A + B * Real.cos t))) := by
  have hd := ((contDiff_liftedCircle c r K s h).differentiable (by simp) t).hasDerivAt
  have hi : ∀ i, HasDerivAt (fun x => liftedCircle c r K A B s x i)
      (deriv (liftedCircle c r K A B s) t i) t := fun i =>
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt t hd
  refine ⟨(hi 0).unique (f := fun x => c + r * Real.cos x) ?_,
    (hi 1).unique (f := fun x => r * Real.sin x) ((Real.hasDerivAt_sin t).const_mul r),
    (hi 2).unique (f := fun x => s * K * Real.sin x * √(A + B * Real.cos x)) ?_⟩
  · simpa using ((Real.hasDerivAt_cos t).const_mul r).const_add c
  · refine (((Real.hasDerivAt_sin t).const_mul (s * K)).mul
      ((((Real.hasDerivAt_cos t).const_mul B).const_add A).sqrt (radicand_pos h t).ne'))
      |>.congr_deriv ?_
    ring

/-- A lifted circle of non-zero radius is regular. -/
theorem deriv_liftedCircle_ne_zero {c r K A B s : ℝ} (hr : r ≠ 0) (h : |B| < A) (t : ℝ) :
    deriv (liftedCircle c r K A B s) t ≠ 0 := fun h0 => by
  obtain ⟨e0, e1, -⟩ := deriv_liftedCircle (c := c) (r := r) (K := K) (s := s) h t
  rw [h0] at e0 e1
  have hs : Real.sin t = 0 := by
    simpa [hr] using e0.symm
  have hc : Real.cos t = 0 := by
    simpa [hr] using e1.symm
  simpa [hs, hc] using Real.sin_sq_add_cos_sq t

/-- A lifted circle is simple. -/
theorem liftedCircle_injective {c r K A B s : ℝ} (hr : r ≠ 0) {t u : ℝ}
    (h : liftedCircle c r K A B s t = liftedCircle c r K A B s u) :
    ∃ n : ℤ, t - u = n * (2 * π) := by
  have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
  have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
  simp only [(liftedCircle_apply c r K A B s _).1, (liftedCircle_apply c r K A B s _).2.1] at h0 h1
  have hc : Real.cos t = Real.cos u := mul_left_cancel₀ hr (by linarith)
  have hs : Real.sin t = Real.sin u := mul_left_cancel₀ hr h1
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨n, by linarith⟩

/-- The profile of the standard surface of genus two, written out. -/
theorem profile_two_apply (x y : ℝ) :
    Surface.StandardModel.profile 2 x y =
      (1 - x ^ 2 - y ^ 2) *
        (((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36) * ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36)) := by
  simp only [Surface.StandardModel.profile, Fin.prod_univ_two, Fin.val_zero, Fin.val_one]
  norm_num

/-- A lifted circle lies on the standard surface when the profile factors along its
shadow. -/
theorem liftedCircle_mem {c r K A B s : ℝ} (hs : s ^ 2 = 1) (h : |B| < A)
    (hid : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      (1 - (c + r * x) ^ 2 - (r * y) ^ 2) * (((c + r * x + 1 / 2) ^ 2 + (r * y) ^ 2 - 1 / 36) *
        ((c + r * x - 1 / 2) ^ 2 + (r * y) ^ 2 - 1 / 36)) = K ^ 2 * y ^ 2 * (A + B * x))
    (t : ℝ) : liftedCircle c r K A B s t ∈ Surface.standard 2 := by
  obtain ⟨e0, e1, e2⟩ := liftedCircle_apply c r K A B s t
  show liftedCircle c r K A B s t 2 ^ 2 = Surface.StandardModel.profile 2 _ _
  rw [e0, e1, e2, profile_two_apply, hid _ _ (Real.cos_sq_add_sin_sq t), mul_pow, mul_pow, mul_pow,
    hs, one_mul, Real.sq_sqrt (radicand_pos h t).le]

/-- The first arm lies on the standard surface of genus two. -/
theorem armA_mem {s : ℝ} (hs : s ^ 2 = 1) (t : ℝ) : armA s t ∈ Surface.standard 2 :=
  liftedCircle_mem hs (by norm_num) (fun x y h => by
    have hy : y ^ 2 = 1 - x ^ 2 := by linarith
    simp only [mul_pow, hy]
    ring) t

/-- The second arm lies on the standard surface of genus two. -/
theorem armB_mem {s : ℝ} (hs : s ^ 2 = 1) (t : ℝ) : armB s t ∈ Surface.standard 2 :=
  liftedCircle_mem hs (by norm_num) (fun x y h => by
    have hy : y ^ 2 = 1 - x ^ 2 := by linarith
    simp only [mul_pow, hy]
    ring) t

/-- The first side circle lies on the standard surface of genus two. -/
theorem sideA_mem {s : ℝ} (hs : s ^ 2 = 1) (t : ℝ) : sideA s t ∈ Surface.standard 2 :=
  liftedCircle_mem hs (by norm_num) (fun x y h => by
    have hy : y ^ 2 = 1 - x ^ 2 := by linarith
    simp only [mul_pow, hy]
    ring) t

/-- The second side circle lies on the standard surface of genus two. -/
theorem sideB_mem {s : ℝ} (hs : s ^ 2 = 1) (t : ℝ) : sideB s t ∈ Surface.standard 2 :=
  liftedCircle_mem hs (by norm_num) (fun x y h => by
    have hy : y ^ 2 = 1 - x ^ 2 := by linarith
    simp only [mul_pow, hy]
    ring) t

/-- The arms meet only at `(1, 0, 0)`. -/
theorem armA_eq_armB {sa sb t u : ℝ} (h : armA sa t = armB sb u) :
    (∃ n : ℤ, t = n * (2 * π)) ∧ ∃ n : ℤ, u = n * (2 * π) := by
  have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
  have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
  simp [armA, armB, liftedCircle] at h0 h1
  have hu : Real.cos u = 1 := by
    have e : 5 / 6 * Real.cos t = 1 / 2 + 1 / 3 * Real.cos u := by linarith
    have := congrArg₂ (fun a b : ℝ => a ^ 2 + b ^ 2) e h1
    linear_combination -3 * this + 25 / 12 * Real.sin_sq_add_cos_sq t -
      1 / 3 * Real.sin_sq_add_cos_sq u
  have ht : Real.cos t = 1 := by linarith
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff t).1 ht
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff u).1 hu
  exact ⟨⟨n, hn.symm⟩, ⟨m, hm.symm⟩⟩

/-- The first arm misses the first side circle of the opposite height. -/
theorem armA_ne_sideA {sa : ℝ} (hs : sa ^ 2 = 1) (t u : ℝ) : armA sa t ≠ sideA (-sa) u := by
  intro h
  have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
  have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
  have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h
  simp [armA, sideA, liftedCircle] at h0 h1 h2
  have hx : Real.cos u = 1 / 5 := by
    have e : 5 / 6 * Real.cos t = -5 / 6 + 1 / 3 * Real.cos u := by linarith
    have := congrArg₂ (fun a b : ℝ => a ^ 2 + b ^ 2) e h1
    linear_combination 9 / 5 * this - 5 / 4 * Real.sin_sq_add_cos_sq t +
      1 / 5 * Real.sin_sq_add_cos_sq u
  have hu : Real.sin u ^ 2 = 24 / 25 := by nlinarith [Real.sin_sq_add_cos_sq u]
  have hA : 0 < √(7 + -(5 * Real.cos t)) :=
    Real.sqrt_pos.2 (by linarith [Real.cos_le_one t])
  have hB : 0 < √(13 + -(7 * Real.cos u)) :=
    Real.sqrt_pos.2 (by linarith [Real.cos_le_one u])
  have key : sa * (Real.sin u * (5 / 27 * (2 / 5) * √(7 + -(5 * Real.cos t)) +
      2 / 27 * √(13 + -(7 * Real.cos u)))) = 0 := by
    have ht : Real.sin t = 2 / 5 * Real.sin u := by linarith
    rw [ht] at h2
    linear_combination h2
  rcases mul_eq_zero.1 key with h' | h'
  · simp [h'] at hs
  rcases mul_eq_zero.1 h' with h'' | h''
  · rw [h''] at hu
    norm_num at hu
  · linarith

/-- The first arm misses the second side circle. -/
theorem armA_ne_sideB (sa sb t u : ℝ) : armA sa t ≠ sideB sb u := by
  intro h
  have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
  have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
  simp [armA, sideB, liftedCircle] at h0 h1
  have := congrArg₂ (fun a b : ℝ => a ^ 2 + b ^ 2) h0 h1
  simp only [mul_pow, ← mul_add, Real.cos_sq_add_sin_sq] at this
  norm_num at this

/-- The second arm misses the first side circle. -/
theorem armB_ne_sideA (sb sa t u : ℝ) : armB sb t ≠ sideA sa u := by
  intro h
  have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
  simp [armB, sideA, liftedCircle] at h0
  linarith [Real.neg_one_le_cos t, Real.cos_le_one u]

/-- The second arm misses the second side circle of the opposite height. -/
theorem armB_ne_sideB {sb : ℝ} (hs : sb ^ 2 = 1) (t u : ℝ) : armB sb t ≠ sideB (-sb) u := by
  intro h
  have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
  have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
  have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h
  simp [armB, sideB, liftedCircle] at h0 h1 h2
  have hx : Real.cos t = -1 / 3 := by
    have e : 1 / 2 * Real.cos u = 1 / 2 + 1 / 3 * Real.cos t := by linarith
    have e' : 1 / 2 * Real.sin u = 1 / 3 * Real.sin t := by linarith
    have := congrArg₂ (fun a b : ℝ => a ^ 2 + b ^ 2) e e'
    linear_combination -3 * this + 3 / 4 * Real.sin_sq_add_cos_sq u -
      1 / 3 * Real.sin_sq_add_cos_sq t
  have ht : Real.sin t ^ 2 = 8 / 9 := by nlinarith [Real.sin_sq_add_cos_sq t]
  have hA : 0 < √(13 + 7 * Real.cos t) := Real.sqrt_pos.2 (by linarith [Real.neg_one_le_cos t])
  have hB : 0 < √(13 + -(3 * Real.cos u)) := Real.sqrt_pos.2 (by linarith [Real.cos_le_one u])
  have key : sb * (Real.sin t * (2 / 27 * √(13 + 7 * Real.cos t) +
      1 / 9 * (2 / 3) * √(13 + -(3 * Real.cos u)))) = 0 := by
    have hu : Real.sin u = 2 / 3 * Real.sin t := by linarith
    rw [hu] at h2
    linear_combination h2
  rcases mul_eq_zero.1 key with h' | h'
  · simp [h'] at hs
  rcases mul_eq_zero.1 h' with h'' | h''
  · rw [h''] at ht
    norm_num at ht
  · linarith

/-- The two side circles share a point of the left hole. -/
theorem sideA_zero_eq (sa sb : ℝ) : sideA sa 0 = sideB sb π := by
  ext i
  fin_cases i <;> simp [sideA, sideB, liftedCircle]
  all_goals norm_num

/-- Both arms start at `(1, 0, 0)`. -/
theorem arm_zero (sa sb : ℝ) : armA sa 0 = !₂[1, 0, 0] ∧ armB sb 0 = !₂[1, 0, 0] := by
  constructor <;> ext i <;> fin_cases i <;> simp [armA, armB, liftedCircle]
  all_goals norm_num

/-- The arms cross transversally. -/
theorem arms_transversal {sa sb : ℝ} (ha : sa ^ 2 = 1) (hb : sb ^ 2 = 1) :
    deriv (armA sa) 0 1 * deriv (armB sb) 0 2 - deriv (armA sa) 0 2 * deriv (armB sb) 0 1 ≠ 0 := by
  obtain ⟨-, a1, a2⟩ := deriv_liftedCircle (c := 1 / 6) (r := 5 / 6) (K := 5 / 27) (A := 7)
    (B := -5) (s := sa) (by norm_num) 0
  obtain ⟨-, b1, b2⟩ := deriv_liftedCircle (c := 2 / 3) (r := 1 / 3) (K := 2 / 27) (A := 13)
    (B := 7) (s := sb) (by norm_num) 0
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_div, neg_zero, add_zero]
    at a1 a2 b1 b2
  norm_num at a2 b2
  rw [armA, armB, a1, a2, b1, b2]
  intro h
  have h1 : sb * √20 = sa * √2 := by linarith
  have h2 := congrArg (· ^ 2) h1
  simp only [mul_pow, ha, hb, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 20),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
  norm_num at h2

end FloerLinks.Greene.Fibre

end
