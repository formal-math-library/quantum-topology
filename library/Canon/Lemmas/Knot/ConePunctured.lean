/-
The cone trick in a punctured space: removal of a closed ray.
-/
import Canon.Lemmas.Knot.ConeTrick
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The cone trick in a punctured space

A smooth orientation-preserving embedding of a punctured Euclidean space carries every link that
misses the puncture to an isotopic link.  The complement of a closed ray is a copy of the whole
space, by the explicit map `Knot.RayRemoval.map`, and a link that misses the point `p` also
misses some closed ray issued from `p`, because the cone over the link with apex `p` is a null
set.  So the cone trick on a copy of the space (`Knot.Link.isotopic_of_injOn_range`) applies.

## Main definitions and results

* `Knot.RayRemoval.map p v`: for a unit vector `v`, a smooth injective map of an inner product
  space into itself with positive Jacobian determinant whose image is the complement of the
  closed ray `{p + s • v | 0 ≤ s}`.
* `Knot.Link.exists_ray_disjoint`: a link in `ℝ³` that misses `p` misses a closed ray from `p`.
* `Knot.Link.isotopic_of_injOn_compl_singleton`: a map that is smooth, injective and of positive
  Jacobian determinant on the complement of a point of `ℝ³` carries every link that misses the
  point to an isotopic link.
-/

open scoped Manifold ContDiff RealInnerProductSpace

namespace Knot

namespace RayRemoval

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The height of the point `y` over `p` in the direction `v`. -/
noncomputable def height (p v y : F) : ℝ := ⟪y - p, v⟫

/-- The square of the distance from `y` to the line through `p` with unit direction `v`. -/
noncomputable def width (p v y : F) : ℝ := ‖y - p‖ ^ 2 - height p v y ^ 2

/-- The new height `(W e^ζ - e^{-ζ}) / 2` of a point of height `ζ` and squared distance `W` to
the axis. -/
noncomputable def profile (W ζ : ℝ) : ℝ := (W * Real.exp ζ - Real.exp (-ζ)) / 2

/-- The amount by which `Knot.RayRemoval.map` moves a point along `v`. -/
noncomputable def shift (p v y : F) : ℝ := profile (width p v y) (height p v y) - height p v y

/-- The ray removal map: it moves each point along the direction `v`, replacing its height `ζ`
over `p` by `(W e^ζ - e^{-ζ}) / 2`, where `W` is the square of its distance to the axis.  For a
unit vector `v` it is a diffeomorphism of the space onto the complement of the closed ray
`{p + s • v | 0 ≤ s}`. -/
noncomputable def map (p v y : F) : F := y + shift p v y • v

/-- Moving a point by `t • v` along a unit vector `v` adds `t` to its height in the direction `v`.
-/
theorem height_add_smul (p : F) {v : F} (hv : ‖v‖ = 1) (y : F) (t : ℝ) :
    height p v (y + t • v) = height p v y + t := by
  unfold height
  rw [add_sub_right_comm, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hv]
  simp

/-- Moving a point along a unit vector `v` does not change the square of its distance to the line
through `p` with the direction `v`. -/
theorem width_add_smul (p : F) {v : F} (hv : ‖v‖ = 1) (y : F) (t : ℝ) :
    width p v (y + t • v) = width p v y := by
  unfold width
  rw [height_add_smul p hv, add_sub_right_comm, norm_add_sq_real, inner_smul_right, norm_smul,
    hv]
  have h : ⟪y - p, v⟫ = height p v y := rfl
  rw [h, Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- For a unit vector `v` the number `width p v y` is nonnegative. -/
theorem width_nonneg (p : F) {v : F} (hv : ‖v‖ = 1) (y : F) : 0 ≤ width p v y := by
  unfold width height
  have h := abs_real_inner_le_norm (y - p) v
  rw [hv, mul_one] at h
  have h2 := sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
  linarith

/-- For `W ≥ 0` the profile `ζ ↦ (W e^ζ - e^{-ζ}) / 2` is strictly increasing. -/
theorem profile_strictMono {W : ℝ} (hW : 0 ≤ W) : StrictMono (profile W) := by
  intro a b hab
  unfold profile
  have h1 : Real.exp a < Real.exp b := Real.exp_lt_exp.2 hab
  have h2 : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.2 (by linarith)
  have h3 : W * Real.exp a ≤ W * Real.exp b := mul_le_mul_of_nonneg_left h1.le hW
  linarith

/-- For a unit vector `v` the ray removal map replaces the height `ζ` of a point by `profile W ζ`,
where `W` is the square of the distance of the point to the axis. -/
theorem height_map (p : F) {v : F} (hv : ‖v‖ = 1) (y : F) :
    height p v (map p v y) = profile (width p v y) (height p v y) := by
  unfold map
  rw [height_add_smul p hv]
  unfold shift
  ring

/-- For a unit vector `v` the ray removal map does not change the square of the distance of a point
to the axis. -/
theorem width_map (p : F) {v : F} (hv : ‖v‖ = 1) (y : F) :
    width p v (map p v y) = width p v y :=
  width_add_smul p hv y _

/-- The ray removal map is injective. -/
theorem map_injective (p : F) {v : F} (hv : ‖v‖ = 1) : Function.Injective (map p v) := by
  intro y₁ y₂ h
  have hW : width p v y₁ = width p v y₂ := by
    rw [← width_map p hv y₁, ← width_map p hv y₂, h]
  have hH : profile (width p v y₁) (height p v y₁) = profile (width p v y₂) (height p v y₂) := by
    rw [← height_map p hv y₁, ← height_map p hv y₂, h]
  rw [hW] at hH
  have hh : height p v y₁ = height p v y₂ :=
    (profile_strictMono (width_nonneg p hv y₂)).injective hH
  have hs : shift p v y₁ = shift p v y₂ := by
    unfold shift
    rw [hW, hh]
  unfold map at h
  rw [hs] at h
  exact add_right_cancel h

/-- The ray removal map misses the apex of the ray. -/
theorem map_ne (p : F) {v : F} (hv : ‖v‖ = 1) (y : F) : map p v y ≠ p := by
  intro h
  have h1 : height p v (map p v y) = 0 := by
    rw [h]
    simp [height]
  have h2 : width p v (map p v y) = 0 := by
    rw [h]
    simp [width, height]
  rw [width_map p hv] at h2
  rw [height_map p hv, h2] at h1
  unfold profile at h1
  have h3 := Real.exp_pos (-(height p v y))
  rw [zero_mul, zero_sub] at h1
  linarith

/-- Every point off the closed ray `{p + s • v | 0 ≤ s}` is in the image of the ray removal
map. -/
theorem mem_range_map (p : F) {v : F} (hv : ‖v‖ = 1) {x : F}
    (hx : ∀ s : ℝ, 0 ≤ s → x ≠ p + s • v) : x ∈ Set.range (map p v) := by
  set q := ‖x - p‖ - height p v x with hq
  have hqpos : 0 < q := by
    have hle : height p v x ≤ ‖x - p‖ := by
      have h := real_inner_le_norm (x - p) v
      rwa [hv, mul_one] at h
    rcases hle.lt_or_eq with hlt | heq
    · linarith
    · exfalso
      have h1 : ⟪x - p, v⟫ = ‖x - p‖ * ‖v‖ := by
        rw [hv, mul_one]
        exact heq
      have h2 := inner_eq_norm_mul_iff_real.1 h1
      rw [hv, one_smul] at h2
      exact hx ‖x - p‖ (norm_nonneg _) (by rw [← h2]; abel)
  set y := x - (height p v x + Real.log q) • v with hy
  have hyh : height p v y = -Real.log q := by
    rw [hy, sub_eq_add_neg, ← neg_smul, height_add_smul p hv]
    ring
  have hyw : width p v y = width p v x := by
    rw [hy, sub_eq_add_neg, ← neg_smul, width_add_smul p hv]
  have hwx : width p v x = q * (q + 2 * height p v x) := by
    unfold width
    rw [hq]
    ring
  have hs : shift p v y = height p v x + Real.log q := by
    unfold shift profile
    rw [hyw, hyh, hwx, neg_neg, Real.exp_neg, Real.exp_log hqpos]
    field_simp
    ring
  refine ⟨y, ?_⟩
  unfold map
  rw [hs, hy]
  abel

/-- The height over `p` in the direction `v` is a smooth function. -/
theorem contDiff_height (p v : F) : ContDiff ℝ ∞ (height p v) :=
  (contDiff_id.sub contDiff_const).inner ℝ contDiff_const

/-- The function `width p v` is smooth. -/
theorem contDiff_width (p v : F) : ContDiff ℝ ∞ (width p v) :=
  ((contDiff_id.sub contDiff_const).norm_sq ℝ).sub ((contDiff_height p v).pow 2)

/-- The amount `shift p v` by which the ray removal map moves a point is a smooth function of the
point. -/
theorem contDiff_shift (p v : F) : ContDiff ℝ ∞ (shift p v) := by
  unfold shift profile
  exact ((((contDiff_width p v).mul (Real.contDiff_exp.comp (contDiff_height p v))).sub
    (Real.contDiff_exp.comp (contDiff_height p v).neg)).div_const 2).sub (contDiff_height p v)

/-- The ray removal map is smooth. -/
theorem contDiff_map (p v : F) : ContDiff ℝ ∞ (map p v) :=
  contDiff_id.add ((contDiff_shift p v).smul contDiff_const)

/-- The derivative of the shift in the direction of the ray. -/
theorem fderiv_shift_apply (p : F) {v : F} (hv : ‖v‖ = 1) (y : F) :
    fderiv ℝ (shift p v) y v =
      (width p v y * Real.exp (height p v y) + Real.exp (-height p v y)) / 2 - 1 := by
  have hline : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have h1 : HasDerivAt (fun s : ℝ => shift p v (y + s • v)) (fderiv ℝ (shift p v) y v) 0 := by
    have hd : HasFDerivAt (shift p v) (fderiv ℝ (shift p v) y) (y + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact ((contDiff_shift p v).differentiable (by simp) y).hasFDerivAt
    exact hd.comp_hasDerivAt 0 hline
  have heq : (fun s : ℝ => shift p v (y + s • v)) = fun s : ℝ =>
      (width p v y * Real.exp (height p v y + s) - Real.exp (-(height p v y + s))) / 2 -
        (height p v y + s) := by
    funext s
    unfold shift profile
    rw [width_add_smul p hv, height_add_smul p hv]
  have h2 : HasDerivAt (fun s : ℝ =>
      (width p v y * Real.exp (height p v y + s) - Real.exp (-(height p v y + s))) / 2 -
        (height p v y + s))
      ((width p v y * Real.exp (height p v y + 0) - -Real.exp (-(height p v y + 0))) / 2 - 1)
      0 := by
    have ha : HasDerivAt (fun s : ℝ => height p v y + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (height p v y)
    have hb : HasDerivAt (fun s : ℝ => Real.exp (height p v y + s))
        (Real.exp (height p v y + 0)) 0 := by
      simpa using ha.exp
    have hc : HasDerivAt (fun s : ℝ => Real.exp (-(height p v y + s)))
        (-Real.exp (-(height p v y + 0))) 0 := by
      simpa using ha.neg.exp
    exact (((hb.const_mul (width p v y)).sub hc).div_const 2).sub ha
  rw [heq] at h1
  rw [h1.unique h2, add_zero]
  ring

/-- The Jacobian determinant of the ray removal map is positive. -/
theorem det_fderiv_map_pos [FiniteDimensional ℝ F] (p : F) {v : F} (hv : ‖v‖ = 1) (y : F) :
    0 < (fderiv ℝ (map p v) y).det := by
  have hd : HasFDerivAt (map p v)
      (ContinuousLinearMap.id ℝ F + (fderiv ℝ (shift p v) y).smulRight v) y :=
    (hasFDerivAt_id y).add
      (((contDiff_shift p v).differentiable (by simp) y).hasFDerivAt.smul_const v)
  have hlin : ((ContinuousLinearMap.id ℝ F + (fderiv ℝ (shift p v) y).smulRight v :
      F →L[ℝ] F) : F →ₗ[ℝ] F) =
      LinearMap.transvection (fderiv ℝ (shift p v) y : F →ₗ[ℝ] ℝ) v := by
    ext h
    simp [LinearMap.transvection.apply]
  rw [hd.fderiv, ContinuousLinearMap.det, hlin, LinearMap.transvection.det]
  have h1 : ((fderiv ℝ (shift p v) y : F →ₗ[ℝ] ℝ)) v = fderiv ℝ (shift p v) y v := rfl
  rw [h1, fderiv_shift_apply p hv]
  have h2 := Real.exp_pos (height p v y)
  have h3 := Real.exp_pos (-height p v y)
  have h4 := mul_nonneg (width_nonneg p hv y) h2.le
  linarith

end RayRemoval

namespace Link

open MeasureTheory

/-- A link in `ℝ³` that misses the point `p` misses a closed ray issued from `p`: the cone over
the link with apex `p` is the union of the images of finitely many smooth maps that factor
through a plane, hence a null set, and any direction outside it will do. -/
theorem exists_ray_disjoint {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p : EuclideanSpace ℝ (Fin 3)) (hp : ∀ i t, L i t ≠ p) :
    ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧ ∀ i t (s : ℝ), 0 ≤ s → L i t ≠ p + s • v := by
  classical
  set Φ : Fin n → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun i x => x 1 • (L i (x 0) - p) with hΦ
  have hc : ∀ j : Fin 3, Differentiable ℝ fun x : EuclideanSpace ℝ (Fin 3) => x j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable
  have hΦd : ∀ i, Differentiable ℝ (Φ i) := by
    intro i
    exact (hc 1).smul ((((L.contDiff i).differentiable (by simp)).comp (hc 0)).sub
      (differentiable_const p))
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ) with he
  have he0 : e ≠ 0 := by
    intro h0
    have h1 : e 2 = 1 := by simp [he]
    rw [h0] at h1
    simp at h1
  have hdet : ∀ i x, (fderiv ℝ (Φ i) x).det = 0 := by
    intro i x
    rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hker
    have hline : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have h1 : HasDerivAt (fun s : ℝ => Φ i (x + s • e)) (fderiv ℝ (Φ i) x e) 0 := by
      have hd : HasFDerivAt (Φ i) (fderiv ℝ (Φ i) x) (x + (0 : ℝ) • e) := by
        rw [zero_smul, add_zero]
        exact (hΦd i x).hasFDerivAt
      exact hd.comp_hasDerivAt 0 hline
    have heq : (fun s : ℝ => Φ i (x + s • e)) = fun _ => Φ i x := by
      funext s
      simp [hΦ, he]
    rw [heq] at h1
    have h2 : fderiv ℝ (Φ i) x e = 0 := h1.unique (hasDerivAt_const 0 _)
    have h3 : e ∈ LinearMap.ker ((fderiv ℝ (Φ i) x : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := h2
    rw [hker] at h3
    exact he0 ((Submodule.mem_bot ℝ).1 h3)
  have hnull : ∀ i, volume (Set.range (Φ i)) = 0 := by
    intro i
    rw [← Set.image_univ]
    exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x _ => (hΦd i x).hasFDerivAt.hasFDerivWithinAt) fun x _ => hdet i x
  have hnull' : volume ((⋃ i, Set.range (Φ i)) ∪ {0}) = 0 :=
    measure_union_null (measure_iUnion_null hnull) (measure_singleton 0)
  obtain ⟨w, hw⟩ : ∃ w, w ∉ (⋃ i, Set.range (Φ i)) ∪ ({0} : Set (EuclideanSpace ℝ (Fin 3))) := by
    by_contra hcon
    rw [not_exists] at hcon
    rw [Set.eq_univ_of_forall fun w => not_not.1 (hcon w)] at hnull'
    exact (isOpen_univ.measure_pos volume Set.univ_nonempty).ne' hnull'
  have hw0 : w ≠ 0 := fun h0 => hw (Or.inr h0)
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  refine ⟨‖w‖⁻¹ • w, ?_, fun i t s hs hst => hw (Or.inl (Set.mem_iUnion.2 ⟨i, ?_⟩))⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne']
  · have hs0 : s ≠ 0 := by
      rintro rfl
      exact hp i t (by simpa using hst)
    refine ⟨!₂[t, ‖w‖ / s, 0], ?_⟩
    have h1 : L i t - p = s • ‖w‖⁻¹ • w := by
      rw [hst]
      abel
    simp only [hΦ, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h1, smul_smul, smul_smul]
    have h2 : ‖w‖ / s * s * ‖w‖⁻¹ = 1 := by
      field_simp
    rw [h2, one_smul]

/-- **Cone trick in a punctured space.** A map `G` that is smooth and injective on the
complement of a point `p` of `ℝ³`, with positive Jacobian determinant there, carries every link
that misses `p` to an isotopic link.  So a homeomorphism of `ℝ³` that is an orientation-preserving
diffeomorphism off one point preserves the isotopy classes of the links that miss that point. -/
theorem isotopic_of_injOn_compl_singleton {n : ℕ}
    {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (p : EuclideanSpace ℝ (Fin 3))
    (hG : ContDiffOn ℝ ∞ G {p}ᶜ) (hGi : Set.InjOn G {p}ᶜ)
    (hGd : ∀ x ∈ ({p}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), 0 < (fderiv ℝ G x).det)
    (L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ∀ i t, L i t ≠ p) (h : ∀ i t, L' i t = G (L i t)) : L'.IsotopicB L := by
  obtain ⟨v, hv, hray⟩ := exists_ray_disjoint L p hL
  exact isotopic_of_injOn_range isOpen_compl_singleton (RayRemoval.contDiff_map p v)
    (RayRemoval.map_injective p hv) (RayRemoval.det_fderiv_map_pos p hv)
    (by rintro _ ⟨y, rfl⟩; exact RayRemoval.map_ne p hv y) hG hGi hGd L L'
    (fun i t => RayRemoval.mem_range_map p hv (hray i t)) h

end Link

end Knot
