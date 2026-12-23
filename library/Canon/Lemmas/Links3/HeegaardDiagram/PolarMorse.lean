/-
The self-indexing Morse function of the three-sphere with two critical points.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Links3.HeegaardDiagram.FlowMorse
import Canon.Lemmas.Links3.HeegaardDiagram.PolarFlow
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# A self-indexing Morse function of the three-sphere

A function of the last coordinate of the unit sphere of `ℝ⁴` that grows from `0` at the south pole
to `3` at the north pole, with the value `3 / 2` on the equator, and the polar field, which is in
normal form with it at both poles.

## Main results

* `Published3.Links.PolarFlow.isSelfIndexingPair_height`: the function and the field.
* `Published3.Links.PolarFlow.isPointedHeegaardDiagram_height`: the diagram of genus zero.
-/

open Filter FloerAnalysis Metric Real Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.PolarFlow

/-! ### The profile -/

/-- The height as a function of the last coordinate: up to `- 1 / 2` it is the square of the
distance from the south pole in a chart, from `1 / 2` on it is `3` minus that from the north pole.
-/
def profile (t : ℝ) : ℝ :=
  (1 - smoothTransition (t + 1 / 2)) * ((1 + t) / (4 * (1 - t))) +
    smoothTransition (t + 1 / 2) * (3 - (1 - t) / (4 * (1 + t)))

theorem profile_of_le {t : ℝ} (ht : t ≤ -(1 / 2)) : profile t = (1 + t) / (4 * (1 - t)) := by
  rw [profile, smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem profile_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : profile t = 3 - (1 - t) / (4 * (1 + t)) := by
  rw [profile, smoothTransition.one_of_one_le (by linarith)]
  ring

theorem profile_zero : profile 0 = 3 / 2 := by
  rw [profile, zero_add, smoothTransition_half]
  norm_num

theorem contDiff_profile : ContDiff ℝ ∞ profile := by
  have hA : ∀ t : ℝ, t ≠ 1 → ContDiffAt ℝ ∞ (fun t : ℝ => (1 + t) / (4 * (1 - t))) t :=
    fun t ht => (contDiffAt_const.add contDiffAt_id).div
      (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id))
        (mul_ne_zero (by norm_num) (sub_ne_zero.2 ht.symm))
  have hB : ∀ t : ℝ, t ≠ -1 → ContDiffAt ℝ ∞ (fun t : ℝ => 3 - (1 - t) / (4 * (1 + t))) t :=
    fun t ht => contDiffAt_const.sub ((contDiffAt_const.sub contDiffAt_id).div
      (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id))
        (mul_ne_zero (by norm_num) fun h => ht (by linarith [show 1 + t = 0 from h])))
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases lt_or_ge t (-(1 / 2)) with h | h
  · exact (hA t (by linarith)).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds h) fun s hs => profile_of_le hs.le)
  rcases lt_or_ge (1 / 2) t with h' | h'
  · exact (hB t (by linarith)).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds h') fun s hs => profile_of_ge hs.le)
  have hψ : ContDiffAt ℝ ∞ (fun t : ℝ => smoothTransition (t + 1 / 2)) t :=
    smoothTransition.contDiffAt.comp t (contDiffAt_id.add contDiffAt_const)
  exact ((contDiffAt_const.sub hψ).mul (hA t (by linarith))).add (hψ.mul (hB t (by linarith)))

/-- The profile grows between the poles. -/
theorem deriv_profile_pos {t : ℝ} (h1 : -1 < t) (h2 : t < 1) : 0 < deriv profile t := by
  have hA : HasDerivAt (fun t : ℝ => (1 + t) / (4 * (1 - t))) (1 / (2 * (1 - t) ^ 2)) t := by
    have h0 : 1 - t ≠ 0 := by linarith
    refine (((hasDerivAt_id t).const_add 1).div (((hasDerivAt_id t).const_sub 1).const_mul 4)
      (mul_ne_zero (by norm_num) h0)).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hB : HasDerivAt (fun t : ℝ => 3 - (1 - t) / (4 * (1 + t))) (1 / (2 * (1 + t) ^ 2)) t := by
    have h0 : 1 + t ≠ 0 := by linarith
    refine ((((hasDerivAt_id t).const_sub 1).div (((hasDerivAt_id t).const_add 1).const_mul 4)
      (mul_ne_zero (by norm_num) h0)).const_sub 3).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  rcases lt_or_ge t (-(1 / 2)) with h | h
  · have e : profile =ᶠ[𝓝 t] fun t => (1 + t) / (4 * (1 - t)) :=
      eventually_of_mem (Iio_mem_nhds h) fun s hs => profile_of_le hs.le
    rw [e.deriv_eq, hA.deriv]
    exact div_pos one_pos (mul_pos two_pos (pow_pos (by linarith) 2))
  rcases lt_or_ge (1 / 2) t with h' | h'
  · have e : profile =ᶠ[𝓝 t] fun t => 3 - (1 - t) / (4 * (1 + t)) :=
      eventually_of_mem (Ioi_mem_nhds h') fun s hs => profile_of_ge hs.le
    rw [e.deriv_eq, hB.deriv]
    exact div_pos one_pos (mul_pos two_pos (pow_pos (by linarith) 2))
  have hψ : HasDerivAt (fun t : ℝ => smoothTransition (t + 1 / 2))
      (deriv smoothTransition (t + 1 / 2)) t := by
    simpa using (((smoothTransition.contDiff (n := 1)).differentiable (by simp)
      (t + 1 / 2)).hasDerivAt.comp_add_const t (1 / 2))
  have hd := ((hψ.const_sub 1).mul hA).add (hψ.mul hB)
  rw [(show HasDerivAt profile _ t from hd).deriv]
  have h0 : 0 ≤ deriv smoothTransition (t + 1 / 2) := smoothTransition.monotone.deriv_nonneg
  have e1 : (1 + t) / (4 * (1 - t)) ≤ 3 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have e2 : (1 - t) / (4 * (1 + t)) ≤ 3 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have e3 : 1 / 8 ≤ 1 / (2 * (1 - t) ^ 2) :=
    one_div_le_one_div_of_le (mul_pos two_pos (pow_pos (by linarith) 2)) (by nlinarith)
  have e4 : 1 / 8 ≤ 1 / (2 * (1 + t) ^ 2) :=
    one_div_le_one_div_of_le (mul_pos two_pos (pow_pos (by linarith) 2)) (by nlinarith)
  have h1' := mul_le_mul_of_nonneg_left e3 (sub_nonneg.2 (smoothTransition.le_one (t + 1 / 2)))
  have h2' := mul_le_mul_of_nonneg_left e4 (smoothTransition.nonneg (t + 1 / 2))
  have h3' := mul_nonneg h0 (show 0 ≤ 3 - (1 - t) / (4 * (1 + t)) - (1 + t) / (4 * (1 - t)) by
    linarith)
  linarith

/-- The southern hemisphere is where the profile is at most `3 / 2`. -/
theorem profile_le_iff {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    (profile t ≤ 3 / 2 ↔ t ≤ 0) ∧ (3 / 2 ≤ profile t ↔ 0 ≤ t) := by
  have h : StrictMonoOn profile (Icc (-1) 1) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    contDiff_profile.continuous.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      exact deriv_profile_pos ht.1 ht.2
  have h0 : (0 : ℝ) ∈ Icc (-1) 1 := by norm_num
  rw [← profile_zero]
  exact ⟨h.le_iff_le ht h0, h.le_iff_le h0 ht⟩

/-! ### The height -/

/-- The self-indexing height of the sphere. -/
def height (q : S3) : ℝ := profile ((q : EuclideanSpace ℝ (Fin 4)) 3)

/-- The last coordinate of a point of the sphere. -/
theorem coord_mem (q : S3) : (q : EuclideanSpace ℝ (Fin 4)) 3 ∈ Icc (-1) 1 := by
  have h := Manifold.sum_sq_of_mem_sphere_fin_four q
  exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))

/-- The coordinates about the pole `(0, 0, 0, s)`, on the points of `ℝ⁴`. -/
def polarCoord (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => x i.castSucc / (2 * (1 + s * x 3))

/-- The point of the sphere with given coordinates about the pole `(0, 0, 0, s)`. -/
def polarInv (s : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  (1 + 4 * ‖z‖ ^ 2)⁻¹ • !₂[4 * z 0, 4 * z 1, 4 * z 2, s * (1 - 4 * ‖z‖ ^ 2)]

theorem norm_sq_three (z : EuclideanSpace ℝ (Fin 3)) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

variable {s : ℝ}

theorem norm_polarCoord (hs : s * s = 1) (q : S3)
    (hq : 1 / 2 < s * (q : EuclideanSpace ℝ (Fin 4)) 3) :
    ‖polarCoord s q‖ ^ 2 = (1 - s * (q : EuclideanSpace ℝ (Fin 4)) 3) /
      (4 * (1 + s * (q : EuclideanSpace ℝ (Fin 4)) 3)) := by
  have h := Manifold.sum_sq_of_mem_sphere_fin_four q
  have h0 : 1 + s * (q : EuclideanSpace ℝ (Fin 4)) 3 ≠ 0 := by linarith
  rw [norm_sq_three]
  simp only [polarCoord, Fin.castSucc_zero, Fin.castSucc_one]
  rw [show Fin.castSucc (2 : Fin 3) = 2 from rfl]
  field_simp
  linear_combination 4 * h + 4 * (q : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 * hs

theorem sum_sq_polarInv (hs : s * s = 1) (z : EuclideanSpace ℝ (Fin 3)) :
    polarInv s z ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h0 : 1 + 4 * ‖z‖ ^ 2 ≠ 0 := by positivity
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, sqrt_eq_one]
  simp only [norm_eq_abs, sq_abs, Fin.sum_univ_four, polarInv, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  rw [norm_sq_three]
  linear_combination (1 - 4 * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)) ^ 2 * hs

theorem contDiffAt_polarCoord {x : EuclideanSpace ℝ (Fin 4)} (hx : 1 / 2 < s * x 3) :
    ContDiffAt ℝ ∞ (polarCoord s) x :=
  contDiffAt_piLp' 2 fun i => (contDiffAt_piLp_apply 2).div
    (contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_piLp_apply 2))))
    (by linarith)

theorem contDiff_polarInv : ContDiff ℝ ∞ (polarInv s) := by
  have hn : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => 4 * ‖z‖ ^ 2 :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  have hc : ∀ i, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => 4 * z i := fun i =>
    contDiff_const.mul (contDiff_piLp_apply 2)
  refine ((contDiff_const.add hn).inv fun z => by positivity).smul (contDiff_piLp' 2 fun i => ?_)
  fin_cases i
  exacts [hc 0, hc 1, hc 2, contDiff_const.mul (contDiff_const.sub hn)]

/-- The coordinates about the pole `(0, 0, 0, s)`, as a chart. -/
def polarChart (hs : s * s = 1) : OpenPartialHomeomorph S3 (EuclideanSpace ℝ (Fin 3)) where
  toFun q := polarCoord s q
  invFun z := ⟨polarInv s z, sum_sq_polarInv hs z⟩
  source := {q | 1 / 2 < s * (q : EuclideanSpace ℝ (Fin 4)) 3}
  target := {z | 12 * ‖z‖ ^ 2 < 1}
  map_source' q hq := by
    have hq' : 1 / 2 < s * (q : EuclideanSpace ℝ (Fin 4)) 3 := hq
    show 12 * ‖polarCoord s q‖ ^ 2 < 1
    rw [norm_polarCoord hs q hq, ← mul_div_assoc, div_lt_one (by linarith)]
    linarith
  map_target' z hz := by
    have hz' : 12 * ‖z‖ ^ 2 < 1 := hz
    show 1 / 2 < s * ((1 + 4 * ‖z‖ ^ 2)⁻¹ * (s * (1 - 4 * ‖z‖ ^ 2)))
    rw [show s * ((1 + 4 * ‖z‖ ^ 2)⁻¹ * (s * (1 - 4 * ‖z‖ ^ 2))) =
      s * s * ((1 - 4 * ‖z‖ ^ 2) / (1 + 4 * ‖z‖ ^ 2)) by ring, hs, one_mul,
      lt_div_iff₀ (by positivity)]
    linarith
  left_inv' q hq := Subtype.ext (by
    have hq' : 1 / 2 < s * (q : EuclideanSpace ℝ (Fin 4)) 3 := hq
    have h0 : 1 + s * (q : EuclideanSpace ℝ (Fin 4)) 3 ≠ 0 := by linarith
    have hn := norm_polarCoord hs q hq
    show polarInv s (polarCoord s q) = q
    rw [polarInv, hn]
    ext i
    fin_cases i
    · simp [polarCoord]
      field_simp
      ring
    · simp [polarCoord]
      field_simp
      ring
    · simp [polarCoord]
      field_simp
      ring
    · simp
      field_simp
      linear_combination (2 * (q : EuclideanSpace ℝ (Fin 4)) 3) * hs)
  right_inv' z _ := by
    have h0 : 1 + 4 * ‖z‖ ^ 2 ≠ 0 := by positivity
    show polarCoord s (polarInv s z) = z
    have h1 : 1 + s * polarInv s z 3 = 2 / (1 + 4 * ‖z‖ ^ 2) := by
      simp [polarInv]
      field_simp
      linear_combination (1 - 4 * ‖z‖ ^ 2) * hs
    ext i
    simp only [polarCoord, h1]
    fin_cases i <;> simp [polarInv] <;> field_simp <;> ring
  open_source := isOpen_lt continuous_const (continuous_const.mul
    ((PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val))
  open_target := isOpen_lt (continuous_const.mul (continuous_norm.pow 2)) continuous_const
  continuousOn_toFun := fun q hq => ((contDiffAt_polarCoord hq).continuousAt.comp
    continuous_subtype_val.continuousAt).continuousWithinAt
  continuousOn_invFun := (contDiff_polarInv.continuous.subtype_mk _).continuousOn

theorem polarChart_mem (hs : s * s = 1) : polarChart hs ∈ IsManifold.maximalAtlas (𝓡 3) ∞ S3 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  refine (polarChart hs).mem_maximalAtlas_of_contMDiffOn (fun q hq => ?_) ?_
  · exact ((contDiffAt_polarCoord hq).contMDiffAt.comp q
      (contMDiff_coe_sphere q)).contMDiffWithinAt
  · exact (contDiff_polarInv.contMDiff.codRestrict_sphere (sum_sq_polarInv hs)).contMDiffOn

/-- In the coordinates about a pole the field is linear. -/
theorem fderiv_polarCoord (hs : s * s = 1) {q : S3}
    (hq : 1 / 2 < s * (q : EuclideanSpace ℝ (Fin 4)) 3) :
    fderiv ℝ (polarCoord s) q (V q) = -s • polarCoord s q := by
  set x := (q : EuclideanSpace ℝ (Fin 4))
  have h0 : 1 + s * x 3 ≠ 0 := by linarith
  have hl : ∀ k : Fin 4, HasDerivAt (fun t : ℝ => x k + t * V x k) (V x k) 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (V x k)).const_add (x k)
  have hline : HasDerivAt (fun t : ℝ => x + t • V x) (V x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (V x)).const_add x
  have hV : ∀ i : Fin 3, V x i.castSucc = -(x 3 * x i.castSucc) := fun i => by
    fin_cases i <;> rfl
  have hV3 : V x 3 = 1 - x 3 ^ 2 := rfl
  ext i
  have h1 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt 0
    (((contDiffAt_polarCoord hq).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      hline (by simp))
  refine h1.unique (((hl i.castSucc).div ((((hl 3).const_mul s).const_add 1).const_mul 2)
    (by simpa using h0)).congr_deriv ?_)
  simp only [zero_mul, add_zero, hV, hV3, polarCoord, PiLp.smul_apply, smul_eq_mul]
  rw [div_eq_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero h0)), ← mul_div_assoc, div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero two_ne_zero h0)]
  linear_combination (4 * x 3 * x i.castSucc * (1 + s * x 3)) * hs

/-- At the poles the height and the field are in normal form. -/
theorem hasMorseZero_height {k : ℕ} (hk : s = 1 ∧ k = 3 ∨ s = -1 ∧ k = 0)
    (h : (0 : ℝ) ^ 2 + s ^ 2 = 1) :
    Export.IsDiagramOfFlow.HasMorseZero height (SphereVectorField.field V) (point 0 s h) k := by
  have hs : s * s = 1 := by linarith
  refine ⟨polarChart hs, polarChart_mem hs, ?_, ?_, fun q hq => ⟨?_, ?_⟩⟩
  · show 1 / 2 < s * s
    rw [hs]
    norm_num
  · show polarCoord s _ = 0
    ext i
    fin_cases i <;> simp [polarCoord, point]
  · have hn := norm_polarCoord hs q hq
    have hq' : 1 / 2 < s * (q : EuclideanSpace ℝ (Fin 4)) 3 := hq
    show profile _ = k + ∑ i : Fin 3, (if (i : ℕ) < k then -1 else 1) * polarCoord s q i ^ 2
    rw [norm_sq_three] at hn
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [one_mul] at hn hq'
      rw [profile_of_ge hq'.le, ← hn]
      simp [Fin.sum_univ_three]
      ring
    · rw [profile_of_le (by linarith)]
      simp only [neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg] at hn
      rw [← hn]
      simp [Fin.sum_univ_three]
  · refine (SphereVectorField.mfderiv_comp_field inner_V q
      ((contDiffAt_polarCoord hq).differentiableAt (by simp))).trans ?_
    rw [fderiv_polarCoord hs hq]
    ext i
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · show -1 * polarCoord 1 q i = (if (i : ℕ) < 3 then -1 else 1) * polarCoord 1 q i
      rw [if_pos i.isLt]
    · show - -1 * polarCoord (-1) q i = (if (i : ℕ) < 0 then -1 else 1) * polarCoord (-1) q i
      rw [if_neg (Nat.not_lt_zero _), neg_neg]

/-- The height and the field are a self-indexing pair with one minimum and one maximum. -/
theorem isSelfIndexingPair_height (a b : Fin 0 → S3) :
    Export.IsDiagramOfFlow.IsSelfIndexingPair height (SphereVectorField.field V)
      (point 0 (-1) (by norm_num)) (point 0 1 (by norm_num)) a b := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hV : ContDiff ℝ ∞ V := contDiff_piLp' 2 fun i => by
    have hc : ∀ i, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x i := fun i =>
      contDiff_piLp_apply 2
    fin_cases i
    exacts [((hc 3).mul (hc 0)).neg, ((hc 3).mul (hc 1)).neg, ((hc 3).mul (hc 2)).neg,
      contDiff_const.sub ((hc 3).pow 2)]
  have hf : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => profile (x 3) :=
    contDiff_profile.comp (contDiff_piLp_apply 2)
  refine ⟨hf.contMDiff.comp contMDiff_coe_sphere, SphereVectorField.contMDiff_field inner_V hV,
    fun i => i.elim0, fun i => i.elim0, hasMorseZero_height (Or.inr ⟨rfl, rfl⟩) _,
    fun i => i.elim0, fun i => i.elim0, hasMorseZero_height (Or.inl ⟨rfl, rfl⟩) _, fun q hq => ?_⟩
  have hne : ∀ r : ℝ, ∀ h : (0 : ℝ) ^ 2 + r ^ 2 = 1, q ≠ point 0 r h →
      (q : EuclideanSpace ℝ (Fin 4)) 3 ≠ r := by
    rintro r h hr rfl
    have h1 := Manifold.sum_sq_of_mem_sphere_fin_four q
    have h2 : ∀ i : Fin 3, (q : EuclideanSpace ℝ (Fin 4)) i.castSucc = 0 := fun i =>
      pow_eq_zero_iff two_ne_zero |>.1 <| (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        sq_nonneg ((q : EuclideanSpace ℝ (Fin 4)) (Fin.castSucc j))).1 (by
          rw [Fin.sum_univ_three]
          exact (by linarith : (q : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
            (q : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 = 0))
        i (Finset.mem_univ i)
    refine hr (Subtype.ext ?_)
    ext i
    fin_cases i
    exacts [h2 0, h2 1, h2 2, rfl]
  have h1 : -1 < (q : EuclideanSpace ℝ (Fin 4)) 3 :=
    (coord_mem q).1.lt_of_ne' (hne _ _ fun h => hq (Or.inl (Or.inl h)))
  have h2 : (q : EuclideanSpace ℝ (Fin 4)) 3 < 1 :=
    (coord_mem q).2.lt_of_ne (hne _ _ fun h => hq (Or.inr (Or.inl h)))
  have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => profile (x 3))
      (deriv profile ((q : EuclideanSpace ℝ (Fin 4)) 3) • PiLp.proj 2 (fun _ : Fin 4 => ℝ) 3)
      (q : EuclideanSpace ℝ (Fin 4)) :=
    ((contDiff_profile.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt _
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) 3).hasFDerivAt
  refine lt_of_lt_of_eq ?_ (SphereVectorField.mfderiv_comp_field inner_V q
    hd.differentiableAt).symm
  rw [hd.fderiv]
  exact mul_pos (deriv_profile_pos h1 h2) (by
    show 0 < 1 - (q : EuclideanSpace ℝ (Fin 4)) 3 ^ 2
    nlinarith)

/-- The hemispheres below and above the equator, without circles and with a basepoint on the
equator, are a pointed Heegaard diagram of genus zero. -/
theorem isPointedHeegaardDiagram_height (α β : Fin (0 + 1 - 1) → Circle → S3) :
    Manifold3.IsPointedHeegaardDiagram 0 1 {q | height q ≤ 3 / 2} {q | 3 / 2 ≤ height q} α β
      ![point 1 0 (by norm_num)] := by
  have h1 : {q | height q ≤ 3 / 2} = {q : S3 | 0 ≤ inner ℝ (q : EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace.single 3 (-1))} := Set.ext fun q => by
    simp [EuclideanSpace.inner_single_right, height, (profile_le_iff (coord_mem q)).1]
  have h2 : {q | 3 / 2 ≤ height q} = {q : S3 | inner ℝ (q : EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace.single 3 (-1)) ≤ 0} := Set.ext fun q => by
    simp [EuclideanSpace.inner_single_right, height, (profile_le_iff (coord_mem q)).2]
  have h3 : height (point 1 0 (by norm_num)) = 3 / 2 := profile_zero
  refine Manifold3.isPointedHeegaardDiagram_one_iff.2 ⟨Manifold3.isHeegaardDiagram_zero_iff.2 ?_,
    fun p hp => ?_, ⟨h3.le, h3.ge⟩, ?_⟩
  · rw [h1, h2]
    exact Manifold3.isHeegaardSplitting_hemispheres (by simp) _ (by simp)
  · exact absurd hp.1 (by simp [Manifold3.circleSet])
  · simp [Manifold3.circleSet]

end Published3.Links.PolarFlow
