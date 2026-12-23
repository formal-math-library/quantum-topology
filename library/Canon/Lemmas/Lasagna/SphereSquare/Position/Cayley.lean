/-
Rotations of space by Cayley's formula, and the parameters that make two maps critical.
-/
import Canon.Lemmas.Lasagna.Pole.TiltCritical

/-!
# Cayley rotations

For a vector `v` of space the rotation `cayley v` is the linear map sending `x` to the one `w`
with `w - x = v × (w + x)`.  For two maps `a`, `b` of a piece of the plane to the unit sphere,
almost no `v` has a point `s` with `cayley v (b s) = a s` at which the differential of
`cayley v ∘ b - a` has a kernel: such `v` are critical values of a map of space to itself.

## Main definitions

* `Lasagna.SphereSquare.cayley`: the rotation.
* `Lasagna.SphereSquare.cayleyParameter`: the parameters carrying one unit vector to another.

## Main results

* `Lasagna.SphereSquare.eq_cayley`: the defining relation has one solution.
* `Lasagna.SphereSquare.null_setOf_critical_cayley`: critical parameters form a null set.
-/

open scoped ContDiff InnerProductSpace Topology
open MeasureTheory Set Function

noncomputable section

namespace Lasagna.SphereSquare

open Pole (cross inner_eq_three contDiff_cross inner_cross_self)

/-- Three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The cross product is bounded and bilinear. -/
theorem isBoundedBilinearMap_cross :
    IsBoundedBilinearMap ℝ fun q : E3 × E3 => cross q.1 q.2 where
  add_left a b c := by ext i; fin_cases i <;> simp [cross] <;> ring
  smul_left r a c := by ext i; fin_cases i <;> simp [cross] <;> ring
  add_right a b c := by ext i; fin_cases i <;> simp [cross] <;> ring
  smul_right r a c := by ext i; fin_cases i <;> simp [cross] <;> ring
  bound := ⟨1, one_pos, fun a b => by
    refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
    have h := inner_cross_self a b
    simp only [real_inner_self_eq_norm_mul_norm] at h
    rw [h]
    nlinarith [mul_self_nonneg ⟪a, b⟫_ℝ]⟩

/-- The rotation with Cayley parameter `v`. -/
def cayley (v : E3) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x =>
        (1 + ⟪v, v⟫_ℝ)⁻¹ • ((1 - ⟪v, v⟫_ℝ) • x + (2 * ⟪v, x⟫_ℝ) • v + (2 : ℝ) • cross v x)
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [cross, inner_eq_three] <;> ring
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp [cross, inner_eq_three] <;> ring }

/-- The formula for the rotation. -/
theorem cayley_apply (v x : E3) : cayley v x =
    (1 + ⟪v, v⟫_ℝ)⁻¹ • ((1 - ⟪v, v⟫_ℝ) • x + (2 * ⟪v, x⟫_ℝ) • v + (2 : ℝ) • cross v x) :=
  rfl

/-- The rotation with parameter zero is the identity. -/
theorem cayley_zero (x : E3) : cayley 0 x = x := by
  rw [cayley_apply]
  ext i
  fin_cases i <;> simp [cross]

/-- The rotation varies smoothly with the parameter and the point. -/
theorem contDiff_cayley : ContDiff ℝ ∞ fun q : E3 × E3 => cayley q.1 q.2 := by
  have hi : ContDiff ℝ ∞ fun q : E3 × E3 => ⟪q.1, q.1⟫_ℝ := contDiff_fst.inner ℝ contDiff_fst
  simp only [cayley_apply]
  exact ((contDiff_const.add hi).inv fun q => by
      nlinarith [real_inner_self_nonneg (x := q.1)]).smul
    ((((contDiff_const.sub hi).smul contDiff_snd).add
      ((contDiff_const.mul (contDiff_fst.inner ℝ contDiff_snd)).smul contDiff_fst)).add
      (contDiff_cross.const_smul (2 : ℝ)))

/-- The defining relation of the rotation. -/
theorem cayley_sub (v x : E3) : cayley v x - x = cross v (cayley v x + x) := by
  have h : (1 + (v 0 * v 0 + v 1 * v 1 + v 2 * v 2)) ≠ 0 := by
    nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  ext i
  simp only [cayley_apply, inner_eq_three]
  fin_cases i <;> simp [cross] <;> field_simp <;> ring

/-- **The relation determines the image.** -/
theorem eq_cayley {v x w : E3} (h : w - x = cross v (w + x)) : w = cayley v x := by
  have hd : w - cayley v x = cross v (w - cayley v x) := by
    calc w - cayley v x = (w - x) - (cayley v x - x) := by abel
      _ = cross v (w + x) - cross v (cayley v x + x) := by rw [h, ← cayley_sub]
      _ = cross v ((w + x) - (cayley v x + x)) :=
        isBoundedBilinearMap_cross.map_sub_right.symm
      _ = cross v (w - cayley v x) := by rw [add_sub_add_right_eq_sub]
  have h0 : ∀ d : E3, ⟪d, cross v d⟫_ℝ = 0 := fun d => by
    simp [cross, inner_eq_three]; ring
  have := h0 (w - cayley v x)
  rw [← hd, real_inner_self_eq_norm_mul_norm, mul_self_eq_zero, norm_eq_zero, sub_eq_zero] at this
  exact this

/-- The opposite parameter gives the inverse rotation. -/
theorem cayley_neg_cayley (v x : E3) : cayley (-v) (cayley v x) = x := by
  refine (eq_cayley ?_).symm
  have h := cayley_sub v x
  rw [← neg_sub, h, add_comm x]
  ext i
  fin_cases i <;> simp [cross] <;> ring

/-- A rotation keeps lengths. -/
theorem norm_cayley (v x : E3) : ‖cayley v x‖ = ‖x‖ := by
  have h : ⟪cayley v x - x, cayley v x + x⟫_ℝ = 0 := by
    rw [cayley_sub]
    generalize cayley v x + x = d
    simp [cross, inner_eq_three]
    ring
  rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm x (cayley v x)] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  linarith

/-- The parameters `v` with `cayley v b = a`, for unit vectors with `a + b ≠ 0`, as the values
of `t`. -/
def cayleyParameter (a b : E3) (t : ℝ) : E3 :=
  (⟪a + b, a + b⟫_ℝ)⁻¹ • cross (a + b) (a - b) + t • (a + b)

/-- The parameters solve the relation. -/
theorem sub_eq_cross_cayleyParameter {a b : E3} (hn : ⟪a, a⟫_ℝ = ⟪b, b⟫_ℝ) (hab : a + b ≠ 0)
    (t : ℝ) : a - b = cross (cayleyParameter a b t) (a + b) := by
  have hc : ⟪a + b, a + b⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hab
  have hd : ⟪a + b, a - b⟫_ℝ = 0 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm a b, hn]
    ring
  have hid : ∀ c d : E3, cross (cross c d) c = ⟪c, c⟫_ℝ • d - ⟪c, d⟫_ℝ • c := fun c d => by
    simp only [inner_eq_three]
    ext i
    fin_cases i <;> simp [cross] <;> ring
  have hcc : cross (a + b) (a + b) = 0 := by
    ext i
    fin_cases i <;> simp [cross] <;> ring
  rw [cayleyParameter, isBoundedBilinearMap_cross.add_left, isBoundedBilinearMap_cross.smul_left,
    isBoundedBilinearMap_cross.smul_left, hid, hcc, hd, smul_zero, zero_smul, sub_zero, add_zero,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- A vector with zero cross product with a nonzero one is a multiple of it. -/
theorem exists_eq_smul_of_cross_eq_zero {c x : E3} (hc : c ≠ 0) (h : cross x c = 0) :
    ∃ μ : ℝ, x = μ • c := by
  refine ⟨(⟪c, c⟫_ℝ)⁻¹ * ⟪x, c⟫_ℝ, ?_⟩
  have hid : ⟪c, c⟫_ℝ • x - ⟪x, c⟫_ℝ • c = cross c (cross x c) := by
    simp only [inner_eq_three]
    ext i
    fin_cases i <;> simp [cross] <;> ring
  have h0 : cross c 0 = 0 := by ext i; fin_cases i <;> simp [cross]
  rw [h, h0, sub_eq_zero] at hid
  rw [mul_smul, ← hid, inv_smul_smul₀ (inner_self_ne_zero.2 hc)]

/-- Every parameter carrying `b` to `a` is one of them. -/
theorem exists_cayleyParameter_eq {a b v : E3} (hb : b ≠ 0) (h : cayley v b = a) :
    a + b ≠ 0 ∧ ∃ t, cayleyParameter a b t = v := by
  have hrel : a - b = cross v (a + b) := by
    have := cayley_sub v b
    rwa [h] at this
  have hab : a + b ≠ 0 := fun h0 => hb (by
    have hz : a - b = 0 := by
      rw [hrel, h0]
      ext i
      fin_cases i <;> simp [cross]
    have h2 : (2 : ℝ) • b = 0 := by
      rw [two_smul, show b + b = (a + b) - (a - b) by abel, h0, hz, sub_zero]
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero)
  refine ⟨hab, ?_⟩
  have hn : ⟪a, a⟫_ℝ = ⟪b, b⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← h, norm_cayley]
  have h0 : cross (v - cayleyParameter a b 0) (a + b) = 0 :=
    isBoundedBilinearMap_cross.map_sub_left.trans (by
      rw [← hrel, ← sub_eq_cross_cayleyParameter hn hab, sub_self])
  obtain ⟨μ, hμ⟩ := exists_eq_smul_of_cross_eq_zero hab h0
  refine ⟨μ, ?_⟩
  rw [sub_eq_iff_eq_add] at hμ
  rw [hμ, cayleyParameter, cayleyParameter, zero_smul, add_zero, add_comm]

/-- **Critical parameters are null.**  Let `a`, `b` map an open set of the plane smoothly to the
unit sphere.  For almost every `v` there is no `s` with `cayley v (b s) = a s` at which some
nonzero vector is in the kernel of the differential of `cayley v ∘ b - a`. -/
theorem null_setOf_critical_cayley {O : Set (EuclideanSpace ℝ (Fin 2))} (hO : IsOpen O)
    {a b : EuclideanSpace ℝ (Fin 2) → E3} (ha : DifferentiableOn ℝ a O)
    (hb : DifferentiableOn ℝ b O) (han : ∀ s ∈ O, ‖a s‖ = 1) (hbn : ∀ s ∈ O, ‖b s‖ = 1) :
    volume {v : E3 | ∃ s ∈ O, cayley v (b s) = a s ∧
      ∃ ξ, ξ ≠ 0 ∧ cayley v (fderiv ℝ b s ξ) = fderiv ℝ a s ξ} = 0 := by
  let P : E3 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  let T : E3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  let J : EuclideanSpace ℝ (Fin 2) → ℝ → E3 := fun s t => !₂[s 0, s 1, t]
  have hP : ∀ s t, P (J s t) = s ∧ T (J s t) = t := fun s t => by
    refine ⟨?_, by simp [T, J]⟩
    ext i
    fin_cases i <;> simp [P, J]
  let G : E3 → E3 := fun x => cayleyParameter (a (P x)) (b (P x)) (T x)
  set D : Set E3 := {x | P x ∈ O ∧ a (P x) + b (P x) ≠ 0}
  have hD : IsOpen D := ((ha.continuousOn.add hb.continuousOn).isOpen_inter_preimage hO
    isOpen_ne).preimage P.continuous
  have haP : ∀ x ∈ D, DifferentiableAt ℝ (fun y => a (P y)) x ∧
      DifferentiableAt ℝ (fun y => b (P y)) x := fun x hx =>
    ⟨((ha.differentiableAt (hO.mem_nhds hx.1))).comp x P.differentiableAt,
      ((hb.differentiableAt (hO.mem_nhds hx.1))).comp x P.differentiableAt⟩
  have hG : ∀ x ∈ D, DifferentiableAt ℝ G x := fun x hx => by
    obtain ⟨h1, h2⟩ := haP x hx
    exact (((h1.add h2).inner ℝ (h1.add h2)).inv (inner_self_ne_zero.2 hx.2)).smul
      ((contDiff_cross.differentiable (by simp) _).comp x ((h1.add h2).prodMk (h1.sub h2)))
      |>.add (T.differentiableAt.smul (h1.add h2))
  refine measure_mono_null (t := G '' {x ∈ D | (fderiv ℝ G x).det = 0}) ?_
    (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hG x hx.1).hasFDerivAt.hasFDerivWithinAt) fun x hx => hx.2)
  rintro v ⟨s, hs, hv, ξ, hξ, hker⟩
  obtain ⟨hab, t, ht⟩ := exists_cayleyParameter_eq (a := a s)
    (norm_ne_zero_iff.1 (by rw [hbn s hs]; exact one_ne_zero)) hv
  obtain ⟨hPs, hTt⟩ := hP s t
  have hxD : J s t ∈ D := by simp [D, hPs, hs, hab]
  have hGx : G (J s t) = v := by simp [G, hPs, hTt, ht]
  refine ⟨J s t, ⟨hxD, ?_⟩, hGx⟩
  -- the derivative of the relation
  set L := fderiv ℝ G (J s t) with hL
  have hA : HasFDerivAt (fun y => a (P y)) ((fderiv ℝ a s).comp P) (J s t) :=
    HasFDerivAt.comp (J s t) (by rw [hPs]; exact (ha.differentiableAt (hO.mem_nhds hs)).hasFDerivAt)
      P.hasFDerivAt
  have hB : HasFDerivAt (fun y => b (P y)) ((fderiv ℝ b s).comp P) (J s t) :=
    HasFDerivAt.comp (J s t) (by rw [hPs]; exact (hb.differentiableAt (hO.mem_nhds hs)).hasFDerivAt)
      P.hasFDerivAt
  have heq : (fun y => a (P y) - b (P y)) =ᶠ[𝓝 (J s t)]
      fun y => cross (G y) (a (P y) + b (P y)) := by
    filter_upwards [hD.mem_nhds hxD] with y hy
    refine sub_eq_cross_cayleyParameter ?_ hy.2 _
    simp [han _ hy.1, hbn _ hy.1]
  have h1 := (hA.sub hB).congr_of_eventuallyEq heq.symm
  have h2 := (isBoundedBilinearMap_cross.hasFDerivAt
    (G (J s t), a (P (J s t)) + b (P (J s t)))).comp
    (J s t) ((hG _ hxD).hasFDerivAt.prodMk (hA.add hB))
  have key := DFunLike.congr_fun (h1.unique h2) (J ξ 0)
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, IsBoundedBilinearMap.deriv_apply, hGx, hPs,
    (hP ξ 0).1] at key
  rw [← hL] at key
  have hk : fderiv ℝ a s ξ - fderiv ℝ b s ξ =
      cross v (fderiv ℝ a s ξ + fderiv ℝ b s ξ) := by
    rw [← hker]
    exact cayley_sub v _
  rw [← hk, left_eq_add] at key
  obtain ⟨μ, hμ⟩ := exists_eq_smul_of_cross_eq_zero hab key
  -- the derivative along the parameter
  have hline : HasDerivAt (fun r : ℝ => J s t + r • J 0 1) (J 0 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (J 0 1)).const_add (J s t)
  have hGl := HasFDerivAt.comp_hasDerivAt (l := G) (0 : ℝ)
    (by simpa using (hG _ hxD).hasFDerivAt) hline
  have hGl' : HasDerivAt (G ∘ fun r : ℝ => J s t + r • J 0 1) (a s + b s) 0 := by
    have e : (G ∘ fun r : ℝ => J s t + r • J 0 1) = fun r =>
        (⟪a s + b s, a s + b s⟫_ℝ)⁻¹ • cross (a s + b s) (a s - b s) +
          (t + r) • (a s + b s) := by
      funext r
      simp [G, cayleyParameter, hPs, hTt, (hP 0 1).1, (hP 0 1).2]
    rw [e]
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add t).smul_const (a s + b s)).const_add
      ((⟪a s + b s, a s + b s⟫_ℝ)⁻¹ • cross (a s + b s) (a s - b s))
  have hL1 : L (J 0 1) = a s + b s := hGl.unique hGl'
  by_contra hdet
  have hinj := (LinearMap.equivOfDetNeZero (L : E3 →ₗ[ℝ] E3) hdet).injective
  have h0 : L (J ξ 0 - μ • J 0 1) = 0 := by rw [map_sub, map_smul, hμ, hL1, sub_self]
  have := hinj (h0.trans (map_zero L).symm)
  refine hξ ?_
  have := congrArg P this
  simpa [map_sub, (hP ξ 0).1, (hP 0 1).1] using this

end Lasagna.SphereSquare

end
