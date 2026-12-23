/-
Small shifts of the disc coordinate in the tubes of a link, in 4-space.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.MovingStrands
import Canon.Lemmas.Manifold.SupportedPerturbation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Shifts in the tubes of the shells

The radius, the parameter of a component and the coordinate of the disc are coordinates on the
union of the tubes over all spheres about the origin.  A compactly supported displacement of the
disc coordinate, depending on the radius and on that coordinate, gives a family of maps of `ℝ⁴`,
and its small members make supported families.

## Main definitions and results

* `Lasagna.tubeShellPoint`: the coordinates.
* `Lasagna.shellShift T D s`: the shift by `s • D`.
* `Lasagna.contDiff_shellShift`, `Lasagna.exists_isSupportedFamily_shellShift`: it is smooth, and
  small shifts end supported families of shifts.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  (T : Knot.Tube L)

/-- The point with given radius, parameter and disc coordinate. -/
def tubeShellPoint (i : Fin m) (p : ℝ × ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  p.1 • tubeFun T i p.2

theorem contDiff_tubeShellPoint (i : Fin m) : ContDiff ℝ ∞ (tubeShellPoint T i) :=
  contDiff_fst.smul ((contDiff_tubeFun T i).comp contDiff_snd)

theorem shellPoint_periodic (i : Fin m) (r t : ℝ) (w : ℂ) (n : ℤ) :
    tubeShellPoint T i (r, t + n * (2 * Real.pi), w) = tubeShellPoint T i (r, t, w) := by
  simp only [tubeShellPoint, tubeFun_periodic]

theorem norm_tubeShellPoint (i : Fin m) {p : ℝ × ℝ × ℂ} (hp : 0 ≤ p.1) : ‖tubeShellPoint T i p‖ = p.1 := by
  rw [tubeShellPoint, norm_smul, norm_tubeFun, mul_one, Real.norm_of_nonneg hp]

theorem fderiv_shellPoint (i : Fin m) (p v : ℝ × ℝ × ℂ) :
    fderiv ℝ (tubeShellPoint T i) p v =
      p.1 • fderiv ℝ (tubeFun T i) p.2 v.2 + v.1 • tubeFun T i p.2 := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).smul
    (((contDiff_tubeFun T i).differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd)
  rw [show tubeShellPoint T i = _ from rfl]
  erw [h.fderiv]
  simp

theorem injective_fderiv_tubeShellPoint (i : Fin m) {p : ℝ × ℝ × ℂ} (hp : p.1 ≠ 0) :
    Injective (fderiv ℝ (tubeShellPoint T i) p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_shellPoint] at hv
  have h1 : v.1 = 0 := by
    have := congrArg (fun x => inner ℝ (tubeFun T i p.2) x) hv
    simpa [inner_add_right, inner_smul_right, inner_tubeFun_fderiv, real_inner_self_eq_norm_sq,
      norm_tubeFun] using this
  rw [h1, zero_smul, add_zero, smul_eq_zero] at hv
  exact Prod.ext h1 ((injective_iff_map_eq_zero _).1 (injective_fderiv_tubeFun T i _) _
    (hv.resolve_left hp))

/-- At a positive radius the coordinates are local coordinates of `ℝ⁴`. -/
theorem exists_localInverse_shellPoint (i : Fin m) {p : ℝ × ℝ × ℂ} (hp : p.1 ≠ 0) :
    ∃ g : EuclideanSpace ℝ (Fin 4) → ℝ × ℝ × ℂ, ContDiffAt ℝ ∞ g (tubeShellPoint T i p) ∧
      g (tubeShellPoint T i p) = p ∧ ∀ᶠ y in 𝓝 (tubeShellPoint T i p), tubeShellPoint T i (g y) = y := by
  have hinj := injective_fderiv_tubeShellPoint T i hp
  have hfr : Module.finrank ℝ (ℝ × ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp [Complex.finrank_real_complex]
  let e : (ℝ × ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (LinearEquiv.ofBijective (fderiv ℝ (tubeShellPoint T i) p).toLinearMap
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1
        hinj⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt (tubeShellPoint T i) (e : (ℝ × ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4)) p :=
    ((contDiff_tubeShellPoint T i).differentiable (by simp) p).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v => rfl)
  have hc := (contDiff_tubeShellPoint T i).contDiffAt (x := p)
  refine ⟨hc.localInverse hd (by simp), hc.to_localInverse hd (by simp),
    hc.localInverse_apply_image hd (by simp), ?_⟩
  exact (hc.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse

/-- The coordinates are determined up to the period. -/
theorem shellPoint_eq {i j : Fin m} {p q : ℝ × ℝ × ℂ} (hp : 0 < p.1) (hq : 0 < q.1)
    (h : tubeShellPoint T i p = tubeShellPoint T j q) :
    i = j ∧ p.1 = q.1 ∧ p.2.2 = q.2.2 ∧ ∃ n : ℤ, p.2.1 = q.2.1 + n * (2 * Real.pi) := by
  have h1 : p.1 = q.1 := by rw [← norm_tubeShellPoint T i hp.le, h, norm_tubeShellPoint T j hq.le]
  obtain ⟨hi, hw, n, hn⟩ := T.injective (Subtype.ext (smul_right_injective _ hp.ne'
    (by simpa only [tubeShellPoint, tubeFun, h1] using h)) : T i p.2 = T j q.2)
  exact ⟨hi, h1, hw, n, by linarith⟩

/-- The shift of the disc coordinates by `s • D`. -/
def shellShift (D : Fin m → ℝ × ℂ → ℂ) (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) := by
  classical
  exact if h : ∃ a : Fin m × (ℝ × ℝ × ℂ), 0 < a.2.1 ∧ x = tubeShellPoint T a.1 a.2 then
    tubeShellPoint T h.choose.1 (h.choose.2.1, h.choose.2.2.1,
      h.choose.2.2.2 + s • D h.choose.1 (h.choose.2.1, h.choose.2.2.2))
  else x

variable {T} {D : Fin m → ℝ × ℂ → ℂ}

theorem shellShift_apply (s : ℝ) (i : Fin m) {p : ℝ × ℝ × ℂ} (hp : 0 < p.1) :
    shellShift T D s (tubeShellPoint T i p) =
      tubeShellPoint T i (p.1, p.2.1, p.2.2 + s • D i (p.1, p.2.2)) := by
  have h : ∃ a : Fin m × (ℝ × ℝ × ℂ), 0 < a.2.1 ∧ tubeShellPoint T i p = tubeShellPoint T a.1 a.2 :=
    ⟨(i, p), hp, rfl⟩
  rw [shellShift, dif_pos h]
  obtain ⟨hi, hr, hw, n, hn⟩ := shellPoint_eq T hp h.choose_spec.1 h.choose_spec.2
  rw [← hi, ← hr, ← hw, hn, shellPoint_periodic]

theorem shellShift_zero (x : EuclideanSpace ℝ (Fin 4)) : shellShift T D 0 x = x := by
  by_cases h : ∃ a : Fin m × (ℝ × ℝ × ℂ), 0 < a.2.1 ∧ x = tubeShellPoint T a.1 a.2
  · obtain ⟨⟨i, p⟩, hp, rfl⟩ := h
    rw [shellShift_apply _ _ hp, zero_smul, add_zero]
  · rw [shellShift, dif_neg h]

/-- The points over a compact set of radii and disc coordinates. -/
def shellSupport (T : Knot.Tube L) (K : Set (ℝ × ℂ)) : Set (EuclideanSpace ℝ (Fin 4)) :=
  ⋃ i, (fun a : (ℝ × ℂ) × ℝ => tubeShellPoint T i (a.1.1, a.2, a.1.2)) '' (K ×ˢ Icc 0 (2 * Real.pi))

theorem isCompact_shellSupport (T : Knot.Tube L) {K : Set (ℝ × ℂ)} (hK : IsCompact K) :
    IsCompact (shellSupport T K) :=
  isCompact_iUnion fun i => (hK.prod isCompact_Icc).image ((contDiff_tubeShellPoint T i).continuous.comp
    ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.prodMk
      (continuous_snd.comp continuous_fst))))

theorem shellPoint_mem_shellSupport {K : Set (ℝ × ℂ)} (i : Fin m) {p : ℝ × ℝ × ℂ}
    (h : (p.1, p.2.2) ∈ K) : tubeShellPoint T i p ∈ shellSupport T K := by
  obtain ⟨t, ht, n, hn⟩ : ∃ t ∈ Icc 0 (2 * Real.pi), ∃ n : ℤ, p.2.1 = t + n * (2 * Real.pi) :=
    ⟨toIcoMod Real.two_pi_pos 0 p.2.1,
      ⟨(toIcoMod_mem_Ico _ _ _).1, by simpa using (toIcoMod_mem_Ico Real.two_pi_pos 0 p.2.1).2.le⟩,
      toIcoDiv Real.two_pi_pos 0 p.2.1, by
        have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 p.2.1
        simp only [zsmul_eq_mul] at this
        linarith⟩
  refine mem_iUnion.2 ⟨i, ((p.1, p.2.2), t), ⟨h, ht⟩, ?_⟩
  show tubeShellPoint T i (p.1, t, p.2.2) = tubeShellPoint T i p
  rw [← shellPoint_periodic T i p.1 t p.2.2 n, ← hn]

theorem shellShift_eq_self {K : Set (ℝ × ℂ)} (hD : ∀ i, ∀ q ∉ K, D i q = 0) (s : ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∉ shellSupport T K) : shellShift T D s x = x := by
  by_cases h : ∃ a : Fin m × (ℝ × ℝ × ℂ), 0 < a.2.1 ∧ x = tubeShellPoint T a.1 a.2
  · obtain ⟨⟨i, p⟩, hp, rfl⟩ := h
    rw [shellShift_apply _ _ hp, hD i (p.1, p.2.2) fun hq => hx (shellPoint_mem_shellSupport i hq),
      smul_zero, add_zero]
  · rw [shellShift, dif_neg h]

/-- **The shift is smooth.** -/
theorem contDiff_shellShift {K : Set (ℝ × ℂ)} (hK : IsCompact K) (hpos : ∀ q ∈ K, 0 < q.1)
    (hs : ∀ i, ContDiff ℝ ∞ (D i)) (hD : ∀ i, ∀ q ∉ K, D i q = 0) :
    ContDiff ℝ ∞ (uncurry (shellShift T D)) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z.2 ∈ shellSupport T K
  · obtain ⟨i, ⟨⟨r, w⟩, t⟩, ⟨hq, -⟩, hx⟩ := mem_iUnion.1 hz
    simp only at hx
    obtain ⟨g, hg, hg0, hev⟩ :=
      exists_localInverse_shellPoint T i (p := (r, t, w)) (hpos _ hq).ne'
    rw [hx] at hg hev hg0
    have hgpos : ∀ᶠ y in 𝓝 z.2, 0 < (g y).1 :=
      (continuous_fst.continuousAt.comp hg.continuousAt).eventually
        (lt_mem_nhds (by simp only [comp_apply, hg0]; exact hpos _ hq))
    let g' : ℝ × EuclideanSpace ℝ (Fin 4) → ℝ × ℝ × ℂ := fun y => g y.2
    have hg' : ContDiffAt ℝ ∞ g' z := hg.comp z contDiffAt_snd
    have h1 : ContDiffAt ℝ ∞ (fun y : ℝ × EuclideanSpace ℝ (Fin 4) => tubeShellPoint T i
        ((g' y).1, (g' y).2.1, (g' y).2.2 + y.1 • D i ((g' y).1, (g' y).2.2))) z :=
      (contDiff_tubeShellPoint T i).contDiffAt.comp z (hg'.fst.prodMk (hg'.snd.fst.prodMk
        (hg'.snd.snd.add (contDiffAt_fst.smul
          ((hs i).contDiffAt.comp z (hg'.fst.prodMk hg'.snd.snd))))))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually (hev.and hgpos)] with y hy
    show shellShift T D y.1 y.2 = _
    conv_lhs => rw [← hy.1]
    exact shellShift_apply _ _ hy.2
  · refine contDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually
      ((isCompact_shellSupport T hK).isClosed.isOpen_compl.mem_nhds hz)] with y hy
    exact shellShift_eq_self hD y.1 hy

/-- **Small shifts.**  A small shift is the last stage of a supported family of shifts. -/
theorem exists_isSupportedFamily_shellShift {K : Set (ℝ × ℂ)} (hK : IsCompact K)
    (hpos : ∀ q ∈ K, 0 < q.1) (hs : ∀ i, ContDiff ℝ ∞ (D i)) (hD : ∀ i, ∀ q ∉ K, D i q = 0) :
    ∃ ε > (0 : ℝ), ∀ s : ℝ, |s| < ε →
      Manifold.IsSupportedFamily univ fun t => shellShift T D (s * Real.smoothTransition t) := by
  obtain ⟨δ, hδ, h⟩ := Manifold.exists_forall_isSupportedFamily_add (O := univ)
    (G := fun s x => shellShift T D s x - x)
    ((contDiff_shellShift hK hpos hs hD).sub contDiff_snd)
    (fun x => by simp [shellShift_zero]) (isCompact_shellSupport T hK) (subset_univ _)
    (fun s x hx => by simp [shellShift_eq_self hD s hx])
  refine ⟨δ, hδ, fun s hsδ => ?_⟩
  have h' := h (fun t => s * Real.smoothTransition t)
    (contDiff_const.mul Real.smoothTransition.contDiff) (by simp) fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg t)]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg s)
        (Real.smoothTransition.le_one t)) hsδ
  simpa using h'

end Lasagna

end
