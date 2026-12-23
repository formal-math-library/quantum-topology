/-
Two discs in `ℂ²` that cross twice, the Whitney disc between them and the Clifford torus.
-/
import Canon.Lemmas.Links3.FourManifold.DualTorusModel
import Canon.Published3.FourManifold.AttachedSurfaces
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Two sheets, a Whitney disc and a Clifford torus

A flat disc of `ℂ²` in the first axis and a disc bent over the parabola `y = x (4 - x)` of the real
plane cross at the points `(0, 0)` and `(4, 0)`.  The region of the real plane between them is a
Whitney disc for these two points.  The torus `S¹ × S¹` is the Clifford torus around the first one.
It meets the Whitney disc once, and its two standard circles can be contracted off the sheets, past
their edges.  Each sheet has a dual sphere, around a point of its edge.

## Main results

* `Published3.DualTorusModel.isAttachedTo_whitneyDisc`
* `Published3.DualTorusModel.isGeometricDual_whitneyDisc`
* `Published3.DualTorusModel.torus_notMem_sheets`
* `Published3.DualTorusModel.nullhomotopic_of_sheets`
* `Published3.DualTorusModel.exists_isGeometricDual_sheet`
-/

open scoped Manifold ContDiff
open TopologicalFour Set

noncomputable section

namespace Published3.DualTorusModel

/-- A flat disc of `ℂ²`, in the first axis. -/
def flatSheet (s : ClosedDisc) : ℂ × ℂ := (6 * s.val, 0)

/-- A bent disc of `ℂ²`, over a segment of the parabola `y = x (4 - x)` of the real plane. -/
def bentSheet (s : ClosedDisc) : ℂ × ℂ :=
  ((6 * s.val.re : ℝ), ⟨6 * s.val.re * (4 - 6 * s.val.re), 6 * s.val.im⟩)

/-- The two sheets, which cross at the points `(0, 0)` and `(4, 0)`. -/
def sheet : Fin 2 → ClosedDisc → ℂ × ℂ := ![flatSheet, bentSheet]

/-- The Whitney disc between the sheets: the region of the real plane between the first axis and
the parabola, parametrised by a square of which two opposite sides shrink to the corners. -/
def whitneyDisc (a : unitInterval × unitInterval) : ℂ × ℂ :=
  ((4 * a.1 : ℝ), (16 * a.2 * (a.1 * (1 - a.1)) : ℝ))

/-- The points of the two sheets. -/
theorem mem_sheets {p : ℂ × ℂ} : p ∈ ⋃ j, range (sheet j) ↔ p.2 = 0 ∧ ‖p.1‖ ≤ 6 ∨
    p.1.im = 0 ∧ p.2.re = p.1.re * (4 - p.1.re) ∧ ‖(⟨p.1.re, p.2.im⟩ : ℂ)‖ ≤ 6 := by
  have h6 : ∀ z : ℂ, ‖z‖ ≤ 6 → ‖z / 6‖ ≤ 1 := fun z hz => by
    rw [norm_div]
    norm_num
    linarith
  constructor
  · intro h
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 h
    have hs := s.norm_val_le
    fin_cases j
    · left
      simp [sheet, flatSheet]
      linarith
    · right
      refine ⟨by simp [sheet, bentSheet], by simp [sheet, bentSheet], ?_⟩
      have : (⟨(sheet 1 s).1.re, (sheet 1 s).2.im⟩ : ℂ) = 6 * s.val := by
        apply Complex.ext <;> simp [sheet, bentSheet]
      change ‖(⟨(sheet 1 s).1.re, (sheet 1 s).2.im⟩ : ℂ)‖ ≤ 6
      rw [this, norm_mul]
      norm_num
      linarith
  · rintro (⟨h2, h1⟩ | ⟨h1, h2, h3⟩)
    · exact mem_iUnion.2 ⟨0, .mk (p.1 / 6) (h6 _ h1), Prod.ext
        (by simp [sheet, flatSheet]; ring) (by simp [sheet, flatSheet, h2])⟩
    · refine mem_iUnion.2 ⟨1, .mk (⟨p.1.re, p.2.im⟩ / 6) (h6 _ h3), ?_⟩
      have e1 : (⟨p.1.re, p.2.im⟩ / 6 : ℂ).re = p.1.re / 6 := by simp
      have e2 : (⟨p.1.re, p.2.im⟩ / 6 : ℂ).im = p.2.im / 6 := by simp
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
      · simp [sheet, bentSheet, e1]; ring
      · simp [sheet, bentSheet, h1]
      · simp [sheet, bentSheet, e1, h2]; ring_nf
      · simp [sheet, bentSheet, e2]; ring

/-- The Whitney disc is attached to the sheets: the sides of the square go to the sheets, and its
inner points do not. -/
theorem isAttachedTo_whitneyDisc :
    IsAttachedTo ((𝓡∂ 1).prod (𝓡∂ 1)) (fun _ : Unit => whitneyDisc) (⋃ j, range (sheet j)) := by
  rintro - ⟨a, b⟩
  have ha := a.2
  have hbd : ((𝓡∂ 1).prod (𝓡∂ 1)).IsBoundaryPoint (a, b) ↔ (a = 0 ∨ a = 1) ∨ b = 0 ∨ b = 1 := by
    have h := Set.ext_iff.1 (ModelWithCorners.boundary_prod (I := 𝓡∂ 1) (J := 𝓡∂ 1)
      (M := unitInterval) (N := unitInterval)) (a, b)
    rw [boundary_Icc] at h
    exact h.trans ((or_congr (and_iff_right trivial) (and_iff_left trivial)).trans or_comm)
  have h1 : whitneyDisc (a, b) ∈ ⋃ j, range (sheet j) ↔
      (a : ℝ) * (1 - a) * b = 0 ∨ (a : ℝ) * (1 - a) * (1 - b) = 0 := by
    have h4 : |4 * (a : ℝ)| ≤ 6 := abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have h5 : ‖((4 * a : ℝ) : ℂ)‖ ≤ 6 := by rwa [Complex.norm_real]
    rw [mem_sheets]
    refine or_congr ?_ ?_
    · refine (and_iff_left h5).trans (Complex.ofReal_eq_zero.trans ?_)
      constructor <;> intro h <;> linarith
    · have h6 : (⟨(whitneyDisc (a, b)).1.re, (whitneyDisc (a, b)).2.im⟩ : ℂ) = (4 * a : ℝ) := by
        apply Complex.ext <;> simp [whitneyDisc]
      rw [h6]
      refine (and_iff_right (Complex.ofReal_im _)).trans ((and_iff_left h5).trans ?_)
      simp only [whitneyDisc, Complex.ofReal_re]
      constructor <;> intro h <;> linarith
  have h2 (c : unitInterval) : c = 0 ∨ c = 1 ↔ (c : ℝ) = 0 ∨ 1 - (c : ℝ) = 0 := by
    rw [sub_eq_zero, eq_comm (a := (1 : ℝ))]
    exact or_congr Set.Icc.coe_eq_zero.symm Set.Icc.coe_eq_one.symm
  rw [hbd, h2, h2]
  refine h1.trans ?_
  simp only [mul_eq_zero]
  tauto

/-- Off the corners the differential of the Whitney disc is onto the real plane. -/
theorem exists_mfderiv_whitneyDisc {a : unitInterval × unitInterval}
    (ha : (a.1 : ℝ) * (1 - a.1) ≠ 0) (x y : ℝ) :
    ∃ u, mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) whitneyDisc a u =
      ((x : ℂ), (y : ℂ)) := by
  have hv (c : unitInterval) : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) c
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val c) :=
    (contMDiff_subtypeVal_Icc.mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h1 := (hv a.1).comp a (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡∂ 1) (x := a))
  have h2 := (hv a.2).comp a (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡∂ 1) (x := a))
  have h3 : HasFDerivAt (fun s : ℝ => ((4 * s : ℝ) : ℂ)) ((4 : ℝ) • Complex.ofRealCLM) a.1 := by
    have := ((4 : ℝ) • Complex.ofRealCLM).hasFDerivAt (x := (a.1 : ℝ))
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    simp
  have h4 : HasFDerivAt (fun q : ℝ × ℝ => 16 * q.2 * (q.1 * (1 - q.1)))
      (((16 * a.2 * (1 - 2 * a.1) : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((16 * (a.1 * (1 - a.1)) : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) ((a.1 : ℝ), (a.2 : ℝ)) := by
    have h := ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((a.1 : ℝ), (a.2 : ℝ)))).const_mul 16).mul
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((a.1 : ℝ), (a.2 : ℝ)))).mul
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((a.1 : ℝ), (a.2 : ℝ)))).const_sub 1))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
    ring
  have e1 := h3.hasMFDerivAt.comp a h1
  have h5 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ)
      (fun a : unitInterval × unitInterval => ((a.1 : ℝ), (a.2 : ℝ))) a _ :=
    ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  have e2 := HasMFDerivAt.comp (f := fun a : unitInterval × unitInterval => ((a.1 : ℝ), (a.2 : ℝ)))
    a (Complex.ofRealCLM.hasFDerivAt.comp _ h4).hasMFDerivAt h5
  have e : mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) whitneyDisc a = _ :=
    (e1.prodMk e2).mfderiv
  let d (c : unitInterval) (r : ℝ) : ℝ :=
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) c (r • (1 : TangentSpace (𝓡∂ 1) c))
  have hd (c : unitInterval) (r : ℝ) : d c r = r := by
    simp only [d]
    rw [map_smul, mfderiv_subtypeVal_Icc_one]
    exact mul_one r
  let r : ℝ := x / 4
  let t : ℝ := (y - 16 * a.2 * (1 - 2 * a.1) * r) / (16 * (a.1 * (1 - a.1)))
  refine ⟨(r • (1 : TangentSpace (𝓡∂ 1) a.1), t • (1 : TangentSpace (𝓡∂ 1) a.2)), ?_⟩
  rw [e]
  change ((4 : ℝ) • (d a.1 r : ℂ), ((16 * a.2 * (1 - 2 * a.1) * d a.1 r +
    16 * (a.1 * (1 - a.1)) * d a.2 t : ℝ) : ℂ)) = _
  rw [hd, hd, mul_div_cancel₀ _ (by simpa using ha), add_sub_cancel]
  refine Prod.ext ?_ rfl
  simp [r]
  ring

/-- The Clifford torus meets the Whitney disc in one point, transversally. -/
theorem isGeometricDual_whitneyDisc :
    IsGeometricDual ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun _ : Unit => whitneyDisc) () (torus fun z => z) := by
  have key : ∀ a p, whitneyDisc a = torus (fun z => z) p →
      p = (1, 1) ∧ (a.1 : ℝ) = 1 / 4 ∧ (a.2 : ℝ) = 1 / 3 := by
    rintro ⟨a, b⟩ ⟨z, w⟩ h
    have h1 (z : Circle) (x : ℝ) (hx : 0 ≤ x) (hz : (x : ℂ) = z) : z = 1 ∧ x = 1 := by
      have h2 : x = 1 := by
        rw [← abs_of_nonneg hx, ← Real.norm_eq_abs, ← Complex.norm_real, hz, z.norm_coe]
      exact ⟨Subtype.ext (by rw [← hz, h2]; rfl), h2⟩
    have ha := a.2
    obtain ⟨rfl, h2⟩ := h1 z _ (by linarith [ha.1]) (congrArg Prod.fst h)
    obtain ⟨rfl, h3⟩ := h1 w _ (mul_nonneg (by linarith [b.2.1])
      (mul_nonneg ha.1 (by linarith [ha.2]))) (congrArg Prod.snd h)
    have h4 : (a : ℝ) = 1 / 4 := by linarith
    refine ⟨rfl, h4, ?_⟩
    rw [h4] at h3
    linarith
  refine ⟨fun a p h => ?_, ⟨((⟨1 / 4, by norm_num⟩, ⟨1 / 3, by norm_num⟩), 1, 1), ?_,
    fun q hq => ?_⟩, fun j hj => absurd (Subsingleton.elim j ()) hj⟩
  · obtain ⟨rfl, h1, -⟩ := key a p h
    refine surjective_sumDeriv_torus (exists_mfderiv_whitneyDisc (by rw [h1]; norm_num))
      ((Manifold.contMDiff_circle_coe (n := 1)).mdifferentiableAt one_ne_zero) hasDerivAt_circle
      (by simp)
  · simp [whitneyDisc, torus]
    norm_num
  · obtain ⟨h1, h2, h3⟩ := key q.1 q.2 hq
    exact Prod.ext (Prod.ext (Subtype.ext h2) (Subtype.ext h3)) h1

/-- The Clifford torus misses the sheets. -/
theorem torus_notMem_sheets (p : Circle × Circle) :
    torus (fun z => z) p ∉ ⋃ j, range (sheet j) := by
  intro h
  rcases mem_sheets.1 h with ⟨h1, -⟩ | ⟨h1, h2, -⟩
  · exact Circle.coe_ne_zero p.2 h1
  · have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans p.2.norm_coe.le))
    have h4 := Circle.normSq_coe p.1
    simp only [torus] at h1 h2
    rw [Complex.normSq_apply, h1] at h4
    rw [h2] at h3
    nlinarith

/-- The standard circles of the Clifford torus are null-homotopic in the complement of the sheets:
each can be taken past the edge of the sheet that it links. -/
theorem nullhomotopic_of_sheets (c : C(Circle, ((⋃ j, range (sheet j))ᶜ : Set (ℂ × ℂ))))
    (hc : (∀ z, (c z : ℂ × ℂ) = torus (fun z => z) (z, 1)) ∨
      ∀ z, (c z : ℂ × ℂ) = torus (fun z => z) (1, z)) : c.Nullhomotopic := by
  rcases hc with hc | hc
  · have hm : ∀ q : unitInterval × Circle,
        ((1 - (q.1 : ℝ) : ℂ) * (q.2 : ℂ), 1 + 10 * (q.1 : ℝ) * Complex.I) ∈
          ((⋃ j, range (sheet j))ᶜ : Set (ℂ × ℂ)) := by
      rintro ⟨t, z⟩ h
      rcases mem_sheets.1 h with ⟨h1, -⟩ | ⟨h1, h2, h3⟩
      · simpa using congrArg Complex.re h1
      · have h4 := (abs_le.1 ((Complex.abs_im_le_norm _).trans h3)).2
        have h5 := Circle.normSq_coe z
        rw [Complex.normSq_apply] at h5
        have ht := t.2
        have e : ((1 - (t : ℝ) : ℂ) * (z : ℂ)).re = (1 - t) * (z : ℂ).re := by simp
        have e' : ((1 - (t : ℝ) : ℂ) * (z : ℂ)).im = (1 - t) * (z : ℂ).im := by simp
        simp only [e, e'] at h1 h2
        simp at h2 h4
        have h6 : ((1 - t) * (z : ℂ).re) ^ 2 = (1 - (t : ℝ)) ^ 2 := by
          linear_combination (1 - (t : ℝ)) ^ 2 * h5 - (1 - t) * (z : ℂ).im * h1
        generalize (1 - (t : ℝ)) * (z : ℂ).re = x at *
        have h7 : 4 / 25 ≤ x ^ 2 := by nlinarith
        have h8 : x ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        nlinarith
    refine ⟨⟨(0, 1 + 10 * Complex.I), by simpa using hm (1, 1)⟩, ⟨?_⟩⟩
    exact
      { toFun := fun q => ⟨_, hm q⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun z => Subtype.ext (by simp [hc, torus])
        map_one_left := fun z => Subtype.ext (by simp) }
  · have hm : ∀ q : unitInterval × Circle,
        (1 + 10 * (q.1 : ℝ) * Complex.I, (1 - (q.1 : ℝ) : ℂ) * (q.2 : ℂ)) ∈
          ((⋃ j, range (sheet j))ᶜ : Set (ℂ × ℂ)) := by
      rintro ⟨t, w⟩ h
      have ht := t.2
      rcases mem_sheets.1 h with ⟨h1, h2⟩ | ⟨h1, h2, -⟩
      · have h3 := (abs_le.1 ((Complex.abs_im_le_norm _).trans h2)).2
        have h4 := (mul_eq_zero.1 h1).resolve_right (Circle.coe_ne_zero w)
        have h5 : (t : ℝ) = 1 := by
          have := congrArg Complex.re h4
          simp at this
          linarith
        simp [h5] at h3
        linarith
      · have h3 : (t : ℝ) = 0 := by simpa using h1
        have h4 := (abs_le.1 ((Complex.abs_re_le_norm _).trans w.norm_coe.le)).2
        simp [h3] at h2
        linarith
    refine ⟨⟨(1 + 10 * Complex.I, 0), by simpa using hm (1, 1)⟩, ⟨?_⟩⟩
    exact
      { toFun := fun q => ⟨_, hm q⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun z => Subtype.ext (by simp [hc, torus])
        map_one_left := fun z => Subtype.ext (by simp) }

/-- The unit sphere of `ℝ³`. -/
abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The sphere in `ℂ²` about the point `c` in the three-space spanned by the images of two real
linear maps. -/
def sphereMap (c : ℂ × ℂ) (L L' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) (p : Sphere) : ℂ × ℂ :=
  (c.1 + L p.1, c.2 + L' p.1)

/-- The differential of such a sphere at a vector orthogonal to the point. -/
theorem exists_mfderiv_sphereMap (c : ℂ × ℂ) (L L' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) (p : Sphere)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : inner ℝ (p : EuclideanSpace ℝ (Fin 3)) v = 0) :
    ∃ u, mfderiv (𝓡 2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (sphereMap c L L') p u = (L v, L' v) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have h1 : v ∈ (mvfderiv (𝓡 2) ((↑) : Sphere → EuclideanSpace ℝ (Fin 3)) p).range := by
    rw [range_mvfderiv_subtypeVal (n := 2)]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 hv
  obtain ⟨u, hu⟩ := h1
  have h2 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      ((↑) : Sphere → EuclideanSpace ℝ (Fin 3)) p _ :=
    ((contMDiff_coe_sphere (n := 2) p).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h3 := ((L.hasFDerivAt.const_add c.1).hasMFDerivAt.comp p h2).prodMk
    ((L'.hasFDerivAt.const_add c.2).hasMFDerivAt.comp p h2)
  have e : mfderiv (𝓡 2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (sphereMap c L L') p = _ := h3.mfderiv
  refine ⟨u, ?_⟩
  rw [e, ← hu]
  rfl

/-- The differential of the flat sheet is onto the first axis. -/
theorem exists_mfderiv_flatSheet (s : ClosedDisc) (z : ℂ) :
    ∃ u, mfderiv (𝓡∂ 2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) flatSheet s u = (z, 0) := by
  have hv : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ClosedDisc.val s _ :=
    (ClosedDisc.contMDiff_val.mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 : HasFDerivAt (fun w : ℂ => 6 * w) ((6 : ℝ) • ContinuousLinearMap.id ℝ ℂ) s.val := by
    refine ((6 : ℝ) • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => ?_)
    simp
  have e : mfderiv (𝓡∂ 2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) flatSheet s = _ :=
    ((h1.hasMFDerivAt.comp s hv).prodMk (hasMFDerivAt_const (0 : ℂ) s)).mfderiv
  obtain ⟨u, hu⟩ := (ClosedDisc.bijective_mfderiv_val s).2 (z / 6 : ℂ)
  refine ⟨u, ?_⟩
  rw [e]
  let u' : ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ClosedDisc.val s u
  change ((6 : ℝ) • u', (0 : ℂ)) = _
  rw [show u' = _ from hu, Complex.real_smul]
  refine Prod.ext ?_ rfl
  push_cast
  ring

/-- The differential of the bent sheet over the imaginary axis. -/
theorem exists_mfderiv_bentSheet {s : ClosedDisc} (hs : s.val.re = 0) (x y : ℝ) :
    ∃ u, mfderiv (𝓡∂ 2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) bentSheet s u = ((x : ℂ), ⟨4 * x, y⟩) := by
  have hv : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ClosedDisc.val s _ :=
    (ClosedDisc.contMDiff_val.mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 : HasFDerivAt (fun w : ℂ => ((6 * w.re : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((6 : ℝ) • Complex.reCLM)) s.val := by
    refine (Complex.ofRealCLM.comp ((6 : ℝ) • Complex.reCLM)).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => ?_)
    simp
  have h2 : HasFDerivAt (fun w : ℂ => 6 * w.re * (4 - 6 * w.re)) ((24 : ℝ) • Complex.reCLM)
      s.val := by
    have h3 := Complex.reCLM.hasFDerivAt (x := s.val)
    refine ((h3.const_mul 6).mul ((h3.const_mul 6).const_sub 4)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    simp [hs]
    ring
  have h3 : HasFDerivAt (fun w : ℂ => (⟨6 * w.re * (4 - 6 * w.re), 6 * w.im⟩ : ℂ))
      (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
        (((24 : ℝ) • Complex.reCLM).prod ((6 : ℝ) • Complex.imCLM))) s.val :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp s.val
      (h2.prodMk ((6 : ℝ) • Complex.imCLM).hasFDerivAt)
  have e : mfderiv (𝓡∂ 2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) bentSheet s = _ :=
    ((h1.hasMFDerivAt.comp s hv).prodMk (h3.hasMFDerivAt.comp s hv)).mfderiv
  obtain ⟨u, hu⟩ := (ClosedDisc.bijective_mfderiv_val s).2 (⟨x / 6, y / 6⟩ : ℂ)
  refine ⟨u, ?_⟩
  rw [e]
  let u' : ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ClosedDisc.val s u
  change (((6 * u'.re : ℝ) : ℂ), (⟨24 * u'.re, 6 * u'.im⟩ : ℂ)) = _
  rw [show u' = _ from hu]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp <;> ring

/-- The sum of two differentials, from their values. -/
theorem exists_sumDeriv_eq {s : ClosedDisc} {p : Sphere} {f : ClosedDisc → ℂ × ℂ}
    {g : Sphere → ℂ × ℂ} {a b m : ℂ × ℂ}
    (hf : ∃ u, mfderiv (𝓡∂ 2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) f s u = a)
    (hg : ∃ v, mfderiv (𝓡 2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) g p v = b) (hab : a + b = m) :
    ∃ w, Manifold.sumDeriv (𝓡∂ 2) (𝓡 2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) f g s p w = m := by
  obtain ⟨u, rfl⟩ := hf
  obtain ⟨v, rfl⟩ := hg
  exact ⟨(u, v), hab⟩

/-- Each sheet has a dual sphere: a small sphere around its edge meets it once. -/
theorem exists_isGeometricDual_sheet (j : Fin 2) :
    ∃ g : Sphere → ℂ × ℂ, ContMDiff (𝓡 2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ g ∧ Function.Injective g ∧
      IsGeometricDual (𝓡∂ 2) (𝓡 2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) sheet j g := by
  let pr (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
  let L' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp ((pr 1).prod (pr 2))
  have hL' (v : EuclideanSpace ℝ (Fin 3)) : L' v = ⟨v 1, v 2⟩ := rfl
  have hsm (c : ℂ × ℂ) (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) :
      ContMDiff (𝓡 2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (sphereMap c L L') := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    exact ((contDiff_const.add L.contDiff).contMDiff.comp contMDiff_coe_sphere).prodMk
      ((contDiff_const.add L'.contDiff).contMDiff.comp contMDiff_coe_sphere)
  have hn (p : Sphere) : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq p.1
    rw [mem_sphere_zero_iff_norm.1 p.2, Fin.sum_univ_three] at h
    linarith
  have hinj (c : ℂ × ℂ) (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) (hL : ∀ v, L v = 0 → v 0 = 0) :
      Function.Injective (sphereMap c L L') := by
    intro p q h
    have h1 : L (p.1 - q.1) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact add_left_cancel (congrArg Prod.fst h)
    have h2 : L' p.1 = L' q.1 := add_left_cancel (congrArg Prod.snd h)
    rw [hL', hL', Complex.mk.injEq] at h2
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · exact sub_eq_zero.1 (hL _ h1)
    · exact h2.1
    · exact h2.2
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := Complex.ofRealCLM.comp (pr 0)
    have hL (v : EuclideanSpace ℝ (Fin 3)) : L v = (v 0 : ℝ) := rfl
    have key (s : ClosedDisc) (p : Sphere) (h : flatSheet s = sphereMap (6, 0) L L' p) :
        s.val = (5 / 6 : ℝ) ∧ p.1 0 = -1 ∧ p.1 1 = 0 ∧ p.1 2 = 0 := by
      have h1 : 6 * s.val = ((6 + p.1 0 : ℝ) : ℂ) := by
        rw [Complex.ofReal_add]
        exact congrArg Prod.fst h
      have h2 : (0 : ℂ) = 0 + ⟨p.1 1, p.1 2⟩ := congrArg Prod.snd h
      have h3 : p.1 1 = 0 := by simpa using (congrArg Complex.re h2).symm
      have h4 : p.1 2 = 0 := by simpa using (congrArg Complex.im h2).symm
      have h5 := hn p
      rw [h3, h4] at h5
      have h6 : 6 * s.val.re = 6 + p.1 0 := by simpa using congrArg Complex.re h1
      have h7 := (Complex.re_le_norm _).trans s.norm_val_le
      have h8 : p.1 0 = -1 := by nlinarith
      rw [h8] at h1
      refine ⟨?_, h8, h3, h4⟩
      have : s.val = (6 * s.val) / 6 := by ring
      rw [this, h1]
      push_cast
      ring
    refine ⟨sphereMap (6, 0) L L', hsm _ _, hinj _ _ fun v hv => Complex.ofReal_eq_zero.1 hv,
      ?_, ?_, ?_⟩
    · rintro s p h ⟨z, w⟩
      obtain ⟨-, h0, h1, h2⟩ := key s p h
      refine exists_sumDeriv_eq (exists_mfderiv_flatSheet s z)
        (exists_mfderiv_sphereMap (6, 0) L L' p (v := !₂[0, w.re, w.im])
        (by simp [PiLp.inner_apply, Fin.sum_univ_three, h1, h2])) ?_
      rw [hL, hL']
      simp
    · refine ⟨(.mk (5 / 6 : ℝ) ?_, ⟨!₂[-1, 0, 0], ?_⟩), ?_, fun q hq => ?_⟩
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos] <;> norm_num
      · simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      · refine Prod.ext ?_ (Complex.ext ?_ ?_)
        · simp [sheet, flatSheet, sphereMap, hL]
          norm_num
        · simp [sheet, flatSheet, sphereMap, hL']
        · simp [sheet, flatSheet, sphereMap, hL']
      · obtain ⟨h1, h2, h3, h4⟩ := key q.1 q.2 hq
        refine Prod.ext (ClosedDisc.ext h1) (Subtype.ext (PiLp.ext fun i => ?_))
        fin_cases i <;> assumption
    · refine Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ s p h => ?_⟩
      have h1 : 6 * s.val.re = 6 + p.1 0 := by
        simpa [sheet, bentSheet, sphereMap, hL] using congrArg (fun q : ℂ × ℂ => q.1.re) h
      have h2 : 6 * s.val.re * (4 - 6 * s.val.re) = p.1 1 := by
        simpa [sheet, bentSheet, sphereMap, hL'] using congrArg (fun q : ℂ × ℂ => q.2.re) h
      have h3 := hn p
      rw [h1] at h2
      nlinarith [sq_nonneg (p.1 2), sq_nonneg (p.1 0 + p.1 1), sq_nonneg (p.1 0 - p.1 1)]
  · let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM.comp (pr 0)
    have hL (v : EuclideanSpace ℝ (Fin 3)) : L v = ⟨0, v 0⟩ := by
      refine Complex.ext ?_ ?_ <;> simp [L, pr]
    have key (s : ClosedDisc) (p : Sphere) (h : bentSheet s = sphereMap (0, ⟨0, 6⟩) L L' p) :
        s.val = ⟨0, 5 / 6⟩ ∧ p.1 0 = 0 ∧ p.1 1 = 0 ∧ p.1 2 = -1 := by
      have h1 : s.val.re = 0 := by
        simpa [bentSheet, sphereMap, hL] using congrArg (fun q : ℂ × ℂ => q.1.re) h
      have h2 : p.1 0 = 0 := by
        simpa [bentSheet, sphereMap, hL, eq_comm] using congrArg (fun q : ℂ × ℂ => q.1.im) h
      have h3 : p.1 1 = 0 := by
        simpa [bentSheet, sphereMap, hL', h1, eq_comm] using
          congrArg (fun q : ℂ × ℂ => q.2.re) h
      have h4 : 6 * s.val.im = 6 + p.1 2 := by
        simpa [bentSheet, sphereMap, hL'] using congrArg (fun q : ℂ × ℂ => q.2.im) h
      have h5 := hn p
      rw [h2, h3] at h5
      have h6 := (Complex.im_le_norm _).trans s.norm_val_le
      have h7 : p.1 2 = -1 := by nlinarith
      exact ⟨Complex.ext h1 (by simp only; linarith), h2, h3, h7⟩
    refine ⟨sphereMap (0, ⟨0, 6⟩) L L', hsm _ _, hinj _ _ fun v hv => ?_, ?_, ?_, ?_⟩
    · rw [hL] at hv
      exact congrArg Complex.im hv
    · rintro s p h ⟨z, w⟩
      obtain ⟨hs, h0, h1, h2⟩ := key s p h
      refine exists_sumDeriv_eq (exists_mfderiv_bentSheet (by rw [hs]) z.re w.im)
        (exists_mfderiv_sphereMap (0, ⟨0, 6⟩) L L' p (v := !₂[z.im, w.re - 4 * z.re, 0])
        (by simp [PiLp.inner_apply, Fin.sum_univ_three, h0, h1])) ?_
      rw [hL, hL']
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp
    · refine ⟨(.mk ⟨0, 5 / 6⟩ ?_, ⟨!₂[0, 0, -1], ?_⟩), ?_, fun q hq => ?_⟩
      · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        rw [abs_zero, zero_add, abs_of_pos] <;> norm_num
      · simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      · refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
        · simp [sheet, bentSheet, sphereMap, hL]
        · simp [sheet, bentSheet, sphereMap, hL]
        · simp [sheet, bentSheet, sphereMap, hL']
        · simp [sheet, bentSheet, sphereMap, hL']
          norm_num
      · obtain ⟨h1, h2, h3, h4⟩ := key q.1 q.2 hq
        refine Prod.ext (ClosedDisc.ext h1) (Subtype.ext (PiLp.ext fun i => ?_))
        fin_cases i <;> assumption
    · refine Fin.forall_fin_two.2 ⟨fun _ s p h => ?_, fun h => absurd rfl h⟩
      have h1 : 0 = 6 + p.1 2 := by
        simpa [sheet, flatSheet, sphereMap, hL'] using congrArg (fun q : ℂ × ℂ => q.2.im) h
      have h2 := hn p
      nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]

end Published3.DualTorusModel
