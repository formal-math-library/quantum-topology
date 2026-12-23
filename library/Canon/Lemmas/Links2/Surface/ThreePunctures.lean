/-
A circle round two of the three punctures of the open half-plane.
-/
import Canon.Lemmas.Skein.ThreadedDiagramFiniteType
import Canon.Lemmas.Surface.PeripheralLoop

/-!
# A circle round two of three punctures

The open half-plane without three points is a sphere with four punctures.  A circle that separates
two of the three points from the third is a diagram with one curve, which is no loop round a
puncture.

## Main results

* `Published2.ThreePunctures.surface`: the open half-plane without three points.
* `Published2.ThreePunctures.exists_diagram`: the circle round two of them, as a diagram.
* `Published2.ThreePunctures.not_isPeripheralLoop_circle`: it is no loop round a puncture.
-/

open Skein Skein.SurfaceDiagram Set

noncomputable section

namespace Published2.ThreePunctures

/-- An increasing bijection of the positive numbers onto the line that is the identity from `1`
on. -/
theorem exists_orderIso : ∃ φ : Ioi (0 : ℝ) ≃o ℝ, ∀ t : Ioi (0 : ℝ), 1 ≤ t.1 → φ t = t := by
  let f : Ioi (0 : ℝ) → ℝ := fun t => t + min (Real.log t) 0
  have hf : StrictMono f := fun s t h =>
    add_lt_add_of_lt_of_le h (min_le_min_right 0 (Real.log_le_log s.2 h.le))
  have hs : Function.Surjective f := fun y => by
    rcases le_or_gt 1 y with hy | hy
    · refine ⟨⟨y, one_pos.trans_le hy⟩, ?_⟩
      show y + min (Real.log y) 0 = y
      rw [min_eq_right (Real.log_nonneg hy), add_zero]
    · have h0 : Real.exp (y - 1) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      obtain ⟨t, ht, h⟩ := intermediate_value_Icc h0 (f := fun t => t + min (Real.log t) 0)
        (continuousOn_id.add ((Real.continuousOn_log.mono fun t ht =>
          ((Real.exp_pos _).trans_le ht.1).ne').inf continuousOn_const))
        (show y ∈ _ from
          ⟨by simp only [Real.log_exp]; linarith [min_le_left (y - 1) 0], by simp [hy.le]⟩)
      exact ⟨⟨t, (Real.exp_pos _).trans_le ht.1⟩, h⟩
  refine ⟨hf.orderIsoOfSurjective f hs, fun t ht => ?_⟩
  show t.1 + min (Real.log t) 0 = t
  rw [min_eq_right (Real.log_nonneg ht), add_zero]

/-- The three points that are removed. -/
def punctures : Set ℂ := {2, ⟨2, 1 / 2⟩, 5}

theorem finite_punctures : punctures.Finite := by simp [punctures]

/-- A point of the half-plane as a complex number. -/
def coord (x : EuclideanHalfSpace 2) : ℂ := ⟨x.1 0, x.1 1⟩

/-- The coordinate is continuous. -/
theorem continuous_coord : Continuous coord := by
  have hx : ∀ i, Continuous fun x : EuclideanHalfSpace 2 => x.1 i := fun i =>
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  exact Complex.equivRealProdCLM.symm.continuous.comp ((hx 0).prodMk (hx 1))

/-- The open half-plane without three points. -/
def surface : TopologicalSpace.Opens (EuclideanHalfSpace 2) :=
  ⟨{x | 0 < (coord x).re ∧ coord x ∉ punctures},
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_coord)).inter
      (finite_punctures.isClosed.isOpen_compl.preimage continuous_coord)⟩

instance : T2Space surface :=
  haveI := PuncturedPlane.t2Space_halfSpace
  inferInstance

/-- The circle of radius `1` about `2` lies in the surface. -/
theorem circle_subset_surface : Circle.circle 0 ⊆ (surface : Set (EuclideanHalfSpace 2)) := by
  intro x hx
  refine ⟨one_pos.trans_le (Circle.one_le_of_mem_circle hx), ?_⟩
  have h := Circle.mem_circle_iff.1 hx
  rintro (h1 | h1 | h1) <;> have h2 := congrArg Complex.re h1 <;>
    have h3 := congrArg Complex.im h1 <;> simp [coord] at h2 h3 <;> rw [h2, h3] at h <;>
    norm_num at h

/-- The surface is homeomorphic to the plane without the three points, by a homeomorphism that is
the coordinate right of `1`. -/
theorem exists_homeomorph : ∃ e : surface ≃ₜ ↥(puncturesᶜ),
    ∀ x : surface, 1 ≤ (coord x.1).re ∨ 1 ≤ (e x : ℂ).re → (e x : ℂ) = coord x.1 := by
  obtain ⟨φ, h1⟩ := exists_orderIso
  have hφ : ∀ t, 1 ≤ t.1 ∨ 1 ≤ φ t → φ t = t := fun t h =>
    h1 t (h.elim id fun h => φ.le_iff_le.1 ((h1 ⟨1, mem_Ioi.2 one_pos⟩ le_rfl).le.trans h))
  have hp : ∀ z ∈ punctures, 1 ≤ z.re := by
    rintro z (rfl | rfl | rfl) <;> norm_num
  have hx : ∀ i, Continuous fun x : surface => x.1.1 i := fun i =>
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp
      (continuous_subtype_val.comp continuous_subtype_val))
  let f : surface → ℂ := fun x => ⟨φ ⟨x.1.1 0, x.2.1⟩, x.1.1 1⟩
  have hf : ∀ x : surface, 1 ≤ (coord x.1).re ∨ 1 ≤ (f x).re → f x = coord x.1 := fun x h =>
    Complex.ext (hφ ⟨x.1.1 0, x.2.1⟩ h) rfl
  let g : ℂ → EuclideanHalfSpace 2 := fun z => ⟨!₂[(φ.symm z.re : ℝ), z.im], (φ.symm z.re).2.le⟩
  have hg : ∀ z, coord (g z) = ⟨φ.symm z.re, z.im⟩ := fun z => rfl
  have hg' : ∀ z, z ∉ punctures → g z ∈ surface := fun z hz => by
    refine ⟨(φ.symm z.re).2, fun h => hz ?_⟩
    have h2 := hφ (φ.symm z.re) (Or.inl (hp _ h))
    rw [φ.apply_symm_apply] at h2
    rw [hg, ← h2] at h
    exact h
  refine ⟨⟨⟨fun x => ⟨f x, fun h => x.2.2 (hf x (Or.inr (hp _ h)) ▸ h)⟩,
    fun z => ⟨g z, hg' z z.2⟩, fun x => ?_, fun z => ?_⟩, ?_, ?_⟩, hf⟩
  · apply Subtype.ext
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [f, g]
  · exact Subtype.ext (Complex.ext (φ.apply_symm_apply _) rfl)
  · exact (Complex.equivRealProdCLM.symm.continuous.comp
      ((φ.continuous.comp ((hx 0).subtype_mk _)).prodMk (hx 1))).subtype_mk _
  · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_subtype_val.comp (φ.symm.continuous.comp
        (Complex.continuous_re.comp continuous_subtype_val))
    · exact Complex.continuous_im.comp continuous_subtype_val

/-- The circle in the coordinate. -/
theorem mem_circle_iff {x : EuclideanHalfSpace 2} :
    x ∈ Circle.circle 0 ↔ coord x ∈ Metric.sphere 2 1 := by
  rw [Circle.mem_circle_iff, mem_sphere_iff_norm, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
  simp [coord]

/-- The circle of radius `1` about `2` is no loop round a puncture: it goes round two of them, and
the two others, the third point and the boundary of the half-plane, lie outside. -/
theorem not_isPeripheralLoop_circle :
    ¬ Surface.IsPeripheralLoop (Subtype.val ⁻¹' Circle.circle 0 : Set surface) := by
  obtain ⟨e, he⟩ := exists_homeomorph
  have hS : ∀ z ∈ Metric.sphere (2 : ℂ) 1, 1 ≤ z.re := fun z hz => by
    have h := (abs_le.1 ((Complex.abs_re_le_norm (z - 2)).trans (mem_sphere_iff_norm.1 hz).le)).1
    simp at h
    linarith
  have h2 : e '' (Subtype.val ⁻¹' Circle.circle 0) =
      {x : ↥(puncturesᶜ) | (x : ℂ) ∈ Metric.sphere 2 1} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h := mem_circle_iff.1 hx
      rwa [← he x (Or.inl (hS _ h))] at h
    · intro hz
      refine ⟨e.symm z, mem_circle_iff.2 ?_, e.apply_symm_apply z⟩
      have h := he (e.symm z)
      rw [e.apply_symm_apply] at h
      exact h (Or.inr (hS _ hz)) ▸ hz
  have h3 : Metric.sphere (2 : ℂ) 1 ⊆ puncturesᶜ := by
    intro z hz h
    rw [mem_sphere_iff_norm, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one] at hz
    rcases h with rfl | rfl | rfl <;> norm_num at hz
  intro h
  have h1 := h.image_homeomorph e
  rw [h2, Surface.isPeripheralLoop_round_circle_iff (by rw [compl_compl]; exact finite_punctures)
    one_pos h3, compl_compl] at h1
  have h4 : (2 : ℂ) ∈ punctures ∩ Metric.ball 2 1 := ⟨Or.inl rfl, Metric.mem_ball_self one_pos⟩
  have h5 : (⟨2, 1 / 2⟩ : ℂ) ∈ punctures ∩ Metric.ball 2 1 := by
    refine ⟨Or.inr (Or.inl rfl), ?_⟩
    rw [mem_ball_iff_norm, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' one_pos]
    norm_num
  rcases h1 with ⟨v, hv⟩ | h1
  · rw [hv] at h4 h5
    have := congrArg Complex.im (h5.trans h4.symm)
    norm_num at this
  · have h6 := h1 (Or.inr (Or.inr rfl) : (5 : ℂ) ∈ punctures)
    rw [mem_ball_iff_norm, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' one_pos] at h6
    norm_num at h6

/-- The circle of radius `1` about `2` is a diagram with one curve. -/
theorem exists_diagram (k : ℕ) : ∃ w : ThreadedDiagram surface, w.n = 1 ∧
    w.curves.carrier = Subtype.val ⁻¹' Circle.circle 0 ∧ ∀ i, w.colour i = k :=
  ThreadedDiagram.exists_of_curve
    (Surface.isSmoothSimpleClosedCurve_preimage_circle circle_subset_surface)
    (Surface.not_boundsSmoothDisk_preimage_circle circle_subset_surface
      fun x h h' => x.2.2 (Or.inl (Complex.ext h h'))) k

end Published2.ThreePunctures
