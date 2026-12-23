/-
A circle and the real axis cut the plane without three points into hexagons.
-/
import Canon.Lemmas.FurtherTheory.SeamSystem.Seams
import Canon.Lemmas.Skein.TwicePuncturedPlane
import Canon.Lemmas.Surface.PuncturedPlaneSphere
import Canon.Lemmas.Surface.PuncturedType
import Canon.Lemmas.Topology.CylinderPlane

/-!
# A circle and the real axis in the plane without three points

The circle `|w| = 2` cuts the plane without `0`, `1` and `3` into two planes without two points.
The real axis crosses the circle at `2` and `-2` and is the real axis in both parts, so that
together they cut the surface into four hexagons.  The statements are for any set `P` of the three
conditions, and need no definition of seams.

## Main statements

* `Teichmuller.FurtherTheory.PlaneCircle.isOfType`: the surface is a sphere with four punctures.
* `Teichmuller.FurtherTheory.PlaneCircle.exists_crossing`: the crossings.
* `Teichmuller.FurtherTheory.PlaneCircle.exists_hexagons`: the parts of the surface.
-/

open Set Topology Surface

noncomputable section

namespace Teichmuller.FurtherTheory.PlaneCircle

variable {P : Set ℂ} (hP : ∀ z, z ∈ P ↔ z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3)

include hP

/-- The plane without three points is the sphere with four punctures. -/
theorem isPuncturedSurface : IsPuncturedSurface (fun z : P => ((z : ℂ) : OnePoint ℂ)) 0 4 := by
  have hop : IsOpen P := by
    have h : P = ({0, 1, 3} : Set ℂ)ᶜ := by
      ext z; simp [hP]
    exact h ▸ (toFinite _).isClosed.isOpen_compl
  have hr : (range fun z : P => ((z : ℂ) : OnePoint ℂ))ᶜ =
      {OnePoint.infty, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((3 : ℂ) : OnePoint ℂ)} := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp
    | coe w => simp [hP]; tauto
  exact ⟨isOfType_onePoint_complex,
    OnePoint.isOpenEmbedding_coe.comp hop.isOpenEmbedding_subtypeVal, by rw [hr]; exact toFinite _, by
      rw [hr, ncard_insert_of_notMem (by simp), ncard_insert_of_notMem (by simp),
        ncard_pair (by simp)]⟩

/-- Inside the circle lies a plane without two points, with the same real axis. -/
theorem exists_inside : ∃ e : ({0, 1}ᶜ : Set ℂ) ≃ₜ {w : P | ‖(w : ℂ)‖ < 2},
    ∀ z, ((e z : P) : ℂ).im = 0 ↔ (z : ℂ).im = 0 := by
  have hne : ∀ u : ({0, 1}ᶜ : Set ℂ), (u : ℂ) ≠ 0 ∧ (u : ℂ) ≠ 1 := fun u => by
    simpa only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] using u.2
  let f : ℂ → ℂ := fun u => ((2 / (1 + ‖u‖) : ℝ) : ℂ) * u
  have hn : ∀ u, ‖f u‖ = 2 * ‖u‖ / (1 + ‖u‖) := fun u => by
    have : (0 : ℝ) < 1 + ‖u‖ := by positivity
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos two_pos this)]
    ring
  have hlt : ∀ u, ‖f u‖ < 2 := fun u => by
    rw [hn, div_lt_iff₀ (by positivity)]; linarith
  have hmem : ∀ u : ({0, 1}ᶜ : Set ℂ), f u ∈ P := fun u => by
    obtain ⟨h0, h1⟩ := hne u
    have hp : (0 : ℝ) < 2 / (1 + ‖(u : ℂ)‖) := by positivity
    refine (hP _).2 ⟨mul_ne_zero (by exact_mod_cast hp.ne') h0, fun h => h1 ?_, fun h => ?_⟩
    · have hu := congrArg norm h
      rw [hn, norm_one, div_eq_one_iff_eq (by positivity)] at hu
      have : ‖(u : ℂ)‖ = 1 := by linarith
      simp [f, this] at h
      norm_num at h
      exact h
    · have := hlt (u : ℂ); rw [h] at this; norm_num at this
  let g : ℂ → ℂ := fun w => ((1 / (2 - ‖w‖) : ℝ) : ℂ) * w
  have hg : ∀ w : {w : P | ‖(w : ℂ)‖ < 2}, g (w.1 : ℂ) ∈ ({0, 1}ᶜ : Set ℂ) := fun w => by
    have hw : ‖(w.1 : ℂ)‖ < 2 := w.2
    obtain ⟨h0, h1, -⟩ := (hP _).1 w.1.2
    have hp : (0 : ℝ) < 1 / (2 - ‖(w.1 : ℂ)‖) := one_div_pos.2 (by linarith)
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨mul_ne_zero (by exact_mod_cast hp.ne') h0, fun h => h1 ?_⟩
    have h2 : (2 - ‖(w.1 : ℂ)‖) ≠ 0 := by linarith
    have hu := congrArg norm h
    simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, norm_one] at hu
    field_simp at hu
    have : ‖(w.1 : ℂ)‖ = 1 := by linarith
    rw [show g (w.1 : ℂ) = (w.1 : ℂ) by simp [g, this]; norm_num] at h
    exact h
  refine ⟨⟨⟨fun u => ⟨⟨f u, hmem u⟩, hlt u⟩, fun w => ⟨g w.1, hg w⟩, fun u => ?_, fun w => ?_⟩,
    ?_, ?_⟩, fun z => ?_⟩
  · refine Subtype.ext ?_
    show g (f u) = u
    have hp : (0 : ℝ) < 1 + ‖(u : ℂ)‖ := by positivity
    simp only [g, hn]
    simp only [f, ← mul_assoc, ← Complex.ofReal_mul]
    rw [show 1 / (2 - 2 * ‖(u : ℂ)‖ / (1 + ‖(u : ℂ)‖)) * (2 / (1 + ‖(u : ℂ)‖)) = 1 by
      field_simp; ring, Complex.ofReal_one, one_mul]
  · refine Subtype.ext (Subtype.ext ?_)
    show f (g (w.1 : ℂ)) = (w.1 : ℂ)
    have hlt' : 0 < 2 - ‖(w.1 : ℂ)‖ := by linarith [show ‖(w.1 : ℂ)‖ < 2 from w.2]
    have hng : ‖g (w.1 : ℂ)‖ = ‖(w.1 : ℂ)‖ / (2 - ‖(w.1 : ℂ)‖) := by
      simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hlt')]
      ring
    simp only [f, hng]
    simp only [g, ← mul_assoc, ← Complex.ofReal_mul]
    rw [show 2 / (1 + ‖(w.1 : ℂ)‖ / (2 - ‖(w.1 : ℂ)‖)) * (1 / (2 - ‖(w.1 : ℂ)‖)) = 1 by
      field_simp; ring, Complex.ofReal_one, one_mul]
  · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop)
      fun u => by positivity)).mul continuous_subtype_val
  · refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop)
      fun w : {w : P | ‖(w : ℂ)‖ < 2} => by linarith [show ‖(w.1 : ℂ)‖ < 2 from w.2])).mul
        (continuous_subtype_val.comp continuous_subtype_val)
  · have hp : (0 : ℝ) < 2 / (1 + ‖(z : ℂ)‖) := by positivity
    show (f z).im = 0 ↔ _
    rw [Complex.im_ofReal_mul, mul_eq_zero, or_iff_right hp.ne']

/-- Outside the circle lies a plane without two points, too, with the same real axis. -/
theorem exists_outside : ∃ e : ({0, 1}ᶜ : Set ℂ) ≃ₜ {w : P | 2 < ‖(w : ℂ)‖},
    ∀ z, ((e z : P) : ℂ).im = 0 ↔ (z : ℂ).im = 0 := by
  have hne : ∀ u : ({0, 1}ᶜ : Set ℂ), (u : ℂ) ≠ 0 ∧ (u : ℂ) ≠ 1 := fun u => by
    simpa only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] using u.2
  let f : ℂ → ℂ := fun u => ((1 + 2 * ‖u‖ : ℝ) : ℂ) / u
  have hn : ∀ u, u ≠ 0 → ‖f u‖ = 2 + 1 / ‖u‖ := fun u hu => by
    have : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
    simp only [f, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 + 2 * ‖u‖)]
    field_simp; ring
  have hgt : ∀ u : ({0, 1}ᶜ : Set ℂ), 2 < ‖f u‖ := fun u => by
    rw [hn _ (hne u).1]
    have : 0 < 1 / ‖(u : ℂ)‖ := one_div_pos.2 (norm_pos_iff.2 (hne u).1)
    linarith
  have hmem : ∀ u : ({0, 1}ᶜ : Set ℂ), f u ∈ P := fun u => by
    obtain ⟨h0, h1⟩ := hne u
    refine (hP _).2 ⟨fun h => ?_, fun h => ?_, fun h => h1 ?_⟩
    · have := hgt u; rw [h] at this; norm_num at this
    · have := hgt u; rw [h] at this; norm_num at this
    · have hu := congrArg norm h
      rw [hn _ h0, Complex.norm_ofNat] at hu
      have : ‖(u : ℂ)‖ = 1 := by
        have hp := norm_pos_iff.2 h0
        field_simp at hu; linarith
      simp only [f, this] at h
      rw [div_eq_iff h0] at h
      norm_num at h
      exact h
  let g : ℂ → ℂ := fun v => ((‖v‖ / (‖v‖ - 2) : ℝ) : ℂ) / v
  have hv0 : ∀ v : {w : P | 2 < ‖(w : ℂ)‖}, (v.1 : ℂ) ≠ 0 := fun v => ((hP _).1 v.1.2).1
  have hg : ∀ v : {w : P | 2 < ‖(w : ℂ)‖}, g (v.1 : ℂ) ∈ ({0, 1}ᶜ : Set ℂ) := fun v => by
    have hv : 2 < ‖(v.1 : ℂ)‖ := v.2
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨div_ne_zero ?_ (hv0 v), fun h => ((hP _).1 v.1.2).2.2 ?_⟩
    · exact_mod_cast (div_pos (by linarith) (by linarith)).ne'
    · have hu := congrArg norm h
      simp only [g, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_norm, abs_of_pos (by linarith : (0 : ℝ) < ‖(v.1 : ℂ)‖ - 2), norm_one] at hu
      have h2 : ‖(v.1 : ℂ)‖ - 2 ≠ 0 := by linarith
      field_simp at hu
      have h3 : ‖(v.1 : ℂ)‖ = 3 := by linarith
      simp only [g, h3] at h
      rw [div_eq_iff (hv0 v)] at h
      norm_num at h
      exact h.symm
  refine ⟨⟨⟨fun u => ⟨⟨f u, hmem u⟩, hgt u⟩, fun v => ⟨g v.1, hg v⟩, fun u => ?_, fun v => ?_⟩,
    ?_, ?_⟩, fun z => ?_⟩
  · refine Subtype.ext ?_
    show g (f u) = u
    have h0 := (hne u).1
    have hp := norm_pos_iff.2 h0
    simp only [g, hn _ h0]
    simp only [f]
    rw [show (2 + 1 / ‖(u : ℂ)‖) / (2 + 1 / ‖(u : ℂ)‖ - 2) = 1 + 2 * ‖(u : ℂ)‖ by
      field_simp; ring]
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (by exact_mod_cast (by positivity :
      (0 : ℝ) < 1 + 2 * ‖(u : ℂ)‖).ne')]
  · refine Subtype.ext (Subtype.ext ?_)
    show f (g (v.1 : ℂ)) = (v.1 : ℂ)
    have hv : 2 < ‖(v.1 : ℂ)‖ := v.2
    have h2 : ‖(v.1 : ℂ)‖ - 2 ≠ 0 := by linarith
    have hng : ‖g (v.1 : ℂ)‖ = 1 / (‖(v.1 : ℂ)‖ - 2) := by
      simp only [g, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_norm, abs_of_pos (by linarith : (0 : ℝ) < ‖(v.1 : ℂ)‖ - 2)]
      have : ‖(v.1 : ℂ)‖ ≠ 0 := by linarith
      field_simp
    simp only [f, hng]
    simp only [g]
    rw [show 1 + 2 * (1 / (‖(v.1 : ℂ)‖ - 2)) = ‖(v.1 : ℂ)‖ / (‖(v.1 : ℂ)‖ - 2) by
      field_simp; ring]
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (by
      exact_mod_cast (div_pos (by linarith) (by linarith : (0 : ℝ) < ‖(v.1 : ℂ)‖ - 2)).ne')]
  · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (Complex.continuous_ofReal.comp (by fun_prop)).div continuous_subtype_val
      fun u => (hne u).1
  · refine Continuous.subtype_mk ?_ _
    refine (Complex.continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop)
      fun v : {w : P | 2 < ‖(w : ℂ)‖} => ?_)).div
      (continuous_subtype_val.comp continuous_subtype_val) hv0
    linarith [show 2 < ‖(v.1 : ℂ)‖ from v.2]
  · have hp : (0 : ℝ) < 1 + 2 * ‖(z : ℂ)‖ := by positivity
    have h0 : Complex.normSq (z : ℂ) ≠ 0 := by simpa using (hne z).1
    show (f z).im = 0 ↔ _
    simp only [f, Complex.div_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, zero_div,
      zero_sub, neg_eq_zero, div_eq_zero_iff, mul_eq_zero, hp.ne', h0, false_or, or_false]

/-- **The parts of the surface** beside the circle, with the real axis in each of them. -/
theorem exists_hexagons {y : P} (hy : ‖(y : ℂ)‖ ≠ 2) :
    ∃ e : ({0, 1}ᶜ : Set ℂ) ≃ₜ connectedComponentIn {w : P | ‖(w : ℂ)‖ = 2}ᶜ y,
      ∀ z, ((e z : P) : ℂ).im = 0 ↔ (z : ℂ).im = 0 := by
  have hpre : ∀ {A : Set P}, (({0, 1}ᶜ : Set ℂ) ≃ₜ A) → IsPreconnected A := fun e => by
    have : PreconnectedSpace ({0, 1}ᶜ : Set ℂ) := isPreconnected_iff_preconnectedSpace.1
      ((toFinite ({0, 1} : Set ℂ)).countable.isConnected_compl_of_one_lt_rank
        (by simp)).isPreconnected
    exact isPreconnected_iff_preconnectedSpace.2
      (e.surjective.denseRange.preconnectedSpace e.continuous)
  have hcomp : ∀ A B : Set P, IsOpen A → IsOpen B → Disjoint A B →
      A ∪ B = {w : P | ‖(w : ℂ)‖ = 2}ᶜ → IsPreconnected A → y ∈ A →
      connectedComponentIn {w : P | ‖(w : ℂ)‖ = 2}ᶜ y = A := by
    intro A B hA hB hd hu hc hy'
    refine Subset.antisymm ?_ (hc.subset_connectedComponentIn hy' (hu ▸ subset_union_left))
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hA hB hd
      (hu ▸ connectedComponentIn_subset _ _) ⟨y, mem_connectedComponentIn hy, hy'⟩
  have hn : Continuous fun w : P => ‖(w : ℂ)‖ := by fun_prop
  have hi : IsOpen {w : P | ‖(w : ℂ)‖ < 2} := isOpen_lt hn continuous_const
  have ho : IsOpen {w : P | 2 < ‖(w : ℂ)‖} := isOpen_lt continuous_const hn
  have hd : Disjoint {w : P | ‖(w : ℂ)‖ < 2} {w : P | 2 < ‖(w : ℂ)‖} :=
    disjoint_left.2 fun w (h1 : ‖(w : ℂ)‖ < 2) (h2 : 2 < ‖(w : ℂ)‖) => lt_asymm h1 h2
  have hu : {w : P | ‖(w : ℂ)‖ < 2} ∪ {w : P | 2 < ‖(w : ℂ)‖} = {w : P | ‖(w : ℂ)‖ = 2}ᶜ := by
    ext w; simp [lt_or_lt_iff_ne]
  rcases lt_or_gt_of_ne hy with h | h
  · obtain ⟨e, he⟩ := exists_inside hP
    rw [hcomp _ _ hi ho hd hu (hpre e) h]
    exact ⟨e, he⟩
  · obtain ⟨e, he⟩ := exists_outside hP
    rw [hcomp _ _ ho hi hd.symm (by rw [union_comm, hu]) (hpre e) h]
    exact ⟨e, he⟩

/-- **The crossings**: near `2` and `-2` the circle and the real axis are the axes of a plane. -/
theorem exists_crossing {x : P} (hx : ‖(x : ℂ)‖ = 2) (hi : (x : ℂ).im = 0) :
    ∃ φ : ℝ × ℝ → P, IsOpenEmbedding φ ∧ φ (0, 0) = x ∧
      φ ⁻¹' {w | (w : ℂ).im = 0} = {p | p.2 = 0} ∧
      φ ⁻¹' {w | ‖(w : ℂ)‖ = 2} = {p | p.1 = 0} := by
  let w : Circle := ⟨(x : ℂ) / 2, by simp [Submonoid.unitSphere, hx]⟩
  obtain ⟨m, hm, hm0, hmp⟩ := FurtherTheory.SeamSystem.exists_planeChart (w := w) (by simp [w, hi])
  let e : Circle × ℝ ≃ₜ ({0}ᶜ : Set ℂ) :=
    { toFun := fun p => ⟨Homeomorph.toPlane p, Homeomorph.toPlane_ne_zero p⟩
      invFun := fun z => Homeomorph.toCylinder z
      left_inv := fun p => Homeomorph.toCylinder_toPlane p
      right_inv := fun z => Subtype.ext (Homeomorph.toPlane_toCylinder z.2)
      continuous_toFun := Homeomorph.continuous_toPlane.subtype_mk _
      continuous_invFun := continuous_iff_continuousAt.2 fun z =>
        (Homeomorph.continuousAt_toCylinder z.2).comp continuous_subtype_val.continuousAt }
  let k : Circle × ℝ ≃ₜ Circle × ℝ := (Homeomorph.refl Circle).prodCongr
    (affineHomeomorph (1 / 2) (Real.log 2) (by norm_num))
  have hf : IsOpenEmbedding fun p => Homeomorph.toPlane (k (m p)) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
      (e.isOpenEmbedding.comp (k.isOpenEmbedding.comp hm))
  have hnorm : ∀ p, ‖Homeomorph.toPlane (k (m p))‖ = 2 * Real.exp ((m p).2 / 2) := fun p => by
    rw [Homeomorph.norm_toPlane]
    show Real.exp (1 / 2 * (m p).2 + Real.log 2) = _
    rw [Real.exp_add, Real.exp_log two_pos]
    ring_nf
  have hlt : ∀ p, 1 < ‖Homeomorph.toPlane (k (m p))‖ ∧ ‖Homeomorph.toPlane (k (m p))‖ < 3 := by
    intro p
    rw [hnorm]
    obtain ⟨h1, h2⟩ := abs_lt.1 (hmp p).1
    have h3 := Real.add_one_le_exp ((m p).2 / 2)
    have h4 := Real.add_one_le_exp (-((m p).2 / 2))
    have h5 : Real.exp ((m p).2 / 2) * Real.exp (-((m p).2 / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    constructor <;> nlinarith
  have hmem : ∀ p, Homeomorph.toPlane (k (m p)) ∈ P := fun p => by
    obtain ⟨h1, h3⟩ := hlt p
    refine (hP _).2 ⟨Homeomorph.toPlane_ne_zero _, fun h => ?_, fun h => ?_⟩
    · rw [h, norm_one] at h1
      exact lt_irrefl _ h1
    · rw [h] at h3
      norm_num at h3
  have hop : IsOpen P := by
    have h : P = ({0, 1, 3} : Set ℂ)ᶜ := by
      ext z; simp [hP]
    exact h ▸ (toFinite _).isClosed.isOpen_compl
  refine ⟨fun p => ⟨_, hmem p⟩, IsOpenEmbedding.of_comp _ hop.isOpenEmbedding_subtypeVal hf,
    Subtype.ext ?_, ?_, ?_⟩
  · show Homeomorph.toPlane (k (m (0, 0))) = x
    rw [hm0]
    show (Real.exp (1 / 2 * 0 + Real.log 2) : ℂ) * ((x : ℂ) / 2) = x
    rw [mul_zero, zero_add, Real.exp_log two_pos]
    push_cast
    ring
  · ext p
    rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, ← (hmp p).2.2]
    show ((Real.exp (1 / 2 * (m p).2 + Real.log 2) : ℂ) * (m p).1).im = 0 ↔ _
    rw [Complex.im_ofReal_mul, mul_eq_zero, or_iff_right (Real.exp_ne_zero _)]
  · ext p
    rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, ← (hmp p).2.1]
    show ‖Homeomorph.toPlane (k (m p))‖ = 2 ↔ _
    rw [hnorm, mul_eq_left₀ two_ne_zero, Real.exp_eq_one_iff, div_eq_zero_iff,
      or_iff_left two_ne_zero]

end Teichmuller.FurtherTheory.PlaneCircle
