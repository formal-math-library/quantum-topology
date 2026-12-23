/-
A symplectic basis of cycles on a surface of genus two.
-/
import Canon.Geometry.Manifold.RiemannSurface.Schottky
import Canon.Lemmas.FurtherTheory.LogCurve.Genus
import Canon.Lemmas.FloerAnalysis.Diag.GeneralPosition.Basic
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticType

/-!
# Cycles on a surface of genus two

The hyperelliptic curve `y² = (1 - x²) (x² - 144/169) (x² - 9/25)` has genus two.  Over the segment
between two neighbouring roots lies an oval, where `y` is real or imaginary.  The ovals over the two
outer segments and those over the segments next to them are a symplectic basis.

## Main results

* `FurtherTheory.GenusTwo.isCanonicalLoopSystem`: these ovals are a canonical system of loops.
* `FurtherTheory.GenusTwo.finrank_eq_two`: the genus is two.
* `FurtherTheory.Marking.exists_basis_of_finrank_eq`: a basis of holomorphic forms as functions.
-/

noncomputable section

open Set FloerAnalysis.Diag FloerAnalysis.Diag.Hyperelliptic
open scoped Manifold ContDiff Topology Real

namespace FurtherTheory

namespace Marking

open TopologicalRecursion RiemannSurface StableMappingClass.Moduli FurtherTheory.RiemannRelations

/-- As functions the holomorphic one-forms have a basis with as many elements as the genus. -/
theorem exists_basis_of_finrank_eq {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {g : ℕ} [Module.Finite ℂ (holomorphicOneForms X)]
    (hg : Module.finrank ℂ (holomorphicOneForms X) = g) :
    ∃ η : Fin g → X → ℂ,
      (∀ i p, AnalyticAt ℂ (chartCoeff (η i) p) (extChartAt 𝓘(ℂ) p p)) ∧
      ∀ f : X → ℂ, (∀ p, AnalyticAt ℂ (chartCoeff f p) (extChartAt 𝓘(ℂ) p p)) →
        ∃! c : Fin g → ℂ, f = ∑ i, c i • η i := by
  let b := Module.finBasisOfFinrankEq ℂ (holomorphicOneForms X) hg
  refine ⟨fun i => coefficient X (b i), fun i => analyticAt_chartCoeff (b i).2, fun f hf => ?_⟩
  have hf' : f = coefficient X ⟨formOf f, formOf_mem hf⟩ := funext fun p => (formOf_self f p).symm
  have h1 : ∀ c : Fin g → ℂ, ∑ i, c i • coefficient X (b i) = coefficient X (∑ i, c i • b i) :=
    fun c => by simp
  refine ⟨b.repr ⟨formOf f, formOf_mem hf⟩, ?_, fun c hc => ?_⟩
  · simp only [h1, b.sum_repr]
    exact hf'
  · have h2 := coefficient_injective (hf'.symm.trans (hc.trans (h1 c)))
    rw [h2, b.repr_sum_self]

end Marking

namespace GenusTwo

section Lift

variable {g : ℕ} {c : ℝ → ℂ × ℂ} (hc : ∀ t, (c t).2 ^ 2 = poly g false (c t).1)

/-- The curve on the surface with given affine coordinates. -/
def lift (t : ℝ) : Curve g := (exists_point (hc t)).choose

/-- Its coordinates. -/
theorem lift_spec (t : ℝ) : val (lift hc t) = param g false (c t) ∧ lift hc t ∈ piece false ∧
    coords false (lift hc t) = c t := (exists_point (hc t)).choose_spec

/-- It is continuous. -/
theorem continuous_lift (h : Continuous c) : Continuous (lift hc) := by
  refine (Topology.IsInducing.subtypeVal (t := carrier g)).continuous_iff.2 ?_
  exact ((continuous_param g false).comp h).congr fun t => (lift_spec hc t).1.symm

/-- A chart reads it as a function of class `C¹`. -/
theorem contDiffAt_chart_lift (h : ContDiff ℝ 1 c) (t : ℝ) {e : OpenPartialHomeomorph (Curve g) ℂ}
    (he : IsCompatibleChart e) (ht : lift hc t ∈ e.source) :
    ContDiffAt ℝ 1 (e ∘ lift hc) t := by
  obtain ⟨k, hk, hcoord, -⟩ := he
  have hev : ∀ᶠ s in 𝓝 t, lift hc s ∈ e.source :=
    (continuous_lift hc h.continuous).continuousAt.eventually (e.open_source.mem_nhds ht)
  have h1 : ContDiffAt ℝ 1 (fun s => coords k (lift hc s)) t := by
    cases k
    · exact h.contDiffAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => (lift_spec hc s).2.2)
    · have h2 : ∀ s, lift hc s ∈ e.source → (c s).1 ≠ 0 ∧
          coords true (lift hc s) = ((c s).1⁻¹, (c s).2 / (c s).1 ^ (g + 1)) := fun s hs => by
        rw [← (lift_spec hc s).2.2]
        exact coords_of_ne (by simp) (lift_spec hc s).2.1 (hk hs)
      refine ContDiffAt.congr_of_eventuallyEq ?_ (hev.mono fun s hs => (h2 s hs).2)
      have h3 := (h2 t ht).1
      simp only [div_eq_mul_inv]
      exact (h.fst.contDiffAt.inv h3).prodMk
        (h.snd.contDiffAt.mul ((h.fst.contDiffAt.pow _).inv (pow_ne_zero _ h3)))
  rcases hcoord with hx | hx
  · exact h1.fst.congr_of_eventuallyEq (hev.mono fun s hs => hx _ hs)
  · exact h1.snd.congr_of_eventuallyEq (hev.mono fun s hs => hx _ hs)

/-- It is of class `C¹`. -/
theorem contMDiff_lift (h : ContDiff ℝ 1 c) : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (lift hc) := fun t => by
  rw [contMDiffAt_iff]
  refine ⟨(continuous_lift hc h.continuous).continuousAt, ?_⟩
  simpa [chartAt_self_eq, Function.comp_def, contDiffWithinAt_univ] using
    contDiffAt_chart_lift hc h t (chart_mem_atlas ℂ (lift hc t)) (mem_chart_source ℂ _)

/-- The second coordinate of its velocity is the velocity in the chart times a factor that depends
on the point only. -/
theorem deriv_snd_eq (h : ContDiff ℝ 1 c) (t : ℝ) :
    deriv (fun s => (c s).2) t = deriv (fun z => (coords false ((chartAt ℂ (lift hc t)).symm z)).2)
      (chartAt ℂ (lift hc t) (lift hc t)) *
        deriv (extChartAt 𝓘(ℂ) (lift hc t) ∘ lift hc) t := by
  set e := chartAt ℂ (lift hc t)
  have ht : lift hc t ∈ e.source := mem_chart_source ℂ _
  have he : IsCompatibleChart e := chart_mem_atlas ℂ (lift hc t)
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' piece false) :=
    e.isOpen_inter_preimage_symm (isOpen_piece false)
  have h1 : DifferentiableAt ℂ (fun z => (coords false (e.symm z)).2) (e (lift hc t)) := by
    have hm : e (lift hc t) ∈ e.target ∩ e.symm ⁻¹' piece false :=
      ⟨e.map_source ht, by rw [mem_preimage, e.left_inv ht]; exact (lift_spec hc t).2.1⟩
    exact ((differentiableOn_coords_symm he false _ hm).differentiableAt (hopen.mem_nhds hm)).snd
  have h2 : HasDerivAt (e ∘ lift hc) (deriv (e ∘ lift hc) t) t :=
    ((contDiffAt_chart_lift hc h t he ht).differentiableAt (by simp)).hasDerivAt
  have h3 := (h1.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h2
  have h4 : (fun s => (c s).2) =ᶠ[𝓝 t] (fun z => (coords false (e.symm z)).2) ∘ e ∘ lift hc := by
    filter_upwards [(continuous_lift hc h.continuous).continuousAt.eventually
      (e.open_source.mem_nhds ht)] with s hs
    simp only [Function.comp_apply, e.left_inv hs, (lift_spec hc s).2.2]
  exact (h3.congr_of_eventuallyEq h4).deriv.trans (mul_comm _ _)

/-- Two of its points agree if their coordinates do. -/
theorem lift_eq_lift_iff {c' : ℝ → ℂ × ℂ} (hc' : ∀ t, (c' t).2 ^ 2 = poly g false (c' t).1)
    {s t : ℝ} : lift hc s = lift hc' t ↔ c s = c' t := by
  refine ⟨fun h => ?_, fun h => val_injective ?_⟩
  · rw [← (lift_spec hc s).2.2, h, (lift_spec hc' t).2.2]
  · rw [(lift_spec hc s).1, (lift_spec hc' t).1, h]

end Lift

section Oval

/-- The polynomial of the curve. -/
theorem poly_two (x : ℂ) :
    poly 2 false x = (1 - x ^ 2) * (x ^ 2 - 144 / 169) * (x ^ 2 - 9 / 25) := by
  simp only [poly, form, cond_false, Fintype.prod_prod_type, Fintype.prod_option,
    Fin.prod_univ_two, root, axisPoint]
  norm_num
  ring

/-- The point under an oval over the segment with centre `m` and half length `r`. -/
def foot (m r t : ℝ) : ℝ := m - r * Real.cos (2 * π * t)

/-- The coordinates of an oval over the segment, or over its mirror image. -/
def ovalCoords (σ m r : ℝ) (a : ℂ) (q : ℝ → ℝ) (t : ℝ) : ℂ × ℂ :=
  ((σ * foot m r t : ℝ), a * (r * Real.sin (2 * π * t) * √(q (foot m r t)) : ℝ))

variable {σ m r : ℝ} {a : ℂ} {q : ℝ → ℝ}

/-- The feet lie in the segment. -/
theorem foot_mem (hr : 0 < r) (t : ℝ) : foot m r t ∈ Icc (m - r) (m + r) := by
  have h1 := Real.cos_le_one (2 * π * t)
  have h2 := Real.neg_one_le_cos (2 * π * t)
  constructor <;> unfold foot <;> nlinarith

/-- An oval lies on the curve. -/
theorem ovalCoords_sq (hr : 0 < r) (hq : ∀ u ∈ Icc (m - r) (m + r), 0 < q u)
    (h : ∀ u : ℝ, a ^ 2 * ((u - (m - r)) * (m + r - u) * q u : ℝ) = poly 2 false (σ * u : ℝ))
    (t : ℝ) : (ovalCoords σ m r a q t).2 ^ 2 = poly 2 false (ovalCoords σ m r a q t).1 := by
  have h1 := Real.sin_sq_add_cos_sq (2 * π * t)
  simp only [ovalCoords]
  rw [← h, mul_pow, ← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (hq _ (foot_mem hr t)).le]
  congr 3
  simp only [foot]
  linear_combination r ^ 2 * h1

/-- Its coordinates are of class `C¹`. -/
theorem contDiff_ovalCoords (hr : 0 < r) (hq : ∀ u ∈ Icc (m - r) (m + r), 0 < q u)
    (hq' : ContDiff ℝ 1 q) : ContDiff ℝ 1 (ovalCoords σ m r a q) := by
  have h1 : ContDiff ℝ 1 (foot m r) := by unfold foot; fun_prop
  have h2 : ContDiff ℝ 1 fun t => √(q (foot m r t)) :=
    (hq'.comp h1).sqrt fun t => (hq _ (foot_mem hr t)).ne'
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul h1)).prodMk
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).mul h2)))

/-- An oval closes up after time one. -/
theorem ovalCoords_periodic : Function.Periodic (ovalCoords σ m r a q) 1 := fun t => by
  simp only [ovalCoords, foot, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- It has no double points. -/
theorem injOn_ovalCoords (hσ : σ ≠ 0) (ha : a ≠ 0) (hr : 0 < r)
    (hq : ∀ u ∈ Icc (m - r) (m + r), 0 < q u) : InjOn (ovalCoords σ m r a q) (Ico 0 1) := by
  intro s hs t ht h
  have h1 : foot m r s = foot m r t :=
    mul_left_cancel₀ hσ (Complex.ofReal_injective (congrArg Prod.fst h))
  have h2 := Complex.ofReal_injective (mul_left_cancel₀ ha (congrArg Prod.snd h))
  rw [h1] at h2
  have h3 := mul_left_cancel₀ hr.ne'
    (mul_right_cancel₀ (Real.sqrt_pos.2 (hq _ (foot_mem hr t))).ne' h2)
  have h4 : Real.cos (2 * π * s) = Real.cos (2 * π * t) :=
    mul_left_cancel₀ hr.ne' (sub_right_injective h1)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h4 h3)
  have h5 : s - t = k := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  have h6 : |(k : ℝ)| < 1 := by rw [← h5, abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
  simpa [sub_eq_zero] using h5

/-- The velocity of the second coordinate over an end of the segment. -/
theorem deriv_ovalCoords (hr : 0 < r) (hq : ∀ u ∈ Icc (m - r) (m + r), 0 < q u)
    (hq' : ContDiff ℝ 1 q) {t : ℝ} (ht : Real.sin (2 * π * t) = 0) :
    deriv (fun s => (ovalCoords σ m r a q s).2) t =
      a * (r * (2 * π * Real.cos (2 * π * t)) * √(q (foot m r t)) : ℝ) := by
  have h1 : ContDiff ℝ 1 (foot m r) := by unfold foot; fun_prop
  have h2 : DifferentiableAt ℝ (fun t => √(q (foot m r t))) t :=
    ((hq'.comp h1).sqrt fun t => (hq _ (foot_mem hr t)).ne').differentiable (by simp) t
  have h3 : HasDerivAt (fun s => r * Real.sin (2 * π * s))
      (r * (2 * π * Real.cos (2 * π * t))) t := by
    have := (((hasDerivAt_id t).const_mul (2 * π)).sin).const_mul r
    simpa [mul_comm] using this
  have h4 := (h3.mul h2.hasDerivAt).ofReal_comp.const_mul a
  rw [ht, mul_zero, zero_mul, add_zero] at h4
  exact h4.deriv

end Oval

/-- The side of the curve on which a cycle lies. -/
def side (i : Fin 2) : ℝ := if i = 0 then -1 else 1

/-- Both sides are signs. -/
theorem side_sq (i : Fin 2) : side i ^ 2 = 1 := by fin_cases i <;> norm_num [side]

/-- Points over different sides are different. -/
theorem eq_of_side_mul_eq {i j : Fin 2} {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : side i * u = side j * v) : i = j := by
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [side] at h; linarith)

/-- The factor of the polynomial on the outer segments. -/
def outer (u : ℝ) : ℝ := (1 + u) * (u + 12 / 13) * (u ^ 2 - 9 / 25)

/-- The factor of the polynomial on the inner segments. -/
def inner (u : ℝ) : ℝ := (1 - u ^ 2) * (u + 12 / 13) * (u + 3 / 5)

/-- It is positive there. -/
theorem outer_pos : ∀ u ∈ Icc (25 / 26 - 1 / 26 : ℝ) (25 / 26 + 1 / 26), 0 < outer u := by
  intro u hu
  norm_num at hu
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by nlinarith)

/-- It is positive there. -/
theorem inner_pos : ∀ u ∈ Icc (99 / 130 - 21 / 130 : ℝ) (99 / 130 + 21 / 130), 0 < inner u := by
  intro u hu
  norm_num at hu
  exact mul_pos (mul_pos (by nlinarith) (by linarith)) (by linarith)

/-- The first factor is smooth. -/
theorem contDiff_outer : ContDiff ℝ 1 outer := by unfold outer; fun_prop

/-- The second factor is smooth. -/
theorem contDiff_inner : ContDiff ℝ 1 inner := by unfold inner; fun_prop

/-- Over the outer segments the polynomial is positive. -/
theorem outer_spec (i : Fin 2) (u : ℝ) : (1 : ℂ) ^ 2 * ((u - (25 / 26 - 1 / 26)) *
    (25 / 26 + 1 / 26 - u) * outer u : ℝ) = poly 2 false (side i * u : ℝ) := by
  have h := side_sq i
  rw [poly_two, one_pow, one_mul, ← Complex.ofReal_pow, mul_pow, h]
  push_cast [outer]
  ring

/-- Over the inner segments it is negative. -/
theorem inner_spec (i : Fin 2) (u : ℝ) : (-Complex.I) ^ 2 * ((u - (99 / 130 - 21 / 130)) *
    (99 / 130 + 21 / 130 - u) * inner u : ℝ) = poly 2 false (side i * u : ℝ) := by
  have h := side_sq i
  rw [poly_two, neg_sq, Complex.I_sq, ← Complex.ofReal_pow, mul_pow, h]
  push_cast [inner]
  ring

/-- The ovals over the outer segments. -/
def cycleA (i : Fin 2) : ℝ → Curve 2 :=
  lift (ovalCoords_sq (by norm_num) outer_pos (outer_spec i))

/-- The ovals over the inner segments. -/
def cycleB (i : Fin 2) : ℝ → Curve 2 :=
  lift (ovalCoords_sq (by norm_num) inner_pos (inner_spec i))

/-- The ovals over the outer segments are simple loops. -/
theorem isSimpleLoop_cycleA (i : Fin 2) : RiemannSurface.IsSimpleLoop (cycleA i) where
  periodic t := (lift_eq_lift_iff _ _).2 (ovalCoords_periodic t)
  contMDiff := contMDiff_lift _ (contDiff_ovalCoords (by norm_num) outer_pos contDiff_outer)
  injOn s hs t ht h := injOn_ovalCoords (by fin_cases i <;> norm_num [side]) one_ne_zero
    (by norm_num) outer_pos hs ht ((lift_eq_lift_iff _ _).1 h)

/-- So are those over the inner segments. -/
theorem isSimpleLoop_cycleB (i : Fin 2) : RiemannSurface.IsSimpleLoop (cycleB i) where
  periodic t := (lift_eq_lift_iff _ _).2 (ovalCoords_periodic t)
  contMDiff := contMDiff_lift _ (contDiff_ovalCoords (by norm_num) inner_pos contDiff_inner)
  injOn s hs t ht h := injOn_ovalCoords (by fin_cases i <;> norm_num [side])
    (neg_ne_zero.2 Complex.I_ne_zero) (by norm_num) inner_pos hs ht ((lift_eq_lift_iff _ _).1 h)

/-- The two kinds of ovals meet over the common ends of the segments. -/
theorem cycleA_eq_cycleB {i j : Fin 2} {s t : ℝ} (h : cycleA i s = cycleB j t) :
    i = j ∧ Real.cos (2 * π * s) = 1 ∧ Real.cos (2 * π * t) = -1 := by
  have h1 := Complex.ofReal_injective (congrArg Prod.fst ((lift_eq_lift_iff _ _).1 h))
  have hs := foot_mem (m := 25 / 26) (r := 1 / 26) (by norm_num) s
  have ht := foot_mem (m := 99 / 130) (r := 21 / 130) (by norm_num) t
  norm_num at hs ht
  obtain rfl := eq_of_side_mul_eq (by linarith) (by linarith) h1
  have h2 : foot (25 / 26) (1 / 26) s = foot (99 / 130) (21 / 130) t :=
    mul_left_cancel₀ (by fin_cases i <;> norm_num [side]) h1
  have h3 : foot (25 / 26) (1 / 26) s = 12 / 13 := by linarith
  have h4 : foot (99 / 130) (21 / 130) t = 12 / 13 := by linarith
  unfold foot at h3 h4
  exact ⟨rfl, by linarith, by linarith⟩

/-- They are a canonical system of loops. -/
theorem isCanonicalLoopSystem : RiemannSurface.IsCanonicalLoopSystem cycleA cycleB where
  isSimpleLoop_A := isSimpleLoop_cycleA
  isSimpleLoop_B := isSimpleLoop_cycleB
  disjoint_A_A i j hij := by
    rw [disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, h⟩
    have hs := foot_mem (m := 25 / 26) (r := 1 / 26) (by norm_num) s
    have ht := foot_mem (m := 25 / 26) (r := 1 / 26) (by norm_num) t
    norm_num at hs ht
    exact hij (eq_of_side_mul_eq (by linarith) (by linarith)
      (Complex.ofReal_injective (congrArg Prod.fst ((lift_eq_lift_iff _ _).1 h.symm))))
  disjoint_B_B i j hij := by
    rw [disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, h⟩
    have hs := foot_mem (m := 99 / 130) (r := 21 / 130) (by norm_num) s
    have ht := foot_mem (m := 99 / 130) (r := 21 / 130) (by norm_num) t
    norm_num at hs ht
    exact hij (eq_of_side_mul_eq (by linarith) (by linarith)
      (Complex.ofReal_injective (congrArg Prod.fst ((lift_eq_lift_iff _ _).1 h.symm))))
  disjoint_A_B i j hij := by
    rw [disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, h⟩
    exact hij (cycleA_eq_cycleB h.symm).1
  exists_crossing i := ⟨0, 1 / 2, (lift_eq_lift_iff _ _).2 (by
    have h : 2 * π * (1 / 2) = π := by ring
    norm_num [ovalCoords, foot, h])⟩
  crossing_unique i s t s' t' h h' := by
    obtain ⟨-, h1, -⟩ := cycleA_eq_cycleB h
    obtain ⟨-, h2, -⟩ := cycleA_eq_cycleB h'
    refine (lift_eq_lift_iff _ _).2 ?_
    have h3 : ∀ x : ℝ, Real.cos x = 1 → Real.sin x = 0 := fun x hx => by
      simpa [hx] using Real.sin_sq_add_cos_sq x
    simp [ovalCoords, foot, h1, h2, h3 _ h1, h3 _ h2]
  isPositiveCrossing i s t h := by
    obtain ⟨-, h1, h2⟩ := cycleA_eq_cycleB h
    have hA := deriv_snd_eq (ovalCoords_sq (by norm_num) outer_pos (outer_spec i))
      (contDiff_ovalCoords (by norm_num) outer_pos contDiff_outer) s
    have hB := deriv_snd_eq (ovalCoords_sq (by norm_num) inner_pos (inner_spec i))
      (contDiff_ovalCoords (by norm_num) inner_pos contDiff_inner) t
    rw [deriv_ovalCoords (by norm_num) outer_pos contDiff_outer
      (by simpa [h1] using Real.sin_sq_add_cos_sq (2 * π * s)), h1] at hA
    rw [deriv_ovalCoords (by norm_num) inner_pos contDiff_inner
      (by simpa [h2] using Real.sin_sq_add_cos_sq (2 * π * t)), h2] at hB
    change _ = deriv (fun z => (coords false ((chartAt ℂ (cycleA i s)).symm z)).2)
      (chartAt ℂ (cycleA i s) (cycleA i s)) *
        deriv (extChartAt 𝓘(ℂ) (cycleA i s) ∘ cycleA i) s at hA
    change _ = deriv (fun z => (coords false ((chartAt ℂ (cycleB i t)).symm z)).2)
      (chartAt ℂ (cycleB i t) (cycleB i t)) *
        deriv (extChartAt 𝓘(ℂ) (cycleB i t) ∘ cycleB i) t at hB
    rw [← h] at hB
    refine ⟨h, ?_⟩
    set D := deriv (fun z => (coords false ((chartAt ℂ (cycleA i s)).symm z)).2)
      (chartAt ℂ (cycleA i s) (cycleA i s))
    set v := deriv (extChartAt 𝓘(ℂ) (cycleA i s) ∘ cycleA i) s
    set w := deriv (extChartAt 𝓘(ℂ) (cycleA i s) ∘ cycleB i) t
    have hv := Real.sqrt_pos.2 (outer_pos _ (foot_mem (by norm_num) s))
    have hw := Real.sqrt_pos.2 (inner_pos _ (foot_mem (by norm_num) t))
    have h3 : 0 < (starRingEnd ℂ (D * v) * (D * w)).im := by
      rw [← hA, ← hB]
      simp only [one_mul, Complex.conj_ofReal, Complex.im_ofReal_mul, neg_mul, Complex.neg_im,
        Complex.I_mul_im, Complex.ofReal_re]
      have := Real.pi_pos
      have h4 := mul_pos (mul_pos this hv) (mul_pos this hw)
      nlinarith
    have h4 : (starRingEnd ℂ (D * v) * (D * w)).im =
        Complex.normSq D * (starRingEnd ℂ v * w).im := by
      rw [← Complex.im_ofReal_mul, ← Complex.mul_conj, map_mul]
      congr 1
      ring
    rw [h4] at h3
    exact pos_of_mul_pos_right h3 (Complex.normSq_nonneg D)

/-- The genus is two. -/
theorem finrank_eq_two : Module.finrank ℂ (RiemannSurface.holomorphicOneForms (Curve 2)) = 2 :=
  finrank_holomorphicOneForms_of_isOfType (Hyperelliptic.isOfType 2)

end GenusTwo

end FurtherTheory

end
