/-
The map to the circle dual to an annular band, in the proofs and in the library.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveDual
import Canon.Published2.CollapseMap
import Mathlib.Order.Monotone.Union

/-!
# The map dual to an annular band

A band in a surface gives a map to the circle that winds once across the band and is `1` away from
it.  In the proofs this is `Canon.IsAnnularBand.dualMap`, for a band parametrised by the plane with
period one in the first variable.  It is `Published2.CollapseMap.dual` for the core of the band,
with the band itself as the bicollar.  The heights of the bicollar are rescaled by a fixed
homeomorphism of the line, since the first map is smooth and the second one turns with constant
speed.

## Main results

* `Published2.Links.CollapseMap.bicollar`: the bicollar of the core of a band.
* `Published2.Links.CollapseMap.dualMap_eq_dual`: the two dual maps are equal.
-/

open Function Set Topology Canon
open scoped Manifold ContDiff Real

noncomputable section

namespace Published2.Links.CollapseMap

/-! ### The heights -/

/-- The heights in a band, rescaled: from `-1/2` to `1/2` this function follows the smooth step, and
beyond it is multiplication by two. -/
def rescale (s : ℝ) : ℝ := 2 * Band.step s - 1 + (2 * s - max (-1) (min (2 * s) 1))

theorem rescale_of_le {s : ℝ} (hs : s ≤ -(1 / 2)) : rescale s = 2 * s := by
  rw [rescale, Band.step, Real.smoothTransition.zero_of_nonpos (by linarith),
    min_eq_left (by linarith), max_eq_left (by linarith)]
  ring

theorem rescale_of_ge {s : ℝ} (hs : 1 / 2 ≤ s) : rescale s = 2 * s := by
  rw [rescale, Band.step, Real.smoothTransition.one_of_one_le (by linarith),
    min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

theorem rescale_of_mem {s : ℝ} (h0 : -(1 / 2) ≤ s) (h1 : s ≤ 1 / 2) :
    rescale s = 2 * Band.step s - 1 := by
  rw [rescale, min_eq_left (by linarith), max_eq_right (by linarith), sub_self, add_zero]

/-- Within one half of the core the phase turns with the rescaled height, and beyond it is
constant. -/
theorem max_min_rescale (s : ℝ) : max (-1) (min (rescale s) 1) = 2 * Band.step s - 1 := by
  have h0 := Real.smoothTransition.nonneg (s + 1 / 2)
  have h1 := Real.smoothTransition.le_one (s + 1 / 2)
  rcases le_total s (-(1 / 2)) with h | h
  · rw [rescale_of_le h, min_eq_left (by linarith), max_eq_left (by linarith), Band.step,
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  rcases le_total s (1 / 2) with h' | h'
  · rw [rescale_of_mem h h', Band.step, min_eq_left (by linarith), max_eq_right (by linarith)]
  · rw [rescale_of_ge h', min_eq_right (by linarith), Band.step,
      Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num

theorem strictMono_rescale : StrictMono rescale := by
  have h1 : StrictMonoOn rescale (Iic (-(1 / 2))) := fun s hs t ht hst => by
    rw [rescale_of_le hs, rescale_of_le ht]
    linarith
  have h2 : StrictMonoOn rescale (Icc (-(1 / 2)) (1 / 2)) := fun s hs t ht hst => by
    rw [rescale_of_mem hs.1 hs.2, rescale_of_mem ht.1 ht.2]
    have := smoothTransition_strictMonoOn (a := s + 1 / 2) (b := t + 1 / 2)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (by linarith)
    unfold Band.step
    linarith
  have h3 : StrictMonoOn rescale (Ici (1 / 2)) := fun s hs t ht hst => by
    rw [rescale_of_ge hs, rescale_of_ge ht]
    linarith
  have h4 := h1.union h2 isGreatest_Iic (isLeast_Icc (by norm_num))
  rw [Iic_union_Icc_eq_Iic (by norm_num)] at h4
  exact h4.Iic_union_Ici h3

theorem continuous_rescale : Continuous rescale := by
  have := Band.contDiff_step.continuous
  unfold rescale
  fun_prop

theorem surjective_rescale : Surjective rescale := by
  refine continuous_rescale.surjective ?_ ?_
  · refine (Filter.tendsto_id.const_mul_atTop two_pos).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 / 2)] with s hs using (rescale_of_ge hs).symm
  · refine (Filter.tendsto_id.const_mul_atBot two_pos).congr' ?_
    filter_upwards [Filter.eventually_le_atBot (-(1 / 2))] with s hs using (rescale_of_le hs).symm

/-- Rescaling the heights, as a homeomorphism of the line. -/
def height : ℝ ≃ₜ ℝ :=
  (strictMono_rescale.orderIsoOfSurjective rescale surjective_rescale).toHomeomorph

theorem height_apply (s : ℝ) : height s = rescale s := rfl

theorem height_symm_zero : height.symm 0 = 0 := by
  rw [Homeomorph.symm_apply_eq, height_apply, rescale_of_mem (by norm_num) (by norm_num),
    Band.step_eq_half_iff.2 rfl]
  norm_num

/-! ### The band as a bicollar of its core -/

section Band

variable {M : Type*}

/-- A map of the plane with period one in the first variable, as a map of the open annulus. -/
def onAnnulus (e : ℝ × ℝ → M) (p : Circle × ℝ) : M := e (Complex.arg p.1 / (2 * π), p.2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {e : ℝ × ℝ → M}

/-- The point of a band over the angle `2πu` at the height `s`. -/
theorem onAnnulus_exp (he : IsAnnularBand I e) (q : ℝ × ℝ) :
    onAnnulus e (Circle.exp (2 * π * q.1), q.2) = e q := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * π * q.1)))
  rw [onAnnulus, hm, add_div, mul_div_cancel_left₀ _ (by positivity),
    mul_div_cancel_right₀ _ (by positivity)]
  exact he.apply_add_int q.1 q.2 m

/-- The plane covers the open annulus. -/
theorem isOpenQuotientMap_annulus :
    IsOpenQuotientMap fun q : ℝ × ℝ => (Circle.exp (2 * π * q.1), q.2) := by
  have h2 : 2 * π ≠ 0 := by positivity
  have h : IsOpenQuotientMap fun u : ℝ => Circle.exp (2 * π * u) :=
    ⟨Circle.exp_surjective.comp (mul_left_surjective₀ h2), by fun_prop,
      isLocalHomeomorph_circleExp.isOpenMap.comp (Homeomorph.mulLeft₀ _ h2).isOpenMap⟩
  exact h.prodMap .id

variable [I.Boundaryless]

/-- A band is an open embedding of the open annulus. -/
theorem isOpenEmbedding_onAnnulus (he : IsAnnularBand I e) : IsOpenEmbedding (onAnnulus e) := by
  have hcomp : onAnnulus e ∘ (fun q : ℝ × ℝ => (Circle.exp (2 * π * q.1), q.2)) = e :=
    funext (onAnnulus_exp he)
  have hq := isOpenQuotientMap_annulus
  refine .of_continuous_injective_isOpenMap (hq.continuous_comp_iff.1 ?_) ?_ ?_
  · rw [hcomp]
    exact he.contMDiff.continuous
  · intro p p' h
    obtain ⟨q, rfl⟩ := hq.surjective p
    obtain ⟨q', rfl⟩ := hq.surjective p'
    rw [onAnnulus_exp he, onAnnulus_exp he] at h
    obtain ⟨h2, m, h1⟩ := he.injective_mod _ _ h
    refine Prod.ext (Circle.exp_eq_exp.2 ⟨-m, ?_⟩) h2
    rw [h1]
    push_cast
    ring
  · refine .of_comp hq.continuous hq.surjective ?_
    rw [hcomp]
    exact he.isLocalDiffeomorph.isOpenMap

/-- The core of a band, as a map of the circle. -/
def core (he : IsAnnularBand I e) : C(Circle, M) :=
  ⟨fun z => onAnnulus e (z, 0), (isOpenEmbedding_onAnnulus he).continuous.comp (by fun_prop)⟩

/-- A band as a bicollar of its core.  The heights are rescaled by the homeomorphism `height` of the
line. -/
def bicollar (he : IsAnnularBand I e) : (core he).Bicollar where
  toFun := ⟨fun p => onAnnulus e (p.1, height.symm p.2),
    (isOpenEmbedding_onAnnulus he).continuous.comp (by fun_prop)⟩
  isOpenEmbedding := (isOpenEmbedding_onAnnulus he).comp
    ((Homeomorph.refl Circle).prodCongr height.symm).isOpenEmbedding
  zero z := by simp [height_symm_zero, core]

/-- The point of the bicollar over the angle `2πu` at the rescaled height `s`. -/
theorem bicollar_exp (he : IsAnnularBand I e) (q : ℝ × ℝ) :
    (bicollar he).toFun (Circle.exp (2 * π * q.1), height q.2) = e q := by
  refine Eq.trans ?_ (onAnnulus_exp he q)
  simp [bicollar]

/-- **The dual map of a band.**  For every annular band `e` in a surface the map to the circle that
is dual to `e` in the proofs is the map `Published2.CollapseMap.dual` that is dual to the core of
the band, with the band as its bicollar. -/
theorem dualMap_eq_dual (he : IsAnnularBand I e) :
    IsAnnularBand.dualMap e = Published2.CollapseMap.dual (bicollar he) := by
  funext x
  by_cases hx : x ∈ range e
  · obtain ⟨q, rfl⟩ := hx
    rw [he.dualMap_apply, ← bicollar_exp he q, Published2.CollapseMap.dual,
      (bicollar he).isOpenEmbedding.injective.extend_apply, height_apply, max_min_rescale,
      Band.phase, mul_sub, mul_one, Circle.exp_sub, ← mul_assoc, mul_comm π 2]
    have hπ : Circle.exp π = -1 := Circle.ext (by simp [Circle.coe_exp])
    rw [hπ, div_neg, div_one, neg_neg]
  · rw [IsAnnularBand.dualMap, extend_apply' _ _ _ hx, Published2.CollapseMap.dual,
      extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨_, hp⟩]
    rfl

end Band

end Published2.Links.CollapseMap
