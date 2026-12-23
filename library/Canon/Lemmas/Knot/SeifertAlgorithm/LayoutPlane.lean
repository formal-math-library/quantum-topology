/-
Layouts: the Seifert circles are smooth curves.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.LayoutChain
import Canon.Lemmas.Knot.SeifertAlgorithm.PlaneCurve
import Canon.Lemmas.Diagram.LocalCurve

/-!
# Layouts: the Seifert circles are smooth curves

Near each of its points a Seifert circle of the picture of a layout is a smooth regular curve:
inside a window it is the graph `x = ∓ ρ y` in the coordinates of the window, and off the windows
it is a piece of the curve of the diagram.

## Main statements

* `Knot.SeifertAlgorithm.exists_isOpen_forall_mem_imp`: the points of a closed curve near a point
  with one parameter only have parameters near that one.
* `Knot.SeifertAlgorithm.IsLayout.isPlaneCurveAt`: the Seifert circles of a layout are smooth
  curves.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Knot.SeifertAlgorithm

open Diagram

variable {P : PD} {o : P.Orientation} {D : PlaneDiagram 1} {par step : P.Dart → ℝ} {l : ℝ}

/-- Let `γ` be a closed curve of the plane, of period `2π`, which passes through the point
`γ θ₀` for the parameter `θ₀` only, up to periods.  Every point of the curve close to `γ θ₀` has
a parameter close to `θ₀`. -/
theorem exists_isOpen_forall_mem_imp {γ : ℝ → E2} (hγ : Continuous γ)
    (hper : Function.Periodic γ (2 * Real.pi)) {θ₀ : ℝ}
    (huniq : ∀ t, γ t = γ θ₀ → ∃ k : ℤ, t = θ₀ + k * (2 * Real.pi)) {η : ℝ} (hη : 0 < η) :
    ∃ U : Set E2, IsOpen U ∧ γ θ₀ ∈ U ∧ ∀ t, γ t ∈ U → ∃ t', |t' - θ₀| < η ∧ γ t' = γ t := by
  have hπ := Real.pi_pos
  -- the parameters of one period which are not close to `θ₀`
  have hK : IsCompact (Icc (θ₀ - Real.pi) (θ₀ + Real.pi) ∩ {t | η ≤ |t - θ₀|}) :=
    isCompact_Icc.inter_right
      (isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
  refine ⟨(γ '' (Icc (θ₀ - Real.pi) (θ₀ + Real.pi) ∩ {t | η ≤ |t - θ₀|}))ᶜ,
    (hK.image hγ).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨t, ⟨⟨ht1, ht2⟩, ht3⟩, ht⟩
    obtain ⟨k, hk⟩ := huniq t ht
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith
      · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
    rw [mem_ofPred_eq, hk, sub_self, abs_zero] at ht3
    linarith
  · intro t ht
    -- the parameter reduced to the period around `θ₀`
    have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
    have hmem := toIcoMod_mem_Ico h2π (θ₀ - Real.pi) t
    have heq : γ (toIcoMod h2π (θ₀ - Real.pi) t) = γ t := by
      rw [← self_sub_toIcoDiv_zsmul]
      exact hper.sub_zsmul_eq _
    refine ⟨toIcoMod h2π (θ₀ - Real.pi) t, ?_, heq⟩
    by_contra hnot
    refine ht ⟨toIcoMod h2π (θ₀ - Real.pi) t, ⟨⟨hmem.1, ?_⟩, not_lt.1 hnot⟩, heq⟩
    have := hmem.2
    linarith

/-- **The Seifert circles of a layout are smooth curves.** -/
theorem IsLayout.isPlaneCurveAt (h : IsLayout o D par step l) (M : BandModel)
    (j : P.Circle (P.seifertResolution o)) {p : E2}
    (hp : p ∈ (layoutPicture o D par step l M).circle j) :
    IsPlaneCurveAt ((layoutPicture o D par step l M).circle j) p := by
  by_cases hp' : p ∈ ⋃ c, (layoutWindows o D par l).win c '' {q | |q 0| < 1 ∧ |q 1| < 1}
  · -- inside an open window square: the arcs of the smoothing
    obtain ⟨c, a, ⟨ha0, ha1⟩, rfl⟩ := mem_iUnion.1 hp'
    exact SeifertPicture.isPlaneCurveAt_circle_of_mem_win (S := layoutPicture o D par step l M)
      (M := M) (h.disjoint_circle M) (h.inter_win M) ha0 ha1 hp
  · -- off the open window squares: a piece of the curve
    obtain ⟨θ₀, η, hη, rfl, huniq, hsub⟩ := h.exists_image_Ioo_subset_circle M hp hp'
    obtain ⟨η', U, f, hη', hη'η, hU, hpU, hf, hdf, hzero⟩ :=
      PlaneCurve.exists_local_definingFunction (D.contDiff 0) (D.deriv_ne_zero 0 θ₀) hη
    obtain ⟨U', hU', hpU', hnear⟩ :=
      exists_isOpen_forall_mem_imp (D.contDiff 0).continuous (D.periodic 0) huniq hη'
    -- the closed squares `|x|, |y| ≤ 3/4` of the windows contain the arcs of the smoothings
    have hW : IsClosed (⋃ c, (layoutWindows o D par l).win c ''
        {q : E2 | |q 0| ≤ 3 / 4 ∧ |q 1| ≤ 3 / 4}) := by
      refine isClosed_iUnion_of_finite fun c => SeifertPicture.isClosed_image_win _ c ?_
      exact (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2)).continuous)
        continuous_const).inter (isClosed_le
          (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2)).continuous) continuous_const)
    have hpW : D 0 θ₀ ∉ ⋃ c, (layoutWindows o D par l).win c ''
        {q : E2 | |q 0| ≤ 3 / 4 ∧ |q 1| ≤ 3 / 4} := by
      intro hmem
      obtain ⟨c, a, ⟨ha0, ha1⟩, ha⟩ := mem_iUnion.1 hmem
      exact hp' (mem_iUnion.2 ⟨c, a, ⟨by linarith, by linarith⟩, ha⟩)
    refine ⟨U ∩ (U' ∩ (⋃ c, (layoutWindows o D par l).win c ''
        {q : E2 | |q 0| ≤ 3 / 4 ∧ |q 1| ≤ 3 / 4})ᶜ), f,
      hU.inter (hU'.inter hW.isOpen_compl), ⟨hpU, hpU', hpW⟩, hf.mono inter_subset_left, hdf, ?_⟩
    ext z
    constructor
    · rintro ⟨hz, hzU, hzU', hzW⟩
      refine ⟨?_, hzU, hzU', hzW⟩
      have hz' : z ∈ ⋃ j, (layoutPicture o D par step l M).circle j := mem_iUnion.2 ⟨j, hz⟩
      rw [h.iUnion_circle M] at hz'
      rcases hz' with ⟨⟨t, rfl⟩, -⟩ | hz'
      · exact (hzero _ hzU).2 (hnear t hzU')
      · obtain ⟨c, b, ⟨hb, hb1⟩, rfl⟩ := mem_iUnion.1 hz'
        have hbW : (layoutWindows o D par l).win c b ∈ ⋃ c, (layoutWindows o D par l).win c ''
            {q : E2 | |q 0| ≤ 3 / 4 ∧ |q 1| ≤ 3 / 4} := by
          refine mem_iUnion.2 ⟨c, b, ⟨?_, hb1⟩, rfl⟩
          have hb0 : |b 0| = M.ρ (b 1) := hb
          rw [hb0]
          exact M.ρ_le (b 1) hb1
        exact absurd hbW hzW
    · rintro ⟨hz, hzU, hzU', hzW⟩
      refine ⟨?_, hzU, hzU', hzW⟩
      obtain ⟨t, ht, rfl⟩ := (hzero z hzU).1 hz
      have ht' := abs_lt.1 ht
      exact hsub ⟨t, ⟨by linarith, by linarith⟩, rfl⟩

end Knot.SeifertAlgorithm
