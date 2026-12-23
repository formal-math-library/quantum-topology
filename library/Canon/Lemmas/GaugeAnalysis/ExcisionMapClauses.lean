/-
The clauses of the map of a cobordism, one at a time.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic
import Canon.Lemmas.TopologicalTheories.Excision.EndFlow
import Canon.Lemmas.TopologicalTheories.Excision.LineModel

/-!
# The clauses of a cobordism, one at a time

The far part of the second end is closed like that of the first.  An instanton tends to its start as
well as to its finish, the linearisation differentiates the term at the connection, and the
perturbation reads the form at which it is taken.  Placed framings and the time of the ends die at
the compact part, and an index is that of a linear operator.

## Main results

* `GaugeAnalysis.Excision.not_isEndPair_rightPunctured`.
* `GaugeAnalysis.Excision.not_solves_step_fromOne`, `linearised_operator_square`, `perturb_leftEnd`.
* `GaugeAnalysis.Excision.placed_boundary`, `tendsto_endTime_boundary`, `not_framed_cube`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel InstantonWeb.FlatCylinder FarTopology.Excision
open SingularInstanton (Border IsLinearOn)

namespace GaugeAnalysis.Excision

/-! ### The ends -/

/-- The two tails of the line as the first half cylinder. -/
def tailsLine (q : ℝ × Bool) : ℝ := if q.2 then q.1 else -q.1

/-- **A second end that runs into a point of the manifold is no end**, though the first is closed
far out, the two are disjoint and what they leave out is compact. -/
theorem not_isEndPair_rightPunctured :
    let right := fun q : ℝ × Unit => Real.exp (1 - q.1)
    (∀ c < (-1 : ℝ), IsClosed (tailsLine '' (Iic c ×ˢ univ))) ∧
      Disjoint (tailsLine '' (Iio (-1) ×ˢ univ)) (right '' (Ioi 1 ×ˢ univ)) ∧
      IsCompact (tailsLine '' (Iio (-2) ×ˢ univ) ∪ right '' (Ioi 2 ×ˢ univ))ᶜ ∧
      ¬ CobordismData.IsEndPair tailsLine right := by
  intro right
  have hl : ∀ T : Set ℝ, tailsLine '' (T ×ˢ univ) = T ∪ {r | -r ∈ T} := fun T => Set.ext fun r => by
    constructor
    · rintro ⟨⟨t, b⟩, ⟨ht, -⟩, rfl⟩
      cases b
      · exact .inr (by simpa [tailsLine] using ht)
      · exact .inl (by simpa [tailsLine] using ht)
    · rintro (h | h)
      · exact ⟨(r, true), ⟨h, trivial⟩, rfl⟩
      · exact ⟨(-r, false), ⟨h, trivial⟩, neg_neg r⟩
  have hr : ∀ a : ℝ, right '' (Ioi a ×ˢ univ) = Ioo 0 (Real.exp (1 - a)) := fun a =>
    Set.ext fun r => by
      constructor
      · rintro ⟨q, ⟨hq, -⟩, rfl⟩
        exact ⟨Real.exp_pos _, Real.exp_lt_exp.2 (by linarith [show a < q.1 from hq])⟩
      · rintro ⟨h0, h1⟩
        refine ⟨(1 - Real.log r, ()), ⟨?_, trivial⟩, ?_⟩
        · show a < 1 - Real.log r
          linarith [(Real.log_lt_iff_lt_exp h0).2 h1]
        · show Real.exp (1 - (1 - Real.log r)) = r
          rw [sub_sub_cancel, Real.exp_log h0]
  have h1 : ∀ {a : ℝ}, 1 ≤ a → Real.exp (1 - a) ≤ 1 := fun ha =>
    Real.exp_le_one_iff.2 (by linarith)
  refine ⟨fun c _ => ?_, ?_, ?_, ?_⟩
  · rw [hl]
    exact isClosed_Iic.union (isClosed_Iic.preimage continuous_neg)
  · rw [hl, hr]
    refine disjoint_left.2 ?_
    rintro r (h | h) ⟨h0, h2⟩
    · linarith [show r < -1 from h]
    · linarith [show -r < -1 from h, h1 le_rfl]
  · rw [hl, hr]
    refine (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).of_isClosed_subset ?_ ?_
    · exact ((isOpen_Iio.union (isOpen_Iio.preimage continuous_neg)).union
        isOpen_Ioo).isClosed_compl
    · intro r hr'
      simp only [mem_compl_iff, mem_union, mem_Iio, mem_ofPred_eq, not_or, not_lt] at hr'
      exact ⟨hr'.1.1, by linarith [hr'.1.2]⟩
  · rintro ⟨-, -, -, h⟩
    have h0 : (0 : ℝ) ∈ right '' (Ici 2 ×ˢ univ) := by
      refine (h 2 (by norm_num)).mem_of_tendsto (f := fun t : ℝ => Real.exp (1 - t)) (b := atTop)
        (Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ 1 tendsto_neg_atTop_atBot)) ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
      exact ⟨(t, ()), ⟨ht, trivial⟩, rfl⟩
    obtain ⟨q, -, e⟩ := h0
    exact (Real.exp_pos _).ne' e

/-! ### The equation and its linearisation -/

/-- **An instanton tends to its start**: the step does not solve the equation from `J dx` to
`J dx`, though it tends to `J dx` at the second end and satisfies it. -/
theorem not_solves_step_fromOne :
    LineModel.lateEnd.IsAsymptotic LineModel.stepConnection (spaceMarked 1) (Ici 2) ∧
      ¬ CobordismData.IsInstanton.Solves LineModel.earlyEnd LineModel.lateEnd (spaceMarked 1)
        (spaceMarked 1) LineModel.stepConnection
        (fun i z μ ν => -selfDual LineModel.lineMetric (curvature LineModel.stepForm) i z μ ν) := by
  refine ⟨LineModel.isAsymptotic_step.2, ?_⟩
  rintro ⟨⟨-, -, -, δ, hδ, h⟩, -, -⟩
  obtain ⟨c, hc⟩ := h () {0} isCompact_singleton (subset_univ _) 0
  have key : ∀ t ≥ (2 : ℝ), ‖generator‖ ≤ c * Real.exp (-δ * t) := fun t ht => by
    have h1 := (hc (-t) (show -t ≤ -2 by linarith) 0 rfl).2 0
    rw [norm_iteratedFDeriv_zero, abs_neg, abs_of_pos (show 0 < t by linarith)] at h1
    have e : LineModel.stepForm (1 : Fin 3) (timeCons (-t) 0) 1 - (spaceMarked 1).form () 0 0 =
        -generator := by
      simp [LineModel.stepForm, spaceMarked, LineModel.lineAtlas, timeCons,
        show 1 < t by linarith, Real.smoothTransition.zero_of_nonpos (show -t ≤ 0 by linarith),
        zero_smul_end]
    exact (le_of_eq ((congrArg norm e).trans (norm_neg _)).symm).trans h1
  have hlim : Tendsto (fun t : ℝ => c * Real.exp (-δ * t)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul c)
  exact absurd (ge_of_tendsto hlim (eventually_atTop.2 ⟨2, key⟩))
    (norm_pos_iff.2 LineModel.generator_ne_zero).not_ge

/-- **The term is differentiated at the connection**: at `J dx₂` the linearisation of the square
of the component `2`, put into the plane `01`, is along `J dx₂` twice `J²`. -/
theorem linearised_operator_square (z : Coord 4) :
    (CobordismData.linearised.operator LineModel.lineMetric
        (fun _ _ μ => if μ = 2 then generator else 0)
        (fun B i y μ ν => if μ = 0 ∧ ν = 1 then B i y 2 * B i y 2 else 0)
        (fun _ _ μ => if μ = 2 then generator else 0)).2 (0 : Fin 3) z 0 1 =
      (2 : ℝ) • (generator * generator) := by
  let u : FrameOneForm LineModel.lineAtlas := fun _ _ μ => if μ = 2 then generator else 0
  let i : LineModel.lineAtlas.Index := (0 : Fin 3)
  have hc : ∀ a b, covCurl u u i z a b = 0 := fun a b => by
    by_cases ha : a = (2 : Fin 4) <;> by_cases hb : b = (2 : Fin 4) <;>
      simp [covCurl, pderiv, u, ha, hb]
  have hs : selfDual LineModel.lineMetric (covCurl u u) i z 0 1 = 0 :=
    (FarTopology.Excision.FlatChart.selfDual_flat (i := i) (z := z) rfl _
      fun a b => by rw [hc, hc, neg_zero]).1.trans (by simp [hc, smul_zero_end])
  have hf : ∀ s : ℝ, (u + s • u) i z 2 = (1 + s) • generator := fun s => by
    show (if (2 : Fin 4) = 2 then generator else 0) +
      s • (if (2 : Fin 4) = 2 then generator else 0) = _
    rw [if_pos rfl]
    module
  have hd : deriv (fun s : ℝ => (u + s • u) i z 2 * (u + s • u) i z 2) 0 =
      (2 : ℝ) • (generator * generator) := by
    simp only [hf]
    have h1 : HasDerivAt (fun s : ℝ => (1 + s) • generator) generator 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const generator)
    have h2 := (h1.mul h1).deriv
    simp only [Pi.mul_def] at h2
    rw [h2, add_zero, one_smul ℝ generator]
    exact (two_smul ℝ (generator * generator)).symm
  have hz : z ∈ LineModel.lineAtlas.domain i := trivial
  show (CobordismData.linearised.operator LineModel.lineMetric u
    (fun B i y μ ν => if μ = 0 ∧ ν = 1 then B i y 2 * B i y 2 else 0) u).2 i z 0 1 = _
  simp only [CobordismData.linearised.operator, if_pos hz, and_self, if_true]
  rw [hs, hd, zero_add]

section Perturb

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  (X : CobordismData a b left right S₄ w₄ φ₄)
  (α : MarkedConnection a.atlas univ L.curve) (β : MarkedConnection b.atlas univ L'.curve)
  (c : MarkedConnection X.atlas univ w₄)

/-- **The perturbation reads the form at which it is taken**: on the first end it is half the term
of that end at the slices of that form, also off the connection. -/
theorem perturb_leftEnd (hα : X.leftEnd.IsAsymptotic c α (Iic (-2)))
    (hβ : X.rightEnd.IsAsymptotic c β (Ici 2)) {B : FrameOneForm X.atlas}
    (hp : EndFlow.HasEndsPerturbation X α β c B) {i : a.atlas.Index} {t : ℝ} (ht : t < -1)
    {x : Coord 3} (hx : x ∈ a.atlas.domain i) (μ : Fin 3) :
    X.perturb α β c B (X.leftEnd.index i) (timeCons t x) 0 μ.succ =
      (2 : ℝ)⁻¹ • X.leftTerm.term a.metric a.perturbation α.spin (-t - 2) (X.leftEnd.slice B t)
        i x μ :=
  EndFlow.perturb_leftEnd X α β c hα hβ hp ht hx μ

end Perturb

/-! ### The compact part -/

set_option synthInstance.maxHeartbeats 100000 in
/-- **Placed paths are zero up to a length one inside the end**: those moved to the ends, and those
read back from the times there. -/
theorem placed_boundary {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M} {A₃ : BifoldAtlas 3 (𝓡 3) M S}
    (T : ℝ) (v : PairPaths A₃) {t : ℝ} :
    (-2 ≤ t → CobordismData.placeEarly.moved T v t = 0 ∧
        CobordismData.placeEarly.back T v (t + T) = 0) ∧
      (t ≤ 2 → CobordismData.placeLate.moved T v t = 0 ∧
        CobordismData.placeLate.back T v (t - T) = 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e : Real.smoothTransition (-t - 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    refine ⟨?_, ?_⟩ <;>
      refine Prod.ext (funext fun i => funext fun x => ?_)
        (funext fun i => funext fun x => funext fun μ => ?_) <;>
      simp [CobordismData.placeEarly.moved, CobordismData.placeEarly.back, translate, e,
        zero_smul_end]
  · have e : Real.smoothTransition (t - 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    refine ⟨?_, ?_⟩ <;>
      refine Prod.ext (funext fun i => funext fun x => ?_)
        (funext fun i => funext fun x => funext fun μ => ?_) <;>
      simp [CobordismData.placeLate.moved, CobordismData.placeLate.back, translate, e,
        zero_smul_end]

/-- **The time of an end tends to zero at its boundary.** -/
theorem tendsto_endTime_boundary :
    Tendsto (fun t : ℝ => endTime (id : ℝ × Unit → ℝ × Unit) (Iio (-1)) (t, ()))
      (𝓝[<] (-1 : ℝ)) (𝓝 0) := by
  have hc : Continuous fun t : ℝ => t * Real.smoothTransition (|t| - 1) :=
    continuous_id.mul (Real.smoothTransition.continuous.comp (by fun_prop))
  have h := (hc.tendsto (-1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio (-1)))
  simp only [abs_neg, abs_one, sub_self, Real.smoothTransition.zero, mul_zero] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun t (ht : t < -1) => ?_)
  have hm : ((t, ()) : ℝ × Unit) ∈ id '' (Iio (-1 : ℝ) ×ˢ (univ : Set Unit)) :=
    ⟨(t, ()), ⟨ht, trivial⟩, rfl⟩
  beta_reduce
  rw [endTime, dif_pos hm, show hm.choose = (t, ()) from hm.choose_spec.2]

/-- **An index is that of a linear operator**: the cube is a bijection of the line, and has no
index zero. -/
theorem not_framed_cube :
    Function.Bijective (fun x : ℝ => x ^ 3) ∧
      ¬ CobordismData.HasIndex.Framed (fun x : ℝ => x ^ 3) univ univ ∅ 0 := by
  refine ⟨⟨(Odd.strictMono_pow (by decide)).injective, fun y => ?_⟩, ?_⟩
  · obtain ⟨x, hx⟩ := (((continuous_id (X := ℝ)).pow 3).surjective
      (tendsto_pow_atTop three_ne_zero)
      ((tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop three_ne_zero).comp
        tendsto_neg_atBot_atTop)).congr fun x => by simp [Odd.neg_pow (show Odd 3 by decide)])) y
    exact ⟨x, hx⟩
  rintro ⟨h, -⟩
  have h2 := h
  obtain ⟨⟨U0, hU, hD⟩, -⟩ := h2
  have h1 : (1 : ℝ) ∈ U0 := by
    rw [← SetLike.mem_coe, hU]
    trivial
  have := hD.1 ⟨1, h1⟩ ⟨1, h1⟩
  norm_num at this

end GaugeAnalysis.Excision

end
