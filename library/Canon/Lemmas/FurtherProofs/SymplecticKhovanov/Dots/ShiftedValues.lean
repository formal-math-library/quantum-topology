/-
Values of a condition on discs that move with a function.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.RegularValues

/-!
# Values that move

The value of a condition on the centres of discs may depend on the centre: it moves from `c` to `c'`
as a function `β` goes from zero to one.  For almost every `c` and almost every `c'` all discs that
satisfy the condition are cut out transversally.

## Main definitions

* `SeidelSmith.PointCondition.shift`: the function of a condition minus a multiple of `β`.

## Main results

* `SeidelSmith.PointCondition.ae_ae_isRegularValue_shift`: almost all pairs of values are regular.
* `SeidelSmith.PointCondition.dot_eq_of_sub_const`: functions that differ by a constant.
-/

open Filter HeegaardFloer MeasureTheory Set
open FloerAnalysis (stripForm)
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The derivative of a function that is nowhere negative is zero where the function is. -/
theorem mfderiv_eq_zero_of_nonneg {β : X → ℝ} (h0 : ∀ x, 0 ≤ β x) {x : X} (hx : β x = 0) :
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) β x = 0 := by
  by_cases h : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) β x
  · rw [h.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
    refine IsLocalMin.fderiv_eq_zero (.of_forall fun z => ?_)
    have h1 : β ((extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm (extChartAt 𝓘(ℝ, Fin d → ℂ) x x)) = 0 := by
      rw [extChartAt_to_inv, hx]
    exact h1.trans_le (h0 ((extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm z))
  · exact mfderiv_zero_of_not_mdifferentiableAt h

namespace PointCondition

variable (h : PointCondition d X) {β : X → ℝ} (hβ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ β)

/-- The condition on the function minus `t` times the function `β`. -/
def shift (t : ℂ) : PointCondition d X where
  source := h.source
  toFun x := h.toFun x - β x * t
  isOpen_source := h.isOpen_source
  contMDiffOn := h.contMDiffOn.sub
    (((Complex.ofRealCLM.contDiff.mul contDiff_const).contMDiff.comp hβ).contMDiffOn)

/-- If the function has a closed graph, the moving value is taken on a closed subset. -/
theorem isClosed_fibre_shift (hh : IsClosed {p : X × ℂ | p.1 ∈ h.fibre p.2}) (t c : ℂ) :
    IsClosed ((h.shift hβ t).fibre c) := by
  have h1 : (h.shift hβ t).fibre c = (fun x => (x, c + β x * t)) ⁻¹' {p | p.1 ∈ h.fibre p.2} :=
    ext fun x => and_congr_right fun _ => sub_eq_iff_eq_add
  have := hβ.continuous
  exact h1 ▸ hh.preimage (by fun_prop)

/-- The derivative of the function. -/
theorem hasMFDerivAt {x : X} (hx : x ∈ h.source) :
    HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) h.toFun x (h.form x) :=
  ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hx)).mdifferentiableAt
    (by simp)).hasMFDerivAt

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {h} {h' : PointCondition d X} {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {deg : X → ℤ} {x y : X}
  {u : C(Metric.closedBall (0 : ℂ) 1, X)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A condition whose function has a proportional derivative is cut out transversally, too. -/
theorem IsRegularAt.of_form (hu : h.IsRegularAt p Tα Tβ J x y u) {t : ℂ} (ht : t ≠ 0)
    (hf : ∀ v, h'.form (stripForm u centre) v = t * h.form (stripForm u centre) v) :
    h'.IsRegularAt p Tα Tβ J x y u := by
  rintro Φ Ψ V W ρ R hΦ ξ hξ ⟨f, z⟩
  obtain ⟨v, hv⟩ := hu Φ Ψ V W ρ R hΦ ξ hξ (f, t⁻¹ * z)
  refine ⟨v, Prod.ext (congrArg (fun w => w.1) hv) ?_⟩
  exact (hf _).trans ((congrArg (fun w => t * w.2) hv).trans (mul_inv_cancel_left₀ ht z))

variable (h)

/-- **Almost all pairs of values are regular** for a condition whose value moves from the first one
to the second one. -/
theorem ae_ae_isRegularValue_shift [T2Space X] [SecondCountableTopology X] (hp : 2 < p)
    (hp' : p ≠ ⊤) (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hfin : (Tα ∩ Tβ).Finite) (hreg : HasRegularDiscs p Tα Tβ J deg) (h0 : ∀ x, 0 ≤ β x) :
    ∀ᵐ c : ℂ, ∀ᵐ c' : ℂ, (h.shift hβ (c' - c)).IsRegularValue p Tα Tβ J c := by
  have hβ' : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => (β x : ℂ) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp hβ
  filter_upwards [h.ae_isRegularValue hp hp' hT hJ hfin hreg] with c hc
  let g : PointCondition d X :=
    { source := h.source ∩ {x | (β x : ℂ) ≠ 0}
      toFun := fun x => (h.toFun x - (1 - β x) * c) / β x
      isOpen_source := h.isOpen_source.inter (isOpen_ne.preimage hβ'.continuous)
      contMDiffOn := by
        have h1 : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => (q.1 - (1 - q.2) * c) / q.2) {q | q.2 ≠ 0} := by
          simp only [div_eq_mul_inv]
          exact (by fun_prop : ContDiff ℝ ∞ fun q : ℂ × ℂ => q.1 - (1 - q.2) * c).contDiffOn.mul
            (contDiff_snd.contDiffOn.inv fun q hq => hq)
        exact h1.contMDiffOn.comp ((h.contMDiffOn.mono inter_subset_left).prodMk_space
          hβ'.contMDiffOn) fun x hx => hx.2 }
  filter_upwards [g.ae_isRegularValue hp hp' hT hJ hfin hreg] with c' hc' x y u hu hcu
  set q := stripForm u centre
  let B : (Fin d → ℂ) →L[ℝ] ℂ := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (fun x => (β x : ℂ)) q
  have h1 := (h.shift hβ (c' - c)).hasMFDerivAt hcu.1
  have hb : HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (fun x => (β x : ℂ)) q B :=
    (hβ'.mdifferentiableAt (by simp)).hasMFDerivAt
  have hcq : h.toFun q - β q * (c' - c) = c := hcu.2
  by_cases hq0 : β q = 0
  · have hcq' : h.toFun q = c := by simpa [hq0] using hcq
    refine (hc x y u hu ⟨hcu.1, hcq'⟩).of_form one_ne_zero fun v => ?_
    have hb0 : B = 0 := by
      have h2 := (hβ.mdifferentiableAt (x := q) (by simp)).hasMFDerivAt
      rw [mfderiv_eq_zero_of_nonneg h0 hq0] at h2
      exact (hasMFDerivAt_unique hb ((Complex.ofRealCLM.hasFDerivAt.hasMFDerivAt).comp q h2)).trans
        (ContinuousLinearMap.comp_zero _)
    have h2 : (h.shift hβ (c' - c)).form q v = h.form q v - (β q * 0 + B v * (c' - c)) :=
      DFunLike.congr_fun (hasMFDerivAt_unique h1 ((h.hasMFDerivAt hcu.1).sub
        (hb.mul' (hasMFDerivAt_const (c' - c) q)))) v
    rw [h2, hb0, zero_apply]
    ring
  · have hq1 : (β q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq0
    have hgq : g.toFun q = c' := by
      show (h.toFun q - (1 - β q) * c) / β q = c'
      rw [div_eq_iff hq1]
      linear_combination hcq
    refine (hc' x y u hu ⟨⟨hcu.1, hq1⟩, hgq⟩).of_form hq1 fun v => ?_
    have h3 := (hb.mul' ((g.hasMFDerivAt ⟨hcu.1, hq1⟩).sub (hasMFDerivAt_const c' q))).add
      (hasMFDerivAt_const c q)
    have h4 : (h.shift hβ (c' - c)).form q v =
        β q * (g.form q v - 0) + B v * (g.toFun q - c') + 0 :=
      DFunLike.congr_fun (hasMFDerivAt_unique h1 (h3.congr_of_eventuallyEq (by
        filter_upwards [(isOpen_ne.preimage hβ'.continuous).mem_nhds hq1] with x hx
        show h.toFun x - β x * (c' - c) = β x * ((h.toFun x - (1 - β x) * c) / β x - c') + c
        field_simp [show (β x : ℂ) ≠ 0 from hx]
        ring))) v
    rw [h4, hgq]
    ring

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} (o : CoherentOrientation 𝒥 Tα Tβ) {h}

/-- **Functions that differ by a constant** have the same dots for values that differ by it. -/
theorem dot_eq_of_sub_const {a : ℂ} (hs : h'.source = h.source)
    (hf : ∀ x, h'.toFun x = h.toFun x - a) (R : Type*) [CommRing R] (c : ℂ) :
    h'.dot R o J c = h.dot R o J (c + a) := by
  have hfib : h'.fibre c = h.fibre (c + a) := by
    ext x
    simp only [fibre, hs, hf, sub_eq_iff_eq_add]
  have hform : ∀ x ∈ h.source, ∀ v, h'.form x v = h.form x v := fun x hx v => by
    have h1 := (h.hasMFDerivAt hx).sub (hasMFDerivAt_const a x)
    have h2 : h'.toFun = h.toFun - fun _ => a := funext hf
    have h3 : h'.form x v = h.form x v - 0 :=
      DFunLike.congr_fun (hasMFDerivAt_unique (h'.hasMFDerivAt (hs ▸ hx)) (h2 ▸ h1)) v
    rw [h3, sub_zero]
  have hsign : ∀ {x y : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y) u,
      stripForm u centre ∈ h.source → h'.dotSign o J φ u = h.dotSign o J φ u := fun φ u hu => by
    have h1 : h'.HasDotSign o J φ u = h.HasDotSign o J φ u := funext fun ε => propext <|
      and_congr_right fun _ => exists_congr fun r => and_congr_right fun _ =>
        and_congr_right fun hr => by
          have h2 : h'.form (r.map centre) = h.form (r.map centre) :=
            ContinuousLinearMap.ext (hform _ (hr _ centre_mem_strip ▸ hu))
          rw [border, border, h2]
    rw [dotSign, dotSign, h1]
  have hcount : ∀ x y : ↥(Tα ∩ Tβ), h'.dotCount o J c x y = h.dotCount o J (c + a) x y :=
    fun x y => finsum_congr fun φ => by
      have h1 : h'.members J c φ = h.members J (c + a) φ := by simp only [members, hfib]
      rw [h1]
      exact finsum_mem_congr rfl fun u hu => hsign φ u hu.2.1
  simp only [dot, hcount]

end PointCondition

end SeidelSmith
