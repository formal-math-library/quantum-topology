/-
Generic structures have no singular discs.
-/
import Canon.Lemmas.InstantonFloer.PerturbationBanach
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SeenDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.LocalStep
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VariedLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NeckLimits
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.RegularParameters
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Singular discs

A disc is singular when its linearised equation is not onto, though it is onto together with the
variations of the almost complex structure.  In a family of structures whose discs have common
settings of compactness, generic structures have no such discs.

## Main definitions

* `KnotContact.IsSingularDisc`: singular discs, in spaces with a small weight.

## Main results

* `KnotContact.IsVariedFamily.exists_isGδ_not_isSingularDisc`: generic structures have none.
-/

open Asymptotics Bornology Filter MeasureTheory Set Topology UpperHalfPlane

noncomputable section

namespace KnotContact

open Compactness (Cylinders IsEndDisc IsSetting Target TendstoTarget)
open Gluing (MarkedDisc HasRate endWeight tendstoLocallyUniformlyOn_iff_tendsto)
open ScaledHalfPlane (area operator scale sections)

variable {ι : Type*}

/-- A disc with the ends `c` and `e` for the structure with the coefficients `t`.  Its linearised
equation, in the spaces with the weight `δ`, is not onto, but it is onto together with the
variations of the structure, which decay along the disc.  Curves for the targets in `𝒯` tend to
their ends with the rate `2 δ`. -/
structure IsSingularDisc (J W : Phase → Phase →L[ℝ] Phase) (μ : ℕ → Phase → Phase →L[ℝ] Phase)
    (f : Phase → ℝ) (L : Set Phase) (N : Phase → Phase) (R δ : ℝ) (V : Cylinders ι) (𝒯 : Set Target)
    {k : ℕ} (c : ι) (e : Fin k → ι) (t : Parameters) (E : MarkedDisc k 0) : Prop where
  target_eq : E.target = ⟨vary J (W + combine μ t), f⟩
  mem : E.target ∈ 𝒯
  isSpread : E.IsSpread
  strictMono : StrictMono E.point
  isEndDisc : IsEndDisc E.target L R V E.point c e E.map
  hasRate : HasRate 𝒯 L R V (2 * δ)
  exists_memLp : ∃ g : ℂ → ℝ, MemLp g 4 (area E.marks (endWeight E.marks δ δ)) ∧
    ∀ i, ∀ z ∈ upperHalf \ E.marks, scale E.marks z *
      ‖(complexFrame E.target.acs (E.map z)).inverse (μ i (E.map z)
        (fderivWithin ℝ E.map upperHalf z 1 -
          J (E.map z) (fderivWithin ℝ E.map upperHalf z Complex.I)))‖ ≤ g z
  exists_eq : let P := E.closedPiece.operator N (endWeight E.marks δ δ)
    ∀ g : Lp Vec 4 (area E.marks (endWeight E.marks δ δ)),
      ∃ (ξ : sections P.marks P.weight P.boundary) (s : Parameters), g =ᵐ[area P.marks P.weight]
        fun z => operator P.marks P.weight P.boundary P.term ξ z + scale E.marks z •
          variationVector E.target.acs J (W + combine μ t) (combine μ s) E.map z
  isFredholm : let P := E.closedPiece.operator N (endWeight E.marks δ δ)
    (operator P.marks P.weight P.boundary P.term).IsFredholm
  not_isOnto : ¬ (E.closedPiece.operator N (endWeight E.marks δ δ)).IsOnto

/-- Curves that tend to cylinders with one rate do so with all smaller ones. -/
theorem Gluing.HasRate.of_le {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {δ δ' : ℝ}
    (h : HasRate 𝒯 L R V δ) (hδ : δ' ≤ δ) : HasRate 𝒯 L R V δ' := by
  refine fun T hT i u r s hr hs => ⟨fun a hu ha => ?_, fun hu ha => ?_⟩
  · refine ((h T hT i u r s hr hs).1 a hu ha).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (a : ℂ) one_pos)]
      with z hz hz'
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 (sub_ne_zero.2 hz.2))
      (mem_ball_iff_norm.1 hz').le hδ
  · refine ((h T hT i u r s hr hs).2 hu ha).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [mem_inf_of_left (tendsto_norm_cobounded_atTop.eventually_ge_atTop 1)] with z hz
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hz (neg_le_neg hδ)

variable {J W : Phase → Phase →L[ℝ] Phase} {μ : ℕ → Phase → Phase →L[ℝ] Phase} {f : Phase → ℝ}
  {L : Set Phase} {N : Phase → Phase} {R : ℝ} {V : Cylinders ι} {P : Set Parameters}
  {𝒯 : Parameters → Set Target}

/-- **Generic structures have no singular discs**, if convergent sequences of structures have common
settings of compactness. -/
theorem IsVariedFamily.exists_isGδ_not_isSingularDisc [Countable ι] (h : IsVariedFamily J W μ)
    (hN : IsRetraction L N) (hP : ∀ t ∈ P, ‖t‖ < 1)
    (h𝒯 : ∀ t₀ ∈ P, ∀ t : ℕ → Parameters, (∀ n, t n ∈ P) → Tendsto t atTop (𝓝 t₀) →
      IsSetting (𝒯 t₀ ∪ ⋃ n, 𝒯 (t n)) L R V) :
    ∃ G : Set Parameters, IsGδ G ∧ Dense G ∧ ∀ t ∈ P, t ∈ G →
      ∀ (m k : ℕ) (c : ι) (e : Fin k → ι) (E : MarkedDisc k 0),
        ¬ IsSingularDisc J W μ f L N R (1 / (m + 1)) V (𝒯 t) c e t E := by
  have : SecondCountableTopology Parameters :=
    have := InstantonFloer.Closed.separableSpace_lp_one
    UniformSpace.secondCountable_of_separable _
  let C (i : Σ k, ℕ × ι × (Fin k → ι)) : Set (Parameters × HalfMap) :=
    {x | x.1 ∈ P ∧ ∃ E : MarkedDisc i.1 0, (∀ z : ℍ, x.2 z = E.map z) ∧
      IsSingularDisc J W μ f L N R (1 / (i.2.1 + 1)) V (𝒯 x.1) i.2.2.1 i.2.2.2 x.1 E}
  have hC i : ∃ G : Set Parameters, IsGδ G ∧ Dense G ∧ ∀ x ∈ C i, x.1 ∉ G := by
    refine FurtherProofs.PropertyP.exists_isGδ_of_nhds fun x ⟨hxP, E, hx, hE⟩ => ?_
    have hm : (0 : ℝ) < 1 / (i.2.1 + 1) := Nat.one_div_pos_of_nat
    obtain ⟨S, hS, hS0, hSE⟩ := h.exists_eventually_isOnto
      (h𝒯 x.1 hxP (fun _ => x.1) (fun _ => hxP) tendsto_const_nhds) hN hm
      (lt_two_mul_self hm) (.inl hE.mem) hE.isSpread hE.strictMono hE.isEndDisc
      (hP _ hxP) (fun y _ => by rw [hE.target_eq]) hE.isFredholm hE.exists_memLp hE.exists_eq
    refine ⟨{y | y ∈ C i → y.1 ∈ S}, ?_, S, hS, hS0, image_subset_iff.2 fun y hy => hy.1 hy.2⟩
    by_contra hn
    obtain ⟨y, hy, hyC⟩ := exists_seq_forall_of_frequently (p := fun y => y ∈ C i ∧ y.1 ∉ S)
      ((not_eventually.1 hn).mono fun y hy => Classical.not_imp.1 hy)
    choose hyP E' hyE hE' using fun n => (hyC n).1
    have ht : Tendsto (fun n => (y n).1) atTop (𝓝 x.1) := (continuous_fst.tendsto x).comp hy
    have hlim : TendstoTarget (fun n => (E' n).target) E.target := by
      simp only [(hE' _).target_eq, hE.target_eq]
      exact ⟨tendstoSmoothlyOn_of_tendstoNear fun z hz => h.tendstoNear_vary ht (hP _ hxP) hz,
        Compactness.tendstoSmoothlyOn_const _ _ _⟩
    obtain ⟨n, hn⟩ := (hSE _ (h𝒯 x.1 hxP _ hyP ht) (fun T hT => hT.elim (hE.hasRate T) fun hT => by
        obtain ⟨n, hT⟩ := mem_iUnion.1 hT
        exact (hE' n).hasRate T hT) (.inl hE.mem) _ E' ht hlim
      ((tendstoLocallyUniformlyOn_iff_tendsto (fun n z => (hyE n z).symm) hx).2
        ((continuous_snd.tendsto x).comp hy)) fun n => ⟨hP _ (hyP n),
          .inr (mem_iUnion.2 ⟨n, (hE' n).mem⟩), fun y _ => by rw [(hE' n).target_eq],
          (hE' n).isSpread, (hE' n).strictMono, (hE' n).isEndDisc, (hE' n).isFredholm⟩).exists
    exact (hE' n).not_isOnto (hn (hyC n).2)
  choose G hG hGd hGC using hC
  refine ⟨⋂ i, G i, .iInter hG, dense_iInter_of_Gδ hG hGd, fun t htP ht m k c e E hE => ?_⟩
  have hc : Continuous fun z : ℍ => E.map z :=
    hE.isEndDisc.continuousOn.1.comp_continuous continuous_coe fun z =>
      ⟨z.im_pos.le, fun i hi => by
        have := congrArg Complex.im hi
        exact z.im_pos.ne' (by simpa using this)⟩
  exact hGC ⟨k, m, c, e⟩ (t, ⟨_, hc⟩) ⟨htP, E, fun z => rfl, hE⟩ (mem_iInter.1 ht _)

end KnotContact

end
