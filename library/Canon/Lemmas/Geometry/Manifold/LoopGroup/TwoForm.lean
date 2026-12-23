/-
The two-form on connections of class `H^(s-1)`, `s > 1/2`.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.Slice
import Canon.Lemmas.Geometry.Manifold.LoopGroup.SplitForm
import Canon.Lemmas.Geometry.Manifold.LoopGroup.TransportPath
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The two-form on Sobolev connections

For `s > 1/2` the two-form on connections with values in the Lie algebra of a compact group of
unitary elements is the only continuous form that is the form of the transport on connections and
directions of class `H^s`.  It is smooth, alternating, and given by the splitting formula in every
splitting.

## Main definitions

* `LoopGauge.transportPath`: the transport on `[0, 1]`.
* `LoopGauge.connForm`: the two-form.

## Main results

* `LoopGauge.connForm_eq_formAt`: independence of the splitting.
* `LoopGauge.contDiff_connForm`, `LoopGauge.connForm_swap`: a smooth two-form.
* `LoopGauge.connForm_incl`: connections and directions of class `H^s`.
* `LoopGauge.connForm_eq_of_forall_incl`: uniqueness.
-/

open Filter Function Topology Set SobolevCircle QuasiHamiltonian
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {s : ℝ} {𝔤 : Submodule ℝ A}

/-- The transport on `[0, 1]` as a path. -/
def transportPath (hs : 1 / 2 < s) (a : Vec 𝔤 (s - 1)) : C(Icc (0 : ℝ) 1, A) :=
  ⟨fun t => transport 1 hs (Vec.map 𝔤.subtypeL a) t,
    (continuous_transport hs _).comp continuous_subtype_val⟩

/-- The values of the path. -/
@[simp] theorem transportPath_apply (hs : 1 / 2 < s) (a : Vec 𝔤 (s - 1)) (t : Icc (0 : ℝ) 1) :
    transportPath hs a t = transport 1 hs (Vec.map 𝔤.subtypeL a) t := rfl

open scoped Classical in
/-- **The two-form on connections**; it is zero at connections without a splitting, of which there
are none. -/
def connForm (B : A →L[ℝ] A →L[ℝ] ℝ) (hs : 1 / 2 < s) (a : Vec 𝔤 (s - 1)) :
    Vec 𝔤 (s - 1) →L[ℝ] Vec 𝔤 (s - 1) →L[ℝ] ℝ :=
  if h : ∃ Ψ, (splitMap hs a Ψ).IsInvertible then formAt B hs a h.choose (transportPath hs a)
  else 0

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {ι : G →* A}
  (hι : Continuous ι) (hinj : Injective ι) (hu : ∀ g, ι g ∈ unitary A)
  (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))

include hι hinj hu h𝔤 in
/-- The path depends smoothly on the connection. -/
theorem contDiff_transportPath (hs : 1 / 2 < s) :
    ContDiff ℝ ∞ (transportPath hs : Vec 𝔤 (s - 1) → C(Icc (0 : ℝ) 1, A)) := by
  obtain ⟨F, hF, hFe⟩ := exists_contDiff_transport (T := 1) hι hinj hu h𝔤 hs
  rwa [show transportPath hs = F from funext fun a => ContinuousMap.ext fun t => (hFe a t).symm]

include hι hu h𝔤 in
/-- **Splittings exist** at every connection. -/
theorem exists_isInvertible_splitMap (hs : 1 / 2 < s) (a : Vec 𝔤 (s - 1)) :
    ∃ Ψ, (splitMap hs a Ψ).IsInvertible := by
  obtain ⟨Ψ, -, hΨ⟩ := exists_directions (T := 1) hι hu h𝔤 hs a
  have hbij := bijective_fderiv_gaugeChart (T := 1) hu h𝔤 hs a Ψ hΨ
  rw [show fderiv ℝ (gaugeChart 1 hs a Ψ) 0 = splitMap hs a Ψ from
    ContinuousLinearMap.ext fun p => by rw [fderiv_gaugeChart hs a Ψ p.1 p.2, splitMap_apply]]
    at hbij
  exact ⟨Ψ, ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hbij.1)
    (LinearMap.range_eq_top.2 hbij.2), ContinuousLinearMap.ext fun _ => rfl⟩

omit [Group G] [TopologicalSpace G] [CompactSpace G] in
/-- Splittings are stable. -/
theorem isOpen_setOf_isInvertible_splitMap (hs : 1 / 2 < s) (Ψ : 𝔤 →L[ℝ] Vec 𝔤 s) :
    IsOpen {a : Vec 𝔤 (s - 1) | (splitMap hs a Ψ).IsInvertible} :=
  ContinuousLinearEquiv.isOpen.preimage (contDiff_splitMap hs Ψ).continuous

variable {B : A →L[ℝ] A →L[ℝ] ℝ} (hBs : ∀ c d, B c d = B d c)
  (hBinf : ∀ X ∈ 𝔤, ∀ c d, B (commutatorMap A X c) d + B c (commutatorMap A X d) = 0)
  (hBinv : ∀ g c d, B (ι g * c * star (ι g)) (ι g * d * star (ι g)) = B c d)
include hι hinj hu h𝔤 hBs hBinf hBinv

omit hinj in
/-- The form of a splitting is the form of the transport on `H^s`. -/
theorem formAt_transportPath_incl (hs : 1 / 2 < s) (Ψ : 𝔤 →L[ℝ] Vec 𝔤 s) (b : Vec 𝔤 s)
    (hb : (splitMap hs (Vec.incl (sub_le_self s zero_le_one) b) Ψ).IsInvertible) (α β : Vec 𝔤 s) :
    formAt B hs (Vec.incl (sub_le_self s zero_le_one) b) Ψ
        (transportPath hs (Vec.incl (sub_le_self s zero_le_one) b))
        (Vec.incl (sub_le_self s zero_le_one) α) (Vec.incl (sub_le_self s zero_le_one) β) =
      pathForm B (transportPath hs (Vec.incl (sub_le_self s zero_le_one) b))
        (pathVals hs (Vec.map 𝔤.subtypeL α)) (pathVals hs (Vec.map 𝔤.subtypeL β)) := by
  refine formAt_incl hu h𝔤 hBs hBinf hBinv hs Ψ b
    (h := transport 1 hs (Vec.map 𝔤.subtypeL (Vec.incl (sub_le_self s zero_le_one) b)))
    (fun t => ?_) (fun t => ?_) (fun t => rfl) hb α β
  · obtain ⟨g, hg⟩ := transport_subtype_mem (T := 1) hι hu h𝔤 hs
      (Vec.incl (sub_le_self s zero_le_one) b) t
    exact ⟨g, hg.symm⟩
  · rw [← Vec.incl_map]
    refine (hasDerivAt_transport_incl hs (Vec.map 𝔤.subtypeL b)
      (map_star_subtype hu h𝔤 b) t).congr_deriv ?_
    simp

/-- **The form does not depend on the splitting.** -/
theorem connForm_eq_formAt (hs : 1 / 2 < s) {a : Vec 𝔤 (s - 1)} {Ψ : 𝔤 →L[ℝ] Vec 𝔤 s}
    (ha : (splitMap hs a Ψ).IsInvertible) :
    connForm B hs a = formAt B hs a Ψ (transportPath hs a) := by
  have hex : ∃ Ψ, (splitMap hs a Ψ).IsInvertible := ⟨Ψ, ha⟩
  rw [connForm, dif_pos hex]
  set Φ := hex.choose
  have hΦ : (splitMap hs a Φ).IsInvertible := hex.choose_spec
  have hc : ∀ {Ψ : 𝔤 →L[ℝ] Vec 𝔤 s}, (splitMap hs a Ψ).IsInvertible →
      Tendsto (fun N : ℕ => formAt B hs (Vec.truncate N a) Ψ
        (transportPath hs (Vec.truncate N a : Vec 𝔤 (s - 1)))) atTop
        (𝓝 (formAt B hs a Ψ (transportPath hs a))) := fun {Ψ} h =>
    ((contDiffAt_formAt B hs Ψ (contDiff_transportPath hι hinj hu h𝔤 hs).contDiffAt
      h).continuousAt.tendsto).comp (Vec.tendsto_truncate a)
  have hts : s - 1 ≤ s := sub_le_self s zero_le_one
  have hev : ∀ᶠ N : ℕ in atTop, ∀ α β : Vec 𝔤 s,
      formAt B hs (Vec.truncate N a) Φ (transportPath hs (Vec.truncate N a : Vec 𝔤 (s - 1)))
          (Vec.incl hts α) (Vec.incl hts β) =
        formAt B hs (Vec.truncate N a) Ψ (transportPath hs (Vec.truncate N a : Vec 𝔤 (s - 1)))
          (Vec.incl hts α) (Vec.incl hts β) := by
    filter_upwards [(Vec.tendsto_truncate a).eventually
      (((isOpen_setOf_isInvertible_splitMap hs Φ).inter
        (isOpen_setOf_isInvertible_splitMap hs Ψ)).mem_nhds ⟨hΦ, ha⟩)] with N hN α β
    rw [← Vec.incl_truncate hts] at hN ⊢
    rw [formAt_transportPath_incl hι hu h𝔤 hBs hBinf hBinv hs Φ _ hN.1,
      formAt_transportPath_incl hι hu h𝔤 hBs hBinf hBinv hs Ψ _ hN.2]
  have key : ∀ α β : Vec 𝔤 s, formAt B hs a Φ (transportPath hs a) (Vec.incl hts α)
      (Vec.incl hts β) = formAt B hs a Ψ (transportPath hs a) (Vec.incl hts α) (Vec.incl hts β) :=
    fun α β => tendsto_nhds_unique
      (((continuous_eval_const _).tendsto _).comp (((continuous_eval_const _).tendsto _).comp
        (hc hΦ)))
      ((((continuous_eval_const _).tendsto _).comp (((continuous_eval_const _).tendsto _).comp
        (hc ha))).congr' (hev.mono fun N hN => (hN α β).symm))
  refine DFunLike.coe_injective (Vec.eq_of_forall_incl (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) hts fun α => ?_)
  exact DFunLike.coe_injective (Vec.eq_of_forall_incl (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) hts fun β => key α β)

/-- **The form is smooth.** -/
theorem contDiff_connForm (hs : 1 / 2 < s) :
    ContDiff ℝ ∞ (connForm B hs : Vec 𝔤 (s - 1) → _) := by
  refine contDiff_iff_contDiffAt.2 fun a => ?_
  obtain ⟨Ψ, hΨ⟩ := exists_isInvertible_splitMap hι hu h𝔤 hs a
  refine (contDiffAt_formAt B hs Ψ (contDiff_transportPath hι hinj hu h𝔤 hs).contDiffAt
    hΨ).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_setOf_isInvertible_splitMap hs Ψ).mem_nhds hΨ] with a' ha'
    using connForm_eq_formAt hι hinj hu h𝔤 hBs hBinf hBinv hs ha'

/-- **Connections and directions of class `H^s`.** -/
theorem connForm_incl (hs : 1 / 2 < s) (b α β : Vec 𝔤 s) :
    connForm B hs (Vec.incl (sub_le_self s zero_le_one) b)
        (Vec.incl (sub_le_self s zero_le_one) α) (Vec.incl (sub_le_self s zero_le_one) β) =
      pathForm B (transportPath hs (Vec.incl (sub_le_self s zero_le_one) b))
        (pathVals hs (Vec.map 𝔤.subtypeL α)) (pathVals hs (Vec.map 𝔤.subtypeL β)) := by
  obtain ⟨Ψ, hΨ⟩ := exists_isInvertible_splitMap hι hu h𝔤 hs
    (Vec.incl (sub_le_self s zero_le_one) b)
  rw [connForm_eq_formAt hι hinj hu h𝔤 hBs hBinf hBinv hs hΨ,
    formAt_transportPath_incl hι hu h𝔤 hBs hBinf hBinv hs Ψ b hΨ]

/-- **The splitting formula.** -/
theorem connForm_splitMap (hs : 1 / 2 < s) {a : Vec 𝔤 (s - 1)} {Ψ : 𝔤 →L[ℝ] Vec 𝔤 s}
    (ha : (splitMap hs a Ψ).IsInvertible) {p q : Vec 𝔤 s × 𝔤}
    (hp : Vec.vals hs p.1 (0 : AddCircle (1 : ℝ)) = 0)
    (hq : Vec.vals hs q.1 (0 : AddCircle (1 : ℝ)) = 0) :
    connForm B hs a (splitMap hs a Ψ p).1 (splitMap hs a Ψ q).1 =
      splitForm B hs a Ψ (transportPath hs a) p q := by
  have e : ∀ {p : Vec 𝔤 s × 𝔤}, Vec.vals hs p.1 (0 : AddCircle (1 : ℝ)) = 0 →
      (splitMap hs a Ψ).inverse ((splitMap hs a Ψ p).1, 0) = p := fun {p} hp => by
    rw [show ((splitMap hs a Ψ p).1, (0 : 𝔤)) = splitMap hs a Ψ p from Prod.ext rfl hp.symm,
      ha.inverse_apply_self]
  rw [connForm_eq_formAt hι hinj hu h𝔤 hBs hBinf hBinv hs ha, formAt_apply, e hp, e hq]

/-- **Uniqueness.** Two continuous functions of a connection and two directions that agree on
class `H^s` agree. -/
theorem connForm_eq_of_forall_incl (hs : 1 / 2 < s) {Φ : Vec 𝔤 (s - 1) →
      Vec 𝔤 (s - 1) →L[ℝ] Vec 𝔤 (s - 1) →L[ℝ] ℝ} (hΦ : Continuous Φ)
    (h : ∀ b α β : Vec 𝔤 s, Φ (Vec.incl (sub_le_self s zero_le_one) b)
        (Vec.incl (sub_le_self s zero_le_one) α) (Vec.incl (sub_le_self s zero_le_one) β) =
      pathForm B (transportPath hs (Vec.incl (sub_le_self s zero_le_one) b))
        (pathVals hs (Vec.map 𝔤.subtypeL α)) (pathVals hs (Vec.map 𝔤.subtypeL β))) :
    Φ = connForm B hs := by
  refine Vec.eq_of_forall_incl hΦ (contDiff_connForm hι hinj hu h𝔤 hBs hBinf hBinv hs).continuous
    (sub_le_self s zero_le_one) fun b => ?_
  refine DFunLike.coe_injective (Vec.eq_of_forall_incl (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) (sub_le_self s zero_le_one) fun α => ?_)
  refine DFunLike.coe_injective (Vec.eq_of_forall_incl (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) (sub_le_self s zero_le_one) fun β => ?_)
  rw [h, connForm_incl hι hinj hu h𝔤 hBs hBinf hBinv hs]

/-- **The form is alternating.** -/
theorem connForm_swap (hs : 1 / 2 < s) (a α β : Vec 𝔤 (s - 1)) :
    connForm B hs a β α = -connForm B hs a α β := by
  have hC := (contDiff_connForm hι hinj hu h𝔤 hBs hBinf hBinv hs).continuous
  have h : (fun a => -(connForm B hs a).flip) = connForm B hs :=
    connForm_eq_of_forall_incl hι hinj hu h𝔤 hBs hBinf hBinv hs
      (((ContinuousLinearMap.flipₗᵢ ℝ _ _ _).continuous.comp hC).neg) fun b α β => by
        simp only [_root_.neg_apply, ContinuousLinearMap.flip_apply,
          connForm_incl hι hinj hu h𝔤 hBs hBinf hBinv hs]
        rw [pathForm_swap, neg_neg]
  conv_rhs => rw [← h]
  simp

end LoopGauge
