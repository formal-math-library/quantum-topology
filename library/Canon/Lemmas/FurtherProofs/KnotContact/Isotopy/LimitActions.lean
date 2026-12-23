/-
The energy of the discs of cobordisms near the trivial one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismActions
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CurveEnergy
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotCone
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LimitFamily

/-!
# The energy of discs of cobordisms near the trivial one

On the cone of the limit a disc of a cobordism near the trivial one has the same actions as before.
So its energy is the length of the chord at infinity, multiplied by the factor of the cobordism,
less the lengths of the chords at its negative punctures.

## Main results

* `KnotContact.IsLimitFamily.tendsto_halfAction_puncture`,
  `KnotContact.IsLimitFamily.tendsto_halfAction_top`: the actions at the ends.
* `KnotContact.IsLimitFamily.energy_disc`: the energy.
-/

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness

variable {K K' : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p p' : ℕ → Space} {p₀ : Space}
  {J J' : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}
  {C : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n)}
  {φ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space} {f : ℕ → Phase → ℝ} {κ : ℕ → ℝ}
  {𝒯 : Set Target} {n : ℕ}

/-- The actions of half circles on the cone of the limit. -/
theorem Cobordism.Disc.halfAction_limitTarget (D : (C n).Disc) {x r : ℝ} (h : ∀ t ∈ Icc 0 Real.pi,
      (x + r * Complex.exp (t * Complex.I) : ℂ) ∈ puncturedHalf D.puncture) :
    (limitTarget C φ f n).halfAction (fun z => cotangentLift (φ n).symm (D.toFun z)) x r =
      Target.halfAction ⟨(C n).acs, f n⟩ D.toFun x r := by
  have hu := D.isDisc.isCurve
  have h1 := Target.halfAction_pullBack (T := ⟨(C n).acs, f n⟩) (κ := 1) (φ n)
    (u := fun z => cotangentLift (φ n).symm (D.toFun z)) (fun t ht =>
      (differentiableAt_cotangentLift (φ n).symm _).comp_differentiableWithinAt _
        (hu.differentiableWithinAt ⟨(h t ht).2, (h t ht).1⟩)) fun t ht => (h t ht).1
  rw [one_mul] at h1
  refine h1.trans (congrArg (Target.halfAction _ · x r) (funext fun z => ?_))
  exact cotangentLift_apply_symm (φ n) _

/-- The actions at the negative punctures on the cone of the limit. -/
theorem IsLimitFamily.tendsto_halfAction_puncture (hC : IsLimitFamily C K₀ p₀ J₀ φ f κ 𝒯)
    (D : (C n).Disc) {i : Fin D.arity} {b : LinkChord (K n) (p n)} (hb : D.chord i = .inl b) :
    Tendsto ((limitTarget C φ f n).halfAction (fun z => cotangentLift (φ n).symm (D.toFun z))
      (D.puncture i)) (𝓝[>] 0) (𝓝 b.length) := by
  obtain ⟨A₀, A₁, hf⟩ := hC.isTwoEnded n
  obtain ⟨R', hR'⟩ := exists_mem_puncturedHalf D.puncture (D.puncture i) (σ := -1) (by simp)
  refine (D.tendsto_halfAction_puncture hf hb).congr' ?_
  filter_upwards [eventually_halfCircle self_mem_nhdsWithin
    (by simpa using Real.tendsto_log_nhdsGT_zero) hR'] with r hr
  exact (D.halfAction_limitTarget hr).symm

/-- The action at infinity on the cone of the limit. -/
theorem IsLimitFamily.tendsto_halfAction_top (hC : IsLimitFamily C K₀ p₀ J₀ φ f κ 𝒯)
    (D : (C n).Disc) :
    Tendsto ((limitTarget C φ f n).halfAction (fun z => cotangentLift (φ n).symm (D.toFun z)) 0)
      atTop (𝓝 (κ n * D.top.length)) := by
  obtain ⟨A₀, A₁, hf⟩ := hC.isTwoEnded n
  obtain ⟨R', hR'⟩ := exists_mem_puncturedHalf D.puncture 0 one_ne_zero
  refine (D.tendsto_halfAction_top hf).congr' ?_
  filter_upwards [eventually_halfCircle (eventually_gt_atTop 0)
    (by simpa using Real.tendsto_log_atTop) hR'] with r hr
  exact (D.halfAction_limitTarget hr).symm

/-- **The energy of a disc** on the cone of the limit. -/
theorem IsLimitFamily.energy_disc (hC : IsLimitFamily C K₀ p₀ J₀ φ f κ 𝒯)
    (h₀ : ∀ s, K₀ 0 s ≠ p₀) {D : (C n).Disc} {R : ℝ}
    (hD : IsBoundedCurve (limitTarget C φ f n) (conormalCone K₀ ∪ fibreCone p₀) R upperHalf
      {z | ∀ i, z ≠ D.puncture i} fun z => cotangentLift (φ n).symm (D.toFun z))
    {b : Fin D.arity → LinkChord (K n) (p n)} (hb : ∀ i, D.chord i = .inl (b i)) :
    ∑ i, (b i).length ≤ κ n * D.top.length ∧ (limitTarget C φ f n).energy upperHalf
      {z | ∀ i, z ≠ D.puncture i} (fun z => cotangentLift (φ n).symm (D.toFun z)) =
        ENNReal.ofReal (κ n * D.top.length - ∑ i, (b i).length) :=
  hC.isFamily.energy_eq_of_tendsto (isLagrangianCone_union h₀) (hC.mem n)
    D.isDisc.strictMono.injective hD.toIsCurve (hC.tendsto_halfAction_top D) fun i =>
      hC.tendsto_halfAction_puncture D (hb i)

end KnotContact

end
