/-
The gradients of odd functions of the holonomy round the loops of a layer.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceTermSum
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.LayerTerm

/-!
# Odd functions of the holonomy

The loops of a layer may be run through several times.  The holonomy is then a power of the holonomy
round the loop, and the sums of the terms of these layers are the gradients of all class functions:
their values are odd functions of the holonomy.

## Main definitions

* `FurtherProofs.PropertyP.LoopLayer.iterate`: the loops run through several times.
* `FurtherProofs.PropertyP.LoopLayer.oddTerm`: the gradient with the coefficients `c`.

## Main results

* `FurtherProofs.PropertyP.LoopLayer.oddTerm_toFun`: its values.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {e : Fin 3 → (x : N) → TangentSpace I x} {G : Type*} [Group G] [MulAction G N]
  {he : IsLocalFrameOn I E ∞ e univ} {q : G → ℍ[ℝ]}

namespace LoopLayer

variable (L : LoopLayer he q)

theorem exists_flow_natCast (ht : IsTwist e q) (n : ℕ) {x : N} (hx : x ∈ L.region) :
    ∃ g : G, L.flow n x = g • x ∧ ∀ y : ℍ[ℝ], Commute (q g) y := by
  induction n with
  | zero => exact ⟨1, by rw [Nat.cast_zero, L.flow_zero hx, one_smul], ht.commute_one⟩
  | succ n ih =>
    obtain ⟨g, hg, hc⟩ := ih
    obtain ⟨h, hh, hc'⟩ := L.exists_flow_one hx
    refine ⟨g * h, ?_, ht.commute_mul hc hc'⟩
    rw [Nat.cast_succ, add_comm, L.flow_add _ _ hx, hg, L.flow_smul g 1 hx, hh, mul_smul]

/-- The loops run through `n` times. -/
def iterate (ht : IsTwist e q) (n : ℕ) : LoopLayer he q where
  region := L.region
  flow s := L.flow (n * s)
  direction := L.direction
  speed := n * L.speed
  weight := L.weight
  isOpen_region := L.isOpen_region
  contMDiffOn_flow := by
    refine L.contMDiffOn_flow.comp (f := fun z : ℝ × N => (n * z.1, z.2)) ?_ fun z hz => hz
    exact (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd).contMDiffOn
  flow_mem s _ := L.flow_mem (n * s)
  flow_zero hx := by rw [mul_zero, L.flow_zero hx]
  flow_add s t _ hx := by rw [mul_add, L.flow_add _ _ hx]
  exists_flow_one hx := by
    rw [mul_one]
    exact L.exists_flow_natCast ht n hx
  smul_mem := L.smul_mem
  flow_smul g s _ := L.flow_smul g (n * s)
  mfderiv_flow s i _ := L.mfderiv_flow (n * s) i
  mfderiv_time {x} hx := by
    refine (mfderiv_comp_mul (((L.contMDiffAt_flow 0 hx).comp (0 : ℝ) (f := fun r : ℝ => (r, x))
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)) (n : ℝ)).trans ?_
    exact (congrArg (fun v : E => (n : ℝ) • v) (L.mfderiv_time hx)).trans (smul_smul _ _ _)
  frameDivergence_eq_zero := L.frameDivergence_eq_zero
  contMDiff_weight := L.contMDiff_weight
  tsupport_weight_subset := L.tsupport_weight_subset
  weight_flow s _ := L.weight_flow (n * s)
  weight_smul := L.weight_smul

theorem holonomy_iterate (ht : IsTwist e q) (n : ℕ) {A : Fin 3 → N → ℍ[ℝ]}
    (hA : IsConnection I q A) {x : N} (hx : x ∈ L.region) :
    (L.iterate ht n).holonomy A x = L.holonomy A x ^ n := by
  have hb := isImaginaryPath_along hA hx
  have h : (L.iterate ht n).along A x = fun r => (n : ℝ) • L.along A x (n * r) :=
    funext fun r => mul_smul _ _ _
  rw [holonomy, h, hb.transport_comp_mul, mul_one,
    hb.transport_natCast (periodic_along ht.ne_zero hA hx)]
  rfl

variable [CompactSpace N] [BoundarylessManifold I N] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace N] [BorelSpace N]

/-- The gradient with the coefficients `c`. -/
def oddTerm (ht : IsTwist e q) (c : ℕ →₀ ℝ) : SliceTerm he q :=
  .sum c.support fun k => c k • (L.iterate ht k).sliceTerm ht

/-- **The values of the gradient.** -/
theorem oddTerm_toFun (ht : IsTwist e q) (c : ℕ →₀ ℝ) {A : Fin 3 → N → ℍ[ℝ]}
    (hA : IsConnection I q A) (i : Fin 3) (x : N) : (L.oddTerm ht c).toFun A i x =
      if i = L.direction then L.weight x • c.sum fun k a => a • (L.holonomy A x ^ k).im else 0 := by
  rw [oddTerm, SliceTerm.sum_toFun, Finset.sum_apply, Finset.sum_apply]
  simp only [SliceTerm.smul_toFun, Pi.smul_apply]
  have h : ∀ k, ((L.iterate ht k).sliceTerm ht).toFun A i x =
      if i = L.direction then L.weight x • (L.holonomy A x ^ k).im else 0 := fun k => by
    by_cases hx : x ∈ L.region
    · rw [← L.holonomy_iterate ht k hA hx]
      rfl
    · refine (congrArg (fun w : ℝ => if i = L.direction then
        w • ((L.iterate ht k).holonomy A x).im else 0) (L.weight_eq_zero hx)).trans ?_
      simp [L.weight_eq_zero hx]
  simp only [h]
  by_cases hi : i = L.direction
  · simp only [hi, if_true, Finsupp.sum, Finset.smul_sum, smul_comm (L.weight x)]
  · simp only [hi, if_false, smul_zero, Finset.sum_const_zero]

end LoopLayer

end FurtherProofs.PropertyP
