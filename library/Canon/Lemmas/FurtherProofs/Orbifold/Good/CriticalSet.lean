/-
Small multiples of directions do not change the critical connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.NearCritical
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.TermCombination
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Basic

/-!
# The critical connections of a changed perturbation

Let all critical connections of a perturbed Chern-Simons function be regular.  If small multiples of
terms which vanish near them are added to the perturbation, the critical connections are the same,
and they are still regular.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.hessian_add_combination`: the Hessian at the critical
  connections.
* `FurtherProofs.Orbifold.SliceTerm.IsRegular.eventually_isRegular_add`: small multiples.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {S : SliceTerm F} {ι : Type*} [Fintype ι] {R : ι → SliceTerm F}

omit [CompactSpace N] [T2Space N] in
/-- A term vanishes at the transforms of the connections where it vanishes. -/
theorem toFun_eq_zero_of_gaugeTransform {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {u : N → ℍ[ℝ]}
    (hA : F.IsConnection A) (hu : u ∈ F.gaugeGroup) (h : S.toFun (F.gaugeTransform u A) = 0) :
    S.toFun A = 0 :=
  funext fun x => PiLp.ext fun i => by
    have h1 := S.toFun_gaugeTransform hA hu x i
    rw [h] at h1
    simpa [QuaternionBundle.ne_zero_of_mem_gaugeGroup hu x] using h1.symm

omit [T2Space N] in
/-- Combinations of terms which vanish at a connection. -/
theorem add_combination_toFun (c : ι → ℝ) {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : ∀ j, (R j).toFun A = 0) : (S + combination R c).toFun A = S.toFun A :=
  (congrArg (S.toFun A + ·) (by simp [combination_toFun, h])).trans (add_zero _)

omit [T2Space N] in
/-- **Directions do not change the Hessian** at the critical connections. -/
theorem deriv_add_combination (hR : ∀ j, S.IsDirection (R j)) (c : ι → ℝ)
    {X a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hX : S.IsCritical X) (ha : F.IsConnection a) :
    (S + combination R c).deriv X a = S.deriv X a := by
  choose r hr0 hr using fun j => (hR j).exists_toFun_eq_zero
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn ha.1.continuous_norm.continuousOn
  simp only [norm_norm] at hK
  have hc : Continuous fun s : ℝ => |s| * K := by fun_prop
  have hs : ∀ᶠ s : ℝ in 𝓝 0, ∀ j, |s| * K ≤ r j := Filter.eventually_all.2 fun j =>
    (hc.tendsto 0).eventually_le_const (by simpa using hr0 j)
  funext x
  refine ((S + combination R c).hasDerivAt_line hX.1 ha x).unique
    ((S.hasDerivAt_line hX.1 ha x).congr_of_eventuallyEq ?_)
  filter_upwards [hs] with s hs
  rw [add_combination_toFun c fun j => hr j X _ hX (hX.1.add (ha.const_smul s)) fun x => ?_]
  rw [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, norm_smul]
  exact (mul_le_mul_of_nonneg_left (hK x (mem_univ x)) (norm_nonneg s)).trans (hs j)

omit [T2Space N] in
/-- The extended Hessians agree if the derivatives of the perturbations do. -/
theorem hessian_congr {S' : SliceTerm F} {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hX : F.IsConnection X) (h : ∀ u : SmoothSection F.imaginaryPairs,
      S.deriv X (fun x => (u x).1.snd) = S'.deriv X fun x => (u x).1.snd) :
    S.hessian hX = S'.hessian hX := by
  have h1 : S.hessianTerm hX = S'.hessianTerm hX := LinearMap.ext fun u => DFunLike.ext _ _ fun x =>
    Subtype.ext (congrArg (fun a => WithLp.toLp 2 (0, a)) (congrFun (h u) x))
  rw [hessian, hessian, h1]

omit [T2Space N] in
/-- The extended Hessian at the critical connections stays the same. -/
theorem hessian_add_combination (hR : ∀ j, S.IsDirection (R j)) (c : ι → ℝ)
    {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hX : S.IsCritical X) :
    (S + combination R c).hessian hX.1 = S.hessian hX.1 :=
  hessian_congr hX.1 fun u => deriv_add_combination hR c hX (isConnection_snd u)

omit [T2Space N] in
/-- The critical connections stay regular if there are no new ones. -/
theorem IsRegular.add_combination (hS : S.IsRegular) (hR : ∀ j, S.IsDirection (R j)) {c : ι → ℝ}
    (h : ∀ X, (S + combination R c).IsCritical X → S.IsCritical X) :
    (S + combination R c).IsRegular := fun X hX u hu => hS X (h X hX) u
  ((LinearMap.congr_fun (hessian_add_combination hR c (h X hX)) u).symm.trans hu)

/-- **Small multiples of directions** do not change the critical connections. -/
theorem IsRegular.eventually_isRegular_add [ConnectedSpace N] (hS : S.IsRegular)
    (hR : ∀ j, S.IsDirection (R j)) : ∀ᶠ c in 𝓝 (0 : ι → ℝ), (S + combination R c).IsRegular ∧
      ∀ X, (S + combination R c).IsCritical X ↔ S.IsCritical X := by
  choose r hr0 hr using fun j => (hR j).exists_toFun_eq_zero
  obtain ⟨δ, hδ, C, -, h⟩ := S.exists_norm_sub_le_gradient hS
  have hm : Tendsto (fun c : ι → ℝ => ∑ j, |c j| * (R j).bound) (𝓝 0) (𝓝 0) := by
    have : Continuous fun c : ι → ℝ => ∑ j, |c j| * ((R j).bound : ℝ) := by fun_prop
    simpa using this.tendsto 0
  have hm' : ∀ᶠ c : ι → ℝ in 𝓝 0, ∀ j, C * ∑ j, |c j| * (R j).bound ≤ r j :=
    Filter.eventually_all.2 fun j => (hm.const_mul C).eventually_le_const (by simpa using hr0 j)
  filter_upwards [hm.eventually_le_const hδ, hm'] with c h1 h2
  have h3 (X) (hX : (S + combination R c).IsCritical X) : S.IsCritical X := by
    obtain ⟨Y, hY, g, hg, hXY⟩ := h X hX.1 _ h1 fun x => by
      have h5 : S.gradient X x = -(combination R c).toFun X x := PiLp.ext fun i => by
        rw [gradient_apply, PiLp.neg_apply, eq_neg_iff_add_eq_zero, add_assoc]
        exact hX.2 i x
      rw [h5, norm_neg, combination_toFun, Finset.sum_apply]
      refine norm_sum_le_of_le _ fun j _ => ?_
      rw [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (enorm_le_coe.1 ((R j).enorm_le x hX.1)))
        (norm_nonneg _)
    refine ⟨hX.1, fun i x => ?_⟩
    rw [← add_combination_toFun c fun j => toFun_eq_zero_of_gaugeTransform hX.1 hg
      (hr j Y _ hY (hX.1.gaugeTransform hg) fun x => (hXY x).trans (h2 j))]
    exact hX.2 i x
  have h4 (X) (hX : S.IsCritical X) (j : ι) : (R j).toFun X = 0 := hr j X X hX hX.1 fun x => by
    simp [(hr0 j).le]
  refine ⟨hS.add_combination hR h3, fun X => ⟨h3 X, fun hX => ⟨hX.1, fun i x => ?_⟩⟩⟩
  rw [add_combination_toFun c (h4 X hX)]
  exact hX.2 i x

end FurtherProofs.Orbifold.SliceTerm
