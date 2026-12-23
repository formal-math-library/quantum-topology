/-
Finitely many slice terms that detect the kernels at all critical connections of a closed orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Critical
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Combination
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.FiniteOrthogonal
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.FiniteFunctionals

/-!
# Finitely many slice terms that detect the kernels

Let slice terms detect the kernels of the extended Hessians at all critical connections of a
perturbed Chern-Simons function on a closed three-orbifold.  The critical connections are compact up
to gauge transformations, so finitely many of the terms do, also for all near perturbations.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsDetected.of_gaugeTransform`: detection is a property of
  classes of connections.
* `FurtherProofs.Orbifold.SliceTerm.exists_finite_detecting`: finitely many terms.
-/

open scoped Manifold Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

open QuaternionBundle (conjPair norm_conjPair)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {S : SliceTerm F} {𝓕 : Set (SliceTerm F)}

/-- **Detection is a property of classes of connections.** -/
theorem IsDetected.of_gaugeTransform {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {hA : F.IsConnection A}
    {g : N → ℍ[ℝ]} (hg : g ∈ F.gaugeGroup) (h : S.IsDetected 𝓕 (hA.gaugeTransform hg)) :
    S.IsDetected 𝓕 hA := fun v hv hR => by
  have h0 : conjPair hg (0 : SmoothSection F.imaginaryPairs) = 0 :=
    norm_eq_zero.1 ((norm_conjPair hg 0).trans norm_zero)
  refine norm_eq_zero.1 ((norm_conjPair hg v).symm.trans (norm_eq_zero.2 (h _ ?_ fun R h𝓕 => ?_)))
  · rw [hessian_gaugeTransform S hA hg, hv, h0]
  · rw [← hR R h𝓕, inner_gradientPair, inner_gradientPair]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [PiLp.inner_apply, R.toFun_gaugeTransform hA hg]
    exact Finset.sum_congr rfl fun i _ => PropertyP.inner_conj (hg.2 x) _ _

omit [T2Space N] in
/-- The gradient of the perturbed Chern-Simons function is small at the critical connections of a
near perturbation. -/
theorem IsNear.norm_gradient_le {P : SliceTerm F} {r : ℝ} (h : P.IsNear S r)
    {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : P.IsCritical A) (x : N) :
    ‖S.gradient A x‖ ≤ r := by
  have h1 : S.gradient A x = S.toFun A x - P.toFun A x := by
    rw [← sub_zero (S.gradient A x), ← (P.isCritical_iff.1 hA).2 x]
    exact PiLp.ext fun i => add_sub_add_left_eq_sub _ _ _
  rw [h1, norm_sub_rev]
  exact (h A hA.1).1 x

variable [ConnectedSpace N]

omit [T2Space N] [ConnectedSpace N] in
/-- A function of a slice term which vanishes at connections arbitrarily near a given one, up to
gauge transformations, vanishes there. -/
theorem function_eq_zero_of_near {Z : SliceTerm F} {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hX : F.IsConnection X) (h : ∀ n : ℕ, ∃ A, F.IsConnection A ∧ Z.function A = 0 ∧
      ∃ g ∈ F.gaugeGroup, ∀ x, ‖F.gaugeTransform g A x - X x‖ ≤ 1 / (n + 1)) :
    Z.function X = 0 := by
  have h0 : Tendsto (fun n : ℕ => Z.bound * (1 / ((n : ℝ) + 1)) * T.volume.real univ) atTop
      (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (Z.bound : ℝ)).mul_const _
  refine abs_nonpos_iff.1 (ge_of_tendsto' h0 fun n => ?_)
  obtain ⟨A, hA, hA0, g, hg, hgX⟩ := h n
  have h1 := abs_function_sub_le (S := Z) hX ((hA.gaugeTransform hg).sub hX) hgX
  rwa [add_sub_cancel, Z.function_gaugeTransform hA hg, hA0, zero_sub, abs_neg] at h1

/-- **Finitely many terms** detect the kernels of the extended Hessians at those critical
connections of all perturbations near `S` at which the terms in `𝒵` vanish, if the terms in `𝓕`
detect them at those of `S`. -/
theorem exists_finite_isDetected (𝒵 : Set (SliceTerm F)) (h : ∀ A (hA : S.IsCritical A),
      (∀ Z ∈ 𝒵, Z.function A = 0) → S.IsDetected 𝓕 hA.1) :
    ∃ 𝓖 ⊆ 𝓕, 𝓖.Finite ∧ ∃ r > 0, ∀ P : SliceTerm F, P.IsNear S r → ∀ A (hA : P.IsCritical A),
      (∀ Z ∈ 𝒵, Z.function A = 0) → P.IsDetected 𝓖 hA.1 := by
  classical
  by_contra! hcon
  -- critical connections of nearer and nearer perturbations, and more and more terms
  choose P hP A hA hAZ hdet using fun z : Finset 𝓕 × ℕ => hcon (Subtype.val '' (z.1 : Set 𝓕))
    (Subtype.coe_image_subset _ _) (z.1.finite_toSet.image _) (1 / (z.2 + 1)) Nat.one_div_pos_of_nat
  -- a limit
  have hl := Ultrafilter.of_le (atTop : Filter (Finset 𝓕 × ℕ))
  have h0 : Tendsto (fun z : Finset 𝓕 × ℕ => 1 / ((z.2 : ℝ) + 1)) atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd
  obtain ⟨X, hX, hlim⟩ := S.exists_isCritical (fun z => (hA z).1) fun ε hε =>
    ((h0.eventually_le_const hε).filter_mono hl).mono fun z hz x =>
      ((hP z).norm_gradient_le (hA z) x).trans hz
  choose z hz g hg hgX using fun p : Finset 𝓕 × ℕ => (((eventually_ge_atTop p).filter_mono
    hl).and (hlim (1 / (p.2 + 1)) Nat.one_div_pos_of_nat)).exists
  have hX0 (Z : SliceTerm F) (hZ : Z ∈ 𝒵) : Z.function X = 0 := function_eq_zero_of_near hX.1
    fun n => ⟨_, (hA (z (∅, n))).1, hAZ _ Z hZ, _, hg (∅, n), hgX (∅, n)⟩
  -- finitely many terms detect the kernel there
  have := (solvableOperator_hessian (S := S) hX.1).toRegularOperator.finiteDimensional_ker_sub 0
  rw [zero_smul, sub_zero] at this
  obtain ⟨Q, -, hQ⟩ := PropertyP.exists_finset_forall_inner_eq_zero (S := univ)
    (f := fun R : 𝓕 => R.1.gradientPair hX.1) (S.hessian hX.1).ker fun v hv hR =>
      h X hX hX0 v hv fun R h𝓕 => (real_inner_comm _ _).trans (hR ⟨R, h𝓕⟩ trivial)
  have hdQ : S.IsDetected (Subtype.val '' (Q : Set 𝓕)) hX.1 := fun v hv hR =>
    hQ v hv fun R hRQ => (real_inner_comm _ _).trans (hR R (mem_image_of_mem _ hRQ))
  obtain ⟨n, hn⟩ := (hdQ.eventually (fun n => (hA (z (Q, n))).1.gaugeTransform (hg (Q, n)))
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => hgX (Q, n)) (S' := fun n => P (z (Q, n)))
      tendsto_one_div_add_atTop_nhds_zero_nat fun n u => ((hP (z (Q, n)) _ _).2 u).trans
        (mul_le_mul_of_nonneg_right (Nat.one_div_le_one_div (hz (Q, n)).2) (norm_nonneg u))).exists
  exact hdet _ fun v hv hR => hn.of_gaugeTransform (hg (Q, n)) v hv fun R hRQ =>
    hR R (image_mono (hz (Q, n)).1 hRQ)

/-- **Finitely many terms** detect the kernels of the extended Hessians at the critical connections
of all perturbations near `S`, if the terms in `𝓕` detect them at those of `S`. -/
theorem exists_finite_detecting (h : ∀ A (hA : S.IsCritical A), ∀ u, S.hessian hA.1 u = 0 →
      (∀ R ∈ 𝓕, ∫ x, ⟪R.toFun A x, (u x).1.snd⟫ ∂T.volume = 0) → u = 0) :
    ∃ (k : ℕ) (R : Fin k → SliceTerm F), (∀ j, R j ∈ 𝓕) ∧ ∃ r > 0, ∀ P : SliceTerm F,
      P.IsNear S r → ∀ A (hA : P.IsCritical A), ∀ u, P.hessian hA.1 u = 0 →
        (∀ j, ∫ x, ⟪(R j).toFun A x, (u x).1.snd⟫ ∂T.volume = 0) → u = 0 := by
  obtain ⟨𝓖, h𝓖, hfin, r, hr, hP⟩ := exists_finite_isDetected (𝓕 := 𝓕) ∅ fun A hA _ u hu hR =>
    h A hA u hu fun R hR' => (R.inner_gradientPair hA.1 u).symm.trans (hR R hR')
  obtain ⟨k, R, -, rfl⟩ := hfin.fin_param
  refine ⟨k, R, fun j => h𝓖 (mem_range_self j), r, hr, fun P hPS A hA u hu hR =>
    hP P hPS A hA (by simp) u hu (forall_mem_range.2 fun j => ?_)⟩
  exact ((R j).inner_gradientPair hA.1 u).trans (hR j)

end FurtherProofs.Orbifold.SliceTerm
