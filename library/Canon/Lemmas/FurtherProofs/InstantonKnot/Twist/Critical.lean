/-
Changes of a perturbation after which the critical connections are twisted.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.NearCritical
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.ChangedTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.Near
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.Restrict
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.TestForm
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Twisted critical connections

Let a regular perturbation of the Chern-Simons function vanish in a solid torus.  For each critical
connection whose parallel sections over the solid torus do not commute there is a test form.  If
other perturbations see the test forms, then after a small change by a combination of them the
parallel sections of all critical connections over a thinner solid torus commute.

## Main result

* `FurtherProofs.InstantonKnot.SliceTerm.IsRegular.exists_combination_hasTwist`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceTerm

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
  {T : MetricFrame (𝓡 3) N 3} {F : QuaternionBundle T}

/-- There are coefficients for which combinations of terms are seen by finitely many forms, if each
of these sees one of the terms. -/
private theorem exists_integral_combination_ne_zero {κ : Type*} [Finite κ]
    {X u : κ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hX : ∀ i, F.IsConnection (X i))
    (hu : ∀ i, F.IsConnection (u i)) {n : ℕ} (R : Fin n → SliceTerm F)
    (h : ∀ i, ∃ j, ∫ y, ⟪(R j).toFun (X i) y, u i y⟫ ∂T.volume ≠ 0) :
    ∃ c : Fin n → ℝ, ∀ i, ∫ y, ⟪(combination R c).toFun (X i) y, u i y⟫ ∂T.volume ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun i j => ∫ y, ⟪(R j).toFun (X i) y, u i y⟫ ∂T.volume) fun i h0 =>
      (h i).elim fun j hj => hj (congrFun h0 j)
  refine ⟨fun j => f fun k => if j = k then 1 else 0, fun i => ?_⟩
  convert hf i using 1
  rw [f.pi_apply_eq_sum_univ]
  simp only [combination_toFun, Finset.sum_apply, Pi.smul_apply, sum_inner, real_inner_smul_left]
  rw [integral_finsetSum _ fun j _ => ((R j).integrable_inner (hX i) (hu i)).const_mul _]
  exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).trans (mul_comm _ _)

variable [T2Space N] [ConnectedSpace N] {S : SliceTerm F} {τ : Circle × ℂ → N} {r : ℝ}

/-- **Twisted critical connections.**  Let the connections `X` represent the critical ones of a
regular term which vanishes in a solid torus, and let terms in `Q` see all one-forms which are not
exact on a shell.  Then a small combination of them makes all critical connections twisted. -/
theorem IsRegular.exists_combination_hasTwist (hS : S.IsRegular) (hτ : IsTube τ) (hr : 0 < r)
    (hSτ : ∀ A, F.IsConnection A → ∀ p, ‖p.2‖ < 4 * r → S.toFun A (τ p) = 0) {ι : Type*} [Finite ι]
    {X : ι → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hX : ∀ i, S.IsCritical (X i))
    (hX' : ∀ A, S.IsCritical A → ∃ i, F.IsGaugeEquivalent A (X i)) {Q : Set (SliceTerm F)}
    (hQ : ∀ i u, F.IsConnection u → (∀ ζ, F.IsSmooth ζ → ∃ p : Circle × ℂ, 2 * r ≤ ‖p.2‖ ∧
      ‖p.2‖ ≤ 3 * r ∧ F.covForm (X i) ζ (τ p) ≠ u (τ p)) →
        ∃ R ∈ Q, ∫ y, ⟪R.toFun (X i) y, u y⟫ ∂T.volume ≠ 0) :
    ∃ (n : ℕ) (R : Fin n → SliceTerm F), (∀ j, R j ∈ Q) ∧ ∃ c : Fin n → ℝ,
      (S + combination R c).IsRegular ∧ ∀ A, (S + combination R c).IsCritical A →
        F.HasTwist (τ '' {p | ‖p.2‖ < r}) A := by
  have hflat i p (hp : ‖p.2‖ < 4 * r) j k : F.curvature (X i) j k (τ p) = 0 :=
    (hX i).curvature_eq_zero (hSτ _ (hX i).1 p hp) j k
  -- the test forms and a term which they see
  let κ := {i // ¬ F.HasTwist (τ '' {p | ‖p.2‖ < 4 * r}) (X i)}
  choose u hu hC hu' using fun i : κ => hS.exists_testForm hτ hr hSτ (hX i) i.2
  choose C hC using hC
  choose R hR hRu using fun i : κ => hQ i (u i) (hu i) (hu' i)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨c, hc⟩ := exists_integral_combination_ne_zero (X := fun i : κ => X i) (u := u)
    (fun i => (hX i).1) hu (R ∘ e.symm) fun i => ⟨e i, by simpa using hRu i⟩
  set R' := R ∘ e.symm
  set P := combination R' c
  obtain ⟨δ, hδ, D, hD, hnear⟩ := S.exists_norm_sub_le_gradient hS
  have h0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, (S + combination R' (s • c)).IsRegular :=
    (show Tendsto (fun s : ℝ => s • c) (𝓝[>] 0) (𝓝 0) by
      simpa using h0.smul_const c).eventually (hS.eventually_isRegular_add_combination R')
  have h2 : ∀ᶠ s : ℝ in 𝓝[>] 0, s * P.bound ≤ δ :=
    (show Tendsto (fun s : ℝ => s * P.bound) (𝓝[>] 0) (𝓝 0) by
      simpa using h0.mul_const (P.bound : ℝ)).eventually_le_const hδ
  have h3 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ i A, F.IsConnection A →
      (∀ y, S.gradient A y = -(s • P.toFun A y)) → (∀ y, ‖A y - X i y‖ ≤ D * P.bound * s) →
        F.HasTwist (τ '' {p | ‖p.2‖ < r}) A := eventually_all.2 fun i => by
    by_cases hi : F.HasTwist (τ '' {p | ‖p.2‖ < 4 * r}) (X i)
    · obtain ⟨ε, hε, h⟩ := (hi.anti hτ hr (by linarith) (hX i).1 (hflat i)).exists_forall_near hτ hr
        (hX i).1 fun p hp => hflat i p (by linarith)
      filter_upwards [(show Tendsto (fun s : ℝ => D * P.bound * s) (𝓝[>] 0) (𝓝 0) by
        simpa using h0.const_mul (D * P.bound : ℝ)).eventually_le_const hε] with s hs A hA _ hAX
      exact h A hA fun y => (hAX y).trans hs
    · exact eventually_of_testForm (hX i).1 (hu ⟨i, hi⟩) (hC ⟨i, hi⟩) (hc ⟨i, hi⟩) (by positivity)
  obtain ⟨s, ⟨h1, h2, h3⟩, hs⟩ := ((h1.and (h2.and h3)).and self_mem_nhdsWithin).exists
  refine ⟨n, R', fun j => hR _, s • c, h1, fun A hA => ?_⟩
  have h4 {A} (hA : (S + combination R' (s • c)).IsCritical A) (y : N) :
      S.gradient A y = -(s • P.toFun A y) := by
    rw [hA.gradient_eq, combination_toFun, combination_toFun]
    simp [Finset.smul_sum, mul_smul]
  obtain ⟨Y, hY, g, hg, hgY⟩ := hnear A hA.1 _ h2 fun x => by
    rw [h4 hA, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hs)]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (enorm_le_coe.1 (P.enorm_le x hA.1)))
      (le_of_lt hs)
  obtain ⟨i, h, hh, hYi⟩ := hX' Y hY
  have hA' := (hA.gaugeTransform hg).gaugeTransform hh
  refine .of_gaugeTransform hg (.of_gaugeTransform hh (h3 i _ hA'.1 (h4 hA') fun y => ?_))
  rw [← hYi, QuaternionBundle.norm_gaugeTransform_sub_gaugeTransform (hh.2 y)]
  exact (hgY y).trans_eq (by ring)

end FurtherProofs.InstantonKnot.SliceTerm
