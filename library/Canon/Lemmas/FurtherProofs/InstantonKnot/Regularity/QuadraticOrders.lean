/-
Bounds of all derivatives for solutions of quadratic equations on closed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.TermDerivative
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.InteriorBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Leibniz
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.MiddleProducts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SupBound

/-!
# Solutions of quadratic equations

Let `D` be an operator of Dirac type on a closed four-manifold, and `β` a parallel pairing.  The
solutions of the equation `D u = g + β u u` which are near a given section in `L⁴` have bounded
derivatives of all orders, with bounds that do not depend on the solution.

## Main result

* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_orderSize_le_near`: the theorem.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (IsDiracSymbol Majorant)

noncomputable section

universe u

namespace FurtherProofs.InstantonKnot.IsParallelSymbol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {V W : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T V}
  {F' : MetricBundle T W} {γ : Fin 4 → V →L[ℝ] W} {β : V →ₗ[ℝ] V →ₗ[ℝ] W} {g : M → W}

/-- Bounded functions on a space of finite measure. -/
private theorem exists_eLpNorm_le_of_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (Λ : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ f : X → ℝ≥0∞, (∀ x, f x ≤ Λ) → eLpNorm f 2 μ ≤ C := by
  have h := (memLp_const_enorm (μ := μ) (p := 2) (c := (Λ : ℝ≥0∞)) (by simp)).2.ne
  exact ⟨_, fun f hf => (eLpNorm_mono_enorm hf).trans_eq (ENNReal.coe_toNNReal h).symm⟩

/-- The derivatives of bounded solutions in the mean. -/
private theorem exists_eLpNorm_orderSize_le (hE : finrank ℝ E = 4) (h : IsParallelSymbol F F' γ)
    (hγ : IsDiracSymbol γ) (hβ : IsParallelPairing F F F' β) (hg : F'.IsSmooth g) (Λ : ℝ≥0)
    (m : ℕ) : ∃ C : ℝ≥0, ∀ u, F.IsSmooth u →
      (∀ x, ∑ i, γ i (F.deriv i u x) = g x + β (u x) (u x)) → (∀ x, ‖u x‖ₑ ≤ Λ) →
        eLpNorm (F.orderSize m u) 2 T.volume ≤ C := by
  have hf := CompactSpace.isFiniteMeasure (μ := T.volume)
  induction m with
  | zero =>
    obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_le T.volume Λ
    exact ⟨C, fun u _ _ h1 => hC _ h1⟩
  | succ m ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨G, hG⟩ := hg.exists_orderSize_le m
    obtain ⟨G', hG'⟩ := exists_eLpNorm_le_of_le T.volume G
    obtain ⟨P, hP⟩ := hβ.exists_orderSize_le m
    have hi : (univ : Set M) ⊆ interior univ := interior_univ.ge
    obtain ⟨C, hC⟩ := h.exists_eLpNorm_orderSize_succ_le hγ isCompact_univ isCompact_univ hi m
    let J : Majorant T.volume :=
      { toFun := fun f => f
        bound := 1
        mono := fun h => h
        add_le := fun _ _ => le_rfl
        smul := fun _ _ _ => rfl
        measurable := fun h => h
        eLpNorm_le := fun _ _ => by simp }
    obtain ⟨D, hD⟩ := F.exists_eLpNorm_le_of_products hE F J isCompact_univ isCompact_univ hi
      (fun _ _ h => h) (Γ := 1) (fun _ => le_rfl) m (α := {u // F.IsSmooth u}) (A := fun u => u.1)
      (a := fun u => u.1) (fun u => u.2) (fun u => u.2)
      (b := fun u => F'.orderSize m fun x => β (u.1 x) (u.1 x))
      (fun K => ⟨P * K, fun u x _ R Q hR h1 h2 => (hP _ _ u.2 u.2 x R K Q (by exact_mod_cast hR)
        h1 h2).trans_eq (by push_cast; rfl)⟩) (Λ + B + 1)
    refine ⟨C * (B + (G' + D * (Λ + B + 1))), fun u hu hu' h1 => ?_⟩
    have h2 := hB u hu hu' h1
    have h3 := hC u hu
    have h4 := hD ⟨u, hu⟩ (Λ + B + 1) (by positivity)
    simp only [Measure.restrict_univ] at h3 h4
    have h5 := hβ.isSmooth hu hu
    refine h3.trans ?_
    push_cast
    refine mul_le_mul' le_rfl (add_le_add h2 ?_)
    simp only [hu']
    refine (eLpNorm_mono_enorm fun x => MetricBundle.orderSize_add_le m hg h5 x).trans
      ((eLpNorm_add_le (MetricBundle.measurable_orderSize m hg).aestronglyMeasurable
        (MetricBundle.measurable_orderSize m h5).aestronglyMeasurable one_le_two).trans
          (add_le_add (hG' _ hG) ((h4 ?_ ?_ ?_).trans_eq (by push_cast; rfl))))
    · have h6 : (Λ : ℝ≥0∞) ≤ (Λ + B + 1 : ℝ≥0) :=
        ENNReal.coe_le_coe.2 (le_self_add.trans le_self_add)
      exact fun x _ => ⟨(h1 x).trans h6, (h1 x).trans h6⟩
    · exact h2.trans (ENNReal.coe_le_coe.2 (le_add_self.trans le_self_add))
    · exact h2.trans (ENNReal.coe_le_coe.2 (le_add_self.trans le_self_add))

/-- **Solutions near a section** have bounded derivatives of all orders. -/
theorem exists_orderSize_le_near (hE : finrank ℝ E = 4) (h : IsParallelSymbol F F' γ)
    (hγ : IsDiracSymbol γ) (hβ : IsParallelPairing F F F' β) (hg : F'.IsSmooth g) {v : M → V}
    (hv : F.IsSmooth v) : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ m, ∃ C : ℝ≥0, ∀ u, F.IsSmooth u →
      (∀ x, ∑ i, γ i (F.deriv i u x) = g x + β (u x) (u x)) →
        eLpNorm (fun x => u x - v x) 4 T.volume ≤ ε → ∀ x, F.orderSize m u x ≤ C := by
  obtain ⟨G, hG⟩ := hg.exists_orderSize_le 0
  obtain ⟨Λ, hΛ⟩ := hv.exists_orderSize_le 0
  obtain ⟨Λ', hΛ'⟩ := hv.exists_norm_deriv_le isCompact_univ
  replace hG : ∀ x, ‖g x‖ ≤ G := fun x => enorm_le_coe.1 (hG x)
  replace hΛ : ∀ x, ‖v x‖ ≤ Λ := fun x => enorm_le_coe.1 (hΛ x)
  obtain ⟨b, hb, hb'⟩ : ∃ b ≥ 0, ∀ p q, ‖β p q‖ ≤ b * ‖p‖ * ‖q‖ :=
    ⟨_, ContinuousLinearMap.opNorm_nonneg _, β.toContinuousBilinearMap.le_opNorm₂⟩
  have hs : 0 ≤ ∑ i, ‖γ i‖ * |Λ'| := by positivity
  obtain ⟨ε, hε, h1⟩ := h.exists_norm_le_of_eLpNorm_le hγ isCompact_univ isOpen_univ subset_rfl
    (B := G + (∑ i, ‖γ i‖ * |Λ'|) + 2 * b * (1 + Λ ^ 2)) (by positivity) one_pos
  refine ⟨ε, hε, fun m => ?_⟩
  obtain ⟨C, hC⟩ := exists_eLpNorm_orderSize_le hE h hγ hβ hg (1 + Λ) (m + 4)
  obtain ⟨D, hD⟩ := F.exists_orderSize_le_eLpNorm isCompact_univ interior_univ.ge m
  refine ⟨D * C, fun u hu hu' h2 x => ?_⟩
  have h3 := h1 (fun x => u x - v x) (fun x _ => (hu.sub hv).isSmoothAt x) (fun x _ => ?_)
    (by rwa [Measure.restrict_univ])
  · have h4 := hD u hu x (mem_univ x)
    rw [Measure.restrict_univ, hE] at h4
    refine h4.trans ((mul_le_mul' le_rfl (hC u hu hu' fun y => enorm_le_coe.2 ?_)).trans_eq
      (ENNReal.coe_mul D C).symm)
    exact (norm_le_norm_sub_add (u y) (v y)).trans (add_le_add (h3 y (mem_univ y)) (hΛ y))
  · have h4 : ∑ i, γ i (F.deriv i (fun x => u x - v x) x) =
        g x + β (u x) (u x) - ∑ i, γ i (F.deriv i v x) := by
      simp only [F.deriv_sub (hu.isDiffAt x) (hv.isDiffAt x), map_sub, Finset.sum_sub_distrib, hu']
    have h5 : ‖∑ i, γ i (F.deriv i v x)‖ ≤ ∑ i, ‖γ i‖ * |Λ'| := norm_sum_le_of_le _ fun i _ =>
      (γ i).le_opNorm_of_le ((hΛ' x (mem_univ x) i).trans (le_abs_self Λ'))
    have h6 : ‖u x‖ ≤ ‖u x - v x‖ + Λ := (norm_le_norm_sub_add (u x) (v x)).trans
      (add_le_add le_rfl (hΛ x))
    rw [h4]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add (hG x) (hb' _ _))) h5).trans ?_)
    have h8 : b * ‖u x‖ * ‖u x‖ ≤ 2 * b * (1 + Λ ^ 2) * (1 + ‖u x - v x‖ + ‖u x - v x‖ ^ 2) := by
      have h9 : ‖u x‖ * ‖u x‖ ≤ 2 * ((1 + Λ ^ 2) * (1 + ‖u x - v x‖ + ‖u x - v x‖ ^ 2)) := by
        have h10 : 0 ≤ Λ ^ 2 * (‖u x - v x‖ + ‖u x - v x‖ ^ 2) := by positivity
        nlinarith [mul_self_le_mul_self (norm_nonneg (u x)) h6, norm_nonneg (u x - v x),
          sq_nonneg (‖u x - v x‖ - Λ)]
      nlinarith [mul_le_mul_of_nonneg_left h9 hb]
    have h9 : (1 : ℝ) ≤ 1 + ‖u x - v x‖ + ‖u x - v x‖ ^ 2 := by
      have := norm_nonneg (u x - v x)
      nlinarith
    nlinarith [mul_nonneg G.2 (sub_nonneg.2 h9), mul_nonneg hs (sub_nonneg.2 h9)]

end FurtherProofs.InstantonKnot.IsParallelSymbol
