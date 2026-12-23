/-
Families of solutions near a connection over a cylinder decay exponentially.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.DecayingMean
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.NearDecay
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.NearOrders

/-!
# Families of solutions near a connection

Let `A` be a connection over the cylinder of a closed three-manifold with bounded derivatives, which
tends to non-degenerate connections at both ends.  The small solutions of the equation near `A`
decay exponentially, with constants that depend on `A` alone.  So a family of them which is smooth
in the mean is smooth, and decays with all its derivatives in the parameter and the point.

## Main definition

* `FurtherProofs.InstantonKnot.SliceTerm.HasNondegenerateEnds S A`: the conditions on `A`.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.HasNondegenerateEnds.exists_decay`: single solutions.
* `FurtherProofs.InstantonKnot.SliceTerm.HasNondegenerateEnds.exists_isDecayingFamily`: families.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  [I.Boundaryless] [T2Space N] [CompactSpace N] {S : SliceTerm F} {A : ℝ × N → FormSpace}

variable (S) in
/-- The connection `A` over the cylinder has bounded derivatives of all orders and tends to
non-degenerate connections at both ends. -/
structure SliceTerm.HasNondegenerateEnds (A : ℝ × N → FormSpace) : Prop where
  isConnection : F.cylinder.IsConnection A
  orderSize_le (m : ℕ) : ∃ K : ℝ≥0, ∀ p, F.cylinder.forms.orderSize m A p ≤ K
  exists_end (σ : ℝ) : |σ| = 1 → ∃ (X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (hX : F.IsConnection X),
    (∀ v, S.hessian hX v = 0 → v = 0) ∧
      ∀ η > 0, ∃ R, ∀ p : ℝ × N, R < σ * p.1 → ‖A p - headForm 3 ℍ[ℝ] (X p.2)‖ ≤ η

namespace SliceTerm.HasNondegenerateEnds

variable (hA : S.HasNondegenerateEnds A)
include hA

/-- Decay at one end. -/
private theorem exists_decay_end {σ : ℝ} (hσ : |σ| = 1) : ∃ η > 0, ∃ δ > 0, ∃ C : ℝ, ∀ a,
    S.IsNearSolution A a → (∀ p, ‖a p‖ ≤ η) → eLpNorm a 2 T.cylinder.volume ≤ 1 →
      ∀ p : ℝ × N, 0 ≤ σ * p.1 → ‖a p‖ ≤ C * Real.exp (-δ * |p.1|) := by
  obtain ⟨X, hX, hker, hR⟩ := hA.exists_end σ hσ
  obtain ⟨η, hη, δ, hδ, C, hC⟩ := S.exists_exp_decay_of_isNearSolution hX hker
  obtain ⟨R, hR⟩ := hR η hη
  refine ⟨η, hη, δ, hδ, (|C| + η) * Real.exp (δ * R), fun a ha haη ha2 p hp => ?_⟩
  have h1 : |p.1| = σ * p.1 := by rw [← abs_of_nonneg hp, abs_mul, hσ, one_mul]
  have h2 : Real.exp (δ * R) * Real.exp (-δ * |p.1|) = Real.exp (-δ * (σ * p.1 - R)) := by
    rw [← Real.exp_add, h1]
    ring_nf
  rw [mul_assoc, h2]
  rcases lt_or_ge R (σ * p.1) with h3 | h3
  · refine (hC A a σ R hσ hA.isConnection ha (fun q hq => ⟨hR q hq, haη q⟩) ha2 p h3).trans ?_
    gcongr
    exact (le_abs_self C).trans (le_add_of_nonneg_right hη.le)
  · refine (haη p).trans ((le_add_of_nonneg_left (abs_nonneg C)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_)))
    nlinarith

/-- **Solutions near `A` decay exponentially**, with constants that depend on `A` only. -/
theorem exists_decay {κ : ℝ≥0} (hκ : 0 < κ) : ∃ ε : ℝ≥0, 0 < ε ∧ ∃ δ > 0, ∃ C : ℝ, ∀ a,
    S.IsNearSolution A a → eLpNorm a 4 T.cylinder.volume ≤ ε →
      eLpNorm a 2 T.cylinder.volume ≤ 1 →
        ∀ p : ℝ × N, ‖a p‖ ≤ κ ∧ ‖a p‖ ≤ C * Real.exp (-δ * |p.1|) := by
  obtain ⟨K, hK⟩ := hA.orderSize_le 0
  obtain ⟨η₁, hη₁, δ₁, hδ₁, C₁, h₁⟩ := hA.exists_decay_end (σ := 1) (by simp)
  obtain ⟨η₂, hη₂, δ₂, hδ₂, C₂, h₂⟩ := hA.exists_decay_end (σ := -1) (by simp)
  obtain ⟨ε, hε, h⟩ := S.exists_norm_le_of_isNearSolution K (δ := min κ (min η₁ η₂))
    (lt_min hκ (lt_min hη₁ hη₂))
  refine ⟨ε, hε, min δ₁ δ₂, lt_min hδ₁ hδ₂, max |C₁| |C₂|, fun a ha ha4 ha2 p => ?_⟩
  have h3 := h A a hA.isConnection (fun p => ?_) ha ha4
  · refine ⟨(h3 p).trans (min_le_left _ _), ?_⟩
    rcases le_total 0 p.1 with hp | hp
    · refine (h₁ a ha (fun p => (h3 p).trans ((min_le_right _ _).trans (min_le_left _ _))) ha2 p
        (by simpa using hp)).trans (mul_le_mul ((le_abs_self _).trans (le_max_left _ _)) ?_
          (Real.exp_pos _).le (by positivity))
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (abs_nonneg _)
    · refine (h₂ a ha (fun p => (h3 p).trans ((min_le_right _ _).trans (min_le_right _ _))) ha2 p
        (by simpa using hp)).trans (mul_le_mul ((le_abs_self _).trans (le_max_right _ _)) ?_
          (Real.exp_pos _).le (by positivity))
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (abs_nonneg _)
  · have h4 := hK p
    rw [MetricBundle.orderSize_zero] at h4
    exact enorm_le_coe.1 h4

/-- **Families of solutions near `A`** which are smooth in the mean decay exponentially with all
derivatives. -/
theorem exists_isDecayingFamily (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {κ : ℝ≥0} (hκ : 0 < κ) : ∃ ε : ℝ≥0, 0 < ε ∧
      ∀ (U : Set P) (w : P → ℝ × N → FormSpace) (G : P → Lp FormSpace 2 T.cylinder.volume),
        IsOpen U → ContDiffOn ℝ ∞ G U →
        (∀ s ∈ U, G s =ᵐ[T.cylinder.volume] w s ∧ S.IsNearSolution A (w s) ∧
          eLpNorm (w s) 4 T.cylinder.volume ≤ ε ∧ eLpNorm (w s) 2 T.cylinder.volume ≤ 1) →
          (F.prod F.forms).IsDecayingFamily U (fun s p => (consForm 3 ℍ[ℝ]).symm (w s p)) ∧
            ∀ s ∈ U, ∀ p, ‖w s p‖ ≤ κ := by
  obtain ⟨ε, hε, δ, hδ, C, h⟩ := hA.exists_decay hκ
  refine ⟨ε, hε, fun U w G hU hG hw => ⟨?_, fun s hs p =>
    (h _ (hw s hs).2.1 (hw s hs).2.2.1 (hw s hs).2.2.2 p).1⟩⟩
  have hj := F.isParallel_consForm.symm
  let L := (consForm 3 ℍ[ℝ]).symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine (F.prod F.forms).isDecayingFamily_of_contDiffOn_Lp hU
    (fun s hs => hj.isSmooth (hw s hs).2.1.isConnection.1) (fun s hs => ⟨C, δ, hδ, ?_⟩)
    (fun s hs m => ?_) ((L.compLpL 2 T.cylinder.volume).contDiff.comp_contDiffOn hG)
    fun s hs => ?_
  · filter_upwards [hU.mem_nhds hs] with s' hs' p
    obtain ⟨-, h1, h4, h2⟩ := hw s' hs'
    exact (LinearIsometryEquiv.norm_map _ _).trans_le (h _ h1 h4 h2 p).2
  · choose K hK using hA.orderSize_le
    obtain ⟨B, hB⟩ :=
      S.exists_orderSize_le_of_isNearSolution m (κ + ∑ i ∈ Finset.range (m + 1), K i)
    refine ⟨B, ?_⟩
    filter_upwards [hU.mem_nhds hs] with s' hs' p
    obtain ⟨-, h1, h4, h2⟩ := hw s' hs'
    refine (hj.orderSize_le (fun v => (LinearIsometryEquiv.norm_map _ _).le) m
      h1.isConnection.1 p).trans (hB A _ hA.isConnection (fun i hi p => (hK i p).trans ?_) h1
        (fun p => (h _ h1 h4 h2 p).1.trans ?_) p)
    · exact ENNReal.coe_le_coe.2 ((Finset.single_le_sum (f := K) (fun _ _ => zero_le)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).trans le_add_self)
    · exact_mod_cast le_self_add
  · filter_upwards [L.coeFn_compLp (G s), (hw s hs).1] with p h1 h2
    exact h1.trans (congrArg L h2)

end SliceTerm.HasNondegenerateEnds

end FurtherProofs.InstantonKnot
