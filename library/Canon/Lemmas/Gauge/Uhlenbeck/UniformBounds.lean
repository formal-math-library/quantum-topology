/-
Bounds on covariant derivatives, uniform in a parameter, for smooth families of periodic forms.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.Family
import Canon.Lemmas.Gauge.Uhlenbeck.GaugeAction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform bounds for smooth families

A jointly smooth family of periodic data has its covariant derivatives of each order bounded
uniformly on compact sets of parameters, and uniformly small near a diagonal where it vanishes.
These give a step in time that is the same along the whole path of connection forms.

## Main results

* `Gauge.Uhlenbeck.exists_covBound`: uniform bounds on a compact set of parameters.
* `Gauge.Uhlenbeck.exists_covBound_lt_of_diagonal`: uniform smallness near the diagonal.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Gauge.Uhlenbeck

variable {𝔹 : Type*} [CStarAlgebra 𝔹]

/-- A bound on covariant derivatives holds with every larger constant. -/
theorem CovBound.mono {A : Fin 4 → (Fin 4 → ℝ) → 𝔹} {k : ℕ} {X : (Fin 4 → ℝ) → 𝔹} {M M' : ℝ}
    (h : CovBound A k X M) (hM : M ≤ M') : CovBound A k X M' := by
  induction k generalizing X with
  | zero => exact fun x => (h x).trans hM
  | succ k ih => exact ⟨fun x => (h.1 x).trans hM, fun i => ih (h.2 i)⟩

/-- A periodic function takes the value at the fractional part of the point. -/
theorem Periodic.apply_fractVec {V : Type*} {f : (Fin 4 → ℝ) → V} (hf : Periodic f)
    (x : Fin 4 → ℝ) : f (fractVec x) = f x := by
  conv_rhs => rw [show x = fractVec x + fun j => ((⌊x j⌋ : ℤ) : ℝ) from
    funext fun j => (Int.fract_add_floor (x j)).symm]
  exact (hf (fractVec x) fun j => ⌊x j⌋).symm

/-- The fractional part of a point lies in the unit cube. -/
theorem fractVec_mem_cube (x : Fin 4 → ℝ) : fractVec x ∈ cube :=
  ⟨fun j => Int.fract_nonneg (x j), fun j => (Int.fract_lt_one (x j)).le⟩

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {A : Q → Fin 4 → (Fin 4 → ℝ) → 𝔹} {X : Q → (Fin 4 → ℝ) → 𝔹}

/-- The partial derivatives of a jointly smooth family form a jointly smooth family. -/
theorem contDiff_pd_uncurry {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : Q → (Fin 4 → ℝ) → W} (hf : ContDiff ℝ ∞ fun z : Q × (Fin 4 → ℝ) => f z.1 z.2)
    (i : Fin 4) : ContDiff ℝ ∞ fun z : Q × (Fin 4 → ℝ) => pd i (f z.1) z.2 :=
  (ContDiff.fderiv (f := fun (z : Q × (Fin 4 → ℝ)) y => f z.1 y)
    (hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd
    (le_of_eq (by rfl))).clm_apply contDiff_const

/-- The covariant derivatives of a jointly smooth family form a jointly smooth family. -/
theorem contDiff_covD_uncurry
    (hA : ∀ i, ContDiff ℝ ∞ fun z : Q × (Fin 4 → ℝ) => A z.1 i z.2)
    (hX : ContDiff ℝ ∞ fun z : Q × (Fin 4 → ℝ) => X z.1 z.2) (i : Fin 4) :
    ContDiff ℝ ∞ fun z : Q × (Fin 4 → ℝ) => covD (A z.1) i (X z.1) z.2 :=
  (contDiff_pd_uncurry hX i).add (((hA i).mul hX).sub (hX.mul (hA i)))

/-- A slice of a jointly smooth family is smooth. -/
theorem contDiff_slice {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : Q → (Fin 4 → ℝ) → W} (hf : ContDiff ℝ ∞ fun z : Q × (Fin 4 → ℝ) => f z.1 z.2) (q : Q) :
    ContDiff ℝ ∞ (f q) :=
  hf.comp (contDiff_prodMk_right q)

/-- On a compact set of parameters the covariant derivatives of order at most `k` of a jointly
smooth periodic family have a common bound. -/
theorem exists_covBound {S : Set Q} (hS : IsCompact S)
    (hA : ∀ i, ContDiff ℝ ∞ fun z : Q × (Fin 4 → ℝ) => A z.1 i z.2)
    (hAp : ∀ q i, Periodic (A q i)) (k : ℕ)
    (hX : ContDiff ℝ ∞ fun z : Q × (Fin 4 → ℝ) => X z.1 z.2) (hXp : ∀ q, Periodic (X q)) :
    ∃ K, ∀ q ∈ S, CovBound (A q) k (X q) K := by
  induction k generalizing X with
  | zero =>
    obtain ⟨K, hK⟩ := (hS.prod (isCompact_cube)).exists_bound_of_continuousOn
      hX.continuous.continuousOn
    exact ⟨K, fun q hq x => by
      rw [← (hXp q).apply_fractVec]
      exact hK (q, fractVec x) ⟨hq, fractVec_mem_cube x⟩⟩
  | succ k ih =>
    obtain ⟨K, hK⟩ := (hS.prod (isCompact_cube)).exists_bound_of_continuousOn
      hX.continuous.continuousOn
    choose K' hK' using fun i => ih (X := fun q => covD (A q) i (X q))
      (contDiff_covD_uncurry hA hX i) fun q => (smoothPeriodic_covD (A := A q)
        (fun j => ⟨contDiff_slice (f := fun q => A q j) (hA j) q, hAp q j⟩) ⟨contDiff_slice hX q, hXp q⟩ i).2
    refine ⟨max K (∑ i, max (K' i) 0), fun q hq => ⟨fun x => ?_, fun i => (hK' i q hq).mono ?_⟩⟩
    · rw [← (hXp q).apply_fractVec]
      exact (hK (q, fractVec x) ⟨hq, fractVec_mem_cube x⟩).trans (le_max_left _ _)
    · exact ((le_max_left _ _).trans (Finset.single_le_sum (f := fun j => max (K' j) 0)
        (fun j _ => le_max_right _ _) (Finset.mem_univ i))).trans (le_max_right _ _)

/-- A jointly continuous periodic family which vanishes on the diagonal of the unit square is
uniformly small near it. -/
theorem exists_norm_le_of_diagonal {X : ℝ × ℝ → (Fin 4 → ℝ) → 𝔹}
    (hX : Continuous fun z : (ℝ × ℝ) × (Fin 4 → ℝ) => X z.1 z.2) (hXp : ∀ q, Periodic (X q))
    (h0 : ∀ t x, X (t, t) x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ h > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, |s - t| ≤ h → ∀ x, ‖X (t, s) x‖ ≤ ε := by
  have hK : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ (cube : Set (Fin 4 → ℝ))) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_cube
  obtain ⟨δ, hδ, hδX⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hX.continuousOn) ε hε
  refine ⟨δ / 2, by linarith, fun t ht s hs hts x => ?_⟩
  rw [← (hXp _).apply_fractVec]
  have h := hδX ((t, s), fractVec x) ⟨⟨ht, hs⟩, fractVec_mem_cube x⟩
    ((t, t), fractVec x) ⟨⟨ht, ht⟩, fractVec_mem_cube x⟩ (by
      simp only [Prod.dist_eq, dist_self, Real.dist_eq]
      simp only [max_lt_iff, hδ, true_and, and_true]
      linarith)
  simpa [h0, dist_eq_norm] using h.le

/-- A jointly smooth periodic family which vanishes on the diagonal of the unit square has all
covariant derivatives of order at most `k` uniformly small near it. -/
theorem exists_covBound_lt_of_diagonal {A : ℝ → Fin 4 → (Fin 4 → ℝ) → 𝔹}
    (hA : ∀ i, ContDiff ℝ ∞ fun z : ℝ × (Fin 4 → ℝ) => A z.1 i z.2)
    (hAp : ∀ t i, Periodic (A t i)) (k : ℕ) {X : ℝ × ℝ → (Fin 4 → ℝ) → 𝔹}
    (hX : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × (Fin 4 → ℝ) => X z.1 z.2)
    (hXp : ∀ q, Periodic (X q)) (h0 : ∀ t x, X (t, t) x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ h > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, |s - t| ≤ h →
      CovBound (A t) k (X (t, s)) ε := by
  induction k generalizing X with
  | zero =>
    obtain ⟨h, hh, hX'⟩ := exists_norm_le_of_diagonal hX.continuous hXp h0 hε
    exact ⟨h, hh, fun t ht s hs hts => hX' t ht s hs hts⟩
  | succ k ih =>
    obtain ⟨h, hh, hX'⟩ := exists_norm_le_of_diagonal hX.continuous hXp h0 hε
    have hAq : ∀ i, ContDiff ℝ ∞ fun z : (ℝ × ℝ) × (Fin 4 → ℝ) => A z.1.1 i z.2 := fun i =>
      (hA i).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    choose h' hh' hX'' using fun i => ih (X := fun q => covD (A q.1) i (X q))
      (contDiff_covD_uncurry (A := fun q : ℝ × ℝ => A q.1) hAq hX i)
      (fun q => (smoothPeriodic_covD (A := A q.1)
        (fun j => ⟨contDiff_slice (f := fun t => A t j) (hA j) q.1, hAp q.1 j⟩)
        ⟨contDiff_slice hX q, hXp q⟩ i).2)
      (fun t x => by
        have hz : X (t, t) = fun _ => 0 := funext (h0 t)
        simp [covD, pd, hz])
    refine ⟨min h (Finset.univ.inf' Finset.univ_nonempty h'), lt_min hh ?_,
      fun t ht s hs hts => ⟨hX' t ht s hs (hts.trans (min_le_left _ _)),
        fun i => hX'' i t ht s hs (hts.trans ((min_le_right _ _).trans
          (Finset.inf'_le _ (Finset.mem_univ i))))⟩⟩
    exact (Finset.lt_inf'_iff _).2 fun i _ => hh' i

end Gauge.Uhlenbeck
