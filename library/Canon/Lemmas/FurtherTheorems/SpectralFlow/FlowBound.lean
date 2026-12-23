/-
The Lieb–Robinson bound of the flow of an interaction, with the norm of the interaction.
-/
import Canon.Lemmas.LatticeDynamics.LiebRobinson
import Canon.Lemmas.FurtherTheorems.SpectralFlow.ClampedPropagator
import Canon.Lemmas.Quantum.Lattice.FiniteVolumeFlow
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet
import Canon.StandardForms.SpectralFlow

/-!
# The Lieb–Robinson bound with the norm of the interaction

A time-dependent interaction of finite norm `N` for a decay function `F` with convolution constant
`C` generates flows in finite volumes whose commutators obey the Lieb–Robinson bound with the factor
`(exp (2 N C |t - s|) - 1) / C`, and so does every limit of these flows in infinite volume.

* `FurtherTheorems.SpectralFlow.sum_iSup_le_interactionNorm`: pair sums of an interaction.
* `FurtherTheorems.SpectralFlow.norm_commutator_propagator_le`: the bound in finite volumes.
* `FurtherTheorems.SpectralFlow.norm_commutator_limit_le`: the bound of the limits.
-/

open Filter Set Topology Quantum.Lattice Quantum.SpectralFlow StandardForms.SpectralFlow
open LatticeDynamics hiding volumeHamiltonian
open scoped CStarAlgebra ENNReal

namespace FurtherTheorems.SpectralFlow

section Norm

variable {V : Type*} [DecidableEq V] [PseudoMetricSpace V] {d : V → ℕ} {κ : Type*} {F : ℝ → ℝ}
  {S : Set κ} {Φ : κ → ∀ X : Finset V, VolumeOp d X}

/-- The largest norms of the terms through two sites sum to at most the norm times the decay. -/
theorem tsum_iSup_le_interactionNorm {x y : V} (hF : 0 < F (dist x y)) :
    ∑' X : {X : Finset V // x ∈ X ∧ y ∈ X}, ⨆ s ∈ S, ‖Φ s X.1‖ₑ ≤
      interactionNorm F S Φ * ENNReal.ofReal (F (dist x y)) := by
  have h0 : ENNReal.ofReal (F (dist x y)) ≠ 0 := (ENNReal.ofReal_pos.2 hF).ne'
  rw [← ENNReal.div_le_iff h0 ENNReal.ofReal_ne_top]
  exact le_iSup₂_of_le x y le_rfl

/-- The largest norm of a term on a set with a site is finite. -/
theorem iSup_enorm_ne_top (hF : 0 < F 0) (hN : interactionNorm F S Φ ≠ ⊤) {X : Finset V}
    (hX : X.Nonempty) : ⨆ s ∈ S, ‖Φ s X‖ₑ ≠ ⊤ := by
  obtain ⟨x, hx⟩ := hX
  have h := tsum_iSup_le_interactionNorm (S := S) (Φ := Φ) (x := x) (y := x)
    (by rwa [dist_self])
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hN ENNReal.ofReal_ne_top)
    ((ENNReal.le_tsum (⟨X, hx, hx⟩ : {X : Finset V // x ∈ X ∧ x ∈ X})).trans h)

/-- Pair sums of an interaction of finite norm, as real numbers. -/
theorem sum_iSup_le_interactionNorm (hF : ∀ r, 0 ≤ r → 0 < F r) (hN : interactionNorm F S Φ ≠ ⊤)
    (x y : V) (T : Finset (Finset V)) (hT : ∀ X ∈ T, x ∈ X ∧ y ∈ X) :
    ∑ X ∈ T, (⨆ s ∈ S, ‖Φ s X‖ₑ).toReal ≤ (interactionNorm F S Φ).toReal * F (dist x y) := by
  have hpos := hF _ (dist_nonneg (x := x) (y := y))
  rw [← ENNReal.toReal_sum fun X hX => iSup_enorm_ne_top (hF 0 le_rfl) hN ⟨x, (hT X hX).1⟩,
    ← ENNReal.toReal_ofReal hpos.le, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hN ENNReal.ofReal_ne_top)
    (le_trans ?_ (tsum_iSup_le_interactionNorm hpos))
  rw [← Finset.sum_attach]
  refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum
    (T.attach.map ⟨fun X => (⟨X.1, hT X.1 X.2⟩ : {X : Finset V // x ∈ X ∧ y ∈ X}),
      fun _ _ h => Subtype.ext (congrArg (fun X => X.1) h)⟩))
  rw [Finset.sum_map]
  rfl

/-- The norm does not see the sign of the terms. -/
theorem interactionNorm_neg (F : ℝ → ℝ) (S : Set κ) (Φ : κ → ∀ X : Finset V, VolumeOp d X) :
    interactionNorm F S (fun s X => -Φ s X) = interactionNorm F S Φ := by
  simp only [interactionNorm, enorm_neg]

omit [PseudoMetricSpace V] in
/-- The Hamiltonian of the negative of an interaction. -/
theorem volumeHamiltonian_neg (Φ : ∀ X : Finset V, VolumeOp d X) (Λ : Finset V) :
    volumeHamiltonian (fun X => -Φ X) Λ = -volumeHamiltonian Φ Λ := by
  simp only [volumeHamiltonian, ← includeHom_apply, map_neg, Finset.sum_neg_distrib]

/-- A term on a set with a site is bounded by its largest norm. -/
theorem norm_le_toReal_iSup (hF : 0 < F 0) (hN : interactionNorm F S Φ ≠ ⊤) {X : Finset V}
    (hX : X.Nonempty) {s : κ} (hs : s ∈ S) : ‖Φ s X‖ ≤ (⨆ s ∈ S, ‖Φ s X‖ₑ).toReal := by
  rw [← toReal_enorm]
  exact ENNReal.toReal_mono (iSup_enorm_ne_top hF hN hX)
    (le_iSup₂_of_le (f := fun s (_ : s ∈ S) => ‖Φ s X‖ₑ) s hs le_rfl)

end Norm

section Bound

variable {V : Type*} [DecidableEq V] [PseudoMetricSpace V] {d : V → ℕ} {F : ℝ → ℝ}
  (hF : ∀ r, 0 ≤ r → 0 < F r) {C : ℝ} (hC : 0 < C)
  (hconv : ∀ (x y : V) (T : Finset V),
    ∑ z ∈ T, F (dist x z) * F (dist z y) ≤ C * F (dist x y))
  {Ψ : ℝ → ∀ X : Finset V, VolumeOp d X}
  (hsa : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Ψ s X))
  (hcont : ∀ X, ContinuousOn (fun s => Ψ s X) (Icc 0 1))
  (hN : interactionNorm F (Icc (0 : ℝ) 1) Ψ ≠ ⊤)
include hF hC hconv hsa hcont hN

/-- **The Lieb–Robinson bound in a finite volume**, with the norm of the interaction and the
convolution constant of the decay function. -/
theorem norm_commutator_propagator_le {Λ : Finset V} {s : ℝ} {U : ℝ → VolumeOp d Λ}
    (hU : IsPropagator (fun r => volumeHamiltonian (Ψ r) Λ) s U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {X Y : Finset V} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hXY : Disjoint X Y) (a : VolumeOp d X)
    (b : VolumeOp d Y) :
    ‖star (U t) * includeOp hX a * U t * includeOp hY b -
        includeOp hY b * (star (U t) * includeOp hX a * U t)‖ ≤
      2 * ‖a‖ * ‖b‖ * min 1
        ((Real.exp (2 * (interactionNorm F (Icc (0 : ℝ) 1) Ψ).toReal * C * |t - s|) - 1) / C *
          ∑ x ∈ X, ∑ y ∈ Y, F (dist x y)) := by
  classical
  set N := (interactionNorm F (Icc (0 : ℝ) 1) Ψ).toReal
  have hinc : ∀ {X : Finset V} (h : X ⊆ Λ) (c : VolumeOp d X), ‖includeOp h c‖ ≤ ‖c‖ :=
    fun h c => by rw [← includeHom_apply]; exact NonUnitalStarAlgHom.norm_apply_le _ c
  have hD : ContinuousOn (fun r => volumeHamiltonian (Ψ r) Λ) (Icc 0 1) := by
    simp only [volumeHamiltonian, ← includeHom_apply]
    exact continuousOn_finsetSum _ fun X _ =>
      (map_continuous (includeHom (Finset.mem_powerset.1 X.2))).comp_continuousOn (hcont X)
  have hDsa : ∀ r ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (volumeHamiltonian (Ψ r) Λ) := fun r hr =>
    isSelfAdjoint_volumeHamiltonian Λ (hsa r hr)
  obtain ⟨V', hV1, hVu, hV, -, -, -, hVeq⟩ := exists_isPropagator_extend hD hDsa
  rw [hVeq s U hU ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
    (hinc hX a) zero_le_two) (hinc hY b) (norm_nonneg _) (by positivity)) ?_)
  swap
  · refine le_min zero_le_one (mul_nonneg (div_nonneg (sub_nonneg.2 (Real.one_le_exp ?_)) hC.le)
      (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => (hF _ dist_nonneg).le))
    have : 0 ≤ N := ENNReal.toReal_nonneg
    positivity
  rw [mul_min_of_nonneg _ _ (by positivity), le_min_iff, mul_one]
  constructor
  · refine (norm_commutator_le _ _).trans ?_
    gcongr
    exact norm_star_mul_mul_le (hVu s t) _
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont ∅)
  set β : Λ.powerset → ℝ := fun X =>
    if X.1.Nonempty then (⨆ s ∈ Icc (0 : ℝ) 1, ‖Ψ s X‖ₑ).toReal else B₀ with hβ
  refine norm_commutator_evolution_le (isLocalNet_volumeNet Λ).commute
    (S := fun X : Λ.powerset => X.1)
    (Φ := fun X r => includeOp (Finset.mem_powerset.1 X.2) (Ψ (clamp r) X))
    (fun X r => includeOp_mem_volumeNet _ _) (fun X r => ?_) (fun X => ?_) (b := β)
    (fun X r => ?_) (hV1 s) (hVu s) (fun r => hV s r) (F := fun x y => F (dist x y))
    (fun x y => (hF _ dist_nonneg).le) hC hconv ENNReal.toReal_nonneg (fun x y => ?_) hXY
    (includeOp_mem_volumeNet hX a) (includeOp_mem_volumeNet hY b) t
  · rw [← includeHom_apply]
    exact (hsa _ (clamp_mem r) _).map _
  · simp only [← includeHom_apply]
    exact (map_continuous _).comp ((hcont X).comp_continuous continuous_clamp clamp_mem)
  · refine (hinc _ _).trans ?_
    simp only [hβ]
    split_ifs with h
    · exact norm_le_toReal_iSup (hF 0 le_rfl) hN h (clamp_mem r)
    · obtain ⟨X, hXΛ⟩ := X
      obtain rfl : X = ∅ := Finset.not_nonempty_iff_eq_empty.1 h
      exact hB₀ _ (clamp_mem r)
  · refine le_trans (le_of_eq ?_) (sum_iSup_le_interactionNorm hF hN x y
      (Λ.powerset.filter fun X => x ∈ X ∧ y ∈ X) fun X hX => (Finset.mem_filter.1 hX).2)
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_coe_sort Λ.powerset fun X =>
      if x ∈ X ∧ y ∈ X then (⨆ s ∈ Icc (0 : ℝ) 1, ‖Ψ s X‖ₑ).toReal else 0]
    refine Finset.sum_congr rfl fun X _ => ?_
    split_ifs with h
    · exact if_pos ⟨x, h.1⟩
    · rfl

/-- **The Lieb–Robinson bound in infinite volume.** A limit of evolved local observables along
volumes growing to the whole space obeys the bound of the finite volumes. -/
theorem norm_commutator_limit_le {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)
    {Λ : ℕ → Finset V} (hΛ : Tendsto Λ atTop atTop) {s : ℝ} {U : ∀ n, ℝ → VolumeOp d (Λ n)}
    (hU : ∀ n, IsPropagator (fun r => volumeHamiltonian (Ψ r) (Λ n)) s (U n)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {X Y : Finset V} (hXY : Disjoint X Y) (a : VolumeOp d X)
    (b : VolumeOp d Y) {e : A}
    (he : Tendsto (fun n => star (ι (Λ n) (U n t)) * ι X a * ι (Λ n) (U n t)) atTop (𝓝 e)) :
    ‖e * ι Y b - ι Y b * e‖ ≤ 2 * ‖a‖ * ‖b‖ * min 1
      ((Real.exp (2 * (interactionNorm F (Icc (0 : ℝ) 1) Ψ).toReal * C * |t - s|) - 1) / C *
        ∑ x ∈ X, ∑ y ∈ Y, F (dist x y)) := by
  refine le_of_tendsto ((he.mul_const (ι Y b)).sub (he.const_mul (ι Y b))).norm ?_
  filter_upwards [hΛ.eventually_ge_atTop (X ∪ Y)] with n hn
  have hX : X ⊆ Λ n := Finset.subset_union_left.trans hn
  have hY : Y ⊆ Λ n := Finset.subset_union_right.trans hn
  rw [← hι.apply_includeOp hX, ← hι.apply_includeOp hY, ← map_star, ← map_mul, ← map_mul,
    ← map_mul, ← map_mul, ← map_sub, hι.norm_apply]
  exact norm_commutator_propagator_le hF hC hconv hsa hcont hN (hU n) ht hX hY hXY a b

end Bound

end FurtherTheorems.SpectralFlow
