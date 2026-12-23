/-
The dimension of the limit of a sequence of monopoles.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.CommonLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.Limit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.Solution

/-!
# The dimension of a broken limit

The limit of a sequence of monopoles on a four-manifold with ends is a monopole.  Each trajectory
which is lost at an end lowers its dimension at least by one.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsBrokenLimit.exists_isAsymptotic_of_isSolution`:
  the limit.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsBrokenLimit.exists_limits`: the limit of
  solutions of one dimension.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsBrokenLimit.exists_isAsymptotic`: the classes of
  its limits.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsBrokenLimit.exists_classes`: its dimension.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory MonopoleFloer Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}
  {Λ Ψ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Ψ]
  {P : S.Family Λ} {C : Λ → (M → PairSpace) → Ψ}

namespace Ends.IsBrokenLimit

/-- **The limit of a sequence of solutions** solves the equation.  It tends at the ends to
`p k 1`. -/
theorem exists_isAsymptotic_of_isSolution [Finite κ] {z : ℕ → Λ × (M → PairSpace)}
    (hz : ∀ n, (P.problem C).IsSolution (z n)) {l₀ : Λ}
    (hl : Tendsto (fun n => (z n).1) atTop (𝓝 l₀)) {g : ℕ → M → ℂ} {a : M → PairSpace}
    (hg : S.TendstoGauge (fun n => (z n).2) g a) {t₀ : ℝ} {m : κ → ℕ}
    (h : W.IsBrokenLimit t₀ (fun n => gauge T (g n) (z n).2) a m) (hN : ∀ k, (N k).IsRegular) :
    (S.theory.IsField a ∧ (P.problem C).equation (l₀, a) = 0) ∧
      ∃ p : ∀ k, Fin (m k + 2) → MonopoleFloer.Field (N k).Slice,
        (∀ k, ∃ y τ w, (W.toEnd k).IsBrokenLimit t₀ (fun _ => ⊤) (fun n => gauge T (g n) (z n).2) y
          (m := m k) τ w (p k)) ∧ IsAsymptotic W.toEnd a fun k => p k 1 := by
  have hzs (n : ℕ) : S.pairs.IsSmooth (z n).2 := (hz n).isField.1
  choose y τ w p hk using h.isBrokenLimit
  have hua (q : M) : Tendsto (fun n => gauge T (g n) (z n).2 q) atTop (𝓝 (a q)) :=
    ((MetricBundle.convergesSmoothly_iff isOpen_univ (fun n x _ =>
      (isSmooth_gauge (hzs n) (hg.contMDiff n) (hg.norm_eq_one n)).isSmoothAt x)
        fun x _ => h.isSmooth.isSmoothAt x).1 h.convergesSmoothly q trivial).tendsto_apply
  have has : IsAsymptotic W.toEnd a fun k => p k 1 :=
    ⟨h.isSmooth, fun k => ⟨t₀, (hk k).exists_isAsymptotic hua (hN k)⟩⟩
  exact ⟨⟨⟨h.isSmooth, exists_norm_le_of_isAsymptotic W.isEndSystem h.isSmooth
    (fun k => ((hk k).isStationary (hN k) 0).smooth) has.2⟩, funext fun y =>
      P.equation_eq_zero hl hzs hg (.of_forall fun n => congrFun (hz n).equation_eq_zero y)⟩,
    p, fun k => ⟨y k, τ k, w k, hk k⟩, has⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] [NormedSpace ℝ Ψ] [FiniteDimensional ℝ Ψ]
  [Finite κ] (hP : P.HasRegularEnds W C) {x : ∀ k, (N k).CriticalClass} {d : ℤ}
  {z : ℕ → Λ × (M → PairSpace)}
  (hz : ∀ n, z n ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d)) {l₀ : Λ}
  (hl : Tendsto (fun n => (z n).1) atTop (𝓝 l₀)) {g : ℕ → M → ℂ} {a : M → PairSpace}
  (hg : S.TendstoGauge (fun n => (z n).2) g a) {t₀ : ℝ} {m : κ → ℕ}
  (h : W.IsBrokenLimit t₀ (fun n => gauge T (g n) (z n).2) a m)
include hz hl hg h

/-- **The limit of a sequence of solutions** is a solution.  It tends at the ends to `p k 1`, and
transforms of the members of the sequence tend to `p k (Fin.last _)`.  The dimension changes by the
flows between these pairs. -/
theorem exists_limits (hP' : P.HasRegularSlices W C) :
    ∃ p : ∀ k, Fin (m k + 2) → MonopoleFloer.Field (N k).Slice,
      ((P.problem C).IsSolution (l₀, a) ∧ IsAsymptotic W.toEnd a fun k => p k 1) ∧
      (∀ k, (∃ y τ w, (W.toEnd k).IsBrokenLimit t₀ (fun _ => ⊤) (fun n => gauge T (g n) (z n).2) y
        (m := m k) τ w (p k)) ∧ (x k).IsRepresentedBy (p k (Fin.last _))) ∧
      (∀ s : ∀ k, (N k).CriticalClass, (∀ k, (s k).IsRepresentedBy (p k 1)) →
        (l₀, a) ∈ (P.problem C).solutions (W.ofDimension (P.problem C) s
          (d + ∑ᶠ k, (W.toEnd k).flow (p k (Fin.last _)) (p k 1)))) ∧
      ∀ᶠ n in atTop, ∃ v, (IsAsymptotic W.toEnd v fun k => p k (Fin.last _)) ∧
        ((z n).1, v) ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d) := by
  have := Fintype.ofFinite κ
  obtain ⟨⟨haF, haE⟩, p, hk, has⟩ :=
    h.exists_isAsymptotic_of_isSolution (fun n => (hz n).1) hl hg hP'.isRegular
  choose y τ w hk using hk
  have hzs (n : ℕ) : S.pairs.IsSmooth (z n).2 := (hz n).1.isField.1
  set u : ℕ → M → PairSpace := fun n => gauge T (g n) (z n).2 with hu
  have hzu (n : ℕ) : IsGaugeEquivalent T (z n).2 (u n) :=
    ⟨g n, hg.contMDiff n, hg.norm_eq_one n, rfl⟩
  have hus (n : ℕ) : S.pairs.IsSmooth (u n) :=
    isSmooth_gauge (hzs _) (hg.contMDiff n) (hg.norm_eq_one n)
  have hpx (k : κ) : (x k).IsRepresentedBy (p k (Fin.last _)) :=
    (hk k).isRepresentedBy (hP'.isRegular k) hus fun n => (hzu n).mem_withLimits (hz n).2.1
  -- the limits of the members of the sequence
  obtain ⟨v, hv, hva, hvp, -⟩ := exists_common_limits W.isEndSystem hP'.isRegular h.pos hus
    h.isSmooth h.convergesSmoothly hk fun k => (hpx k).isMonopole.spinor_ne_zero
  have h1 : ∀ᶠ n in atTop, (IsAsymptotic W.toEnd (v n) fun k => p k (Fin.last _)) ∧
      ((z n).1, v n) ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d) := by
    filter_upwards [hvp] with n hn
    have h2 : IsAsymptotic W.toEnd (v n) fun k => p k (Fin.last _) :=
      ⟨(hv n).1, fun k => ⟨_, hn k⟩⟩
    have h3 := (W.isInvariant_ofDimension hP'.isCondition x d univ).mem_solutions
      (z := z n) ⟨(hz n).1, (hz n).2, trivial⟩ ⟨(hv n).1, exists_norm_le_of_isAsymptotic
        W.isEndSystem (hv n).1 (fun k => (hpx k).isMonopole.smooth) h2.2⟩
          ((equivalence_isGaugeEquivalent T).trans (hzu n) (hv n).2)
    exact ⟨h2, h3.1, h3.2.1⟩
  have haC : (P.problem C).condition l₀ a = 0 := by
    obtain ⟨K, hK, hKC⟩ := hP'.isCondition.exists_isCompact
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun η hη => ?_)
    obtain ⟨η', hη', h6⟩ := hKC l₀ a haF η hη
    obtain ⟨n, ⟨-, hn⟩, hn', hn''⟩ := (h1.and
      (((tendsto_iff_norm_sub_tendsto_zero.1 hl).eventually_lt_const hη').and
        (hva 0 K (subset_univ _) hK _ (ENNReal.ofReal_pos.2 (half_pos hη'))))).exists
    have h7 := h6 (z n).1 (v n) hn.1.isField hn' fun x hx => by
      have h8 := hn'' x hx
      rw [MetricBundle.orderSize_zero, ← ofReal_norm,
        ENNReal.ofReal_le_ofReal_iff (half_pos hη').le] at h8
      exact h8.trans_lt (half_lt_self hη')
    have h8 : C (z n).1 (v n) = 0 := hn.1.condition_eq_zero
    rw [h8, zero_sub, norm_neg] at h7
    rw [zero_add]
    exact h7.le
  refine ⟨p, ⟨⟨haF, haE, haC⟩, has⟩, fun k => ⟨⟨y k, τ k, w k, hk k⟩, hpx k⟩, fun s hs => ?_,
    h1.mono fun n hn => ⟨v n, hn⟩⟩
  obtain ⟨n, hn, hn'⟩ := h1.exists
  refine ⟨⟨haF, haE, haC⟩, has.mem_withLimits W.isEndSystem hs, ?_⟩
  · have h6 := Family.hasDimension_add_flow (τ := W.time) (Φ := W.toEnd) W.isEndSystem
      (l := (z n).1) (l' := l₀) (C := C) (C' := C) (d := d - finrank ℝ Λ + finrank ℝ Ψ)
      hP'.hasEnds.isAdapted (hP'.posDef _) hP'.hasEnds.isAdapted (hP'.posDef _) hP'.isCondition
      (fun k => (hP'.isRegular k).isNondegenerate (hpx k).isMonopole)
      (fun k => (hP'.isRegular k).isNondegenerate (hs k).isMonopole) hn has
        (by convert hn'.2.2 using 1; ring)
    have h7 : d - finrank ℝ Λ + finrank ℝ Ψ + ∑ k, (W.toEnd k).flow (p k (Fin.last _)) (p k 1) +
        finrank ℝ Λ - finrank ℝ Ψ = d + ∑ᶠ k, (W.toEnd k).flow (p k (Fin.last _)) (p k 1) := by
      rw [finsum_eq_sum_of_fintype]
      ring
    exact h7 ▸ h6

include hP

/-- **The classes of the limits** of the limit of a sequence of solutions. -/
theorem exists_isAsymptotic :
    ∃ (s : ∀ k, (N k).CriticalClass) (p : ∀ k, Fin (m k + 2) → MonopoleFloer.Field (N k).Slice),
      (l₀, a) ∈ (P.problem C).solutions (W.ofDimension (P.problem C) s
        (d + ∑ᶠ k, (W.toEnd k).flow (p k (Fin.last _)) (p k 1))) ∧
      (∀ k, (∃ y τ w, (W.toEnd k).IsBrokenLimit t₀ (fun _ => ⊤) (fun n => gauge T (g n) (z n).2) y
        (m := m k) τ w (p k)) ∧ (s k).IsRepresentedBy (p k 1) ∧
          (x k).IsRepresentedBy (p k (Fin.last _))) ∧
      (IsAsymptotic W.toEnd a fun k => p k 1) ∧ ∀ᶠ n in atTop, ∃ v,
        (IsAsymptotic W.toEnd v fun k => p k (Fin.last _)) ∧
          ((z n).1, v) ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d) := by
  obtain ⟨p, ⟨ha, has⟩, hk, hd, hv⟩ := h.exists_limits hz hl hg hP.toHasRegularSlices
  choose y τ w hb using fun k => (hk k).1
  have hp (k : κ) := (hb k).isStationary (hP.isRegular k) 0
  -- the limits are generators
  have hpa (k : κ) : p k 1 ∈ (N k).allowed :=
    hP.keepsAllowed l₀ a _ ⟨ha.isField, ha.equation_eq_zero, rfl⟩ has hp
      (fun k hk' => ((hb k).isGenerator (hP.isRegular k) (fun h0 => (h0.not_gt hk').elim)
        (fun _ => (hk k).2.isGenerator.mem_allowed) 0).mem_allowed) k
  choose s hs using fun k => ((hP.isRegular k).isGenerator (hp k) (hpa k)).exists_isRepresentedBy
  exact ⟨s, p, hd s hs, fun k => ⟨(hk k).1, hs k, (hk k).2⟩, has, hv⟩

/-- **The dimension of the limit.**  The end `k` loses trajectories from the limit `p k 1` of the
solution to the limit `p k (Fin.last _)` of the sequence, and the dimension changes by their
flows. -/
theorem exists_classes :
    ∃ (s : ∀ k, (N k).CriticalClass) (p : ∀ k, Fin (m k + 2) → MonopoleFloer.Field (N k).Slice),
      (l₀, a) ∈ (P.problem C).solutions (W.ofDimension (P.problem C) s
        (d + ∑ᶠ k, (W.toEnd k).flow (p k (Fin.last _)) (p k 1))) ∧
      ∀ k, (∃ y τ w, (W.toEnd k).IsBrokenLimit t₀ (fun _ => ⊤) (fun n => gauge T (g n) (z n).2) y
        (m := m k) τ w (p k)) ∧ (s k).IsRepresentedBy (p k 1) ∧
          (x k).IsRepresentedBy (p k (Fin.last _)) :=
  have ⟨s, p, hs, hp, _⟩ := h.exists_isAsymptotic hP hz hl hg
  ⟨s, p, hs, hp⟩

end Ends.IsBrokenLimit

end FurtherProofs.MonopoleKnot.SpincBundle
