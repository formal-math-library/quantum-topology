/-
Equations near one which keeps the allowed pairs keep them.
-/
import Canon.Lemmas.MonopoleFloer.Height
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.Dimension
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Paths

/-!
# Keeping the allowed pairs is an open condition

A family of equations on a four-manifold with ends may keep the allowed pairs for one parameter.  If
the determinant lines on the ends have flat connections, it keeps them for all parameters near this
one.  For the functional is bounded on its stationary pairs, and so monopoles have broken limits.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_abs_functional_le`: the functional on
  stationary pairs.
* `FurtherProofs.MonopoleKnot.SpincBundle.End.IsBrokenLimit.eventually_mem_allowed_iff`: the last
  pair of a broken limit.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.eventually_keepsAllowed`: parameters near one
  which keeps the allowed pairs.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- **The functional is bounded on the stationary pairs** if the determinant line has a flat
connection. -/
theorem SliceDatum.IsRegular.exists_abs_functional_le {D : SliceDatum} (hD : D.IsRegular)
    (hf : HasFlatConnection D.isLocalFrameOn D.field) : ∃ C, ∀ x,
      IsStationary D.isLocalFrameOn D.field D.perturbation x → |D.functional x| ≤ C := by
  obtain ⟨S, hS⟩ := hD.isMorse.exists_isStationarySystem D.contMDiff_field D.field_ne_zero D.isTame
  obtain ⟨C, hC⟩ := (hS.finite.image fun x => |D.functional x|).bddAbove
  refine ⟨C, fun x hx => ?_⟩
  obtain ⟨_, ⟨hy, g, hg, rfl⟩, -⟩ := hS.existsUnique x (mem_univ x) hx
  have h1 : D.functional (gaugeField D.isLocalFrameOn D.field g x) = D.functional x :=
    congrArg₂ (· + ·) (chernSimonsDirac_gaugeField_of_hasFlatConnection D.contMDiff_field
      D.field_ne_zero hf hg hx.smooth) (D.isTame.exists_gradient.choose_spec.1 g hg x hx.smooth)
  exact h1 ▸ hC (mem_image_of_mem _ hy)

namespace SpincBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- **The last pair of a broken limit** is allowed if and only if the limits of the monopoles of the
sequence are. -/
theorem End.IsBrokenLimit.eventually_mem_allowed_iff {e : S.End} {t₀ : ℝ} {v : ℕ → M → PairSpace}
    {g : ℕ → M → ℂ} {z : ℕ → ℝ → MonopoleFloer.Field e.datum.Slice} {m : ℕ}
    {τ : Fin (m + 1) → ℕ → ℝ} {w : Fin (m + 1) → ℝ → MonopoleFloer.Field e.datum.Slice}
    {p : Fin (m + 2) → MonopoleFloer.Field e.datum.Slice}
    (h : e.IsBrokenLimit t₀ (fun _ => ⊤) (fun n => gauge T (g n) (v n)) z τ w p)
    (he : e.datum.IsRegular) (hv : ∀ n, S.pairs.IsSmooth (v n))
    (hg : ∀ n, ContMDiff I 𝓘(ℝ, ℂ) ∞ (g n)) (hg1 : ∀ n x, ‖g n x‖ = 1)
    {x : ℕ → MonopoleFloer.Field e.datum.Slice} (hx : ∀ n, IsSmoothField (x n))
    (hvx : ∀ n, ∃ r, ∃ δ > 0, e.IsAsymptotic (v n) (x n) r δ) :
    ∀ᶠ n in atTop, (x n ∈ e.datum.allowed ↔ p (Fin.last _) ∈ e.datum.allowed) := by
  obtain ⟨y, hy, hzy, hyp⟩ := h.exists_tendsto_limits he
  filter_upwards [hzy, (he.isMorse.exists_gaugeField_eq_of_tendsto e.datum.contMDiff_field
    e.datum.field_ne_zero e.datum.isTame hy (fun _ => mem_univ _) (h.isSmoothField _) hyp).2]
    with n hn ⟨γ, hγ, h2⟩
  obtain ⟨r, δ, hδ, h3⟩ := hvx n
  obtain ⟨δ', hδ', h4⟩ := End.exists_isAsymptotic (a := gauge T (g n) (v n)) he (b := t₀) (c := 0)
    (r := t₀) (h.isSmoothFamily_path n)
    ⟨(h.isFlowOn n).1, fun t ht => (h.isFlowOn n).2 t ⟨ht, le_top⟩⟩ (hy n) hn fun t ht =>
      ⟨h.time_eq_zero n t ht le_top, by rw [h.slice_eq n t ht le_top, sub_zero]⟩
  obtain ⟨γ', hγ', h5⟩ := e.exists_gaugeField_eq (hv n) (hv n) (by simp) (hx n) (hy n).smooth hδ h3
    hδ' (hg n) (hg1 n) h4
  rw [← h2, e.datum.gaugeField_mem_allowed_iff hγ, ← h5, e.datum.gaugeField_mem_allowed_iff hγ']

variable [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]

/-- **Keeping the allowed pairs is an open condition** on the parameters of a family of
equations. -/
theorem Family.eventually_keepsAllowed {κ : Type} [Fintype κ] {N : κ → SliceDatum}
    {ε : κ → ℝ} {W : S.Ends N ε} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {P : S.Family Λ} (hP : P.IsCylindrical W)
    (hN : ∀ k, (N k).IsRegular)
    (hf : ∀ k, HasFlatConnection (N k).isLocalFrameOn (N k).field) {l : Λ}
    (h : (P.comp (f := fun _ : Unit => l) contDiff_const).KeepsAllowed W) :
    ∀ᶠ l' in 𝓝 l, (P.comp (f := fun _ : Unit => l') contDiff_const).KeepsAllowed W := by
  by_contra hn
  obtain ⟨s, hs, hsn⟩ := exists_seq_forall_of_frequently (not_eventually.1 hn)
  simp only [Family.KeepsAllowed, not_forall] at hsn
  choose i v x hv hvx hx hxa k₀ hk₀ using hsn
  have hz (n : ℕ) : (P.problem fun _ _ => ()).IsSolution (s n, v n) :=
    ⟨(hv n).isField, (hv n).equation_eq_zero, rfl⟩
  -- the energy is bounded
  choose B hB using fun k => (hN k).exists_abs_functional_le (hf k)
  obtain ⟨R₀, hR₀⟩ := P.exists_energy_le_of_isAsymptotic W.isEndSystem hP.hasEnds.isAdapted
    (S.theory.isCondition_of_contDiff (f := fun _ : Λ => ()) contDiff_const)
    hs.isCompact_insert_range
  obtain ⟨φ, l₀, g, a, t₀, m, hφ, hl, hg, h1⟩ := hP.exists_isBrokenLimit hN
    hs.isCompact_insert_range (fun n => ⟨hz n, .inr ⟨n, rfl⟩⟩) ⟨R₀, fun R hR => by
      obtain ⟨A, c, h1⟩ := hR₀ R hR
      refine ⟨|A| * (|c| + ∑ k, B k), fun n => ?_⟩
      have h2 := h1 (s n, v n) (.inr ⟨n, rfl⟩) (hz n) (v n)
        ((equivalence_isGaugeEquivalent T).refl _) (hz n).isField (x n) (hvx n)
        fun k => (hx n k).smooth
      have h3 : A * (c - ∑ k, ε k * (N k).functional (x n k)) ≤ |A| * (|c| + ∑ k, B k) := by
        refine (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (add_le_add_right ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ => ?_)) _)) (abs_nonneg A)))
        have h4 : |ε k| = 1 := (W.toEnd k).toMetricEnd.abs_sign
        rw [abs_mul, h4, one_mul]
        exact hB k _ (hx n k)
      exact ⟨h2.1.trans h3, fun k r => (h2.2 k r).trans h3⟩⟩
  obtain rfl := tendsto_nhds_unique hl (hs.comp hφ.tendsto_atTop)
  obtain ⟨⟨haF, haE⟩, p, hp, hap⟩ :=
    h1.exists_isAsymptotic_of_isSolution (fun n => hz (φ n)) hl hg hN
  choose y τ w hp using hp
  -- the last pairs are allowed if and only if the limits of the sequence are
  obtain ⟨n, hn⟩ := (eventually_all.2 fun k => (hp k).eventually_mem_allowed_iff (hN k)
    (fun n => (hz (φ n)).isField.1) hg.contMDiff hg.norm_eq_one (x := fun n => x (φ n) k)
      (fun n => (hx (φ n) k).smooth) fun n => (hvx (φ n)).2 k).exists
  have hin (k : κ) (hk : ε k < 0) : p k (Fin.last _) ∈ (N k).allowed := (hn k).1 (hxa (φ n) k hk)
  -- so the limits of the limit are allowed, and the last pairs, too
  have h2 := h () a _ ⟨haF, haE, rfl⟩ hap (fun k => (hp k).isStationary (hN k) 0) fun k hk =>
    ((hp k).isGenerator (hN k) (fun h0 => (h0.not_gt hk).elim) (fun _ => hin k hk) 0).mem_allowed
  exact hk₀ (φ n) ((hn _).2 ((hp _).isGenerator (hN _) (fun _ => h2 _) (hin _)
    (Fin.last _)).mem_allowed)

end SpincBundle

end FurtherProofs.MonopoleKnot
