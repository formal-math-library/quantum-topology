/-
The number of monopoles along a path which further parameters make regular.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Detour

/-!
# Paths with further parameters

A path of metrics and perturbations joins two regular families on a four-manifold with ends.  The
monopoles on the path need not be regular.  If small values of finitely many further parameters make
them regular, and if the monopoles for small values of these parameters are compact, then both
families have the same number of monopoles.  The monopoles may have to satisfy conditions and to lie
in a region, and these may change along the path.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.SignSystem.number_eq_of_frequently_surjective`:
  the number of monopoles which satisfy conditions and lie in a region.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.SignSystem.number_eq_of_surjective`: the number of
  all monopoles, if the problem with all parameters is regular.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {κ : Type*} [Fintype κ]
  {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] {L Φ : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [FiniteDimensional ℝ L] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
  {Q : S.Family (Unit × ℝ × L)} {C : Unit × ℝ × L → (M → PairSpace) → Φ}
  {b : Unit × ℝ × L → (M → PairSpace) → ℝ} {x : ∀ k, (N k).CriticalClass}

omit [Fintype κ] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ L]
  [FiniteDimensional ℝ Φ] in
/-- Limits of monopoles on the path.  A property of monopoles for small values of the further
parameters, where the function `g` is small. -/
private theorem exists_forall_of_isCompact {ρ : ℝ} (hρ : 0 < ρ)
    (hcompact : ∀ z : ℕ → (Unit × ℝ × L) × (M → PairSpace), (∀ n, z n ∈
        (Q.problem C).solutions (W.ofDimension (Q.problem C) x (finrank ℝ L + 1)) ∧
          (z n).1.2.1 ∈ Icc (-1) 1 ∧ ‖(z n).1.2.2‖ ≤ ρ ∧ b (z n).1 (z n).2 < 0) → ∃ z' ∈
        (Q.problem C).solutions (W.ofDimension (Q.problem C) x (finrank ℝ L + 1)),
          b z'.1 z'.2 < 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ S.TendsToPair (z ∘ φ) z')
    {g : ℝ → ℝ} (hg : Continuous g) {p : (Unit × ℝ × L) × (M → PairSpace) → Prop}
    (hp : ∀ z : ℕ → (Unit × ℝ × L) × (M → PairSpace), (∀ n, z n ∈
        (Q.problem C).solutions (W.ofDimension (Q.problem C) x (finrank ℝ L + 1))) → ∀ z' ∈
        (Q.problem C).solutions (W.ofDimension (Q.problem C) x (finrank ℝ L + 1)),
      S.TendsToPair z z' → z'.1.2.1 ∈ Icc (-1) 1 → g z'.1.2.1 ≤ 0 → z'.1.2.2 = 0 →
        b z'.1 z'.2 < 0 → ∀ᶠ n in atTop, p (z n)) :
    ∃ δ > 0, ∀ z ∈ (Q.problem C).solutions
      (W.ofDimension (Q.problem C) x (finrank ℝ L + 1)), z.1.2.1 ∈ Icc (-1) 1 → g z.1.2.1 ≤ δ →
        ‖z.1.2.2‖ ≤ δ → b z.1 z.2 < 0 → p z := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_of_tendsto (l := fun z => z.1.2.2) (s := fun z => z.1.2.1) hg
    (A := {z | z ∈ (Q.problem C).solutions (W.ofDimension (Q.problem C) x (finrank ℝ L + 1)) ∧
      z.1.2.1 ∈ Icc (-1) 1 ∧ ‖z.1.2.2‖ ≤ ρ ∧ b z.1 z.2 < 0}) (p := p) fun z hz s hs hs' h1 h2 => by
      obtain ⟨z', hz', hb', φ, hφ, hφz⟩ := hcompact z hz
      have h3 : Tendsto (fun n => (z (φ n)).1.2) atTop (𝓝 z'.1.2) := hφz.1.snd_nhds
      obtain rfl := tendsto_nhds_unique (h1.comp hφ.tendsto_atTop) h3.fst_nhds
      exact (hp _ (fun n => (hz (φ n)).1) z' hz' hφz hs hs'
        (tendsto_nhds_unique h3.snd_nhds (h2.comp hφ.tendsto_atTop)) hb').exists.imp' φ fun _ => id
  exact ⟨min δ ρ, lt_min hδ hρ, fun z hz hs hg hl hb =>
    h z ⟨hz, hs, hl.trans (min_le_right _ _), hb⟩ hs (hg.trans (min_le_left _ _))
      (hl.trans (min_le_left _ _))⟩

/-- **The number of monopoles at the ends of a path** is the same, if small values of further
parameters make the monopoles on the path regular and if these are compact for small values of the
parameters.  Only the monopoles in the region `b < 0` are considered. -/
theorem SignSystem.number_eq_of_frequently_surjective (hE : finrank ℝ E = 4)
    (hQ : Q.HasRegularSlices W C) (hb : S.theory.IsCondition b) {ρ : ℝ} (hρ : 0 < ρ)
    (hcompact : ∀ z : ℕ → (Unit × ℝ × L) × (M → PairSpace), (∀ n, z n ∈
        (Q.problem C).solutions (W.ofDimension (Q.problem C) x (finrank ℝ L + 1)) ∧
          (z n).1.2.1 ∈ Icc (-1) 1 ∧ ‖(z n).1.2.2‖ ≤ ρ ∧ b (z n).1 (z n).2 < 0) → ∃ z' ∈
        (Q.problem C).solutions (W.ofDimension (Q.problem C) x (finrank ℝ L + 1)),
          b z'.1 z'.2 < 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ S.TendsToPair (z ∘ φ) z')
    (h1 : ∃ᶠ l in 𝓝 (0 : L), let R := (Q.problem C).comp fun p : Unit × ℝ => (p.1, p.2, l)
      ∀ z ∈ R.solutions (W.ofDimension R x 1), z.1.2 ∈ Icc (-1) 1 → b (z.1.1, z.1.2, l) z.2 < 0 →
        Function.Surjective (R.linearization z))
    (h0 : ∀ z ∈ (Q.problem C).solutions (W.ofDimension (Q.problem C) x (finrank ℝ L + 1)),
      z.1.2.1 ^ 2 = 1 → z.1.2.2 = 0 → b z.1 z.2 < 0 → (Q.problem C).IsRegularAt z)
    {F : ℤˣ → S.Family Unit} (hF : ∀ i, (F i).IsCylindrical W) {c : ℤˣ → (M → PairSpace) → Φ}
    {b' : ℤˣ → (M → PairSpace) → ℝ}
    (hQF : ∀ i : ℤˣ, ∀ᶠ s in 𝓝 ((i : ℤ) : ℝ),
      Q.AgreesAt ((), s, 0) (F i) () ∧ C ((), s, 0) = c i ∧ b ((), s, 0) = b' i)
    {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}
    (σ : W.SignSystem r d o₀) :
    ((F 1).problem fun _ => c 1).number {z | z.2 ∈ withLimits W.toEnd x ∧ b' 1 z.2 < 0}
        (σ.signs (hF 1) x).sgn =
      ((F (-1)).problem fun _ => c (-1)).number {z | z.2 ∈ withLimits W.toEnd x ∧ b' (-1) z.2 < 0}
        (σ.signs (hF (-1)) x).sgn := by
  obtain ⟨δ, hδ, h2⟩ := exists_forall_of_isCompact hρ hcompact (g := fun s => 1 - s ^ 2)
    (p := (Q.problem C).IsRegularAt) (by fun_prop) fun z hz z' hz' h hs hs' hl hzb =>
      hQ.eventually_isRegularAt hE hz hz' h (h0 z' hz' ((sub_nonpos.1 hs').antisymm'
        ((sq_le_one_iff_abs_le_one _).2 (abs_le.2 hs))) hl hzb)
  obtain ⟨l₀, hl₀, hl₀'⟩ := (h1.and_eventually (Metric.closedBall_mem_nhds _ (lt_min hδ hρ))).exists
  replace hl₀' : ‖l₀‖ ≤ min δ ρ := mem_closedBall_zero_iff.1 hl₀'
  -- the path
  have hf := contDiff_detour δ l₀
  have hψl (p : Unit × ℝ) : ‖(detour δ l₀ p).2.2‖ ≤ min δ ρ := (norm_detour_le δ l₀ p).trans hl₀'
  let C' (p : Unit × ℝ) : (M → PairSpace) → Φ := C (detour δ l₀ p)
  have hR : (Q.comp hf).HasRegularSlices W C' := hQ.comp hf (hQ.isCondition.precomp hf)
  have hd : (1 : ℤ) - finrank ℝ (Unit × ℝ) = finrank ℝ L + 1 - finrank ℝ (Unit × ℝ × L) := by
    simp [finrank_zero_of_subsingleton (M := Unit)]
    ring
  have hz {z} (hz : z ∈ ((Q.comp hf).problem C').solutions
      (W.ofDimension ((Q.comp hf).problem C') x 1)) : (detour δ l₀ z.1, z.2) ∈
        (Q.problem C).solutions (W.ofDimension (Q.problem C) x (finrank ℝ L + 1)) :=
    mem_solutions_of_agreesAt hR hQ (Q.agreesAt_comp hf z.1) hz hd
  -- monopoles near the ends of the path are regular
  have hreg {z} (hzR : z ∈ ((Q.comp hf).problem C').solutions
      (W.ofDimension ((Q.comp hf).problem C') x 1)) (hs : z.1.2 ∈ Icc (-1) 1)
      (hzb : b (detour δ l₀ z.1) z.2 < 0) (hsδ : 1 - z.1.2 ^ 2 ≤ δ) :
      ((Q.comp hf).problem C').IsRegularAt z :=
    show (Q.problem C).IsRegularAt (detour δ l₀ z.1, z.2) from
      h2 _ (hz hzR) hs hsδ ((hψl _).trans (min_le_left _ _)) hzb
  refine σ.number_eq_of_isCompact_of_condition hE hR (b := fun p => b (detour δ l₀ p))
    (hb.precomp hf) hF (c := c) (b' := b') (fun i => ?_) (fun z hzR => ?_) (fun z hzR hs hzb => ?_)
    fun z hzR hs hzb => ?_
  · filter_upwards [eventually_detour_eq (l := l₀) hδ (s := ((i : ℤ) : ℝ)) (by
      rcases Int.units_eq_one_or i with rfl | rfl <;> norm_num), hQF i] with s h5 hsF
    exact ⟨(Q.agreesAt_comp hf _).trans (h5 ▸ hsF.1), (congrArg C h5).trans hsF.2.1,
      (congrArg b h5).trans hsF.2.2⟩
  · obtain ⟨z', hz', hb', φ, hφ, h4, h5⟩ := hcompact (fun n => (detour δ l₀ (z n).1, (z n).2))
      fun n => ⟨hz (hzR n).1, (hzR n).2.1, (hψl _).trans (min_le_right _ _), (hzR n).2.2⟩
    have h6 : z'.1 = detour δ l₀ ((), z'.1.2.1) := by
      refine tendsto_nhds_unique h4 (((hf.continuous.tendsto ((), z'.1.2.1))).comp
        (tendsto_const_nhds.prodMk_nhds h4.snd_nhds.fst_nhds))
    refine ⟨(((), z'.1.2.1), z'.2), mem_solutions_of_agreesAt hQ hR (l := z'.1)
      (h6 ▸ (Q.agreesAt_comp hf _).symm) hz' hd.symm
        (congrArg (C · z'.2) h6),
      (congrArg (b · z'.2) h6).symm.trans_lt hb', φ, hφ,
      tendsto_const_nhds.prodMk_nhds h4.snd_nhds.fst_nhds, h5⟩
  · exact Family.surjective_detour hδ hzR (hreg hzR hs hzb) fun h4 hz =>
      hl₀ z hz hs ((congrArg (b · z.2) h4).symm.trans_lt hzb)
  · refine hreg hzR ?_ hzb ?_
    · exact abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hs.le)
    · rw [hs, sub_self]
      exact hδ.le

/-- **The number of all monopoles at the ends of a path** is the same, if further parameters make
the monopoles on the path regular and if these are compact for small values of the parameters. -/
theorem SignSystem.number_eq_of_surjective (hE : finrank ℝ E = 4)
    (hQ : Q.HasRegularSlices W fun _ _ => ()) {ρ : ℝ} (hρ : 0 < ρ)
    (hcompact : ∀ z : ℕ → (Unit × ℝ × L) × (M → PairSpace), (∀ n, z n ∈
        (Q.problem fun _ _ => ()).solutions (W.ofDimension (Q.problem fun _ _ => ()) x
          (finrank ℝ L + 1)) ∧ (z n).1.2.1 ∈ Icc (-1) 1 ∧ ‖(z n).1.2.2‖ ≤ ρ) → ∃ z' ∈
        (Q.problem fun _ _ => ()).solutions (W.ofDimension (Q.problem fun _ _ => ()) x
          (finrank ℝ L + 1)), ∃ φ : ℕ → ℕ, StrictMono φ ∧ S.TendsToPair (z ∘ φ) z')
    (h1 : ∀ z ∈ (Q.problem fun _ _ => ()).solutions (W.ofDimension (Q.problem fun _ _ => ()) x
      (finrank ℝ L + 1)), z.1.2.1 ∈ Icc (-1) 1 → z.1.2.2 = 0 →
        Function.Surjective ((Q.problem fun _ _ => ()).linearization z))
    (h0 : ∀ z ∈ (Q.problem fun _ _ => ()).solutions (W.ofDimension (Q.problem fun _ _ => ()) x
      (finrank ℝ L + 1)), z.1.2.1 ^ 2 = 1 → z.1.2.2 = 0 →
        (Q.problem fun _ _ => ()).IsRegularAt z) {F : ℤˣ → S.Family Unit}
    (hF : ∀ i, (F i).IsCylindrical W)
    (hQF : ∀ i : ℤˣ, ∀ᶠ s in 𝓝 ((i : ℤ) : ℝ), Q.AgreesAt ((), s, 0) (F i) ())
    {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}
    (σ : W.SignSystem r d o₀) : σ.number (hF 1) univ x = σ.number (hF (-1)) univ x := by
  have hc (z : ℕ → (Unit × ℝ × L) × (M → PairSpace)) (hz : ∀ n, z n ∈
      (Q.problem fun _ _ => ()).solutions (W.ofDimension (Q.problem fun _ _ => ()) x
        (finrank ℝ L + 1)) ∧ (z n).1.2.1 ∈ Icc (-1) 1 ∧ ‖(z n).1.2.2‖ ≤ ρ ∧ (-1 : ℝ) < 0) :
      ∃ z' ∈ (Q.problem fun _ _ => ()).solutions (W.ofDimension (Q.problem fun _ _ => ()) x
        (finrank ℝ L + 1)), (-1 : ℝ) < 0 ∧
          ∃ φ : ℕ → ℕ, StrictMono φ ∧ S.TendsToPair (z ∘ φ) z' := by
    obtain ⟨z', hz', h2⟩ := hcompact z fun n => ⟨(hz n).1, (hz n).2.1, (hz n).2.2.1⟩
    exact ⟨z', hz', by norm_num, h2⟩
  obtain ⟨δ, hδ, h2⟩ := exists_forall_of_isCompact (b := fun _ _ => -1) hρ hc (g := fun _ => 0)
    (p := fun z => Function.Surjective ((Q.problem fun _ _ => ()).linearization z))
    continuous_const fun z hz z' hz' h hs _ hl _ =>
      hQ.eventually_surjective hE hz hz' h (h1 z' hz' hs hl)
  obtain ⟨G, hG, h3⟩ := hQ.exists_dense_surjective hE
  have h4 := σ.number_eq_of_frequently_surjective hE hQ (b := fun _ _ => -1)
    (S.theory.isCondition_of_contDiff (f := fun _ => (-1 : ℝ)) contDiff_const) hρ hc
    (((mem_closure_iff_frequently.1 (hG 0)).and_eventually (Metric.closedBall_mem_nhds _ hδ)).mono
      fun l hl z hz hs _ => h3 l hl.1 hz le_rfl (h2 _ ?_ hs hδ.le (mem_closedBall_zero_iff.1 hl.2)
        (by norm_num))) (fun z hz hs hl _ => h0 z hz hs hl) hF (c := fun _ _ => ())
    (b' := fun _ _ => -1) fun i => (hQF i).mono fun s hs => ⟨hs, rfl, rfl⟩
  · simpa [SignSystem.number] using h4
  · have hf : ContDiff ℝ ∞ fun p : Unit × ℝ => (p.1, p.2, l) := by fun_prop
    refine mem_solutions_of_agreesAt (hQ.comp hf (hQ.isCondition.precomp hf)) hQ
      (Q.agreesAt_comp hf z.1) hz ?_
    simp [finrank_zero_of_subsingleton (M := Unit)]
    ring

end FurtherProofs.MonopoleKnot.SpincBundle.Ends
