/-
Regular paths of equations by generic further parameters.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Detour
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.LostSequences

/-!
# Regular detours

A path of Seiberg-Witten equations is part of a family with further parameters.  The linearised
equations are onto at the monopoles on the path whose dimension in the family is at most `k ≤ 1` if
all parameters vary.  If all these monopoles have the dimension `k` or `k - 1`, then on some detour
the equations are regular to the dimension `k`.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularEnds.exists_regular_detour`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter Module Function

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {Q : S.Family (Unit × ℝ × L)}

/-- **Regular detours.** -/
theorem Family.HasRegularEnds.exists_regular_detour (hE : finrank ℝ E = 4)
    (hQ : Q.HasRegularEnds W fun _ _ => ()) {o : ∀ k, (N k).Signs}
    {n : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ℤ} (hn : ∀ k, (N k).IsCount (o k) (n k))
    {k b : ℤ} (hk : k ≤ 1)
    (hb : ∀ x d, ∀ z ∈ (Q.problem fun _ _ => ()).solutions
      (W.ofDimension (Q.problem fun _ _ => ()) x d), b ≤ d)
    (h1 : ∀ x d, ∀ z ∈ (Q.problem fun _ _ => ()).solutions
      (W.ofDimension (Q.problem fun _ _ => ()) x d), z.1.2.1 ∈ Icc (-1) 1 → z.1.2.2 = 0 →
        d ≤ finrank ℝ L + k → finrank ℝ L + k ≤ d + 1 ∧
          Surjective ((Q.problem fun _ _ => ()).linearization z))
    (h0 : ∀ x d, ∀ z ∈ (Q.problem fun _ _ => ()).solutions
      (W.ofDimension (Q.problem fun _ _ => ()) x d), z.1.2.1 ^ 2 = 1 → z.1.2.2 = 0 →
        d ≤ finrank ℝ L + k → finrank ℝ L + 1 ≤ d ∧ (Q.problem fun _ _ => ()).IsRegularAt z) :
    ∃ δ > 0, ∃ l : L, let R := (Q.comp (contDiff_detour δ l)).problem fun _ _ => ()
      ∀ x d, ∀ z ∈ R.solutions (W.ofDimension R x d), z.1.2 ∈ Icc (-1) 1 → d ≤ k →
        Surjective (R.linearization z) := by
  have (j : κ) := (hQ.isRegular j).finite_criticalClass
  -- monopoles near the path
  have hA (x : ∀ k, (N k).CriticalClass) {d : ℤ} (hd : d ≤ finrank ℝ L + k) :
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ (Q.problem fun _ _ => ()).solutions
        (W.ofDimension (Q.problem fun _ _ => ()) x d), z.1.2.1 ∈ Icc (-1) 1 → ‖z.1.2.2‖ ≤ δ →
          Surjective ((Q.problem fun _ _ => ()).linearization z) := by
    obtain ⟨δ, hδ, h⟩ := exists_forall_of_tendsto (L := L)
      (A := (Q.problem fun _ _ => ()).solutions (W.ofDimension (Q.problem fun _ _ => ()) x d))
      (s := fun z => z.1.2.1) (l := fun z => z.1.2.2) (g := fun _ => 0) continuous_const
      (p := fun z => Surjective ((Q.problem fun _ _ => ()).linearization z))
      fun z hz s hs _ hl hl' => by
        by_contra! h2
        obtain ⟨φ, hφ, v, hv, h3⟩ := hQ.exists_tendsToPair hE hn (l := ((), s, 0))
          (fun t v d' hv hd' => by
            have h4 := h1 t d' _ hv hs rfl (by linarith)
            exact ⟨by linarith, h4.2⟩) hz (tendsto_const_nhds.prodMk_nhds (hl.prodMk_nhds hl')) h2
        obtain ⟨n, hn⟩ := (hQ.eventually_surjective hE (fun n => hz (φ n)) hv h3
          (h1 _ _ _ hv hs rfl hd).2).exists
        exact h2 _ hn
    filter_upwards [Ioc_mem_nhdsGT hδ] with δ' hδ' z hz hs hl
    exact h z hz hs hδ.le (hl.trans hδ'.2)
  have hB (x : ∀ k, (N k).CriticalClass) {d : ℤ} (hd : d ≤ finrank ℝ L + k) :
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ (Q.problem fun _ _ => ()).solutions
        (W.ofDimension (Q.problem fun _ _ => ()) x d), z.1.2.1 ∈ Icc (-1) 1 →
          1 - z.1.2.1 ^ 2 ≤ δ → ‖z.1.2.2‖ ≤ δ → (Q.problem fun _ _ => ()).IsRegularAt z := by
    obtain ⟨δ, hδ, h⟩ := exists_forall_of_tendsto (L := L)
      (A := (Q.problem fun _ _ => ()).solutions (W.ofDimension (Q.problem fun _ _ => ()) x d))
      (s := fun z => z.1.2.1) (l := fun z => z.1.2.2) (g := fun s => 1 - s ^ 2) (by fun_prop)
      (p := (Q.problem fun _ _ => ()).IsRegularAt) fun z hz s hs hs' hl hl' => by
        have hs1 : s ^ 2 = 1 :=
          (sub_nonpos.1 hs').antisymm' ((sq_le_one_iff_abs_le_one _).2 (abs_le.2 hs))
        obtain ⟨φ, hφ, v, ⟨hv, h3, -⟩ | ⟨j, t, τ, -, hv, -⟩⟩ := hQ.exists_tendsto_or_loss
          (l := ((), s, 0)) (fun t v d' hv => by
            by_contra! h4
            linarith [(h1 t d' _ hv hs rfl (by linarith)).1]) hz
          (tendsto_const_nhds.prodMk_nhds (hl.prodMk_nhds hl'))
        · exact (hQ.eventually_isRegularAt hE (fun n => hz (φ n)) hv h3
            (h0 _ _ _ hv hs1 rfl hd).2).exists.imp' φ fun _ => id
        · linarith [(h0 _ _ _ hv hs1 rfl (by linarith)).1]
    filter_upwards [Ioc_mem_nhdsGT hδ] with δ' hδ' z hz hs hs' hl
    exact h z hz hs (hs'.trans hδ'.2) (hl.trans hδ'.2)
  obtain ⟨δ, ⟨hA, hB⟩, hδ⟩ := (((eventually_all.2 fun x =>
    (finite_Icc b (finrank ℝ L + k)).eventually_all.2 fun d hd => hA x hd.2).and
      (eventually_all.2 fun x => (finite_Icc b (finrank ℝ L + k)).eventually_all.2
        fun d hd => hB x hd.2)).and self_mem_nhdsWithin).exists
  replace hδ : 0 < δ := hδ
  obtain ⟨G, hG, hGs⟩ := hQ.exists_dense_surjective hE
  obtain ⟨l, hlG, hl⟩ := hG.exists_mem_open Metric.isOpen_ball ⟨(0 : L), Metric.mem_ball_self hδ⟩
  replace hl : ‖l‖ ≤ δ := (mem_ball_zero_iff.1 hl).le
  refine ⟨δ, hδ, l, fun x d z hz hs hd => ?_⟩
  have hz' {f : Unit × ℝ → Unit × ℝ × L} (hf : ContDiff ℝ ∞ f)
      (hz : z ∈ ((Q.comp hf).problem fun _ _ => ()).solutions
        (W.ofDimension ((Q.comp hf).problem fun _ _ => ()) x d)) : (f z.1, z.2) ∈
        (Q.problem fun _ _ => ()).solutions
          (W.ofDimension (Q.problem fun _ _ => ()) x (finrank ℝ L + d)) :=
    Ends.mem_solutions_of_agreesAt (hQ.toHasRegularSlices.comp hf (hQ.isCondition.precomp hf))
      hQ.toHasRegularSlices (Q.agreesAt_comp hf z.1) hz (by
        simp [finrank_zero_of_subsingleton (M := Unit)]
        ring)
  have h2 := hz' _ hz
  have hd' : (finrank ℝ L + d : ℤ) ∈ Icc b (finrank ℝ L + k) := ⟨hb _ _ _ h2, by linarith⟩
  exact Family.surjective_detour (C := fun _ _ => ()) hδ hz
    (fun hs' => hB x _ hd' _ h2 hs hs' ((norm_detour_le δ l z.1).trans hl)) fun _ hz₁ =>
      hGs l hlG hz₁ (hd.trans hk) (hA x _ hd' _
        (hz' (f := fun p : Unit × ℝ => (p.1, p.2, l)) (by fun_prop) hz₁) hs hl)

end FurtherProofs.MonopoleKnot.SpincBundle
