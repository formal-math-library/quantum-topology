/-
Paths on which further parameters are switched on.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Persistence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Transverse

/-!
# Detours

A path of Seiberg-Witten equations is part of a family with further parameters, which are zero on
the path.  On a detour these parameters have a constant value except near the ends of the path,
where they are zero.  If the linearised equations are onto for all parameters, then they are so on
detours for generic values of the further parameters.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.detour δ l`: the detour with the further parameters `l`.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularSlices.surjective_detour`: monopoles on
  a detour.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularSlices.exists_dense_surjective`:
  generic values of the further parameters.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

section Detour

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] (δ : ℝ) (l : L)

/-- The path from `-1` to `1` on which the further parameters are `l`, but zero near the ends. -/
def detour (p : Unit × ℝ) : Unit × ℝ × L :=
  (p.1, p.2, Real.smoothTransition (3 * (1 - p.2 ^ 2) / δ - 1) • l)

theorem contDiff_detour : ContDiff ℝ ∞ (detour δ l) :=
  contDiff_fst.prodMk (contDiff_snd.prodMk
    ((Real.smoothTransition.contDiff.comp (by fun_prop)).smul contDiff_const))

theorem norm_detour_le (p : Unit × ℝ) : ‖(detour δ l p).2.2‖ ≤ ‖l‖ := by
  rw [detour, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

variable {δ l} (hδ : 0 < δ)
include hδ

theorem detour_eq_of_lt {p : Unit × ℝ} (hp : δ < 1 - p.2 ^ 2) : detour δ l p = (p.1, p.2, l) := by
  rw [detour, Real.smoothTransition.one_of_one_le, one_smul]
  rw [le_sub_iff_add_le, le_div_iff₀ hδ]
  linarith

/-- Detours end as the path. -/
theorem eventually_detour_eq {s : ℝ} (hs : 1 ≤ s ^ 2) :
    ∀ᶠ t in 𝓝 s, detour δ l ((), t) = ((), t, 0) := by
  have h : ContinuousAt (fun t : ℝ => 3 * (1 - t ^ 2) / δ - 1) s := by fun_prop
  filter_upwards [h.eventually_lt_const (u := 0) (by
    have := div_nonpos_of_nonpos_of_nonneg (show 3 * (1 - s ^ 2) ≤ 0 by linarith) hδ.le
    linarith)] with t ht
  rw [detour, Real.smoothTransition.zero_of_nonpos ht.le, zero_smul]

end Detour

/-- A property of monopoles for small values of the further parameters, where the function `g` is
small: each sequence with these limits needs a member with this property. -/
theorem exists_forall_of_tendsto {L Z : Type*} [NormedAddCommGroup L] {A : Set Z} {s : Z → ℝ}
    {l : Z → L} {g : ℝ → ℝ} (hg : Continuous g) {p : Z → Prop}
    (hp : ∀ z : ℕ → Z, (∀ n, z n ∈ A) → ∀ s₀ ∈ Icc (-1 : ℝ) 1, g s₀ ≤ 0 →
      Tendsto (s ∘ z) atTop (𝓝 s₀) → Tendsto (l ∘ z) atTop (𝓝 0) → ∃ n, p (z n)) :
    ∃ δ > 0, ∀ z ∈ A, s z ∈ Icc (-1) 1 → g (s z) ≤ δ → ‖l z‖ ≤ δ → p z := by
  by_contra! h
  choose z hz hs hg' hl h using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  obtain ⟨s₀, hs₀, φ, hφ, hφs⟩ := isCompact_Icc.tendsto_subseq hs
  have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  obtain ⟨n, hn⟩ := hp (z ∘ φ) (fun n => hz (φ n)) s₀ hs₀
    (le_of_tendsto_of_tendsto' ((hg.tendsto _).comp hφs) h1 fun n => hg' (φ n)) hφs
    (squeeze_zero_norm (fun n => hl (φ n)) h1)
  exact h (φ n) hn

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} {L Φ : Type*} [NormedAddCommGroup L]
  [NormedSpace ℝ L] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {x : ∀ k, (N k).CriticalClass} {d : ℤ}

/-- The linearised problem depends on the problem for nearby parameters only. -/
private theorem surjective_of_agreesNear {P P' : Problem S.theory (Unit × ℝ) Φ}
    {z : (Unit × ℝ) × (M → PairSpace)} (h : P.AgreesNear P' z.1)
    (hz : z ∈ P.solutions (W.ofDimension P x d))
    (h' : z ∈ P'.solutions (W.ofDimension P' x d) → Function.Surjective (P'.linearization z)) :
    Function.Surjective (P.linearization z) := by
  obtain ⟨A, hA, hAi⟩ := hz.2.2
  have h1 := h.isLinearization hA
  have h2 := h' ⟨h.isSolution hz.1, hz.2.1, A, h1, hAi⟩
  rwa [h1.linearization_eq, ← hA.linearization_eq] at h2

/-- **Monopoles on a detour.**  The linearised equations are onto, if they are so near the ends for
fixed parameters, and else for fixed further parameters. -/
theorem Family.surjective_detour {Q : S.Family (Unit × ℝ × L)}
    {C : Unit × ℝ × L → (M → PairSpace) → Φ} {δ : ℝ} (hδ : 0 < δ) {l : L}
    {z : (Unit × ℝ) × (M → PairSpace)}
    (hz : let R := (Q.comp (contDiff_detour δ l)).problem fun p => C (detour δ l p)
      z ∈ R.solutions (W.ofDimension R x d))
    (h0 : 1 - z.1.2 ^ 2 ≤ δ → (Q.problem C).IsRegularAt (detour δ l z.1, z.2))
    (h1 : detour δ l z.1 = (z.1.1, z.1.2, l) →
      let R := (Q.problem C).comp fun p : Unit × ℝ => (p.1, p.2, l)
      z ∈ R.solutions (W.ofDimension R x d) → Function.Surjective (R.linearization z)) :
    Function.Surjective (((Q.comp (contDiff_detour δ l)).problem
      fun p => C (detour δ l p)).linearization z) := by
  rcases le_or_gt (1 - z.1.2 ^ 2) δ with hs | hs
  · obtain ⟨A, hA, -⟩ := hz.2.2
    have h2 : ((Q.comp (contDiff_detour δ l)).problem fun p => C (detour δ l p)).IsRegularAt z :=
      h0 hs
    obtain ⟨e, he⟩ := (Problem.isRegularAt_iff hA).1 h2
    rw [hA.linearization_eq]
    exact fun y => ⟨_, (DFunLike.congr_fun he _).symm.trans (e.apply_symm_apply y)⟩
  · refine surjective_of_agreesNear ?_ hz (h1 (detour_eq_of_lt hδ hs))
    have h2 : ContinuousAt (fun p : Unit × ℝ => 1 - p.2 ^ 2) z.1 := by fun_prop
    filter_upwards [h2.eventually_const_lt hs] with p hp
    have h3 := detour_eq_of_lt (l := l) hδ hp
    exact ⟨congrArg Q.metric h3, congrArg Q.term h3, congrArg C h3⟩

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ L]
  {Q : S.Family (Unit × ℝ × L)}

private theorem finrank_ker_snd_snd : finrank ℝ
    (.snd ℝ ℝ L ∘L .snd ℝ Unit (ℝ × L) : Unit × ℝ × L →L[ℝ] L).ker = 1 := by
  have h := (ContinuousLinearMap.snd ℝ ℝ L ∘L
    .snd ℝ Unit (ℝ × L)).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (Prod.snd_surjective.comp Prod.snd_surjective), finrank_top,
    finrank_prod, finrank_prod, finrank_zero_of_subsingleton (M := Unit), finrank_self] at h
  omega

/-- **For generic values of the further parameters** the linearised equations are onto at the
monopoles on the path, of dimension at most one, at which they are onto if all parameters vary. -/
theorem Family.HasRegularSlices.exists_dense_surjective [Fintype κ] (hE : finrank ℝ E = 4)
    (hQ : Q.HasRegularSlices W fun _ _ => ()) : ∃ G : Set L, Dense G ∧ ∀ l ∈ G,
      let R := (Q.problem fun _ _ => ()).comp fun p : Unit × ℝ => (p.1, p.2, l)
      ∀ {x d z}, z ∈ R.solutions (W.ofDimension R x d) → d ≤ 1 →
        Function.Surjective ((Q.problem fun _ _ => ()).linearization ((z.1.1, z.1.2, l), z.2)) →
          Function.Surjective (R.linearization z) := by
  obtain ⟨G, -, hG, h3⟩ := hQ.exists_isGδ_of_index_le (k := 1) hE (isOfClass_two hQ.isCondition)
    (q := .snd ℝ ℝ L ∘L .snd ℝ Unit (ℝ × L))
    (ContinuousLinearMap.HasRightInverse.snd.comp .snd)
  refine ⟨G, hG, fun l hl x d z hz hd h5 => ?_⟩
  have hf : ContDiff ℝ ∞ fun p : Unit × ℝ => (p.1, p.2, l) := by fun_prop
  have hz' : ((z.1.1, z.1.2, l), z.2) ∈ (Q.problem fun _ _ => ()).solutions
      (W.ofDimension (Q.problem fun _ _ => ()) x (finrank ℝ L + d)) :=
    Ends.mem_solutions_of_agreesAt (hQ.comp hf (hQ.isCondition.precomp hf)) hQ
      (Q.agreesAt_comp hf z.1) hz (by
        simp [finrank_zero_of_subsingleton (M := Unit)]
        ring)
  obtain ⟨A, hA, hF, hi⟩ := hz'.2.2
  rw [hA.linearization_eq] at h5
  have h6 : A.toLinearMap.index = (A ∘L .inr ℝ _ S.pairs.jets).toLinearMap.index +
      finrank ℝ (Unit × ℝ × L) :=
    (PropertyP.isFredholm_of_comp_inr (isFredholm_comp_inr hF)).2
  rw [hi, finrank_prod, finrank_prod, finrank_zero_of_subsingleton (M := Unit),
    finrank_self] at h6
  push_cast at h6
  have h7 := h3 ((z.1.1, z.1.2, l), z.2) hl hz'.1 ⟨x, hz'.2.1⟩ A hA h5 (by
    rw [finrank_ker_snd_snd]
    push_cast
    linarith)
  have h8 := hA.comp (f := fun p : Unit × ℝ => (p.1, p.2, l)) (l' := z.1)
    (π := (ContinuousLinearMap.id ℝ Unit).prodMap (.inl ℝ ℝ L)) fun m =>
      Prod.ext rfl (Prod.ext rfl (add_zero l).symm)
  rw [h8.linearization_eq]
  intro y
  obtain ⟨⟨⟨u, s, l'⟩, J⟩, hl', hJ⟩ : ∃ w : (Unit × ℝ × L) × S.pairs.jets, w.1.2.2 = 0 ∧
      A w = y := by
    obtain ⟨⟨u, s, l'⟩, hl', J, hJ⟩ := h7 y
    exact ⟨((u, s, l'), J), hl', hJ⟩
  obtain rfl : l' = 0 := hl'
  exact ⟨((u, s), J), hJ⟩

end FurtherProofs.MonopoleKnot.SpincBundle
