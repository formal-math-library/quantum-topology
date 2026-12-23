/-
The numbers of solutions on paths whose rigid solutions are regular.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.PathEnds

/-!
# Paths with regular rigid solutions

On a regular path between two data all solutions of dimension at most one are regular.  To count the
solutions of dimension zero less is enough: those of dimension at most zero are regular, and beyond
the two data the equations do not change.  Up to homotopy the number of solutions is the same.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.IsPathNumber.exists_sub_eq`: the numbers on regular paths
  and on such paths are homotopic.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Metric Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

section Still

variable {P : Family F (Unit × ℝ)} {p : Family F Unit} {z : (Unit × ℝ) × (M → FormSpace)}
  (h : ∀ᶠ m in 𝓝 z.1, P.CoincidesAt m p ())
include h

/-- Where a path stands still at connections, it has the same equations as a constant path. -/
private theorem exists_constant : ∃ R : Family F (Unit × ℝ),
    (P.problem fun _ _ => ()).AgreesNear (R.problem fun _ _ => ()) z.1 ∧
      ((p.comp contDiff_fst).problem fun _ _ => ()).Coincides (R.problem fun _ _ => ()) := by
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 h
  let φ : ContDiffBump z.1 := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hf : ContDiff ℝ ∞ fun m : Unit × ℝ => z.1 + φ m • (m - z.1) :=
    contDiff_const.add (φ.contDiff.smul (contDiff_id.sub contDiff_const))
  refine ⟨P.comp hf, ?_, Family.coincides fun m => ?_⟩
  · filter_upwards [φ.eventuallyEq_one] with m hm
    have h2 : z.1 + φ m • (m - z.1) = m := by rw [hm, Pi.one_apply, one_smul, add_sub_cancel]
    exact ⟨congrArg P.metric h2.symm, congrArg P.term h2.symm, rfl⟩
  · refine (P.agreesAt_comp hf m).coincidesAt.trans (h1 ?_)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg φ.nonneg]
    by_cases hm : m ∈ ball z.1 ε
    · exact (mul_le_of_le_one_left (norm_nonneg _) φ.le_one).trans_lt (mem_ball_iff_norm.1 hm)
    · rwa [φ.zero_of_le_dist (not_lt.1 hm), zero_mul]

variable {S : Set (M → FormSpace)} (hp : (p.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ S} 0)
include hp

/-- Where a path stands still at a regular datum its solutions are regular. -/
private theorem isRegularTo_still (hz : z.2 ∈ S) : (P.problem fun _ _ => ()).IsRegularTo {z} 1 := by
  obtain ⟨R, hR, hR'⟩ := exists_constant h
  have h1 : ((p.comp contDiff_fst).problem fun _ _ => ()).IsRegularTo {z} 1 :=
    isRegularTo_singleton (z := z.1) (.of_forall fun m => p.agreesAt_comp contDiff_fst m) hp hz
  rintro _ ⟨hz', rfl⟩ L hL
  exact hR'.isRegularTo_iff.2 h1 _ ⟨hR.isSolution hz', rfl⟩ L (hR.isLinearization hL)

/-- Where a path stands still at a regular datum it has no solutions of dimension zero. -/
private theorem not_hasDimension_still
    (hz : z ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ S}) :
    ¬(P.problem fun _ _ => ()).HasDimension z 0 := by
  rintro ⟨L, hL, hL'⟩
  obtain ⟨R, hR, hR'⟩ := exists_constant h
  have h1 := hR.isSolution hz.1
  refine not_hasDimension_zero (R := p.comp contDiff_fst) (P := p) (fun w hw => ?_)
    ⟨hR'.isSolution_iff.1 h1, hz.2⟩ (.of_forall fun m => p.agreesAt_comp contDiff_fst m)
      ⟨L, (hR'.isLinearization_iff h1.isField).1 (hR.isLinearization hL), hL'⟩
  exact isRegularTo_singleton (z := w.1) (.of_forall fun m => p.agreesAt_comp contDiff_fst m) hp
    hw.2 w ⟨hw.1, rfl⟩

end Still

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {ι κ : Type} [Fintype ι]
  [Fintype κ] [DecidableEq ι] [DecidableEq κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {W : F.Ends (slice N N') (endSign ι κ)} {Q : Perturbation F}
  {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r : ι → ℕ} {r' : κ → ℕ} {σ : SignSystem W Q o₀ r r'}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))} {p q : Family F Unit}

/-- **The numbers on regular paths** from `p` to `q` and on a path `P` whose solutions of dimension
at most zero are regular are homotopic.  Beyond the data `p` and `q` the path does not change at
connections. -/
theorem IsPathNumber.exists_sub_eq {a : Entries N N'} (ha : IsPathNumber σ 𝒟 p q a)
    (h : ComparisonLaws σ 𝒟)
    (h𝒟 : ∀ {G τ τ'}, (G, τ) ∈ 𝒟 → (∀ A, F.IsConnection A → τ' A = τ A) → (G, τ') ∈ 𝒟)
    {P : Family F (Unit × ℝ)} (hP : P.IsIn W Q 𝒟)
    (hp : ∀ t ≤ -1, ∀ᶠ m in 𝓝 ((), t), P.CoincidesAt m p ())
    (hq : ∀ t ≥ 1, ∀ᶠ m in 𝓝 ((), t), P.CoincidesAt m q ()) {U : Set (Unit × ℝ)}
    (hU : ∀ t, |t| ≤ 1 → ((), t) ∈ U)
    (hr : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} 0) :
    ∃ K : Entries N N', (a - fun x y => (σ.number hP.toIsOver U (limits x y) : ℂ)) =
      K.differentialRight r - K.differentialLeft r' := by
  obtain ⟨S, hS, hSp, hSq, rfl⟩ := ha
  have hn (l : Unit × ℝ) : ‖l‖ = |l.2| := by
    rw [Prod.norm_def, Subsingleton.elim l.1 0, norm_zero, Real.norm_eq_abs]
    exact max_eq_right (abs_nonneg _)
  -- beyond its ends the path stands still at a regular datum
  have h1 {l : Unit × ℝ} (hl : 1 ≤ |l.2|) : ∃ d : Family F Unit, (∀ᶠ m in 𝓝 l, S.AgreesAt m d ()) ∧
      (∀ᶠ m in 𝓝 l, P.CoincidesAt m d ()) ∧
        ∀ x, (d.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0 := by
    obtain ⟨d, h1, h2⟩ : ∃ d : Family F Unit, (∀ᶠ m in 𝓝 l, S.AgreesAt m d ()) ∧
        ∀ᶠ m in 𝓝 l, P.CoincidesAt m d () := by
      rcases le_abs.1 hl with hl | hl
      exacts [⟨q, hSq _ hl, hq _ hl⟩, ⟨p, hSp _ (le_neg_of_le_neg hl), hp _ (le_neg_of_le_neg hl)⟩]
    refine ⟨d, h1, h2, fun x z hz => ?_⟩
    have h3 : (S.problem fun _ _ => ()).AgreesNear ((d.problem fun _ _ => ()).comp Prod.fst)
        (z.1, l.2) := h1.mono fun m hm => ⟨hm.1, hm.2, rfl⟩
    exact (h3.isRegularTo_iff (k := 0) (A := z.2)).1
      ((hS.isRegularTo x).mono (singleton_subset_iff.2 hz.2)) z ⟨hz.1, rfl⟩
  have hPr (x) : (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0 := by
    intro z hz L hL hF hk
    by_cases hl : |z.1.2| ≤ 1
    · exact hr x z ⟨hz.1, hz.2, hU _ hl⟩ L hL hF hk
    · obtain ⟨d, -, hPd, hd⟩ := h1 (not_le.1 hl).le
      exact isRegularTo_still hPd (hd x) hz.2 z ⟨hz.1, rfl⟩ L hL hF (hk.trans zero_le_one)
  -- beyond the ends the path is made equal to the regular one
  obtain ⟨R, hR, hRP⟩ := hP.exists_replaced hS.toIsIn h𝒟
    (ψ := fun m => Real.smoothTransition (m.2 ^ 2 - 1))
    (Real.smoothTransition.contDiff.comp ((contDiff_snd.pow 2).sub contDiff_const))
    (fun l => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩) fun l => by
      rcases lt_or_ge |l.2| 1 with hl | hl
      · exact .inl <| (continuous_snd.abs.continuousAt.eventually_lt_const hl).mono fun m hm =>
          Real.smoothTransition.zero_of_nonpos
            (sub_nonpos.2 ((sq_lt_one_iff_abs_lt_one m.2).2 hm).le)
      · obtain ⟨d, hSd, hPd, -⟩ := h1 hl
        exact .inr (hPd.mp (hSd.mono fun m h2 h3 => h3.trans h2.coincidesAt.symm))
  have h2 := Family.coincides fun l => (hRP l).1
  have h3 {Y : Family F (Unit × ℝ)} (hY : ∀ l, Y.CoincidesAt l P l) {x z}
      (hz : z ∈ (Y.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x})
      (h0 : (Y.problem fun _ _ => ()).HasDimension z 0) : |z.1.2| < 1 := by
    by_contra! hl
    obtain ⟨d, -, hPd, hd⟩ := h1 hl
    exact not_hasDimension_still (hPd.mono fun m hm => (hY m).trans hm) (hd x) hz h0
  have h4 (x y) : σ.number hR.toIsOver univ (limits x y) = σ.number hP.toIsOver U (limits x y) := by
    rw [σ.number_congr hR.toIsOver (U' := {m | |m.2| < 1}) fun z hz h0 =>
      ⟨fun _ => h3 (fun l => (hRP l).1) hz h0, fun _ => mem_univ _⟩,
      σ.number_congr hP.toIsOver (U' := {m | |m.2| < 1}) fun z hz h0 =>
        ⟨fun _ => h3 (fun l => ⟨rfl, fun _ _ => rfl⟩) hz h0, fun hz => hU _ (le_of_lt hz)⟩]
    refine (h2.number_eq _).trans (finsum_congr fun c => ?_)
    obtain ⟨hz, hx, hl⟩ := c.out.2
    split_ifs
    · refine (dif_pos hx).trans (Eq.trans ?_ (dif_pos hx).symm)
      exact σ.sign_eq hR.toIsOver hP.toIsOver ((hRP _).2.1 (Real.smoothTransition.zero_of_nonpos
        (sub_nonpos.2 ((sq_lt_one_iff_abs_lt_one _).2 hl).le))) _ hx _
    · rfl
  obtain ⟨Y, rfl, rfl⟩ : ∃ Y : ℤˣ → Family F (Unit × ℝ), Y (-1) = R ∧ Y 1 = S :=
    ⟨fun i => if i = 1 then S else R, if_neg (by decide), if_pos rfl⟩
  have h5 (i : ℤˣ) : (Y i).IsIn W Q 𝒟 ∧
      (∀ x, ((Y i).problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0) ∧
        ∀ x, ∀ z ∈ ((Y i).problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x},
          ((Y i).problem fun _ _ => ()).HasDimension z 0 → ‖z.1‖ ≤ 2 := by
    rcases Int.units_eq_one_or i with rfl | rfl
    · refine ⟨hS.toIsIn, fun x z hz L hL hF hk => hS.isRegularTo x z hz L hL hF
        (hk.trans zero_le_one), fun x z hz h0 => ?_⟩
      by_contra! hl
      obtain ⟨d, hSd, -, -⟩ := h1 (l := z.1) (by rw [← hn]; linarith)
      exact not_hasDimension_zero (hS.isRegularTo x) hz hSd h0
    · refine ⟨hR, fun x => h2.isRegularTo_iff.2 (hPr x), fun x z hz h0 => ?_⟩
      rw [hn]
      linarith [h3 (fun l => (hRP l).1) hz h0]
  obtain ⟨K, hK⟩ := h.exists_sub_eq (fun i => (h5 i).1) (ρ := 2) zero_le_two (fun l hl =>
    (hRP l).2.2 (Real.smoothTransition.one_of_one_le (by
      rw [hn] at hl
      nlinarith [sq_abs l.2]))) (fun i => (h5 i).2.1) fun i => (h5 i).2.2
  refine ⟨K, funext₂ fun x y => ?_⟩
  have h6 : (-1 : ℂ) ^ finrank ℝ (Unit × ℝ) = -1 := by
    rw [finrank_prod, finrank_zero_of_subsingleton, zero_add, finrank_self, pow_one]
  have h7 := hK x y
  rw [h4, h6, neg_one_mul, ← sub_eq_add_neg] at h7
  exact h7

end FurtherProofs.InstantonKnot.Bordism
