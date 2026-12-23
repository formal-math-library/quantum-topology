import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.FurtherNotions.EmbeddedCut.MovedEmbeddings

/-!
# Sublevel parts of nearby embedded manifolds

Let `j₀` embed a compact manifold in `V × ℝ` such that the height `b₀` is a regular value which is
taken only at interior points. The part below the height `b` of an embedded manifold near `j₀`, `b`
near `b₀`, is then the image of the part of the manifold below `b₀` under an embedding near `j₀`.

## Main results

* `FurtherNotions.EmbeddedCut.exists_emb_sublevel`: the embeddings.
-/

open Set Function Topology Filter Manifold Published2.ManifoldSpace
open ComparisonTheorems.CobordismCategory CobordismProgram.Topological
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.EmbeddedCut

/-- Constants that converge do so with all derivatives. -/
theorem tendstoJets_of_tendsto {P E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter P} {c : P → F} {c₀ : F}
    (hc : Tendsto c l (𝓝 c₀)) (x : E) : TendstoJets ⊤ l (fun q _ => c q) (fun _ => c₀) x where
  contDiffAt := .of_forall fun _ => contDiffAt_const
  eventually_contDiffAt := .of_forall fun _ => contDiffAt_const
  tendsto k _ := by
    cases k with
    | zero =>
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact ((continuousMultilinearCurryFin0 ℝ E F).symm.continuous.tendsto c₀).comp
        (hc.comp tendsto_fst)
    | succ k =>
      simp only [iteratedFDeriv_succ_const]
      exact tendsto_const_nhds

variable {V F H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The times by which the points near the level `b₀` of `j₀` are moved: a cut-off multiple of the
difference of the heights above the two levels. -/
def levelTime (j₀ : Emb (V × ℝ) I M) {b₀ : ℝ} (κ : ContDiffBump b₀) (q : ℝ × Emb (V × ℝ) I M)
    (x : M) : ℝ :=
  κ (j₀.1 x).2 * ((q.2.1 x).2 - q.1 - (j₀.1 x).2 + b₀)

theorem isVanishing_levelTime (j₀ : Emb (V × ℝ) I M) {b₀ : ℝ} (κ : ContDiffBump b₀)
    (hint : ∀ x, |(j₀.1 x).2 - b₀| ≤ κ.rOut → I.IsInteriorPoint x) :
    IsVanishing I (𝓝 (b₀, j₀)) {x | |(j₀.1 x).2 - b₀| ≤ κ.rOut} (levelTime j₀ κ) where
  isClosed := isClosed_le (((continuous_snd.comp j₀.1.contMDiff.continuous).sub
    continuous_const).abs) continuous_const
  isInteriorPoint := hint
  eq_zero q x hx := by
    rw [levelTime, κ.zero_of_le_dist (not_le.1 hx).le, zero_mul]
  contMDiff q := by
    have h1 : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => (j₀.1 x).2 :=
      contDiff_snd.contMDiff.comp j₀.1.contMDiff
    have h2 : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => (q.2.1 x).2 :=
      contDiff_snd.contMDiff.comp q.2.1.contMDiff
    exact (κ.contDiff.contMDiff.comp h1).mul (((h2.sub contMDiff_const).sub h1).add contMDiff_const)
  tendstoJets x y hy := by
    have h1 := tendstoJets_emb_chart (j := Prod.snd) (l := 𝓝 (b₀, j₀)) continuousAt_snd hy
    have h2 := tendstoJets_of_tendsto (c := Prod.fst) (l := 𝓝 (b₀, j₀)) continuousAt_fst y
    have h3 : ContDiff ℝ ∞ fun w : ℝ × (V × ℝ) × V × ℝ =>
        κ w.2.2.2 * (w.2.1.2 - w.1 - w.2.2.2 + b₀) := by
      have := κ.contDiff (n := ⊤)
      fun_prop
    refine (TendstoJets.comp (.const h3 _) (h2.prodMk (h1.prodMk h1.limit))).congr
      (.of_forall fun _ => rfl) (.of_forall fun z => ?_)
    simp

/-- The height of `q.2` above `q.1` finally differs little from that of `j₀` above `b₀`. -/
theorem eventually_abs_height_sub_lt [CompactSpace M] (j₀ : Emb (V × ℝ) I M) (b₀ : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ q : ℝ × Emb (V × ℝ) I M in 𝓝 (b₀, j₀), ∀ x, |(q.2.1 x).2 - q.1 - (j₀.1 x).2 + b₀| < ε := by
  have hc : Continuous fun z : (ℝ × Emb (V × ℝ) I M) × M =>
      |(z.1.2.1 z.2).2 - z.1.1 - (j₀.1 z.2).2 + b₀| :=
    ((((continuous_snd.comp ((continuous_eval_emb continuous_id).comp
      (continuous_fst.snd.prodMk continuous_snd))).sub continuous_fst.fst).sub
      (continuous_snd.comp (j₀.1.contMDiff.continuous.comp continuous_snd))).add
      continuous_const).abs
  have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (b₀, j₀))
    (P := fun (q : ℝ × Emb (V × ℝ) I M) (x : M) => |(q.2.1 x).2 - q.1 - (j₀.1 x).2 + b₀| < ε)
    fun x _ => hc.continuousAt.eventually_lt_const (by simpa using hε)
  exact h.mono fun q hq x => hq x (mem_univ x)

/-- **Sublevel parts of nearby embedded manifolds.** If `b₀` is a regular value of the height of
`j₀`, taken only at interior points, there are embeddings `g q` that tend to `j₀` as `q` tends to
`(b₀, j₀)` and send the part of the manifold below `b₀` onto the part of the image of `q.2` below
`q.1`. -/
theorem exists_emb_sublevel [CompactSpace M] (j₀ : Emb (V × ℝ) I M) {b₀ r : ℝ} (hr : 0 < r)
    (hint : ∀ x, |(j₀.1 x).2 - b₀| ≤ r → I.IsInteriorPoint x)
    (hreg : ∀ x, (j₀.1 x).2 = b₀ → mfderiv I 𝓘(ℝ, ℝ) (fun x => (j₀.1 x).2) x ≠ 0) :
    ∃ g : ℝ × Emb (V × ℝ) I M → Emb (V × ℝ) I M, Tendsto g (𝓝 (b₀, j₀)) (𝓝 j₀) ∧
      ∀ᶠ q in 𝓝 (b₀, j₀),
        (g q).1 '' {x | (j₀.1 x).2 ≤ b₀} = range q.2.1 ∩ {p | p.2 ≤ q.1} := by
  classical
  have : T2Space M := j₀.2.isEmbedding.t2Space
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => (j₀.1 x).2 :=
    contDiff_snd.contMDiff.comp j₀.1.contMDiff
  obtain ⟨δ, A, hδ, hδr, hA, hA0, hAadd, hAh⟩ := exists_flow_across_level hs hr hint hreg
  let κ : ContDiffBump b₀ := ⟨δ / 3, 2 * δ / 3, by positivity, by linarith⟩
  have hv := isVanishing_levelTime j₀ κ fun x hx => hint x (hx.trans (by
    change 2 * δ / 3 ≤ r
    linarith))
  obtain ⟨θ, hθ, hθlim, hθjets⟩ := hv.exists_inverse_moves hA hA0 hAadd
  let g : ℝ × Emb (V × ℝ) I M → Emb (V × ℝ) I M := fun q =>
    if hq : IsSmoothEmbedding I 𝓘(ℝ, V × ℝ) ∞ (q.2.1 ∘ θ q) then ⟨⟨_, hq.contMDiff⟩, hq⟩ else j₀
  have hg : ∀ᶠ q in 𝓝 (b₀, j₀), ∀ x, (g q).1 x = q.2.1 (θ q x) := by
    filter_upwards [hθ] with q hq x
    let e : Diffeomorph I I M M ∞ :=
      { toFun := θ q
        invFun := fun x => A (levelTime j₀ κ q x) x
        left_inv := hq.1
        right_inv := hq.2.1
        contMDiff_toFun := hq.2.2.1
        contMDiff_invFun := hA.comp ((hv.contMDiff q).prodMk contMDiff_id) }
    have he : IsSmoothEmbedding I 𝓘(ℝ, V × ℝ) ∞ (q.2.1 ∘ θ q) := q.2.2.comp_diffeomorph e
    have hgq : g q = ⟨⟨_, he.contMDiff⟩, he⟩ := dif_pos he
    rw [hgq]
    rfl
  refine ⟨g, tendsto_emb_comp_moves continuousAt_snd hv.isClosed hv.isInteriorPoint
    (hθ.mono fun q hq => hq.2.2.2) hθlim hθjets hg, ?_⟩
  filter_upwards [hg, hθ, eventually_abs_height_sub_lt j₀ b₀ (show 0 < δ / 3 by positivity)]
    with q hq1 hq2 hq3
  -- the heights of the moved points
  have hle (x : M) : (j₀.1 (A (levelTime j₀ κ q x) x)).2 ≤ b₀ ↔ (q.2.1 x).2 ≤ q.1 := by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hq3 x)
    rcases le_or_gt |(j₀.1 x).2 - b₀| (2 * δ / 3) with hx | hx
    · have h3 : |levelTime j₀ κ q x| < δ / 3 := by
        rw [levelTime, abs_mul, abs_of_nonneg κ.nonneg]
        exact (mul_le_of_le_one_left (abs_nonneg _) κ.le_one).trans_lt (hq3 x)
      obtain ⟨h4, h5⟩ := abs_lt.1 h3
      obtain ⟨h6, h7⟩ := abs_le.1 hx
      rw [hAh x _ (hx.trans (by linarith)) (abs_le.2 ⟨by linarith, by linarith⟩)]
      rcases le_or_gt |(j₀.1 x).2 - b₀| (δ / 3) with hx' | hx'
      · rw [levelTime, κ.one_of_mem_closedBall (mem_closedBall_iff_norm.2 hx')]
        constructor <;> intro h8 <;> linarith
      · rcases lt_abs.1 hx' with h8 | h8 <;> constructor <;> intro h9 <;> linarith
    · rw [levelTime, κ.zero_of_le_dist hx.le, zero_mul, hA0]
      rcases lt_abs.1 hx with h8 | h8 <;> constructor <;> intro h9 <;> linarith
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [hq1]
    refine ⟨mem_range_self _, (hle _).1 ?_⟩
    rwa [hq2.1]
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    exact ⟨_, (hle x).2 hx, by rw [hq1, hq2.2.1]⟩

end FurtherNotions.EmbeddedCut
