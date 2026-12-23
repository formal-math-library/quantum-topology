/-
The heights of the punctures through a collision without translations.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsHeights

/-!
# The heights of the punctures through a collision

A deformation near the trivial one moves the level of a collision up by its height component there.
So for small offsets `(0, d)` the two heights of the split maps near the level are a distance `d`
apart, and the set of their heights determines the offset.

## Main results

* `BorderedFloer.Isotopy.East.LevelSplit.exists_eventually_heights`: the heights near the level.
* `BorderedFloer.Isotopy.East.IsHeightPair.eq`: they determine the offset.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis
open BorderedFloer.Strips BorderedFloer.Strips.East BorderedFloer.Strips.East.LevelSplit

noncomputable section

namespace BorderedFloer.Isotopy.East

/-- Nearer than `ε` to `t₀` the set `T` has only the numbers `t₀ + c` and `t₀ + c + d`, which are
near to it. -/
structure IsHeightPair (T : Set ℝ) (ε t₀ c d : ℝ) : Prop where
  /-- The distances are small. -/
  small : |d| < ε / 4 ∧ |c| < ε / 4
  /-- The two numbers. -/
  mem : t₀ + c ∈ T ∧ t₀ + c + d ∈ T
  /-- There are no others. -/
  eq_or_eq : ∀ t ∈ T, |t - t₀| < ε → t = t₀ + c ∨ t = t₀ + c + d

/-- **The set determines the distance** of the two numbers. -/
theorem IsHeightPair.eq {T : Set ℝ} {ε t₀ c d c' d' : ℝ} (h : IsHeightPair T ε t₀ c d)
    (h' : IsHeightPair T ε t₀ c' d') (hd : 0 < d) (hd' : 0 < d') : d = d' := by
  obtain ⟨h1, h2⟩ := h.small
  rw [abs_lt] at h1 h2
  rcases h'.eq_or_eq _ h.mem.1 (abs_lt.2 ⟨by linarith, by linarith⟩) with e | e <;>
    rcases h'.eq_or_eq _ h.mem.2 (abs_lt.2 ⟨by linarith, by linarith⟩) with e' | e' <;> linarith

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : Strips.CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ}

namespace LevelSplit

/-- **The heights near the level.**  For small offsets and parameters the punctures of the maps near
the level lie at the height of the moved level and `d` above it. -/
theorem exists_eventually_heights (S : Strips.East.LevelSplit M t₀) [BorderedRiemannSurface X]
    [CompactSpace X] (hfin : E.Finite) (hre : ∀ q ∈ E, (v q).re = 1) {c₀ : κ}
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hc₀ : M.data.centre c₀ = 1 + t₀ * Complex.I)
    (hnz : ∀ j, ∃ q ∈ S.level, S.exps q j ≠ 0) :
    ∃ ε > (0 : ℝ), ∀ᶠ a : ℝ × M.data.Parameter in 𝓝 (0, 0), ∀ Ht : Set ℝ, (∀ t : ℝ, t ∈ Ht ↔
        ∃ z ∈ S.splitEast ![0, a.1], M.data.deform a.2 z = 1 + t * Complex.I) →
      IsHeightPair Ht ε t₀ (a.2.2 c₀) a.1 := by
  have hev : ∀ q ∈ E, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      q ∈ S.level ∨ 2 * ε ≤ |(v q).im - t₀| := fun q hq => by
    by_cases hl : q ∈ S.level
    · exact .of_forall fun ε => .inl hl
    · have hne : (v q).im ≠ t₀ := fun he => hl ⟨hq, Complex.ext (by simp [hre q hq]) (by simp [he])⟩
      refine ((ge_mem_nhds (half_pos (abs_pos.2 (sub_ne_zero.2 hne)))).filter_mono
        nhdsWithin_le_nhds : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ |(v q).im - t₀| / 2).mono
        fun ε hε => .inr (by linarith)
  obtain ⟨ε, hε, hall⟩ := (eventually_mem_nhdsWithin.and
    ((Filter.eventually_all_finite hfin).2 hev)).exists
  replace hε : 0 < ε := hε
  refine ⟨ε, hε, ?_⟩
  obtain ⟨hρ0, -, hρR⟩ := S.innerRadius_spec
  have hd : ∀ᶠ a : ℝ × M.data.Parameter in 𝓝 (0, 0),
      |a.1| < min (ε / 4) (min (M.data.bump c₀).rIn S.innerRadius) :=
    (continuous_fst.abs.tendsto' ((0 : ℝ), (0 : M.data.Parameter)) 0 (by simp)).eventually
      (gt_mem_nhds (lt_min (by linarith) (lt_min (M.data.bump c₀).rIn_pos hρ0)))
  have hc : ∀ᶠ a : ℝ × M.data.Parameter in 𝓝 (0, 0), |a.2.2 c₀| < ε / 4 :=
    ((((continuous_apply c₀).comp (continuous_snd.comp continuous_snd)).abs).tendsto'
      ((0 : ℝ), (0 : M.data.Parameter)) 0 (by simp)).eventually (gt_mem_nhds (by linarith))
  have hb := (continuous_snd.tendsto ((0 : ℝ), (0 : M.data.Parameter))).eventually
    (M.data.eventually_dist_deform_le (show (0 : ℝ) < ε / 2 by linarith))
  filter_upwards [hd, hc, hb] with ⟨d, b⟩ hd hc hb Ht hHt
  simp only [lt_min_iff] at hd
  have hsR : ∀ j, |(![0, d] : Fin 2 → ℝ) j| < S.radius := fun j => by
    fin_cases j <;> simp <;> linarith [abs_nonneg d]
  have hedge : ∀ q ∈ S.level, ∀ j,
      M.data.deform b (chartPoint (M.cover.chart (S.chart q)) (1, t₀ + (![0, d] : Fin 2 → ℝ) j)) =
        1 + ((t₀ + b.2 c₀ + (![0, d] : Fin 2 → ℝ) j : ℝ) : ℂ) * Complex.I := fun q hq j => by
    obtain ⟨-, -, h1, h2⟩ := edgePoint_spec (S := S) hq (hsR j)
    have hdist : dist (1 + ((t₀ + (![0, d] : Fin 2 → ℝ) j : ℝ) : ℂ) * Complex.I)
        (M.data.centre c₀) ≤ (M.data.bump c₀).rIn := by
      rw [dist_eq_norm]
      conv_lhs => rw [hc₀]
      fin_cases j
      · simp [(M.data.bump c₀).rIn_pos.le]
      · simp [add_mul, Complex.norm_real, hd.2.1.le]
    rw [M.data.deform_of_mem_boundary b h1, h2, heightShift_of_dist_le _ b.2 (l := c₀) hdist
      fun l' hl' => le_of_lt <| not_le.1 fun h => disjoint_left.1 (hsep hl') (mem_closedBall.2 h)
        (mem_closedBall.2 (hdist.trans (M.data.bump c₀).rIn_lt_rOut.le))]
    push_cast
    ring
  have hin : ∀ j, t₀ + b.2 c₀ + (![0, d] : Fin 2 → ℝ) j ∈ Ht := fun j => by
    obtain ⟨q, hq, hj⟩ := hnz j
    exact (hHt _).2 ⟨_, .inr ⟨q, hq, j, hj, rfl⟩, hedge q hq j⟩
  refine ⟨⟨hd.1, hc⟩, ⟨by simpa using hin 0, by simpa using hin 1⟩, fun t ht htε => ?_⟩
  obtain ⟨z, hz, he⟩ := (hHt t).1 ht
  rcases hz with ⟨hzE, hzl⟩ | ⟨q, hq, j, -, rfl⟩
  · have h1 := (hall z hzE).resolve_left hzl
    have h2 : |(M.data.deform b z).im - (v z).im| < ε := by
      rw [← Complex.sub_im]
      exact ((Complex.abs_im_le_norm _).trans
        ((dist_eq_norm _ _).symm.trans_le (hb z))).trans_lt (by linarith)
    have h3 := abs_sub_le (v z).im (M.data.deform b z).im t₀
    rw [abs_sub_comm (v z).im (M.data.deform b z).im, he] at h3
    rw [he] at h2
    simp at h2 h3
    linarith
  · have h := congrArg Complex.im (he.symm.trans (hedge q hq j))
    simp only [Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re] at h
    fin_cases j <;> simp at h <;> simp [h]

end LevelSplit

end BorderedFloer.Isotopy.East
