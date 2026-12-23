/-
Good right paths of the small waves in the setting of a band slide.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.BandPiece
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.GoodPathExists
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Map
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Setting

/-!
# Good paths of small waves

Outside a disc slightly inside the right core the capped piece of a small wave of neck bands has
only the region of the basepoint, so its data have good right paths as near the complex structure
as wanted.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.eventually_exists_isGoodPiece`: the paths.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (bandCurve)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_upper)
open FloerTheory.BorderedUniqueness.Cap

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- What the right piece leaves outside the closed disc of radius `3/8` is on the left outside the
closed disc of radius `21/128`. -/
theorem mem_left_outside_of_notMem_right {p : GluedSurface L H}
    (hp : p ∉ right L H '' (H.endChart.symm '' closedBall 0 (3 / 8))ᶜ) :
    p ∈ left L H '' (L.endChart.symm '' closedBall 0 (21 / 128))ᶜ := by
  rcases exists_outer_or_neck L H p with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨r, hr, θ, -, rfl⟩
  · exact ⟨x, notMem_disc_of_ball (by norm_num) hx, rfl⟩
  · exact absurd ⟨y, notMem_disc_of_ball (by norm_num) hy, rfl⟩ hp
  have hr0 : 0 < r := by linarith [hr.1]
  have hn := norm_neckAt (θ := θ) hr0.le
  refine ⟨_, fun h => hp ?_, rfl⟩
  rw [symm_mem_disc_iff L (hn.trans_lt (by linarith [hr.2])) (by norm_num), hn] at h
  rw [neckAt, left_symm_eq_right L H (by rw [hn]; linarith [hr.1]) (by rw [hn]; linarith [hr.2])]
  refine ⟨_, fun h' => ?_, rfl⟩
  have hn' : ‖1 / (16 * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ = 1 / (16 * r) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, hn]
  have h1 : 1 / (16 * r) < 1 := by rw [div_lt_one (by linarith)]; linarith [hr.1]
  rw [symm_mem_disc_iff H (hn'.trans_lt h1) (by norm_num), hn', div_le_iff₀ (by linarith)] at h'
  linarith

variable {Q : Set (GluedSurface L H)} {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}

/-- The capped pieces of a small wave have only the regions of the basepoints outside a set that
holds the upper circles and has closure inside the right core. -/
theorem exists_confiningSet_wave (hG : IsNeckBands L H Q G) :
    ∃ U : Set (GluedSurface L H), closure U ⊆ interior (rightCore L H) ∧
      (∀ i k, range ((cappedBased L H i).upper k) ⊆ U) ∧
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ i
        (hb : IsDiagramFamily (cappedBased L H i) (cappedSelect (bandCurve G (τ, 0)) i))
        (hbu : CurveFamily.Crosses (cappedSelect (bandCurve G (τ, 0)) i)
          (cappedBased L H i).upper),
        Uᶜ ⊆ closure
          (withCircles hb (isDiagramFamily_upper (cappedBased L H i)) hbu).baseRegion := by
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  set U : Set (GluedSurface L H) := right L H '' (H.endChart.symm '' closedBall 0 (3 / 8))ᶜ
  -- the left outside a disc between that of the core and that of `U`
  set E : Set (GluedSurface L H) := left L H '' (L.endChart.symm '' ball 0 (21 / 128))ᶜ
  have hE : IsClosed E :=
    (((L.endChart.symm.isOpen_image_of_subset_source isOpen_ball fun z hz =>
      mem_endChart_target L ((mem_ball_zero_iff.1 hz).trans (by norm_num))).isClosed_compl.isCompact
    ).image_of_continuousOn ((left L H).continuousOn.mono fun x hx =>
      mem_left_of_notMem L H le_rfl (notMem_disc_of_ball (by norm_num) hx))).isClosed
  have hEO : E ⊆ left L H '' (L.endChart.symm '' closedBall 0 (5 / 32))ᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, notMem_disc_of_ball (by norm_num) hx, rfl⟩
  set N : Set (GluedSurface L H) := left L H '' (L.endChart.symm '' closedBall 0 (21 / 128))ᶜ
  have hN : IsOpen N := (left L H).isOpen_image_of_subset_source
    (isCompact_disc L (by norm_num)).isClosed.isOpen_compl
    fun x hx => mem_left_of_notMem L H (by norm_num) hx
  choose τ₀ hτ₀ hreg using fun i => hG.exists_translate_baseRegion_of_subset i hE hEO
  refine ⟨U, ?_, fun i k => ?_, ?_⟩
  · refine (closure_minimal (image_mono (compl_subset_compl.2 (image_mono ball_subset_closedBall)))
      (((H.endChart.symm.isOpen_image_of_subset_source isOpen_ball fun z hz =>
        mem_endChart_target H ((mem_ball_zero_iff.1 hz).trans (by norm_num))
        ).isClosed_compl.isCompact
      ).image_of_continuousOn ((right L H).continuousOn.mono fun y hy =>
        mem_right_of_notMem L H le_rfl (notMem_disc_of_ball (by norm_num) hy))).isClosed).trans ?_
    rintro _ ⟨y, hy, rfl⟩
    exact right_mem_interior_rightCore L H (notMem_disc_of_ball (by norm_num) hy)
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, notMem_disc H (beta_notMem H k t) (closedBall_subset_ball (by norm_num)), rfl⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min (hτ₀ 0) (hτ₀ 1))] with τ hτ i hb hbu
  have hlt : |τ| + |(0 : ℝ)| < τ₀ i := by
    rw [abs_of_pos hτ.1, abs_zero, add_zero]
    fin_cases i
    exacts [hτ.2.trans_le (min_le_left _ _), hτ.2.trans_le (min_le_right _ _)]
  set C : Set (GluedSurface L H) :=
    circleSet (cappedSelect (bandCurve G (τ, 0)) i) ∪ circleSet (cappedBased L H i).upper
  set B := withCircles hb (isDiagramFamily_upper (cappedBased L H i)) hbu
  have hdense : Dense Cᶜ := by
    rw [compl_union]
    exact (dense_compl_iUnion_range (S := B.Surface) B.isCurveFamily_lower).inter_of_isOpen_left
      (dense_compl_iUnion_range (S := B.Surface) B.isCurveFamily_upper)
      (isClosed_iUnion_of_finite fun a =>
        (isCompact_range (B.isCurveFamily_lower.continuous a)).isClosed).isOpen_compl
  have hbase : N ∩ Cᶜ ⊆ B.baseRegion := fun p hp => by
    have h := hreg i (τ, 0) hlt p (image_mono (compl_subset_compl.2
      (image_mono ball_subset_closedBall)) hp.1) hp.2
    refine mem_iUnion.2 ⟨(0 : Fin 1), ?_⟩
    show p ∈ connectedComponentIn Cᶜ (gluedBasepoint L H)
    exact (connectedComponentIn_eq h).subset (mem_connectedComponentIn hp.2)
  exact fun p hp => closure_mono hbase
    (hdense.open_subset_closure_inter hN (mem_left_outside_of_notMem_right hp))

variable {s j : Fin (L.genus + H.genus)} {ψ : ℝ × ℝ → GluedSurface L H} {u₀ w₀ δ : ℝ}

/-- **Good right paths of a small wave**, as near the complex structure as wanted. -/
theorem eventually_exists_isGoodPiece (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∀ (hb : ∀ i, IsDiagramFamily (cappedBased L H i) (cappedSelect (bandCurve G (τ, 0)) i))
        (hbu : ∀ i, CurveFamily.Crosses (cappedSelect (bandCurve G (τ, 0)) i)
          (cappedBased L H i).upper),
        (∀ i, (withCircles (hb i) (isDiagramFamily_upper (cappedBased L H i))
          (hbu i)).IsAdmissible) →
      ∀ D : (i : Fin 2) → AnalyticData
          (withCircles (hb i) (isDiagramFamily_upper (cappedBased L H i)) (hbu i)),
        (∀ i, (D i).nearDiagonal = (D 0).nearDiagonal ∧ (D i).metric = (D 0).metric) →
      ∀ O ∈ 𝓝 (complexStructurePath
          (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
        ∃ J ∈ O, IsGoodPiece hb hbu D J := by
  obtain ⟨U, hUC, hup, hev⟩ := exists_confiningSet_wave hS.bands
  filter_upwards [hev] with τ hτ hb hbu hadm D hD O hO
  exact exists_goodPath hb hbu hadm hUC hup (fun i => hτ i (hb i) (hbu i)) D
    (fun i => (hD i).1) (fun i => (hD i).2) hO

end FloerTheory.BorderedUniqueness.Lower

end
