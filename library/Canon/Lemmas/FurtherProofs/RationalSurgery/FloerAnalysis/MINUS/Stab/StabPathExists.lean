/-
Long necks exist.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.StabPathDbar
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.StabPathFormulas
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.StabPathParams
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.Theta

/-!
# Long necks exist

For a point of stabilisation of a good path there are constants and an open set about the crossing
tuples such that, for every short parameter, the path of the long neck with its data has all
properties of a model of a long neck.

## Main results

* `FloerAnalysis.Stab.StabSetup.hasNeckModels`: long necks exist.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery
open PairBlend

/-- An area bound holds with any larger constant. -/
theorem HasAreaBound.mono {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    [Nonempty Y]
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : Y => TangentSpace 𝓘(ℝ, ℂ) p}
    {K K' : ℝ≥0} (h : HasAreaBound g K) (hK : K ≤ K') : HasAreaBound g K' :=
  fun d Ω u h₁ h₂ h₃ h₄ f h₅ h₆ N h₇ h₈ M h₉ =>
    (h d Ω u h₁ h₂ h₃ h₄ f h₅ h₆ N h₇ h₈ M h₉).trans (by gcongr)

/-- The sum of the areas of a lift of a nearly symmetric path is nonnegative. -/
theorem factorArea_nonneg_of_path {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] [Nonempty Y] {d : ℕ} {V : Set (SymmetricProductSpace Y d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : Y => TangentSpace 𝓘(ℝ, ℂ) p}
    {J : ℝ → ∀ x : SymmetricProductSpace Y d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {p : Fin d → Y} (hp : Function.Injective p) {v w : Fin d → ℂ}
    (hw : J s (SymmetricProductSpace.mk p) (mkDeriv p v) = mkDeriv p w) :
    0 ≤ factorArea g p v w := by
  by_cases hV : SymmetricProductSpace.mk p ∈ V
  · rw [hJ.2.1 s hs _ hV, ← mkDeriv_smul_I] at hw
    rw [← (bijective_mkDeriv hp).1 hw]
    exact factorArea_smul_I_nonneg g p v
  · by_cases hv : v = 0
    · subst hv
      refine Finset.sum_nonneg fun k _ => ?_
      rw [Pi.zero_apply, mul_zero]
      exact ((g.symm (p k) _ _).trans (map_zero ((g.inner (p k)) (w k)))).ge
    · exact (hJ.2.2 s hs p hV v w hv hw.symm).le

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}

/-- **Long necks exist.** -/
theorem StabSetup.hasNeckModels (S : StabSetup D A J) : S.HasNeckModels := by
  classical
  obtain ⟨g₀, k₀, d, hd₁, hd, Srf, hty, lo, up, wb, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := D
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have : CompactSpace Srf := hty.compactSpace
  obtain ⟨J₀, ⟨hMk, -, -, -, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  set c₀ := S.coord with hc₀
  have hJI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace Srf (m + 1),
      (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → ∀ v : Fin (m + 1) → ℂ,
        J s x v = Complex.I • v :=
    fun s hs x hx => S.good.1.2.1 s hs x (S.mem_nearDiagonal x hx)
  obtain ⟨χ, hχ, hχI, hχ0, hχ1⟩ := exists_torusCutoff
  obtain ⟨κ, hκ, hκI, hκ0, hκ1⟩ := exists_punctureCutoff
  obtain ⟨B, hB, hcut⟩ := exists_neckCutoff
  obtain ⟨χ₃, K₃, O, hχ₃, hχ₃I, hχ₃0, hK₃, hnd, hfarMk, hOo, hΞO, hO⟩ :=
    exists_othersCutoff (m := m) (c₀ := c₀) S.target
      (hMk.isClosed.union (isClosed_closure (s := S.guard))) S.crossings.finite_toSet
      S.points_crossing
      fun ξ hξ a ha hne => fun h => h.elim (S.notMem_marked ξ hξ a ha hne)
        (S.notMem_guard ξ hξ a ha)
  obtain ⟨μ, M, hμ, h1, hsizes⟩ := exists_neckSize (c₀ := c₀) S.target hg
  obtain ⟨K, hK⟩ := exists_area_le_of_split c₀ S.target A.metric hg AngleTorus.flatMetric
    AngleTorus.flatMetric_mul_I
  obtain ⟨C, hC, hzones⟩ := eventually_isNeckZone (c₀ := c₀) hB hχ₃ hχ₃I hχ₃0 hK₃ hnd
    (fun x hx a ha => (hfarMk x hx a ha).1) hκ hκI hκ0
  have hT : ∀ (a : ℝ) (n : ℕ) (b : ℝ), n ≠ 0 → 0 < b → ∀ᶠ t : ℝ in 𝓝[>] 0, a * t ^ n < b :=
    fun a n b hn hb => (tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun t : ℝ => a * t ^ n).tendsto' 0 0
        (by simp [hn]))).eventually (Iio_mem_nhds hb)
  refine ⟨B, K + 1, χ, O, hχ, hχI, hχ1, hOo, hΞO, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hzones,
    hT (32 * M * C) 10 μ (by norm_num) hμ,
    hT ((m + 2) * 256 / μ * (C + B + 1) ^ 2) 19 1 (by norm_num) one_pos,
    S.eventually_exists_isNeckMap hB hOo
      (fun x hx => let ⟨b, x₃, h, h', _, h''⟩ := hO x hx; ⟨b, x₃, h, h', h''⟩) rfl,
    eventually_notMem_annulus (c₀ := c₀) hMk,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with t (ht : 0 < t)
    hzone hsmall₁₀ hsmall₁₉ hmap hann (ht2 : t < 1 / 2)
  have ht1 : t ^ 20 ≤ 1 := pow_le_one₀ ht.le (by linarith)
  obtain ⟨c, hc, hpt⟩ := exists_isShrunkCoordinate c₀ S.target (pow_pos ht 20) ht1
  obtain ⟨β, hβ⟩ := hcut (t ^ 5) (pow_pos ht 5) (pow_le_one₀ ht.le (by linarith))
  obtain ⟨hz, htwist⟩ := hzone c β hc hβ
  have hsmall : ∀ q ∈ zoneCore (t ^ 5) K₃, 32 * M * ‖neckTwist χ₃ κ (t ^ 20) β q‖ ≤ μ :=
    fun q hq => by
      nlinarith [htwist q hq, zero_le_one.trans h1.2, norm_nonneg (neckTwist χ₃ κ (t ^ 20) β q)]
  have hsub : (c.coord 0).source ⊆ (c₀.coord 0).source := fun x hx => ((hc.mem_source x).1 hx).1
  have hdis := S.disjoint.mono_left hsub
  obtain ⟨g', hg', hold, hnew, harea⟩ := hK (t ^ 20) (pow_pos ht 20) ht1 c hc.target
    fun x hx => ⟨hsub hx, hc.coord_eq x hx⟩
  obtain ⟨hbase, hdata, hmeet, hcl⟩ := isNearlySymmetric_neckBasePath (χ := χ) _ c
    hc.target hdis A (fun x ⟨a, ha, hac⟩ => S.mem_nearDiagonal x ⟨a, ha, hsub hac⟩) hχ hχI hχ0
    hg' hold S.good.1
  have hsize := fun q (hq : q ∈ zoneCore (t ^ 5) K₃) =>
    hz.metricSize_mem hold hnew h1 hsizes hq
  have hMN : ∀ q ∈ zoneCore (t ^ 5) K₃,
      8 * M * ‖neckTwist χ₃ κ (t ^ 20) β q‖ < μ := fun q hq => by
    linarith [hsmall q hq]
  have hpath := hz.isNearlySymmetricPathFor_stabPath S.mem_nearDiagonal hbase hg' hμ
    fun q hq => ⟨(hsize q hq).1, (hsize q hq).2, hMN q hq⟩
  let A' : AnalyticData (modelDiagram _ c hc.target hdis) :=
    { marked := modelMarked c A.marked
      nearDiagonal := neckNearDiagonal c A.nearDiagonal \
        neckZoneChart c c₀ (t ^ 5) '' zoneCore (t ^ 5) K₃
      metric := g'
      isData :=
        ⟨hdata.1, hdata.2.1, isNearlySymmetricData_sdiff_zone _ _ _ _ _ _ _
          hz.isCompact_zoneCore hz.zoneCore_subset (fun q hq => hnd q.1 hq.1) hdata.2.2
          fun q hq a ha => hz.notMem_modelMarked (fun x hx b hb hM => (hfarMk x hx b hb).2
              (Or.inl hM)) hann hq ha⟩
      meetsEveryRegion := hmeet
      disjoint_closure := hcl.mono_left (closure_mono sdiff_subset)
      w_mem := fun i =>
        Or.inr ⟨wb i, ⟨A.w_mem i, (notMem_coord_source _ c hdis).2.2 i⟩, rfl⟩ }
  have p10 : t ^ 10 ≤ t ^ 5 := pow_le_pow_of_le_one ht.le (by linarith) (by norm_num)
  have hl15 : 4 * t ^ 20 ≤ t ^ 15 := by
    nlinarith [pow_le_pow_left₀ ht.le ht2.le 5, pow_pos ht 15]
  have p15 : t ^ 15 ≤ t ^ 4 := pow_le_pow_of_le_one ht.le (by linarith) (by norm_num)
  have p43 : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one ht.le (by linarith) (by norm_num)
  have p3 : t ^ 3 ≤ 3 := (pow_le_one₀ ht.le (by linarith)).trans (by norm_num)
  have h54 : 2 * t ^ 5 < t ^ 4 := by nlinarith [pow_pos ht 4]
  obtain ⟨hneck, hpunct⟩ := hz.le_metricSize hg hold hnew h1 hsizes
  set J' := stabPath c c₀ (t ^ 5) χ χ₃ κ (t ^ 20) β J
  have hJone : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace Srf (m + 1),
      Scaling.scaleToI 1 (Scaling.modelMap (J s x)) = Scaling.modelMap (J s x) :=
    fun s hs x => scaleToI_one_of_isPath S.good.1 hs x
  have hθ : IsThetaPath c c₀ (t ^ 5) (t ^ 20) β O J J' :=
    { eq_I := hJI
      eq_prod := fun s hs x hx e he v b =>
        hz.stabPath_gluePoint S.mem_nearDiagonal hbase hχ1 hJone hs hx he v b
      eq_I_of_two := fun s hs y h2 hann v =>
        hz.stabPath_eq_I_of_two S.mem_nearDiagonal hbase hJI hs h2 hann v
      eq_zone := fun s hs {m'} append happ q hqO hr1 hr2 hsum v a b hab => by
        have hmm : m' = m := by
          have h := congrArg Multiset.card (happ (q.1, c₀.point 0))
          rw [card_points, Multiset.card_cons, card_points] at h
          omega
        subst hmm
        obtain rfl : append = appendPoint := funext fun p =>
          SymmetricProductSpace.ext (by rw [happ p, points_appendPoint])
        obtain ⟨b', x₃, hx, ⟨hb₀, hb1⟩, hχ₃1, hfar⟩ := hO _ hqO
        rw [points_appendPoint] at hx
        have hcf : c₀.point 0 ∉ points x₃ := fun hc' => by
          have := norm_coord_of_mem_farSide (hfar _ hc') (c₀.point_mem 0)
          rw [c₀.coord_point 0, norm_zero] at this
          linarith
        have hb' : c₀.point 0 = b' := (Multiset.mem_cons.1
          (hx ▸ Multiset.mem_cons_self _ _)).resolve_right hcf
        rw [← hb', Multiset.cons_inj_right] at hx
        obtain rfl : q.1 = x₃ := SymmetricProductSpace.ext hx
        exact hz.stabPath_zone hκ1 s hχ₃1 hfar ⟨hr1, hr2⟩ hsum v hab }
  obtain ⟨Θ, hΘ⟩ := hmap c hc.target hdis β J' hc hβ hθ
  refine ⟨c, hc.target, hdis, β, A', J', Θ,
    { toIsNeckMap := hΘ
      pos := ht
      lt_half := ht2
      shrunk := hc
      point_eq := hpt
      cutoff := hβ
      isPath := hpath
      isInvariantI := hg'
      metric_eq := hold
      area_le := HasAreaBound.mono harea (le_add_of_nonneg_right zero_le_one)
      eq_I_band := fun s hs y ⟨a, ha, hab⟩ v => ?_
      eq_I_guard := fun s hs y ⟨a, haU, hay⟩ v =>
        hz.stabPath_eq_I_of_point S.mem_nearDiagonal hbase hs
          (disjoint_left.1 S.disjoint_guard (subset_closure haU))
          (fun x hx hax => (hfarMk x hx a hax).2 (Or.inr (subset_closure haU))) hay
          (fun x hx => S.good.1.2.1 s hs x (S.guard_nearDiagonal x ⟨a, hx, haU⟩)) v
      eq_split := fun s hs y hy v => ?_
      collapse := fun s hs y a hy h2 f hfa hfb v => ?_
      sum_holomorphic := fun s hs y h2 hyO hsum v => ?_
      neck_energy := fun s hs p v w hp hband hw => ?_
      sum_dbar := fun s hs p v w hp hw => ?_ }⟩
  · rcases hab with hab | hab
    · exact hz.stabPath_eq_I_band S.mem_nearDiagonal hJI hbase hs hl15 (by linarith [hz.radius])
        (Or.inl p10) ⟨a, ha, hab⟩ v
    · exact hz.stabPath_eq_I_band S.mem_nearDiagonal hJI hbase hs (hl15.trans p15) (by norm_num)
        (Or.inr h54.le) ⟨a, ha, hab⟩ v
  · exact hz.stabPath_eq_split S.mem_nearDiagonal hbase hχ0 (hl15.trans (p15.trans p43))
      (h54.trans_le p43) p3 hs hy v
  · exact hz.mfderiv_map_stabPath S.mem_nearDiagonal hJI hbase hs hy h2 hfa hfb v
  · exact hz.mfderiv_torusSum_stabPath S.mem_nearDiagonal hJI hbase hκ1
      (fun x hx => let ⟨b, x₃, h, _, h', h''⟩ := hO x hx; ⟨b, x₃, h, h', h''⟩) hs h2 hyO hsum v
  · exact hz.stabPath_energy_le S.mem_nearDiagonal hJI hbase hg' hμ
      (fun q hq => ⟨(hsize q hq).1, (hsize q hq).2, hsmall q hq⟩) hs hp hband hw
  · have harea0 := factorArea_nonneg_of_path hpath hs hp hw
    have hC' : C * t ^ 10 ≤ (C + B + 1) * t ^ 10 := by gcongr; linarith
    have hl' : (B + 1) * (t ^ 20 / (t ^ 5) ^ 2) ≤ (C + B + 1) * t ^ 10 := by
      rw [show t ^ 20 / (t ^ 5) ^ 2 = t ^ 10 by field_simp]
      gcongr
      linarith
    refine (hz.stabPath_dbar_le S.mem_nearDiagonal hJI hbase hg' hμ
      (fun q hq => ⟨(hsize q hq).1, (hsize q hq).2, hsmall q hq⟩) hneck hpunct
      (fun q hq => (htwist q hq).trans hC') hl' hs hp hw harea0).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ harea0
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hsmall₁₉.le ht.le, mul_nonneg K.coe_nonneg ht.le]

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
