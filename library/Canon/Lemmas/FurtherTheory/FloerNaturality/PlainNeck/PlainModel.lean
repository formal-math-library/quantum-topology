/-
The split path of a long neck has the properties of a model of a long neck.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.ConfinedTuples
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.PlainDbar
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathExists

/-!
# The split path as a model of a long neck

The path of a long neck is the split path changed near the crossing tuples.  With no crossing tuple
there is no change, so the split path has all properties of a model of a long neck for the empty
open set, at every short coordinate.  Read by a cut-off of radius one, the sum in the torus is
nearly holomorphic as well.

## Main results

* `FurtherTheory.FloerNaturality.exists_isNeckModel_plainPath`: the model.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab PairBlend

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}

/-- **The split path is a model of a long neck** for the empty open set, at every short coordinate,
and for it the sum in the torus read by a cut-off of radius one is nearly holomorphic. -/
theorem exists_isNeckModel_plainPath (S : StabSetup D A J) {χ : AngleTorus → ℝ}
    (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ e ∈ (torusCoordinates.coord 0).symm '' ball 0 (7 / 2), χ e = 0)
    (hχ1 : ∀ e ∈ crossNbhd (3 / 2), χ e = 1) (B₁ : ℝ) :
    ∃ (B : ℝ) (K : ℝ≥0), ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (c : BoundaryCoordinates D.Surface 1)
      (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)),
      IsShrunkCoordinate c S.coord (t ^ 20) → c.point 0 = S.coord.point 0 →
      ∃ (β : ℂ → ℝ) (A' : AnalyticData (modelDiagram D c hc hdis))
        (Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
          (SymmetricProductSpace (ModelSurface c) (D.d + 1))),
        IsNeckModel S B K χ ∅ t c hc hdis β A' (plainPath c hc hdis χ J) Θ ∧
        ∀ β₁ : ℂ → ℝ, IsNeckCutoff β₁ B₁ 1 → ∀ s ∈ Icc (0 : ℝ) 1,
          ∀ (p : Fin (D.d + 1) → ModelSurface c) (v w : Fin (D.d + 1) → ℂ), Function.Injective p →
          plainPath c hc hdis χ J s (SymmetricProductSpace.mk p) (mkDeriv p v) = mkDeriv p w →
          ‖∑ k, torusDeriv (pinchMap c (neckFunction S.coord β₁ (t ^ 20))) (p k) (v k) +
              Complex.I *
                ∑ k, torusDeriv (pinchMap c (neckFunction S.coord β₁ (t ^ 20))) (p k) (w k)‖ ^ 2 ≤
            K * t * factorArea A'.metric p v w := by
  classical
  obtain ⟨g₀, k₀, d, hd₁, hd, Srf, hty, lo, up, wb, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := D
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  let D : PointedDiagram := ⟨g₀, k₀, m + 1, hd₁, hd, Srf, hty, lo, up, wb, h₂, h₃, h₄, h₅, h₆, h₇,
    h₈, h₉, h₁₀⟩
  have : CompactSpace Srf := hty.compactSpace
  by_contra hG
  obtain ⟨J₀, ⟨hMk, -, -, -, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  refine hG ?_
  set c₀ := S.coord with hc₀
  have hJI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace Srf (m + 1),
      (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → ∀ v : Fin (m + 1) → ℂ,
        J s x v = Complex.I • v :=
    fun s hs x hx => S.good.1.2.1 s hs x (S.mem_nearDiagonal x hx)
  by_contra hG
  obtain ⟨κ, hκ, hκI, hκ0, -⟩ := exists_punctureCutoff
  obtain ⟨B, hB, hcut⟩ := exists_neckCutoff
  obtain ⟨μ, M, hμ, h1, hsizes⟩ := exists_neckSize (c₀ := c₀) S.target hg
  obtain ⟨K, hK⟩ := exists_area_le_of_split c₀ S.target A.metric hg AngleTorus.flatMetric
    AngleTorus.flatMetric_mul_I
  obtain ⟨C, -, hzones⟩ := eventually_isNeckZone (c₀ := c₀) (m := m) hB (χ₃ := fun _ => 0)
    (K₃ := ∅) contMDiff_const (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ _ => rfl) isCompact_empty
    (fun _ h => h.elim) (fun _ h => h.elim) hκ hκI hκ0
  have hT : ∀ (a : ℝ) (n : ℕ) (b : ℝ), n ≠ 0 → 0 < b → ∀ᶠ t : ℝ in 𝓝[>] 0, a * t ^ n < b :=
    fun a n b hn hb => (tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun t : ℝ => a * t ^ n).tendsto' 0 0
        (by simp [hn]))).eventually (Iio_mem_nhds hb)
  refine hG ⟨B, K + 1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hzones,
    hT ((m + 2) * 4 / μ * (B + 1) ^ 2) 19 1 (by norm_num) one_pos,
    hT ((m + 2) * 4 / μ * (B₁ + 1) ^ 2) 39 1 (by norm_num) one_pos,
    S.eventually_exists_isNeckMap hB (O := ∅) isOpen_empty (fun _ h => h.elim) rfl,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with t (ht : 0 < t)
    hzone hsmall₁₉ hsmall₃₉ hmap (ht2 : t < 1 / 2)
  intro c hct hdis hc hpt
  have ht1 : t ^ 20 ≤ 1 := pow_le_one₀ ht.le (ht2.le.trans (by norm_num))
  obtain ⟨β, hβ⟩ := hcut (t ^ 5) (pow_pos ht 5) (pow_le_one₀ ht.le (ht2.le.trans (by norm_num)))
  obtain ⟨hz, -⟩ := hzone c β hc hβ
  have hcore : ∀ q : SymmetricProductSpace Srf m × (ℂ × AngleTorus), q ∉ zoneCore (t ^ 5) ∅ :=
    fun q hq => hq.1
  have hsub : (c.coord 0).source ⊆ (c₀.coord 0).source := fun x hx => ((hc.mem_source x).1 hx).1
  obtain ⟨g', hg', hold, hnew, harea⟩ := hK (t ^ 20) (pow_pos ht 20) ht1 c hct
    fun x hx => ⟨hsub hx, hc.coord_eq x hx⟩
  obtain ⟨hbase, hdata, hmeet, hcl⟩ := isNearlySymmetric_neckBasePath (χ := χ) _ c
    hct hdis A (fun x ⟨a, ha, hac⟩ => S.mem_nearDiagonal x ⟨a, ha, hsub hac⟩) hχ hχI hχ0
    hg' hold S.good.1
  let A' : AnalyticData (modelDiagram D c hct hdis) :=
    { marked := modelMarked c A.marked
      nearDiagonal := neckNearDiagonal c A.nearDiagonal
      metric := g'
      isData := hdata
      meetsEveryRegion := hmeet
      disjoint_closure := hcl
      w_mem := fun i =>
        Or.inr ⟨wb i, ⟨A.w_mem i, (notMem_coord_source D c hdis).2.2 i⟩, rfl⟩ }
  have p10 : t ^ 10 ≤ t ^ 5 := pow_le_pow_of_le_one ht.le (ht2.le.trans (by norm_num)) (by norm_num)
  have hl15 : 4 * t ^ 20 ≤ t ^ 15 := by
    nlinarith [pow_le_pow_left₀ ht.le ht2.le 5, pow_pos ht 15]
  have p15 : t ^ 15 ≤ t ^ 4 := pow_le_pow_of_le_one ht.le (ht2.le.trans (by norm_num)) (by norm_num)
  have p43 : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one ht.le (ht2.le.trans (by norm_num)) (by norm_num)
  have p3 : t ^ 3 ≤ 3 := (pow_le_one₀ ht.le (ht2.le.trans (by norm_num))).trans (by norm_num)
  have h54 : 2 * t ^ 5 < t ^ 4 := by nlinarith [pow_pos ht 4]
  have hV := S.mem_nearDiagonal
  have hE : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (y : SymmetricProductSpace (ModelSurface c) (m + 1 + 1))
      (v : Fin (m + 1 + 1) → ℂ), neckBasePath c χ J s y v =
        stabPath c c₀ (t ^ 5) χ (fun _ => 0) κ (t ^ 20) β J s y v := fun s hs y v =>
    (hz.stabPath_eq_base hV hbase hs (fun ⟨q, hq, _⟩ => hcore q hq) v).symm
  have hJone : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace Srf (m + 1),
      Scaling.scaleToI 1 (Scaling.modelMap (J s x)) = Scaling.modelMap (J s x) :=
    fun s hs x => scaleToI_one_of_isPath S.good.1 hs x
  have hθ : IsThetaPath c c₀ (t ^ 5) (t ^ 20) β ∅ J (neckBasePath c χ J) :=
    { eq_I := hJI
      eq_prod := fun s hs x hx e he v b =>
        (hE s hs _ _).trans (hz.stabPath_gluePoint hV hbase hχ1 hJone hs hx he v b)
      eq_I_of_two := fun s hs y h2 hann v =>
        (hE s hs _ _).trans (hz.stabPath_eq_I_of_two hV hbase hJI hs h2 hann v)
      eq_zone := fun _ _ _ _ _ _ h => h.elim }
  obtain ⟨Θ, hΘ⟩ := hmap c hct hdis β (neckBasePath c χ J) hc hβ hθ
  -- the derivative of the sum, for a cut-off at any radius
  have hdbar : ∀ {B' r : ℝ} {β' : ℂ → ℝ}, IsNeckCutoff β' B' r → 4 * t ^ 20 ≤ r → r ≤ 1 →
      (m + 2) * 4 / μ * (B' + 1) ^ 2 * (t ^ 20 / r ^ 2) ^ 2 ≤ t → ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ (p : Fin (m + 1 + 1) → ModelSurface c) (v w : Fin (m + 1 + 1) → ℂ), Function.Injective p →
      neckBasePath c χ J s (SymmetricProductSpace.mk p) (mkDeriv p v) = mkDeriv p w →
      ‖∑ k, torusDeriv (pinchMap c (neckFunction c₀ β' (t ^ 20))) (p k) (v k) +
          Complex.I *
            ∑ k, torusDeriv (pinchMap c (neckFunction c₀ β' (t ^ 20))) (p k) (w k)‖ ^ 2 ≤
        (K + 1 : ℝ≥0) * t * factorArea g' p v w := by
    intro B' r β' hβ' hlr hr1 hle s hs p v w hp hw
    have harea0 := factorArea_nonneg_of_path hbase hs hp hw
    refine (neckBasePath_dbar_le hc hβ' hlr hJI hg' hμ (fun x _ hx₀ hrx hxr v =>
      le_metricSize_of_annulus hc hg hold (fun ζ hζ => (hsizes ζ hζ).1) hx₀ (hlr.trans hrx)
        (hxr.trans (mul_le_of_le_one_right zero_le_two hr1)) v) hs hp hw harea0).trans
            (mul_le_mul_of_nonneg_right ?_ harea0)
    push_cast
    calc _ = (m + 2) * 4 / μ * (B' + 1) ^ 2 * (t ^ 20 / r ^ 2) ^ 2 := by ring
      _ ≤ t := hle
      _ ≤ (K + 1) * t := le_mul_of_one_le_left ht.le (le_add_of_nonneg_left K.coe_nonneg)
  refine ⟨β, A', Θ,
    { toIsNeckMap := hΘ
      pos := ht
      lt_half := ht2
      shrunk := hc
      point_eq := hpt
      cutoff := hβ
      isPath := hbase
      isInvariantI := hg'
      metric_eq := hold
      area_le := HasAreaBound.mono harea (le_add_of_nonneg_right zero_le_one)
      eq_I_band := fun s hs y ⟨a, ha, hab⟩ v => ?_
      eq_I_guard := fun s hs y ⟨a, haU, hay⟩ v => (hE s hs y v).trans
        (hz.stabPath_eq_I_of_point hV hbase hs
          (disjoint_left.1 S.disjoint_guard (subset_closure haU)) (fun x hx => hx.elim) hay
          (fun x hx => S.good.1.2.1 s hs x (S.guard_nearDiagonal x ⟨a, hx, haU⟩)) v)
      eq_split := fun s hs y hy v => (hE s hs y v).trans
        (hz.stabPath_eq_split hV hbase hχ0 (hl15.trans (p15.trans p43)) (h54.trans_le p43) p3 hs
          hy v)
      collapse := fun s hs y a hy h2 f hfa hfb v => (congrArg _ (hE s hs y v)).trans
        (hz.mfderiv_map_stabPath hV hJI hbase hs hy h2 hfa hfb v)
      sum_holomorphic := fun _ _ _ _ ⟨_, h, _⟩ => h.elim
      neck_energy := fun s hs p v w hp hband hw =>
        hz.stabPath_energy_le hV hJI hbase hg' hμ (M := M) (fun q hq => (hcore q hq).elim) hs hp
          hband ((hE s hs _ _).symm.trans hw)
      sum_dbar := fun s hs p v w hp hw => ?_ }, fun β₁ hβ₁ s hs p v w hp hw => ?_⟩
  · refine (hE s hs y v).trans ?_
    rcases hab with hab | hab
    · exact hz.stabPath_eq_I_band hV hJI hbase hs hl15 (by linarith [hz.radius]) (Or.inl p10)
        ⟨a, ha, hab⟩ v
    · exact hz.stabPath_eq_I_band hV hJI hbase hs (hl15.trans p15) (by norm_num) (Or.inr h54.le)
        ⟨a, ha, hab⟩ v
  · refine hdbar hβ hz.four_mul_le (by linarith [hz.radius, pow_pos ht 5]) ?_ s hs p v w hp hw
    rw [show t ^ 20 / (t ^ 5) ^ 2 = t ^ 10 by field_simp]
    nlinarith [mul_le_mul_of_nonneg_left hsmall₁₉.le ht.le]
  · refine hdbar hβ₁ (hz.four_mul_le_one) le_rfl ?_ s hs p v w hp hw
    nlinarith [mul_le_mul_of_nonneg_left hsmall₃₉.le ht.le]

end FurtherTheory.FloerNaturality

end
