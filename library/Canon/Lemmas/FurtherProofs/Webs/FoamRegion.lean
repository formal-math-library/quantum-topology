/-
The marked region of the cobordism of a foam.
-/
import Canon.Lemmas.GaugeAnalysis.WebAtlas.HopfWeb
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Official.StrataPaths
import Canon.Lemmas.FurtherProofs.Orbifold.RegularStratum
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Bifold
import Canon.Lemmas.FurtherProofs.Webs.MarkedRegion
import Canon.Lemmas.FurtherProofs.Webs.MarkedTube

/-!
# The marked region of the cobordism of a foam

Near the ends and in the marked tube the singular set of the cobordism of a foam is a product with
the line, so the strata of its points there go to infinity.  The regular points are connected.

## Main result

* `InstantonWeb.IsBallPath.isMarkedRegion`: the marked region.
-/

open Set Metric FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb

variable {K₀ K₁ : Web} {F : Foam K₀ K₁}

/-- **The ends of the cobordism** of a foam, off the balls at infinity, are products. -/
theorem IsBallPath.exists_collar {r₀ r₁ : ℝ} {ρ : ℝ → ℝ} (hρ : IsBallPath F r₀ r₁ ρ) :
    ∃ ε > 0, ∀ q : CylinderSpace, q.2 ∉ fromInfinity '' closedBall 0 (ρ q.1) →
      (q.1 < ε → (q ∈ foamSharpSet F ρ ↔ q.2 ∈ toSphere '' K₀.carrier)) ∧
        (1 - ε < q.1 → (q ∈ foamSharpSet F ρ ↔ q.2 ∈ toSphere '' K₁.carrier)) := by
  obtain ⟨ε, hε, hF⟩ := F.exists_collar
  refine ⟨min ε 1, by positivity, fun ⟨t, p⟩ hp => ?_⟩
  have h1 : (t, p) ∈ foamSharpSet F ρ ↔ p ∈ toSphere '' {x | (t, x) ∈ F.carrier ∨
      t < 0 ∧ x ∈ K₀.carrier ∨ 1 < t ∧ x ∈ K₁.carrier} := or_iff_left fun h => hp (image_mono
    (fun y hy => mem_closedBall_zero_iff.2 ((GaugeAnalysis.WebAtlas.norm_le_of_mem_hopfWeb (hρ.2.1 t)
      hy).trans (by linarith [hρ.2.1 t]))) h)
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · obtain ⟨h2, h3⟩ := lt_min_iff.1 ht
    rw [h1, show {x | (t, x) ∈ F.carrier ∨ t < 0 ∧ x ∈ K₀.carrier ∨ 1 < t ∧ x ∈ K₁.carrier} =
      K₀.carrier from ext fun x => ?_]
    rcases lt_or_ge t 0 with h4 | h4
    · have h5 : (t, x) ∉ F.carrier := fun h => (F.subset_slab h).1.1.not_gt h4
      simp [h4, h5, h3.not_gt]
    · simp [(hF t x).1 h4 h2, h4.not_gt, h3.not_gt]
  · obtain ⟨h2, h3⟩ : 1 - ε < t ∧ 0 < t := ⟨by linarith [min_le_left ε 1], by
      linarith [min_le_right ε 1]⟩
    rw [h1, show {x | (t, x) ∈ F.carrier ∨ t < 0 ∧ x ∈ K₀.carrier ∨ 1 < t ∧ x ∈ K₁.carrier} =
      K₁.carrier from ext fun x => ?_]
    rcases lt_or_ge 1 t with h4 | h4
    · have h5 : (t, x) ∉ F.carrier := fun h => (F.subset_slab h).1.2.not_gt h4
      simp [h4, h5, h3.not_gt]
    · simp [(hF t x).2 h2 h4, h4.not_gt, h3.not_gt]

/-- The closed balls at infinity have constant size in the coordinates of the marked tube. -/
theorem IsBallPath.image_closedBall {r₀ r₁ : ℝ} {ρ : ℝ → ℝ} (hρ : IsBallPath F r₀ r₁ ρ) (t : ℝ) :
    fromInfinity '' closedBall 0 (ρ t) = (fun z => fromInfinity (ρ t • z)) '' closedBall 0 1 := by
  rw [← smul_unitClosedBall_of_nonneg (hρ.2.1 t).le, ← image_smul, image_image]

/-- The closed balls at infinity form a closed set. -/
theorem IsBallPath.isClosed_balls {r₀ r₁ : ℝ} {ρ : ℝ → ℝ} (hρ : IsBallPath F r₀ r₁ ρ) :
    IsClosed {p : CylinderSpace | p.2 ∈ fromInfinity '' closedBall 0 (ρ p.1)} := by
  have hc : Continuous fromInfinity :=
    GaugeAnalysis.WebAtlas.signedPoint_false ▸ SphereModel.continuous_signedPoint _
  have h1 : IsClosed {q : CylinderSpace × closedBall (0 : Space) 1 |
      fromInfinity (ρ q.1.1 • q.2.1) = q.1.2} :=
    isClosed_eq (hc.comp ((hρ.1.continuous.comp (continuous_fst.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd))) (continuous_snd.comp continuous_fst)
  have : CompactSpace (closedBall (0 : Space) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  convert isClosedMap_fst_of_compactSpace _ h1 using 1
  ext p
  rw [mem_ofPred_eq, hρ.image_closedBall]
  exact ⟨fun ⟨z, hz, h⟩ => ⟨(p, ⟨z, hz⟩), h, rfl⟩, fun ⟨⟨_, z⟩, h, e⟩ => ⟨z.1, z.2, e ▸ h⟩⟩

variable {a : SharpData K₀} {b : SharpData K₁}

/-- **The marked region** of the cobordism of a foam: the ends, the closed marked tube and any
closed set of regular points. -/
theorem IsBallPath.isMarkedRegion {ρ : ℝ → ℝ} (hρ : IsBallPath F a.radius b.radius ρ)
    (X : CylinderCobordism a.data.metric a.data.perturbation b.data.metric b.data.perturbation
      (foamSharpSet F ρ) (markedTube ρ) (hopfBand ρ)) {B : Set CylinderSpace}
    (hB : IsClosed B) (hBS : Disjoint B (foamSharpSet F ρ)) : X.IsMarkedRegion
      ({p | p.1 ≤ 0 ∨ 1 ≤ p.1} ∪ closure (markedTube ρ) ∪ B : Set CylinderSpace) where
  isClosed := (((isClosed_le continuous_fst continuous_const).union
    (isClosed_le continuous_const continuous_fst)).union isClosed_closure).union hB
  mem_of_lt h := .inl (.inl (h.imp le_of_lt le_of_lt))
  subset _ hp := .inl (.inr (subset_closure hp))
  exists_motion t := (hρ.exists_homotopy t).2
  exists_lt {p V} t hp hV hpV := by
    have ht : t < |(|t| + 1)| := (lt_add_one t).trans_le ((add_le_add_left (le_abs_self t) 1).trans
      (le_abs_self _))
    by_cases hS : p ∈ foamSharpSet F ρ
    swap
    · -- the regular points are connected
      have : ConnectedSpace ThreeSphere := Manifold.connectedSpace_sphere 3
      have : PreconnectedSpace (Bifold X.atlas) :=
        inferInstanceAs (PreconnectedSpace (ℝ × ThreeSphere))
      have h1 : Dense (V : Set CylinderSpace) := hV.dense
        (isSlight_compl_regular X.atlas) ((lift_mem_regular_iff_notMem p).2 hS) hpV
      obtain ⟨q, hq, hqV⟩ := h1.inter_open_nonempty {q | t < |q.1|}
        (isOpen_lt continuous_const continuous_fst.abs) ⟨(|t| + 1, p.2), ht⟩
      exact ⟨q, hqV, hq⟩
    by_cases hZ : p.2 ∈ fromInfinity '' closedBall 0 (ρ p.1)
    · -- the Hopf link in the marked tube
      rw [hρ.image_closedBall] at hZ
      obtain ⟨z, hz, hzp⟩ := hZ
      replace hzp : (p.1, fromInfinity (ρ p.1 • z)) = p := Prod.ext rfl hzp
      have hzH : z ∈ hopfLink 1 := (hρ.mem_foamSharpSet_iff hz).1 (hzp.symm ▸ hS)
      have hz1 : z ∈ Metric.ball 0 1 := mem_ball_zero_iff.2
        ((GaugeAnalysis.WebAtlas.norm_le_of_mem_hopfWeb one_pos hzH).trans_lt (by norm_num))
      obtain ⟨φ, hφ, hφ'⟩ := hρ.exists_chart
      let ψ := φ.restrOpen (univ ×ˢ Metric.ball 0 1) (isOpen_univ.prod isOpen_ball)
      have h1 (q) (hq : q ∈ ψ.source) : ψ q ∈ foamSharpSet F ρ ↔ q.2 ∈ hopfLink 1 :=
        (hφ' q).symm ▸ hρ.mem_foamSharpSet_iff (ball_subset_closedBall hq.2.2)
      have h2 (s : ℝ) : (s, z) ∈ ψ.source := ⟨hφ ▸ trivial, trivial, hz1⟩
      have h3 : ψ (p.1, z) = p := (hφ' _).trans hzp
      have h4 := BifoldAtlas.mem_iff_of_chart hV ψ h1 isPreconnected_univ (fun s _ => h2 s)
        (mem_univ p.1) (mem_univ (|t| + 1))
      rw [h3] at h4
      exact ⟨_, h4.1 hpV, (hφ' (|t| + 1, z)).symm ▸ ht⟩
    · -- the ends
      have hp' : p.1 ≤ 0 ∨ 1 ≤ p.1 := by
        rcases hp with (hp | hp) | hp
        · exact hp
        · exact (hZ (hρ.isClosed_balls.closure_subset_iff.2
            (fun q => (image_mono ball_subset_closedBall ·)) hp)).elim
        · exact (disjoint_left.1 hBS hp hS).elim
      obtain ⟨ε, hε, hc⟩ := hρ.exists_collar
      have h1 {U T : Set ℝ} (hU : IsOpen U) (hT : IsPreconnected T) (hTU : T ⊆ U) {K : Web}
          (h : ∀ q : CylinderSpace, q.2 ∉ fromInfinity '' closedBall 0 (ρ q.1) → q.1 ∈ U →
            (q ∈ foamSharpSet F ρ ↔ q.2 ∈ toSphere '' K.carrier)) {r : ℝ}
          (hr : ∀ s ∈ T, ρ s = r) (hpT : p.1 ∈ T) {s : ℝ} (hs : s ∈ T) :
          ((s, p.2) : CylinderSpace) ∈ V :=
        (BifoldAtlas.mem_iff_of_chart hV (.ofSet _ ((hU.preimage continuous_fst).sdiff
          hρ.isClosed_balls)) (fun q hq => h q hq.2 hq.1) hT (fun s hs => ⟨hTU hs, fun h => hZ
            (by rwa [hr _ hpT, ← hr s hs])⟩) hpT hs).1 hpV
      rcases hp' with hp | hp
      · refine ⟨_, h1 isOpen_Iio isPreconnected_Iic (Iic_subset_Iio.2 hε) (fun q hq => (hc q hq).1)
          hρ.2.2.1 hp (s := -(|t| + 1)) ?_, ?_⟩
        · exact mem_Iic.2 (neg_nonpos.2 (by positivity))
        · rwa [abs_neg]
      · exact ⟨_, h1 isOpen_Ioi isPreconnected_Ici (Ici_subset_Ioi.2 (by linarith))
          (fun q hq => (hc q hq).2) hρ.2.2.2.1 hp (s := |t| + 1)
            (le_add_of_nonneg_left (abs_nonneg t)), ht⟩

end InstantonWeb
