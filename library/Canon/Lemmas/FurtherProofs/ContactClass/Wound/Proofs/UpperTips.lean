/-
Tips of fingers above the meridian, beside the longitude, in radial bands.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.RadialChange
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Tips
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.UpperArcs

/-!
# Tips in radial bands

Lower circles with upper arcs are radii in bands about the upper circles of a tube with tunnels.  An
isotopy that fixes the upper arcs and the part of the meridian between the lower circle `α i₀` and
the parallel gives the lower circles tips of fingers at all points of a small box above the meridian
beside the parallel.

## Main results

* `FurtherProofs.ContactClass.exists_tips_of_upperArcs`
-/

open Set Filter Function Topology FloerAnalysis HeegaardFloer MOV
open HeegaardFloer.CurveFamily
open FloerAnalysis.Surgery
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : Knot.Link (𝓡 3) Y 1} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {T : Knot.Tube L} {φ : Fin d → EuclideanSpace ℝ (Fin 3) → Y} {ι : S → Y} {a₀ θ₀ δ : ℝ}
  {α : Fin (d + 1) → Circle → S} {B : Fin (d + 1) → ℝ × ℝ → S} {c : Circle → S} {σ : ℝ × ℝ → ℝ}
  {i₀ : Fin (d + 1)} {K O P : Set S} {x : ℝ} {N : ℕ}

/-- **Tips above the meridian.** -/
theorem exists_tips_of_upperArcs [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
    (R : IsRadialBands T φ ι a₀ θ₀ α B c δ σ) (hαc : IsPreconnected (⋃ i, range (α i))ᶜ)
    (hac : IsPreconnected (⋃ j, range (graphCircle (B j) 0))ᶜ)
    (hK : IsUpperArcs α (fun j => graphCircle (B j) 0) (Fin.last d) i₀ K O) (hx : θ₀ < x)
    (hxπ : x < θ₀ + 2 * π)
    (hx₀ : range (α i₀) ∩ range (graphCircle (B (Fin.last d)) 0) = {B (Fin.last d) (x, 0)})
    (hfree : ∀ i, ∀ s ∈ Ico θ₀ x, B (Fin.last d) (s, 0) ∉ range (α i)) (hP : P.Finite)
    (hPα : ∀ i, Disjoint (range (α i)) P) (hN : 0 < N) :
    ∃ D : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ)
        (range (α i₀) ∪ K ∪ B (Fin.last d) '' (Icc θ₀ x ×ˢ {0}) ∪ P),
      Crosses (fun i => D.map 1 ∘ α i) (fun j => graphCircle (B j) 0) ∧
      (∀ i s t, D.map 1 (α i s) = c t →
        (conj (velocity (D.map 1 ∘ α i) s) * velocity c t).im ≠ 0) ∧
      ∃ s₁ ∈ Ioo (θ₀ - 2 * π) θ₀, ∃ η ∈ Ioc (0 : ℝ) (1 / 2),
        (∀ i, ∀ s ∈ Icc s₁ θ₀, B (Fin.last d) (s, 0) ∉ range (D.map 1 ∘ α i)) ∧
        ∀ s ∈ Ioo s₁ θ₀, ∀ t ∈ Ioo 0 η, HasTips (fun i => D.map 1 ∘ α i) i₀
          (range c ∪ ⋃ j, range (graphCircle (B j) 0))ᶜ (B (Fin.last d) (s, t)) N := by
  -- the band run backwards
  set G : ℝ × ℝ → S := fun p => B (Fin.last d) (-p.1, p.2) with hGd
  have hG : Isotopy.IsBand G := (isBand_flip (R.isBand (Fin.last d))).1
  have hGB : ∀ s t, B (Fin.last d) (s, t) = G (-s, t) := fun s t => by simp [hGd]
  have hGc := hG.contMDiff.continuous
  have hrad := R.isRadial (Fin.last d)
  have hαs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α i) := fun i =>
    hrad.isSmoothEmbedding (some i)
  have has : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle (B j) 0) := fun j =>
    (R.isBand j).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp
  have hαr : ∀ i (p : ℝ × ℝ), |p.2| < 1 → (G p ∈ range (α i) ↔ G (p.1, 0) ∈ range (α i)) :=
    fun i p hp => hrad.mem_iff (some i) (-p.1, p.2) hp
  have hfreeG : ∀ i, ∀ s ∈ Ioc (-x) (-θ₀), G (s, 0) ∉ range (α i) := fun i s hs =>
    hfree i (-s) ⟨le_neg.2 hs.2, neg_lt.2 hs.1⟩
  -- a sector behind the parallel without lower circles
  obtain ⟨y, hy, hxy, hfree'⟩ : ∃ y > -θ₀, y ≤ -x + 2 * π ∧
      ∀ i, ∀ s ∈ Ioo (-x) y, ∀ t : ℝ, |t| < 1 → G (s, t) ∉ range (α i) := by
    have hev : ∀ᶠ s in 𝓝 (-θ₀), ∀ i, G (s, 0) ∉ range (α i) := eventually_all.2 fun i =>
      (hGc.comp (Continuous.prodMk_left 0)).continuousAt.eventually
        ((isCompact_range (hαs i).contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
          (hfreeG i (-θ₀) ⟨neg_lt_neg hx, le_rfl⟩))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min (-θ₀ + ε) (-x + 2 * π), lt_min (lt_add_of_pos_right _ hε) (by linarith),
        min_le_right _ _,
      fun i s hs t ht => ?_⟩
    rw [hαr i (s, t) ht]
    by_cases h : s ≤ -θ₀
    · exact hfreeG i s ⟨hs.1, h⟩
    · refine hball ?_ i
      rw [Real.dist_eq]
      exact abs_lt.2 ⟨by linarith, sub_lt_iff_lt_add'.2 (hs.2.trans_le (min_le_left _ _))⟩
  obtain ⟨s₁, hs₁, hs₁y⟩ := exists_between hy
  have hs₁x : s₁ ∈ Ioo (-x) y := ⟨(neg_lt_neg hx).trans hs₁, hs₁y⟩
  -- the cores and the parallel in the band
  have hcoreB : ∀ j, j ≠ Fin.last d → ∀ p : ℝ × ℝ, |p.2| < 1 →
      G p ∉ range (graphCircle (B j) 0) := fun j hj p hp ⟨u, hu⟩ => by
    obtain ⟨r, -, hr⟩ := exists_graphCircle_zero_eq (R.isBand j) u
    exact hj (R.band_disjoint j _ (r, 0) (-p.1, p.2) (by simp) hp (hr.symm.trans hu))
  have hcore : ∀ p : ℝ × ℝ, |p.2| < 1 → p.2 ≠ 0 → G p ∉ ⋃ j, range (graphCircle (B j) 0) :=
    fun p hp h0 hm => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    by_cases hjμ : j = Fin.last d
    · subst hjμ
      obtain ⟨u, hu⟩ := hj
      obtain ⟨r, -, hr⟩ := exists_graphCircle_zero_eq (R.isBand _) u
      exact h0 ((R.isBand _).injective (r, 0) (-p.1, p.2) (by simp) hp (hr.symm.trans hu)).1.symm
    · exact hcoreB j hjμ p hp hj
  have hs₁' : -s₁ ∈ Ioo (θ₀ - 2 * π) θ₀ := ⟨by linarith, neg_lt.2 hs₁⟩
  have hcl : IsClosed (range c ∪ ⋃ j, range (graphCircle (B j) 0)) :=
    (isCompact_range R.isSmoothEmbedding_long.contMDiff.continuous).isClosed.union
      (isClosed_iUnion_of_finite fun j => (isCompact_range (has j).contMDiff.continuous).isClosed)
  obtain ⟨D, hDx, hDc, -, htip⟩ := hK.exists_admissible
    ⟨hαs, R.lower_disjoint, fun _ => disjoint_empty _, hαc⟩
    ⟨has, fun i j hij => disjoint_left.2 fun z hz hz' => by
      obtain ⟨u, rfl⟩ := hz
      obtain ⟨r, -, hr⟩ := exists_graphCircle_zero_eq (R.isBand i) u
      obtain ⟨v, hv⟩ := hz'
      obtain ⟨r', -, hr'⟩ := exists_graphCircle_zero_eq (R.isBand j) v
      exact hij (R.band_disjoint i j (r, 0) (r', 0) (by simp) (by simp)
        (hr.symm.trans (hv.symm.trans hr'))), fun _ => disjoint_empty _, hac⟩
    R.crosses_core hG (fun z ⟨u, hu⟩ => by
      obtain ⟨r, -, hr⟩ := exists_graphCircle_zero_eq (R.isBand (Fin.last d)) u
      exact ⟨-r, by rw [← hu, hr, hGB]⟩) hcoreB hs₁x hxy (t₁ := 1 / 2)
    (by norm_num) (by rw [hx₀, hGB]) hfree' R.isSmoothEmbedding_long.contMDiff R.crosses_long hP hPα
    hcl.isOpen_compl (fun h => h.elim (notMem_long_of_mem_Ioo R hs₁' (by norm_num [abs_lt]))
      (hcore (s₁, 1 / 2) (by norm_num [abs_lt]) (by norm_num))) hN
  have hsub : range (α i₀) ∪ K ∪ B (Fin.last d) '' (Icc θ₀ x ×ˢ {0}) ∪ P ⊆
      range (α i₀) ∪ K ∪ bandHook G (-x) s₁ (1 / 2) ∪ P := by
    refine union_subset_union_left _ (union_subset_union_right _ ?_)
    rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    exact ⟨(-s, t), Or.inl ⟨⟨neg_le_neg hs.2, (neg_le_neg hs.1).trans hs₁.le⟩, ht⟩, (hGB s t).symm⟩
  -- the hook stays off the lower circles
  have hfix : ∀ p ∈ bandHook G (-x) s₁ (1 / 2), ∀ i, p ∉ range (α i) →
      p ∉ range (D.map 1 ∘ α i) := fun p hp i hi ⟨u, hu⟩ =>
    hi ⟨u, (D.map 1).injective (hu.trans (D.map_eq_self 1 p (Or.inl (Or.inr hp))).symm)⟩
  have hoff0 : ∀ i, ∀ s ∈ Icc (-θ₀) s₁, G (s, 0) ∉ range (D.map 1 ∘ α i) := fun i s hs =>
    hfix _ ⟨(s, 0), Or.inl ⟨⟨(neg_le_neg hx.le).trans hs.1, hs.2⟩, rfl⟩, rfl⟩ i
      (hfree' i s ⟨(neg_lt_neg hx).trans_le hs.1, hs.2.trans_lt hs₁y⟩ 0 (by simp))
  have hoff1 : ∀ i, ∀ t ∈ Icc (0 : ℝ) (1 / 2), G (s₁, t) ∉ range (D.map 1 ∘ α i) := fun i t ht =>
    hfix _ ⟨(s₁, t), Or.inr ⟨rfl, ht⟩, rfl⟩ i
      (hfree' i s₁ hs₁x t (abs_lt.2
          ⟨lt_of_lt_of_le (by norm_num) ht.1, ht.2.trans_lt (by norm_num)⟩))
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s ∈ Icc (-θ₀) s₁, ∀ i, G (s, t) ∉ range (D.map 1 ∘ α i) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => eventually_all.2 fun i =>
      (hGc.comp continuous_swap).continuousAt (x := (0, s)) |>.eventually
        ((isCompact_range ((D.map 1).continuous.comp
          (hαs i).contMDiff.continuous)).isClosed.isOpen_compl.mem_nhds (hoff0 i s hs))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨D.restrict hsub, hDx, hDc, -s₁, hs₁', min ε (1 / 2),
    ⟨lt_min hε (by norm_num), min_le_right _ _⟩, fun i s hs => ?_, fun s hs t ht => ?_⟩
  · rw [hGB]
    exact hoff0 i (-s) ⟨neg_le_neg hs.2, neg_le.2 hs.1⟩
  have ht1 : t < 1 / 2 := ht.2.trans_le (min_le_right _ _)
  have hsG : -s ∈ Ioo (-θ₀) s₁ := ⟨neg_lt_neg hs.2, neg_lt.2 hs.1⟩
  have hmem : ∀ r ∈ Ioc (-θ₀) s₁, ∀ u ∈ Icc t (1 / 2),
      (∀ i, G (r, u) ∉ range (D.map 1 ∘ α i)) →
      G (r, u) ∈ (range c ∪ ⋃ j, range (graphCircle (B j) 0))ᶜ \
        ⋃ i, range (D.map 1 ∘ α i) := fun r hr u hu h => by
    have hu1 : |u| < 1 := abs_lt.2
        ⟨(lt_of_le_of_lt (by norm_num) ht.1).trans_le hu.1, hu.2.trans_lt (by norm_num)⟩
    refine ⟨fun hm => hm.elim (notMem_long_of_mem_Ioo R
      ⟨by linarith [hr.2, hs₁'.1], neg_lt.2 hr.1⟩ hu1)
      (hcore (r, u) hu1 (ht.1.trans_le hu.1).ne'), fun hm => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact h i hi
  rw [hGB]
  refine htip.of_joinedIn Subset.rfl (JoinedIn.trans (y := G (s₁, t)) ?_ ?_)
  · refine ((((convex_Icc (-s) s₁).isPathConnected (nonempty_Icc.2 hsG.2.le)).joinedIn (-s)
      (left_mem_Icc.2 hsG.2.le) s₁ (right_mem_Icc.2 hsG.2.le)).map
      (hGc.comp (Continuous.prodMk_left t))).mono ?_
    rintro _ ⟨r, hr, rfl⟩
    exact hmem r ⟨hsG.1.trans_le hr.1, hr.2⟩ t ⟨le_rfl, ht1.le⟩ (hball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_le (min_le_left _ _)) r ⟨hsG.1.le.trans hr.1, hr.2⟩)
  · refine ((((convex_Icc t (1 / 2)).isPathConnected (nonempty_Icc.2 ht1.le)).joinedIn t
      (left_mem_Icc.2 ht1.le) (1 / 2) (right_mem_Icc.2 ht1.le)).map
      (hGc.comp (Continuous.prodMk_right s₁))).mono ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hmem s₁ ⟨hs₁, le_rfl⟩ u hu fun i => hoff1 i u ⟨ht.1.le.trans hu.1, hu.2⟩

end FurtherProofs.ContactClass

end
