/-
The ends, the free stretches and the heights of a relative framed link of the region with a dent,
for the walk of a cocore. -/
import Canon.Lemmas.FurtherNotions.Column.OffCocores
import Canon.Lemmas.Skein.Relative.IsoNarrow

/-!
# Margins of a relative framed link over the disc of the dent

Let `Φ : plane × [0, 1] → W` be a column in a three-manifold and `(b, a)` a parametrisation of a
relative framed link of the region `FurtherNotions.Column.dented Φ` with a dent.  This file collects
four facts used when the cocore of the dent walks past the link, narrowed by the tapers
`(η, Skein.taperFun δ₀ η)`.

## Main results

* `FurtherNotions.Column.IsColumn.exists_end_margin`: if the framed points lie below the handle, the
  rectangles do not lie over the open disc near their two ends.
* `FurtherNotions.Column.exists_forall_disjoint_narrowSet_taperFun`: a closed set over the open disc
  which misses the centre lines misses the narrowed links for all small widths.
* `FurtherNotions.Column.IsColumn.height_mem_Ioo`: over the open disc the link lies strictly between the
  ceiling of the dent and the height `1`.
* `FurtherNotions.Column.exists_contDiff_forall_mem_Ioo`: a smooth function on an open set of the plane
  with values in an open interval agrees on a compact subset with a smooth function on the plane
  with values in that interval. -/

open Set Function Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.Column

/-- A compact set of real numbers which does not contain the number `x` stays at a positive
distance from `x`. -/
private theorem exists_pos_forall_le_abs_sub {T : Set ℝ} (hT : IsCompact T) {x : ℝ}
    (hx : x ∉ T) : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ T, δ ≤ |y - x| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hT.isClosed.isOpen_compl x hx
  refine ⟨δ, hδ, fun y hy => ?_⟩
  by_contra hlt
  exact hball (Metric.mem_ball.2 (by rw [Real.dist_eq]; exact not_le.1 hlt)) hy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W}

/-- Near their two ends the rectangles of a relative framed link of the region with a dent, with
framed points on the boundary circle of the disc below the handle, do not lie over the open disc. -/
theorem IsColumn.exists_end_margin [T2Space W] [IsManifold I ∞ W] (hΦ : IsColumn I Φ) {k n m : ℕ}
    {ξ : Fin k → ℝ → W}
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ)
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I (dented Φ) ξ b a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ j s t, 0 ≤ s → s ≤ 1 → (s ≤ δ₀ ∨ 1 - δ₀ ≤ s) →
      |t| ≤ 1 → a j (s, t) ∈ outer Φ := by
  obtain ⟨-, -, hsm, -, -, -, hbd, hend, -⟩ := h
  set R : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 with hR
  have hRc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hhc : IsClosed (handle Φ) :=
    (((isCompact_closedBall _ _).prod (isClosed_le continuous_const
      continuous_subtype_val).isCompact).image hΦ.contMDiff.continuous).isClosed
  -- the parameters of the rectangles in the handle
  set Kh : Set (ℝ × ℝ) := ⋃ j, R ∩ a j ⁻¹' handle Φ with hKh
  have hKc : IsCompact Kh := isCompact_iUnion fun j =>
    hRc.of_isClosed_subset ((hsm j).continuousOn.preimage_isClosed_of_isClosed hRc.isClosed hhc)
      inter_subset_left
  -- the two ends lie below the handle
  have hlow : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ handle Φ := by
    intro i t ht hmem
    obtain ⟨p, hp, hpx⟩ := hc i t ht
    rw [← hpx, apply_mem_handle_iff hΦ.injective] at hmem
    have h1 : (p.2 : ℝ) < 5 / 8 := hp.2
    linarith [hmem.2]
  have h0 : (0 : ℝ) ∉ Prod.fst '' Kh := by
    rintro ⟨⟨s, t⟩, hq, hs⟩
    obtain ⟨j, hqR, hqK⟩ := mem_iUnion.1 hq
    obtain ⟨i, i', hii⟩ := hend j
    have hs' : s = 0 := hs
    subst hs'
    refine hlow i (-t) ⟨by linarith [hqR.2.2], by linarith [hqR.2.1]⟩ ?_
    rw [← (hii t hqR.2).1]
    exact hqK
  have h1 : (1 : ℝ) ∉ Prod.fst '' Kh := by
    rintro ⟨⟨s, t⟩, hq, hs⟩
    obtain ⟨j, hqR, hqK⟩ := mem_iUnion.1 hq
    obtain ⟨i, i', hii⟩ := hend j
    have hs' : s = 1 := hs
    subst hs'
    refine hlow i' t hqR.2 ?_
    rw [← (hii t hqR.2).2]
    exact hqK
  obtain ⟨σ₀, hσ₀, hσ₀'⟩ := exists_pos_forall_le_abs_sub (hKc.image continuous_fst) h0
  obtain ⟨σ₁, hσ₁, hσ₁'⟩ := exists_pos_forall_le_abs_sub (hKc.image continuous_fst) h1
  have hδ : min (min σ₀ σ₁ / 2) (1 / 4) < min σ₀ σ₁ :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self (lt_min hσ₀ hσ₁))
  refine ⟨min (min σ₀ σ₁ / 2) (1 / 4), lt_min (half_pos (lt_min hσ₀ hσ₁)) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun j s t hs0 hs1 hs ht => ?_⟩
  have hp : ((s, t) : ℝ × ℝ) ∈ R := ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩
  refine (hbd j _ hp).1.resolve_right fun hmem => ?_
  have hq : ((s, t) : ℝ × ℝ) ∈ Kh := mem_iUnion.2 ⟨j, hp, hmem⟩
  have e0 := hσ₀' s ⟨_, hq, rfl⟩
  have e1 := hσ₁' s ⟨_, hq, rfl⟩
  rw [sub_zero, abs_of_nonneg hs0] at e0
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs1)] at e1
  rcases hs with hs | hs
  · linarith [min_le_left σ₀ σ₁]
  · linarith [min_le_right σ₀ σ₁]

/-- A closed set over the open disc which misses the centre lines of a relative framed link of
the region with a dent misses its narrowings by the tapers `(η, taperFun δ₀ η)` for all
small `η`, if the rectangles do not lie over the open disc at the parameters up to `δ₀` and
from `1 - δ₀`. -/
theorem exists_forall_disjoint_narrowSet_taperFun [T2Space W] [IsManifold I ∞ W] {k n m : ℕ}
    {ξ : Fin k → ℝ → W}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I (dented Φ) ξ b a) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hend : ∀ j s t, 0 ≤ s → s ≤ 1 → (s ≤ δ₀ ∨ 1 - δ₀ ≤ s) → |t| ≤ 1 →
      a j (s, t) ∈ outer Φ)
    {Z : Set W} (hZ : IsClosed Z) (hZD : Disjoint (outer Φ) Z)
    (hcore : Disjoint (relCoreSet b a) Z) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η, 0 < η → η ≤ η₀ →
      Disjoint (narrowSet η (taperFun δ₀ η) b a) Z := by
  set R : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 with hR
  have hRc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  -- the parameters sent into `Z`
  set Kb : Set (ℝ × ℝ) := ⋃ i, R ∩ b i ⁻¹' Z with hKb
  set Ka : Set (ℝ × ℝ) := ⋃ j, R ∩ a j ⁻¹' Z with hKa
  have hKbc : IsCompact Kb := isCompact_iUnion fun i =>
    hRc.inter_right (hZ.preimage (h.1.1 i).continuous)
  have hKac : IsCompact Ka := isCompact_iUnion fun j =>
    hRc.of_isClosed_subset
      ((h.2.2.1 j).continuousOn.preimage_isClosed_of_isClosed hRc.isClosed hZ) inter_subset_left
  -- the centre lines are not sent into `Z`
  have h0b : (0 : ℝ) ∉ Prod.snd '' Kb := by
    rintro ⟨⟨s, t⟩, hq, ht⟩
    obtain ⟨i, -, hqZ⟩ := mem_iUnion.1 hq
    have ht0 : t = 0 := ht
    subst ht0
    exact disjoint_left.1 hcore (Or.inl ⟨i, s, rfl⟩) hqZ
  have h0a : (0 : ℝ) ∉ Prod.snd '' Ka := by
    rintro ⟨⟨s, t⟩, hq, ht⟩
    obtain ⟨j, hqR, hqZ⟩ := mem_iUnion.1 hq
    have ht0 : t = 0 := ht
    subst ht0
    exact disjoint_left.1 hcore (Or.inr ⟨j, s, hqR.1.1, hqR.1.2, rfl⟩) hqZ
  obtain ⟨δb, hδb, hδb'⟩ := exists_pos_forall_le_abs_sub (hKbc.image continuous_snd) h0b
  obtain ⟨δa, hδa, hδa'⟩ := exists_pos_forall_le_abs_sub (hKac.image continuous_snd) h0a
  refine ⟨min (min (δb / 2) (δa / 2)) 1, lt_min (lt_min (half_pos hδb) (half_pos hδa)) one_pos,
    min_le_right _ _, fun η hη hηle => disjoint_left.2 fun x hx hxZ => ?_⟩
  have hη1 : η ≤ 1 := hηle.trans (min_le_right _ _)
  have hηb : η < δb := lt_of_le_of_lt
    (hηle.trans ((min_le_left _ _).trans (min_le_left _ _))) (half_lt_self hδb)
  have hηa : η < δa := lt_of_le_of_lt
    (hηle.trans ((min_le_left _ _).trans (min_le_right _ _))) (half_lt_self hδa)
  have htap : IsTaper η (taperFun δ₀ η) := isTaper_taperFun hη hη1
  rw [mem_narrowSet_iff htap] at hx
  rcases hx with ⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩
  · -- a point of a closed band
    have hfr : b i (Int.fract s, t) = b i (s, t) := by
      have h' := apply_add_int_of_periodic (f := b i) (h.1.2.1 i) (-⌊s⌋) s t
      rw [← h', Int.fract]
      push_cast
      ring_nf
    have hq : ((Int.fract s, t) : ℝ × ℝ) ∈ Kb :=
      mem_iUnion.2 ⟨i, ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
        abs_le.1 (ht.trans hη1)⟩, by
          change b i (Int.fract s, t) ∈ Z
          rwa [hfr]⟩
    have h1 := hδb' t ⟨_, hq, rfl⟩
    rw [sub_zero] at h1
    linarith
  · -- a point of a rectangle
    have hw1 : taperFun δ₀ η s ≤ 1 := htap.width_le_one s ⟨hs0, hs1⟩
    rcases le_or_gt s δ₀ with hs | hs
    · exact disjoint_left.1 hZD (hend j s t hs0 hs1 (Or.inl hs) (ht.trans hw1)) hxZ
    rcases le_or_gt (1 - δ₀) s with hs' | hs'
    · exact disjoint_left.1 hZD (hend j s t hs0 hs1 (Or.inr hs') (ht.trans hw1)) hxZ
    rw [taperFun_eq hδ₀ hs.le hs'.le] at ht
    have hq : ((s, t) : ℝ × ℝ) ∈ Ka :=
      mem_iUnion.2 ⟨j, ⟨⟨hs0, hs1⟩, abs_le.1 (ht.trans hη1)⟩, hxZ⟩
    have h1 := hδa' t ⟨_, hq, rfl⟩
    rw [sub_zero] at h1
    linarith

/-- Over the open disc a relative framed link of the region with a dent, with framed points on the
boundary circle of the disc below the handle, lies strictly between the ceiling of the dent and the
height `1`. -/
theorem IsColumn.height_mem_Ioo [T2Space W] [IsManifold I ∞ W] (hΦ : IsColumn I Φ) {k n m : ℕ}
    {ξ : Fin k → ℝ → W} (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ)
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I (dented Φ) ξ b a) {x : W}
    (hx : x ∈ bandSet b ∪ arcSet a) (hxD : x ∉ outer Φ) : height Φ x ∈ Ioo (3 / 4 : ℝ) 1 := by
  obtain ⟨p, hp, rfl⟩ := not_not.1 hxD
  have hc' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, height Φ (ξ i t) < 3 / 4 := fun i t ht => by
    linarith [height_lt_of_mem_lowCircle hΦ.injective (hc i t ht)]
  obtain ⟨δ, hδ, -, hgap⟩ := hΦ.exists_height_gap h hc' (mem_ball_zero_iff.1 hp.1)
  have hlow : 3 / 4 < height Φ (Φ p) := by
    have h1 := hgap _ hx (mem_image_of_mem Φ ⟨mem_closedBall_zero_iff.2 le_rfl, mem_univ _⟩)
    linarith
  refine ⟨hlow, ?_⟩
  have hint : I.IsInteriorPoint (Φ p) := by
    obtain ⟨hb, -, -, -, -, -, hbd, hend, -⟩ := h
    rcases hx with ⟨i, s, t, ht, hx⟩ | ⟨j, s, t, hs0, hs1, ht, hx⟩
    · rw [← hx]
      exact hb.2.2.2.2 i s t ht
    · have hq : ((s, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩
      by_contra hbdy
      have hfr : a j (s, t) ∈ regionBoundary I (dented Φ) :=
        Or.inr ⟨(hbd j _ hq).1,
          (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_left (hx ▸ hbdy)⟩
      obtain ⟨i, i', hii⟩ := hend j
      rw [← hx] at hlow
      rcases ((hbd j _ hq).2.1 hfr : s = 0 ∨ s = 1) with rfl | rfl
      · rw [(hii t (abs_le.1 ht)).1] at hlow
        linarith [hc' i (-t) ⟨by linarith [(abs_le.1 ht).2], by linarith [(abs_le.1 ht).1]⟩]
      · rw [(hii t (abs_le.1 ht)).2] at hlow
        linarith [hc' i' t (abs_le.1 ht)]
  rw [height_apply hΦ.injective]
  exact (hΦ.mem_Ioo_of_isInteriorPoint hint).2

/-- A smooth function on an open set of the plane with values in an open interval agrees on a
compact subset with a smooth function on the plane with values in that interval. -/
theorem exists_contDiff_forall_mem_Ioo {V S : Set (EuclideanSpace ℝ (Fin 2))} (hV : IsOpen V)
    (hS : IsCompact S) (hSV : S ⊆ V) {τ₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hτ₀ : ContDiffOn ℝ ∞ τ₀ V) {lo hi : ℝ} (hlt : lo < hi) (hval : ∀ v ∈ V, τ₀ v ∈ Ioo lo hi) :
    ∃ τ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ τ ∧ (∀ v, τ v ∈ Ioo lo hi) ∧
      ∀ v ∈ S, τ v = τ₀ v := by
  -- a cut-off equal to `1` near `S` and vanishing near the complement of `V`
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (n := ⊤) hV.isClosed_compl hS.isClosed
    (disjoint_compl_left.mono_right hSV)
  have hfsm : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.1 f.contMDiff
  set mid : ℝ := (lo + hi) / 2 with hmid
  refine ⟨fun v => mid + f v * (τ₀ v - mid), ?_, fun v => ?_, fun v hv => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : v ∈ V
    · exact contDiffAt_const.add
        (hfsm.contDiffAt.mul ((hτ₀.contDiffAt (hV.mem_nhds hv)).sub contDiffAt_const))
    · have h0 : ∀ᶠ y in 𝓝 v, f y = 0 := hf0.filter_mono (nhds_le_nhdsSet hv)
      refine (contDiffAt_const (c := mid)).congr_of_eventuallyEq ?_
      filter_upwards [h0] with y hy
      simp [hy]
  · by_cases hv : v ∈ V
    · obtain ⟨h1, h2⟩ := hval v hv
      obtain ⟨h3, h4⟩ := hf v
      have e : mid + f v * (τ₀ v - mid) = (1 - f v) * mid + f v * τ₀ v := by ring
      change mid + f v * (τ₀ v - mid) ∈ Ioo lo hi
      rw [e]
      constructor
      · have h5 := mul_nonneg (sub_nonneg.2 h4) (by rw [hmid]; linarith : (0 : ℝ) ≤ mid - lo)
        have h6 := mul_nonneg h3 (sub_nonneg.2 h1.le)
        rcases eq_or_lt_of_le h3 with h7 | h7
        · rw [← h7]
          simp only [sub_zero, one_mul, zero_mul, add_zero]
          rw [hmid]
          linarith
        · have h8 := mul_pos h7 (sub_pos.2 h1)
          nlinarith
      · have h5 := mul_nonneg (sub_nonneg.2 h4) (by rw [hmid]; linarith : (0 : ℝ) ≤ hi - mid)
        rcases eq_or_lt_of_le h3 with h7 | h7
        · rw [← h7]
          simp only [sub_zero, one_mul, zero_mul, add_zero]
          rw [hmid]
          linarith
        · have h8 := mul_pos h7 (sub_pos.2 h2)
          nlinarith
    · have h0 : f v = 0 := hf0.self_of_nhdsSet v hv
      simp only [h0, zero_mul, add_zero]
      rw [hmid]
      constructor <;> linarith
  · have h1 : f v = 1 := hf1.self_of_nhdsSet v hv
    simp [h1]

end FurtherNotions.Column
