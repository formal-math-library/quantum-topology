/-
Dragging the region of the basepoint to a radius in each of the dual bands.
-/
import Canon.Lemmas.Analysis.SmoothReparametrisation
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.CrossingBands
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.RealMaps
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.StripChange
import Canon.Lemmas.FloerAnalysis.SURG.BandShift
import Canon.Lemmas.Manifold.MovePoints
import Canon.HeegaardFloer.TwoHandleTriple

/-!
# Tips

If the closed middles of crossing bands and the circles crossing them do not separate the surface,
a diffeomorphism moves the bands so that in each of them a radius reaches into the region of the
basepoint: it is joined to the basepoint off both systems and off the parts of all bands below its
height.  The basepoint is joined to a given point off the bands as well.

## Main results

* `FloerTheory.TorsionNonvanishing.exists_tipBands`: the moved bands.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand)

/-- A periodic weight concentrated near the angle `π`. -/
theorem exists_angleBump {ρ : ℝ} (hρ : 0 < ρ) (hρπ : ρ < π) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ s, β s ∈ Icc (0 : ℝ) 1) ∧ Periodic β (2 * π) ∧ β π = 1 ∧
      ∀ s, β s ≠ 0 → ∃ l : ℤ, |s - π - l * (2 * π)| < ρ := by
  have hcρ : Real.cos ρ < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hρπ.le hρ
  have hlo : (-1 : ℝ) < -Real.cos ρ := neg_lt_neg hcρ
  refine ⟨fun s => 1 - Real.smoothStep (-1) (-Real.cos ρ) (Real.cos s),
    contDiff_const.sub ((Real.contDiff_smoothStep _ _).comp Real.contDiff_cos), fun s => ?_,
    fun s => by simp only [Real.cos_add_two_pi],
    by simp [Real.cos_pi, Real.smoothStep_of_le hlo le_rfl], fun s hs => ?_⟩
  · simp only [Real.smoothStep, mem_Icc]
    exact ⟨by linarith [Real.smoothTransition.le_one ((Real.cos s - -1) / (-Real.cos ρ - -1))],
      by linarith [Real.smoothTransition.nonneg ((Real.cos s - -1) / (-Real.cos ρ - -1))]⟩
  · have hc : Real.cos s < -Real.cos ρ := by
      by_contra hle
      push Not at hle
      exact hs (by simp [Real.smoothStep_of_ge hlo hle])
    set l := toIcoDiv Real.two_pi_pos 0 s
    refine ⟨l, ?_⟩
    have hm := toIcoMod_mem_Ico Real.two_pi_pos 0 s
    have e : toIcoMod Real.two_pi_pos 0 s = s - l * (2 * π) := by
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    rw [e, zero_add] at hm
    have hc' : Real.cos (s - l * (2 * π)) < Real.cos (π - ρ) := by
      rwa [Real.cos_sub_int_mul_two_pi, Real.cos_pi_sub]
    rw [abs_lt]
    constructor
    · by_contra hle
      push Not at hle
      exact hc'.not_ge (Real.cos_le_cos_of_nonneg_of_le_pi hm.1 (by linarith) (by linarith))
    · by_contra hle
      push Not at hle
      rw [← Real.cos_two_pi_sub (s - l * (2 * π))] at hc'
      exact hc'.not_ge (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hm.2]) (by linarith)
        (by linarith))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d k : ℕ} {a b : Fin d → Circle → S} {z : S} {idx : Fin k → Fin d} {r : ℝ}
  {G : Fin k → ℝ × ℝ → S}

/-- Pushes in disjoint bands combine. -/
theorem exists_pushDiffeomorphs (hG : ∀ i, IsBand (G i))
    (hd : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j)
    {δ : Fin k → ℝ} (hδ : ∀ i, δ i < 1) {β τ : Fin k → ℝ → ℝ}
    (hβ : ∀ i, ContDiff ℝ ∞ (β i)) (hβ01 : ∀ i s, β i s ∈ Icc (0 : ℝ) 1)
    (hβp : ∀ i, Periodic (β i) (2 * π)) (hτ : ∀ i, ContDiff ℝ ∞ (τ i))
    (hτ' : ∀ i t, 0 < deriv (τ i) t) (hτid : ∀ i t, δ i ≤ |t| → τ i t = t) :
    ∃ f : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, Manifold.IsSmoothlyIsotopicRefl f ∧
      (∀ i (p : ℝ × ℝ), |p.2| < 1 →
        f (G i p) = G i (p.1, p.2 + β i p.1 * (τ i p.2 - p.2))) ∧
      ∀ x, (∀ i (p : ℝ × ℝ), |p.2| < 1 → β i p.1 ≠ 0 → τ i p.2 ≠ p.2 → G i p ≠ x) → f x = x := by
  classical
  have hlt : ∀ i {t : ℝ}, τ i t ≠ t → |t| < 1 := fun i t h =>
    (not_le.1 fun hle => h (hτid i t hle)).trans (hδ i)
  have hin : ∀ i (p : ℝ × ℝ), |p.2| < 1 → |p.2 + β i p.1 * (τ i p.2 - p.2)| < 1 := by
    intro i p hp
    by_cases h : τ i p.2 = p.2
    · simpa [h] using hp
    have hτb : |τ i p.2| < 1 := by
      refine abs_lt.2 ⟨?_, ?_⟩ <;> by_contra hle <;> push Not at hle
      · have h0 : (1 : ℝ) ≤ |τ i p.2| := le_abs.2 (Or.inr (by linarith))
        have h1 : δ i ≤ |τ i p.2| := (hδ i).le.trans h0
        have h2 := (strictMono_of_deriv_pos (hτ' i)).injective (hτid i _ h1)
        exact h h2
      · have h0 : (1 : ℝ) ≤ |τ i p.2| := le_abs.2 (Or.inl hle)
        have h1 : δ i ≤ |τ i p.2| := (hδ i).le.trans h0
        have h2 := (strictMono_of_deriv_pos (hτ' i)).injective (hτid i _ h1)
        exact h h2
    obtain ⟨h0, h1⟩ := hβ01 i p.1
    obtain ⟨h2, h3⟩ := abs_lt.1 hp
    obtain ⟨h4, h5⟩ := abs_lt.1 hτb
    rcases le_total p.2 (τ i p.2) with hle | hle <;> exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
  choose f hfi hf hfid using fun i => exists_pushIsotopy (hG i) (hδ i) (hβ i) (hβ01 i) (hβp i)
    (hτ i) (hτ' i) (hτid i)
  have hother : ∀ i l (p : ℝ × ℝ), l ≠ i → |p.2| < 1 → f i (G l p) = G l p := fun i l p hl hp =>
    hfid i _ fun q _ hq e => hl (hd i l q p (hlt i hq) hp e).symm
  suffices h : ∀ s : Finset (Fin k), ∃ F : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      Manifold.IsSmoothlyIsotopicRefl F ∧
      (∀ i (p : ℝ × ℝ), |p.2| < 1 → F (G i p) =
        if i ∈ s then G i (p.1, p.2 + β i p.1 * (τ i p.2 - p.2)) else G i p) ∧
      ∀ x, (∀ i (p : ℝ × ℝ), |p.2| < 1 → β i p.1 ≠ 0 → τ i p.2 ≠ p.2 → G i p ≠ x) → F x = x by
    obtain ⟨F, hF, h₁, h₂⟩ := h Finset.univ
    exact ⟨F, hF, fun i p hp => by simpa using h₁ i p hp, h₂⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨Diffeomorph.refl _ S ∞, .refl, fun i p _ => by simp, fun x _ => rfl⟩
  | @insert i s hi ih =>
    obtain ⟨F, hFi, hF, hFid⟩ := ih
    refine ⟨F.trans (f i), hFi.trans (hfi i), fun l p hp => ?_, fun x hx => ?_⟩
    · show f i (F (G l p)) = _
      rw [hF l p hp]
      rcases eq_or_ne l i with rfl | hl
      · simp [hi, hf l p hp]
      · by_cases hls : l ∈ s <;> simp only [hls, Finset.mem_insert, hl, or_self, or_true,
          if_true, if_false]
        exacts [hother i l (p.1, _) hl (hin l p hp), hother i l p hl hp]
    · show f i (F x) = x
      rw [hFid x hx]
      exact hfid i x fun p hp hp' => hx i p (hlt i hp') hp hp'

omit [RiemannSurface S] in
/-- A connected open set about a point holds a compact connected set with the point and as many
further points off a finite set as wanted. -/
theorem exists_compact_joined {W P : Set S} (hW : IsOpen W) (hz : z ∈ W) (hP : P.Finite) (k : ℕ) :
    ∃ (K : Set S) (x : Fin k → S), K ⊆ W ∧ IsCompact K ∧ IsPreconnected K ∧ z ∈ K ∧ Injective x ∧
      (∀ i, x i ∈ K) ∧ ∀ i, x i ∉ P := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  set U := connectedComponentIn W z
  have hU : IsOpen U := hW.connectedComponentIn
  have hzU : z ∈ U := mem_connectedComponentIn hz
  have hpath : IsPathConnected U :=
    hU.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hz)
  set e := chartAt ℂ z
  have hinf : (U ∩ e.source).Infinite := by
    refine Infinite.of_image e (infinite_of_mem_nhds (e z) ?_)
    exact (e.isOpen_image_of_subset_source (hU.inter e.open_source) inter_subset_right).mem_nhds
      ⟨z, ⟨hzU, mem_chart_source ℂ z⟩, rfl⟩
  set emb := (hinf.sdiff hP).natEmbedding
  have hxU : ∀ n : ℕ, (emb n : S) ∈ U := fun n => (emb n).2.1.1
  choose γ hγ using fun i : Fin k => hpath.joinedIn z hzU (emb i) (hxU i)
  refine ⟨{z} ∪ ⋃ i, range (γ i), fun i => emb i, ?_, ?_, ?_, Or.inl rfl, ?_, ?_, ?_⟩
  · refine union_subset (singleton_subset_iff.2 hz) (iUnion_subset fun i => ?_)
    rintro _ ⟨t, rfl⟩
    exact connectedComponentIn_subset W z (hγ i t)
  · exact isCompact_singleton.union (isCompact_iUnion fun i => isCompact_range (γ i).continuous)
  · have h : ∀ i, z ∈ range (γ i) := fun i => ⟨0, (γ i).source⟩
    have e : ({z} ∪ ⋃ i, range (γ i)) = ⋃₀ insert {z} (range fun i => range (γ i)) := by
      simp [sUnion_insert, sUnion_range]
    rw [e]
    refine isPreconnected_sUnion z _ ?_ ?_
    · rintro s (rfl | ⟨i, rfl⟩)
      exacts [rfl, h i]
    · rintro s (rfl | ⟨i, rfl⟩)
      exacts [isPreconnected_singleton, isPreconnected_range (γ i).continuous]
  · exact fun i j hij => Fin.val_injective (emb.injective (Subtype.ext hij))
  · exact fun i => Or.inr (mem_iUnion_of_mem i ⟨1, (γ i).target⟩)
  · exact fun i h => (emb i).2.2 h

/-- **Bands with tips in the region of the basepoint.**  A given point off the bands is joined to
the basepoint off the circles and most of the bands. -/
theorem exists_tipBands [CompactSpace S] (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b z) (hG : IsCrossingBands a b z idx r G)
    (hconn : IsPreconnected (circleSet b ∪ ⋃ i, G i '' (univ ×ˢ Icc (-(9 / 10)) (9 / 10)))ᶜ)
    {z' : S} (hbz' : z' ∉ circleSet b) (hGz' : ∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ≠ z') :
    ∃ f : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, Manifold.IsSmoothlyIsotopicRefl f ∧
      IsCrossingBands a b z idx r (fun i => f ∘ G i) ∧
      (∃ C : Set S, IsCompact C ∧ IsPreconnected C ∧ z ∈ C ∧ z' ∈ C ∧ Disjoint C (circleSet b) ∧
        ∀ i (p : ℝ × ℝ), |p.2| ≤ 9 / 10 → f (G i p) ∉ C) ∧
      ∀ i, ∀ L ∈ Icc (-(9 / 10) : ℝ) (-(43 / 50)), ∃ C : Set S, IsCompact C ∧ IsPreconnected C ∧
        z ∈ C ∧ f (G i (π, L)) ∈ C ∧ Disjoint C (circleSet a) ∧ Disjoint C (circleSet b) ∧
        ∀ l (p : ℝ × ℝ), |p.2| < -L → f (G l p) ∉ C := by
  classical
  have hcl : ∀ {c : Fin d → Circle → S}, IsAttachingFamily c z → IsClosed (circleSet c) :=
    fun hc => isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hc.1 i).isEmbedding.continuous).isClosed
  set M := ⋃ i, G i '' (univ ×ˢ Icc (-(9 / 10)) (9 / 10))
  have hM : IsClosed M := isClosed_iUnion_of_finite fun i => (hG.isBand i).isClosed_image_middle
  have hMmem : ∀ i s {t : ℝ}, |t| ≤ 9 / 10 → G i (s, t) ∈ M := fun i s t ht =>
    mem_iUnion_of_mem i ⟨(s, t), ⟨mem_univ _, abs_le.1 ht⟩, rfl⟩
  have hzM : z ∉ M := fun h => by
    obtain ⟨i, p, ⟨-, hp⟩, e⟩ := mem_iUnion.1 h
    exact hG.ne_base i p ((abs_le.2 hp).trans_lt (by norm_num)) e
  set W := (circleSet a ∪ circleSet b ∪ M)ᶜ
  have hW : IsOpen W := (((hcl ha).union (hcl hb)).union hM).isOpen_compl
  have hzW : z ∈ W := by rintro ((h | h) | h); exacts [ha.2.2.2 h, hb.2.2.2 h, hzM h]
  obtain ⟨K, x, hKW, hKc, hKp, hzK, hx, hxK, hxz⟩ := exists_compact_joined hW hzW
    (toFinite {z, z'}) k
  have hπ : ∀ l : ℤ, π ≠ l * (2 * π) := fun l h => by
    have h1 : ((2 * l : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      push_cast
      exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have h2 := Int.cast_injective h1
    omega
  -- the points are moved onto the radii
  have hU : IsOpen (circleSet b ∪ M)ᶜ := ((hcl hb).union hM).isOpen_compl
  obtain ⟨Ψ, hΨ, hΨfix, -, hΨi⟩ :=
    Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected (I := 𝓘(ℝ, ℂ))
      (y := fun i => G i (π, -(19 / 20))) (by simp [Complex.finrank_real_complex])
      (hU.sdiff (toFinite {z, z'}).isClosed)
      (Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (by simp [Complex.rank_real_complex]) hU
        hconn (fun x _ => BoundarylessManifold.isInteriorPoint) (toFinite {z, z'}))
      (fun _ _ => BoundarylessManifold.isInteriorPoint) hx
      (fun i j e => hG.disjoint i j (π, -(19 / 20)) (π, -(19 / 20)) (by norm_num) (by norm_num) e)
      (fun i => ⟨by
        rintro (h | h)
        exacts [hKW (hxK i) (Or.inl (Or.inr h)), hKW (hxK i) (Or.inr h)], hxz i⟩)
      fun i => by
        refine ⟨?_, fun h => h.elim (hG.ne_base i (π, -(19 / 20)) (by norm_num))
          (hGz' i (π, -(19 / 20)) (by norm_num))⟩
        rintro (h | h)
        · obtain ⟨l, hl⟩ := (hG.mem_circleSet_iff (p := (π, -(19 / 20))) (by norm_num)).1 h
          exact hπ l hl
        · obtain ⟨l, p, ⟨-, hp⟩, e⟩ := mem_iUnion.1 h
          have hp1 : |p.2| < 1 := (abs_le.2 hp).trans_lt (by norm_num)
          obtain rfl := hG.disjoint l i p (π, -(19 / 20)) hp1 (by norm_num) e
          have := ((hG.isBand l).injective p (π, -(19 / 20)) hp1 (by norm_num) e).1
          linarith [hp.1, show p.2 = -(19 / 20) from this]
  have hΨz : Ψ z = z := hΨfix z fun h => h.2 (Or.inl rfl)
  have hΨz' : Ψ z' = z' := hΨfix z' fun h => h.2 (Or.inr rfl)
  set C₁ := Ψ '' K with hC₁
  have hC₁c : IsCompact C₁ := hKc.image Ψ.continuous
  set V := Ψ '' W with hV
  have hVo : IsOpen V := Ψ.toHomeomorph.isOpen_image.2 hW
  have hCV : C₁ ⊆ V := image_mono hKW
  have hVfix : ∀ y ∈ circleSet b ∪ M, y ∉ V := by
    rintro y hy ⟨w, hw, e⟩
    have hy' : Ψ y = y := hΨfix y fun h => h.1 hy
    exact hw ((Ψ.injective (e.trans hy'.symm)) ▸ hy.elim (fun h => Or.inl (Or.inr h)) Or.inr)
  -- the first points of the radii in the moved region
  have htop : ∀ i, ∃ e ∈ Ioo (-1 : ℝ) (-(9 / 10)), G i (π, e) ∈ C₁ ∧
      ∀ t ∈ Ioc e (-(17 / 20)), G i (π, t) ∉ C₁ := fun i => by
    have hc : Continuous fun t => G i (π, t) :=
      (hG.isBand i).contMDiff.continuous.comp (by fun_prop)
    obtain ⟨e, ⟨he, heC⟩, hmax⟩ := (isCompact_Icc.inter_right
      (hC₁c.isClosed.preimage hc)).exists_isGreatest
      (s := Icc (-(19 / 20)) (-(17 / 20)) ∩ (fun t => G i (π, t)) ⁻¹' C₁)
      ⟨-(19 / 20), ⟨by norm_num, by norm_num⟩, ⟨x i, hxK i, hΨ i⟩⟩
    have he' : e < -(9 / 10) := by
      by_contra h
      push Not at h
      exact hVfix _ (Or.inr (hMmem i π (abs_le.2 ⟨h, by linarith [he.2]⟩))) (hCV heC)
    exact ⟨e, ⟨by linarith [he.1], he'⟩, heC, fun t ht hm =>
      ht.1.not_ge (hmax ⟨⟨by linarith [he.1, ht.1], ht.2⟩, hm⟩)⟩
  choose e he heC hetop using htop
  have hbox : ∀ i, ∃ ε : ℝ, 0 < ε ∧ -1 < e i - ε ∧ e i + ε < -(9 / 10) ∧
      ∀ s t, |s - π| ≤ ε → |t - e i| ≤ ε → G i (s, t) ∈ V := fun i => by
    have hc : Continuous fun p : ℝ × ℝ => G i p := (hG.isBand i).contMDiff.continuous
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
      (hc.continuousAt.eventually (hVo.mem_nhds (hCV (heC i))))
    obtain ⟨h1, h2⟩ := he i
    refine ⟨min (ε / 2) (min ((e i + 1) / 2) ((-(9 / 10) - e i) / 2)),
      lt_min (by linarith) (lt_min (by linarith) (by linarith)), ?_, ?_, fun s t hs ht => ?_⟩
    · have := (min_le_right _ _).trans (min_le_left ((e i + 1) / 2) ((-(9 / 10) - e i) / 2))
        (a := min (ε / 2) (min ((e i + 1) / 2) ((-(9 / 10) - e i) / 2)))
      linarith
    · have := (min_le_right _ _).trans (min_le_right ((e i + 1) / 2) ((-(9 / 10) - e i) / 2))
        (a := min (ε / 2) (min ((e i + 1) / 2) ((-(9 / 10) - e i) / 2)))
      linarith
    · refine h (y := (s, t)) ?_
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨by linarith [min_le_left (ε / 2) (min ((e i + 1) / 2) ((-(9 / 10) - e i) / 2))],
        by linarith [min_le_left (ε / 2) (min ((e i + 1) / 2) ((-(9 / 10) - e i) / 2))]⟩
  choose ε hε hε1 hε2 hεV using hbox
  have hwide : ∀ i, ∃ ρ : ℝ, 0 < ρ ∧ ρ < π ∧ ρ ≤ ε i ∧
      ∀ s t, |s - π| ≤ ρ → t ∈ Icc (e i + ε i) (-(17 / 20)) → G i (s, t) ∉ C₁ := fun i => by
    have hc : Continuous fun q : ℝ × ℝ => G i q := (hG.isBand i).contMDiff.continuous
    have hev : ∀ᶠ s in 𝓝 π, ∀ t ∈ Icc (e i + ε i) (-(17 / 20)), G i (s, t) ∉ C₁ :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
        hc.continuousAt.eventually (hC₁c.isClosed.isOpen_compl.mem_nhds
          (hetop i t ⟨by linarith [ht.1, hε i], ht.2⟩))
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min (ρ / 2) (min (ε i) (π / 2)), lt_min (by linarith) (lt_min (hε i)
      (by linarith [Real.pi_pos])), ?_, (min_le_right _ _).trans (min_le_left _ _),
      fun s t hs ht => h (y := s) ?_ t ht⟩
    swap
    · rw [Real.dist_eq]
      linarith [min_le_left (ρ / 2) (min (ε i) (π / 2))]
    linarith [(min_le_right (ρ / 2) _).trans (min_le_right (ε i) (π / 2)), Real.pi_pos]
  choose ρ hρ hρπ hρε hρC using hwide
  choose β hβ hβ01 hβp hβπ hβsupp using fun i => exists_angleBump (hρ i) (hρπ i)
  choose τ hτ hτ' hτl hτr hτm using fun i => exists_squeeze (a := e i - ε i) (b := e i + ε i)
    (c := -(17 / 20)) (d := -(41 / 50)) (by linarith [hε i]) (by linarith [hε2 i]) (by norm_num)
  have hsupp : ∀ i {t : ℝ}, τ i t ≠ t → e i - ε i < t ∧ t < -(41 / 50) := fun i t h =>
    ⟨not_le.1 fun hle => h (hτl i t hle), not_le.1 fun hle => h (hτr i t hle)⟩
  obtain ⟨Θ, hΘi, hΘ, hΘfix⟩ := exists_pushDiffeomorphs hG.isBand hG.disjoint
    (δ := fun i => -(e i - ε i)) (fun i => by linarith [hε1 i]) hβ hβ01 hβp hτ hτ' fun i t ht => by
      rcases le_abs.1 ht with h | h
      · exact hτr i t (by linarith [hε2 i, hε i])
      · exact hτl i t (by linarith)
  have hΘb : ∀ y ∈ circleSet b, Θ y = y := fun y hy => hΘfix y fun i p hp hβ0 _ e' => by
    obtain ⟨l, hl⟩ := (hG.mem_circleSet_iff hp).1 (e' ▸ hy)
    obtain ⟨m, hm⟩ := hβsupp i _ hβ0
    have h1 : ((2 * (l - m) - 1 : ℤ) : ℝ) * π = p.1 - π - m * (2 * π) := by
      rw [hl]
      push_cast
      ring
    have h2 : (1 : ℝ) ≤ |((2 * (l - m) - 1 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (by omega)
    rw [← h1, abs_mul, abs_of_pos Real.pi_pos] at hm
    nlinarith [hρπ i, Real.pi_pos]
  set Φ := Θ.trans Ψ.symm
  have hΦ : ∀ y, Φ y = Ψ.symm (Θ y) := fun y => rfl
  have hΨs : ∀ y, Ψ y = y → Ψ.symm y = y := fun y h => by
    conv_lhs => rw [← h]
    exact Ψ.left_inv y
  have hΘz : Θ z = z := hΘfix z fun i p hp _ _ => hG.ne_base i p hp
  have hΦz : Φ z = z := by rw [hΦ, hΘz, hΨs z hΨz]
  have hΦz' : Φ z' = z' := by
    rw [hΦ, hΘfix z' fun i p hp _ _ => hGz' i p hp, hΨs z' hΨz']
  have hΦb : ∀ y ∈ circleSet b, Φ y = y := fun y hy => by
    rw [hΦ, hΘb y hy, hΨs y (hΨfix y fun h => h.1 (Or.inl hy))]
  -- the given point
  have hzU : z ∈ (circleSet b ∪ M)ᶜ := fun h => h.elim hb.2.2.2 hzM
  have hzU' : z' ∈ (circleSet b ∪ M)ᶜ := fun h => h.elim hbz' fun h => by
    obtain ⟨i, p, ⟨-, hp⟩, e⟩ := mem_iUnion.1 h
    exact hGz' i p ((abs_le.2 hp).trans_lt (by norm_num)) e
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  obtain ⟨γ, hγ⟩ := (hU.isConnected_iff_isPathConnected.1 ⟨⟨z, hzU⟩, hconn⟩).joinedIn z hzU z' hzU'
  refine ⟨Φ, hΘi.trans hΨi.symm, hG.comp Φ hΦz
    (fun j => EqOn.image_eq_self fun y hy => hΦb y (mem_iUnion_of_mem j hy))
    (fun i y hy => hΦb y (mem_iUnion_of_mem _ hy.1)), ⟨Φ '' range γ,
      (isCompact_range γ.continuous).image Φ.continuous,
      (isPreconnected_range γ.continuous).image _ Φ.continuous.continuousOn,
      ⟨z, ⟨0, γ.source⟩, hΦz⟩, ⟨z', ⟨1, γ.target⟩, hΦz'⟩, disjoint_left.2 ?_, ?_⟩,
    fun i L hL => ?_⟩
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ h
    exact hγ t (Or.inl (Φ.injective (hΦb _ h) ▸ h))
  · rintro i p hp ⟨_, ⟨t, rfl⟩, h⟩
    exact hγ t (Or.inr (Φ.injective h ▸ hMmem i p.1 hp))
  set σ := (fun t => G i (π, t)) '' Icc (e i) L
  have hσc : Continuous fun t => G i (π, t) :=
    (hG.isBand i).contMDiff.continuous.comp (by fun_prop)
  have heL : e i ≤ L := by linarith [(he i).2, hL.1]
  have hin : ∀ y ∈ C₁ ∪ σ, Θ y ∈ V := by
    rintro y (hy | ⟨t, ht, rfl⟩)
    · by_cases h : ∀ l (p : ℝ × ℝ), |p.2| < 1 → β l p.1 ≠ 0 → τ l p.2 ≠ p.2 → G l p ≠ y
      · rw [hΘfix y h]
        exact hCV hy
      push Not at h
      obtain ⟨l, ⟨s, t⟩, hp, hβ0, hτ0, rfl⟩ := h
      obtain ⟨m, hm⟩ := hβsupp l s hβ0
      obtain ⟨ht1, ht2⟩ := hsupp l hτ0
      have hper : ∀ u, G l (s - m * (2 * π), u) = G l (s, u) := fun u => by
        rw [← (hG.isBand l).periodic_int m (s - m * (2 * π)) u, sub_add_cancel]
      have hs : |s - m * (2 * π) - π| ≤ ρ l := by
        rw [sub_right_comm]
        exact hm.le
      have ht3 : t < e l + ε l := by
        by_contra hle
        push Not at hle
        rcases le_or_gt t (-(17 / 20)) with h3 | h3
        · exact hρC l _ t hs ⟨hle, h3⟩ (by rwa [hper])
        · exact hVfix _ (Or.inr (hMmem l s (abs_le.2 ⟨by linarith, by linarith⟩))) (hCV hy)
      obtain ⟨h5, h6⟩ := hτm l t ht1.le (by linarith [hε2 l])
      obtain ⟨h7, h8⟩ := hβ01 l s
      rw [hΘ l (s, t) hp, ← hper]
      refine hεV l _ _ (hs.trans (hρε l)) (abs_le.2 ⟨?_, ?_⟩) <;> simp only <;> nlinarith
    · rw [hΘ i (π, t) (abs_lt.2 ⟨by linarith [(he i).1, ht.1], by linarith [hL.2, ht.2]⟩), hβπ,
        one_mul, add_sub_cancel]
      obtain ⟨h5, h6⟩ := hτm i t (by linarith [hε i, ht.1]) (by linarith [hL.2, ht.2])
      exact hεV i π _ (by simpa using (hε i).le) (abs_le.2 ⟨by linarith, by linarith⟩)
  have hCW : ∀ y ∈ C₁ ∪ σ, Φ y ∈ W := fun y hy => by
    obtain ⟨w, hw, e'⟩ := hin y hy
    rw [hΦ, ← e']
    rwa [show Ψ.symm (Ψ w) = w from Ψ.left_inv w]
  have hCp : IsPreconnected (C₁ ∪ σ) :=
    IsPreconnected.union (s := C₁) (t := σ) (G i (π, e i)) (heC i)
      ⟨e i, left_mem_Icc.2 heL, rfl⟩ (hKp.image _ Ψ.continuous.continuousOn)
      (isPreconnected_Icc.image _ hσc.continuousOn)
  refine ⟨Φ '' (C₁ ∪ σ), (hC₁c.union (isCompact_Icc.image hσc)).image Φ.continuous,
    hCp.image _ Φ.continuous.continuousOn,
    ⟨z, Or.inl ⟨z, hzK, hΨz⟩, hΦz⟩, ⟨G i (π, L), Or.inr ⟨L, right_mem_Icc.2 heL, rfl⟩, rfl⟩,
    ?_, ?_, fun l p hp hmem => ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ h
    exact hCW y hy (Or.inl (Or.inl h))
  · rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ h
    exact hCW y hy (Or.inl (Or.inr h))
  · obtain ⟨y, hy, e'⟩ := hmem
    obtain rfl : y = G l p := Φ.injective e'
    have hp9 : |p.2| ≤ 9 / 10 := by linarith [hL.1]
    rcases hy with hy | ⟨t, ht, e''⟩
    · exact hVfix _ (Or.inr (hMmem l p.1 hp9)) (hCV hy)
    · have ht1 : |t| < 1 :=
        abs_lt.2 ⟨by linarith [(he i).1, ht.1], by linarith [hL.2, ht.2]⟩
      have hp1 : |p.2| < 1 := hp9.trans_lt (by norm_num)
      obtain rfl := hG.disjoint i l (π, t) p ht1 hp1 e''
      have h3 : t = p.2 := ((hG.isBand i).injective (π, t) p ht1 hp1 e'').1
      linarith [neg_abs_le p.2, ht.2]

end FloerTheory.TorsionNonvanishing

end
