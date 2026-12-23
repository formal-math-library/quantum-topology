import Canon.Lemmas.FloerApplications.Based.Signs.Counts.Proofs.RegionTriangle
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.ShiftDomains
import Canon.Lemmas.FloerApplications.Signs.Finger.Proofs.FingerRegions
import Canon.Lemmas.FloerAnalysis.CONT.Transport.SymmetricMap
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Signs.Finger.Proofs.FingerMaps

/-!
# The rigid triangles of short shifts

Across a small finger a generator and its image under a short shift bound, in each band, a small
triangle with the top of the two waves, away from the bottom.  There both orders of the waves
have points off the regions, so the classes of triangles through the top that are nowhere negative
vanish outside the regions, and near the product complex structure exactly one rigid triangle is
left (Ozsváth and Szabó, the proof of Theorem 7.3).

## Main results

* `FurtherProofs.DInvariant.FarFloer.Based.Signs.exists_nhds_forall_ncard_waves`: the count for
  pairs with regions.
* `FurtherProofs.DInvariant.FarFloer.Based.hasFingerCounts_of_isTangencyAt`: the counts of a
  finger.
* `FurtherProofs.DInvariant.FarFloer.Based.hasHatFingerMaps_of_signedEnds`: the maps of a finger.
-/

open Set Function Filter Metric Topology HeegaardFloer Manifold3 SymmetricProductSpace

open FloerAnalysis

open FloerAnalysis.Isotopy (IsBandFamily IsCircleSystem IsCircleWitness bandCurve wave topAngle
  topPoint waveArg waveNorm waveNorm_pos wave_sub_eq_sin abs_wave_le periodic_wave
  isCircleSystem_comp_exp)

open FarFloer.Based.Isotopy (IsDiagramFamily withTriple isDiagramFamily_lower)

open FarFloer.Signs (IsTangencyAt IsBandShift IsTranslateBy HasWaveRegion)

open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Based

open _root_.FarFloer.Based

namespace Signs

open _root_.FarFloer.Based.Signs

variable {M : FarFloer.Based.MultiDiagram 3} {Q : Set M.Surface} {G : Fin M.d → ℝ × ℝ → M.Surface}
  {v v' : ℝ × ℝ}

/-- Between two waves there are, in both orders and off a dense complement, points of a band away
from the angles of a margin about their top. -/
private theorem exists_between (hG : IsBandFamily (range M.w ∪ Q) G) (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v') {ε : ℝ} (hε : 0 < ε) {O : Set M.Surface}
    (hO : Dense O) (i : Fin M.d) :
    (∃ t z, wave v t < z ∧ z < wave v' t ∧ G i (t, z) ∈ O ∧
        Real.cos (t - topAngle G v v' i) < ε - 1) ∧
      ∃ t z, wave v' t < z ∧ z < wave v t ∧ G i (t, z) ∈ O ∧
        Real.cos (t - topAngle G v v' i) < ε - 1 := by
  set e := topAngle G v v' i with he
  have hsin : Real.sin (e - waveArg v v') = 0 := by
    rw [he, topAngle, add_sub_cancel_left]
    split_ifs <;> simp
  have hcos : Real.cos (e - waveArg v v') ≠ 0 := fun h => by
    simpa [h, hsin] using Real.sin_sq_add_cos_sq (e - waveArg v v')
  -- a small angle on either side of the bottom
  obtain ⟨η, ⟨hη0, hηπ⟩, hηε⟩ : ∃ η ∈ Ioo 0 π, -Real.cos η < ε - 1 := by
    have h : Tendsto (fun η : ℝ => -Real.cos η) (𝓝[>] 0) (𝓝 (-1)) :=
      ((Real.continuous_cos.neg).tendsto' 0 (-1) (by simp)).mono_left nhdsWithin_le_nhds
    exact ((show ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo 0 π from Ioo_mem_nhdsGT Real.pi_pos).and
      (h.eventually_lt_const (show (-1 : ℝ) < ε - 1 by linarith))).exists
  have hval : ∀ σ : ℝ, σ = η ∨ σ = -η → wave v' (e + π + σ) - wave v (e + π + σ) =
      -(waveNorm v v' * Real.cos (e - waveArg v v') * Real.sin σ) ∧
      Real.cos (e + π + σ - e) < ε - 1 := by
    refine fun σ hσ => ⟨?_, ?_⟩
    · rw [wave_sub_eq_sin, show e + π + σ - waveArg v v' = (e - waveArg v v') + σ + π by ring,
        Real.sin_add_pi, Real.sin_add, hsin]
      ring
    · rw [show e + π + σ - e = σ + π by ring, Real.cos_add_pi]
      rcases hσ with rfl | rfl <;> simpa using hηε
  have hk : waveNorm v v' * Real.cos (e - waveArg v v') * Real.sin η ≠ 0 :=
    mul_ne_zero (mul_ne_zero (waveNorm_pos hne).ne' hcos)
      (Real.sin_pos_of_pos_of_lt_pi hη0 hηπ).ne'
  have hcont : ∀ w : ℝ × ℝ, Continuous fun q : ℝ × ℝ => wave w q.1 := fun w => by
    unfold wave
    fun_prop
  -- an open piece between the waves meets the dense set
  have hpick : ∀ {u u' : ℝ × ℝ}, |u.1| + |u.2| < 1 → |u'.1| + |u'.2| < 1 →
      (∃ σ, (σ = η ∨ σ = -η) ∧ wave u (e + π + σ) < wave u' (e + π + σ)) →
      ∃ t z, wave u t < z ∧ z < wave u' t ∧ G i (t, z) ∈ O ∧ Real.cos (t - e) < ε - 1 := by
    rintro u u' hu hu' ⟨σ, hσ, hlt⟩
    set U : Set (ℝ × ℝ) :=
      {q | wave u q.1 < q.2 ∧ q.2 < wave u' q.1 ∧ Real.cos (q.1 - e) < ε - 1} with hU
    have hUo : IsOpen U := by
      simp only [hU, Set.ofPred_and]
      exact (isOpen_lt (hcont u) continuous_snd).inter ((isOpen_lt continuous_snd (hcont u')).inter
        (isOpen_lt (Real.continuous_cos.comp (continuous_fst.sub continuous_const))
          continuous_const))
    have hUs : ∀ q ∈ U, |q.2| < 1 := fun q hq => abs_lt.2
      ⟨by linarith [hq.1, (abs_lt.1 ((abs_wave_le u q.1).trans_lt hu)).1],
        by linarith [hq.2.1, (abs_lt.1 ((abs_wave_le u' q.1).trans_lt hu')).2]⟩
    obtain ⟨_, ⟨⟨t, z⟩, ⟨h1, h2, h3⟩, rfl⟩, hqO⟩ := hO.inter_open_nonempty _
      (hG.isBandSystem.isOpen_image i U hUo fun q hq => ⟨mem_univ _, abs_lt.1 (hUs q hq)⟩)
      ⟨_, (e + π + σ, (wave u (e + π + σ) + wave u' (e + π + σ)) / 2),
        ⟨by linarith, by linarith, (hval σ hσ).2⟩, rfl⟩
    exact ⟨t, z, h1, h2, hqO, h3⟩
  have hp := (hval η (Or.inl rfl)).1
  have hn := (hval (-η) (Or.inr rfl)).1
  rw [Real.sin_neg, mul_neg, neg_neg] at hn
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · exact ⟨hpick hv hv' ⟨η, Or.inl rfl, by linarith⟩,
      hpick hv' hv ⟨-η, Or.inr rfl, by linarith⟩⟩
  · exact ⟨hpick hv hv' ⟨-η, Or.inr rfl, by linarith⟩,
      hpick hv' hv ⟨η, Or.inl rfl, by linarith⟩⟩

variable [Fact ((1 : ℝ≥0∞) ≤ 4)]

/-- **One rigid triangle at pairs with regions at the top of two waves.** -/
theorem exists_nhds_forall_ncard_waves (hG : IsBandFamily (range M.w ∪ Q) G)
    (hv : |v.1| + |v.2| < 1) (hsum : |v'.1 - v.1| + |v'.2 - v.2| < 1 - (|v.1| + |v.2|))
    (hne : v ≠ v') (h1 : M.curve 1 = bandCurve G v) (h2 : M.curve 2 = bandCurve G v')
    (hwit : IsCircleWitness (range M.w) Q (M.curve 0) (bandCurve G v)) (hadm : M.IsAdmissible)
    (Δ : FarFloer.Based.MultiAnalyticData M) {ε : ℝ} (hε : 0 < ε)
    {R : SymmetricProductSpace M.Surface M.d → SymmetricProductSpace M.Surface M.d → Prop}
    (hR : ∀ (x : M.Generator 0 1) (y : M.Generator 0 2), R x.1 y.1 →
      ∃ (τ : Equiv.Perm (Fin M.d)) (p p' : Fin M.d → M.Surface),
        x.1 = SymmetricProductSpace.mk p ∧ y.1 = SymmetricProductSpace.mk p' ∧
        ∀ k, HasWaveRegion G (M.curve 0) ε v v' k (τ k) (p k) (p' k)) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
        (Δ.pairData 1 2 (by decide)).IsPath J₂ → (Δ.pairData 0 2 (by decide)).IsPath J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ M.curve 0) (range ∘ M.curve 1)
            (range ∘ M.curve 2) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ K, P K ∧ ∀ (x : M.Generator 0 1) (y : M.Generator 0 2), R x.1 y.1 →
            (rigidTriangles (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2) M.w K x.1
              (SymmetricProductSpace.mk (topPoint G v v')) y.1).ncard = 1 := by
  have hv' : |v'.1| + |v'.2| < 1 := by
    linarith [abs_sub_abs_le_abs_sub v'.1 v.1, abs_sub_abs_le_abs_sub v'.2 v.2]
  have : Finite (M.Generator 0 1) := (M.pair 0 1 (by decide)).finite_generator
  have : Finite (M.Generator 0 2) := (M.pair 0 2 (by decide)).finite_generator
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  refine FloerAnalysis.exists_nhds_forall_generic (hJ₀ 0 1).1 (hJ₀ 1 2).1
    fun J hJ hlim L hL hLlim => ?_
  refine eventually_all.2 fun x => eventually_all.2 fun y => ?_
  by_cases hxy : R x.1 y.1
  swap
  · exact Eventually.of_forall fun _ h => absurd h hxy
  obtain ⟨τ, p, p', hx, hy, hreg⟩ := hR x y hxy
  choose K E Φ Ψ χ hT hKG hΨx hΨy hΨθ using hreg
  have hT' : ∀ k, HS.IsTranslateRegion (circleSet (M.curve 0)) (M.curve 0 k) (M.curve 1 (τ k))
      (M.curve 2 (τ k)) (K k) (E k) (Φ k) (Ψ k) (χ k) := by rwa [h1, h2]
  have hwave : ∀ {u : ℝ × ℝ}, |u.1| + |u.2| < 1 → ∀ t, |wave u t| < 1 := fun h t =>
    (abs_wave_le _ t).trans_lt h
  -- the regions are disjoint and meet the waves of their own band only
  have hband : ∀ k, ∀ z ∈ K k, ∀ j (q : ℝ × ℝ), |q.2| < 1 → G j q = z →
      j = τ k ∧ ε - 1 < Real.cos (q.1 - topAngle G v v' (τ k)) := fun k z hz j q hq e => by
    obtain ⟨r, ⟨hr, hcos⟩, hrz⟩ := hKG k hz
    obtain rfl := hG.eq_of_apply_eq j (τ k) q r hq hr (e.trans hrz.symm)
    obtain ⟨-, m, hm⟩ := (hG.isBand (τ k)).injective q r hq hr (e.trans hrz.symm)
    refine ⟨rfl, hcos.trans_eq ?_⟩
    rw [show q.1 - topAngle G v v' (τ k) = r.1 - topAngle G v v' (τ k) + m * (2 * π) by linarith,
      Real.cos_add_int_mul_two_pi]
  have hdisj : Pairwise (onFun Disjoint K) := fun k l hkl => disjoint_left.2 fun z hz hzl => by
    obtain ⟨r, ⟨hr, -⟩, hrz⟩ := hKG k hz
    exact hkl (τ.injective (hband l z hzl (τ k) r hr hrz).1)
  have hown : ∀ {u : ℝ × ℝ}, |u.1| + |u.2| < 1 → ∀ k,
      circleSet (bandCurve G u) ∩ K k ⊆ range (bandCurve G u (τ k)) := fun {u} hu k z hz => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz.1
    have hj' := hj
    rw [hG.range_bandCurve] at hj'
    obtain ⟨t, ht⟩ := hj'
    rwa [← (hband k z hz.2 j (t, wave u t) (hwave hu t) ht).1]
  have hKc : ∀ k, IsClosed (K k) := fun k => ((hT k).region.image_eq ▸
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hT k).region.inv_continuousOn : IsCompact (K k)).isClosed
  have hoffK : ∀ z ∈ range M.w ∪ Q, z ∉ ⋃ k, K k := fun z hz h => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    obtain ⟨r, ⟨hr, -⟩, rfl⟩ := hKG k hk
    exact hG.notMem _ r hr hz
  -- the test points
  set P : Set M.Surface := (⋃ k, K k)ᶜ ∩ (⋃ l, ⋃ c, range (M.curve l c))ᶜ with hP
  have hPw : range M.w ⊆ P := by
    rintro _ ⟨m, rfl⟩
    refine ⟨hoffK _ (Or.inl ⟨m, rfl⟩), fun h => ?_⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    exact M.w_notMem m l hl
  have hPdense : (⋃ k, K k)ᶜ ⊆ closure P :=
    M.dense_compl_curves.open_subset_closure_inter (isClosed_iUnion_of_finite hKc).isOpen_compl
  have hPoff : ∀ z ∈ P, z ∉ ⋃ l, circleSet (M.curve l) := fun z hz => hz.2
  have hPoff₃ : ∀ z ∈ P,
      z ∉ circleSet (M.curve 0) ∪ circleSet (M.curve 1) ∪ circleSet (M.curve 2) := fun z hz h => by
    rcases h with (h | h) | h <;> exact hPoff z hz (mem_iUnion.2 ⟨_, h⟩)
  have hθmem : SymmetricProductSpace.mk (topPoint G v v') ∈
      torus (range ∘ M.curve 1) ∩ torus (range ∘ M.curve 2) := by
    rw [h1, h2]
    exact
      ⟨⟨_, fun k => (FloerAnalysis.Isotopy.topPoint_mem hG v v' k).1, rfl⟩,
        ⟨_, fun k => (FloerAnalysis.Isotopy.topPoint_mem hG v v' k).2, rfl⟩⟩
  set θ : M.Generator 1 2 := ⟨_, hθmem⟩
  have hθ : θ.1 = SymmetricProductSpace.mk fun k => Ψ k (-1) :=
    (FloerAnalysis.Transport.mk_comp_perm (topPoint G v v') τ).symm.trans
      (congrArg _ (funext fun k => (hΨθ k).symm))
  have hx' : x.1 = SymmetricProductSpace.mk fun k => Ψ k (-Complex.I) :=
    hx.trans (congrArg _ (funext fun k => (hΨx k).symm))
  have hy' : y.1 = SymmetricProductSpace.mk fun k => Ψ k Complex.I :=
    hy.trans (congrArg _ (funext fun k => (hΨy k).symm))
  have hsecond : ∀ k, circleSet (M.curve 1) ∩ K k ⊆ range (M.curve 1 (τ k)) := by
    rw [h1]
    exact hown hv
  have hthird : ∀ k, circleSet (M.curve 2) ∩ K k ⊆ range (M.curve 2 (τ k)) := by
    rw [h2]
    exact hown hv'
  obtain ⟨u, h, -, -, hzero, -⟩ := HS.exists_translateTriangle (M.isCurveFamily_curve 0)
    (M.isCurveFamily_curve 1) (M.isCurveFamily_curve 2) τ hT' hdisj
    (fun k z hz h => h.imp (fun h => hsecond k ⟨h, hz⟩) fun h => hthird k ⟨h, hz⟩)
    hx' hθ hy' hPdense hPoff₃ fun z hz k hk => hz.1 (mem_iUnion.2 ⟨k, hk⟩)
  have hw₀ : IsWFreeTriangle M.w (Quot.mk _ ⟨u, h⟩ : TriangleClass (torus (range ∘ M.curve 0))
      (torus (range ∘ M.curve 1)) (torus (range ∘ M.curve 2)) x.1 θ.1 y.1) := fun m r => by
    refine ⟨fun hr => ?_, fun hr => hr ▸ hzero _ (hPw ⟨m, rfl⟩)⟩
    refine (existsUnique_isTriangleMultiplicity (fun c hc => ?_) (fun c hc => ?_)
      (fun c hc => ?_) _).unique hr (hzero _ (hPw ⟨m, rfl⟩))
    all_goals exact M.w_notMem m _ (mem_iUnion.2 ⟨c, hc⟩)
  have hPE : Disjoint P (⋃ k, K k) := disjoint_left.2 fun z hz => hz.1
  have htest : ∀ i, (∃ t z, wave v t < z ∧ z < wave v' t ∧
      G i (t, z) ∉ circleSet (M.curve 0) ∪ ⋃ k, K k) ∧
      ∃ t z, wave v' t < z ∧ z < wave v t ∧ G i (t, z) ∉ circleSet (M.curve 0) ∪ ⋃ k, K k := by
    intro i
    have hnot : ∀ t z : ℝ, |z| < 1 → G i (t, z) ∈ (⋃ l, ⋃ c, range (M.curve l c))ᶜ →
        Real.cos (t - topAngle G v v' i) < ε - 1 →
        G i (t, z) ∉ circleSet (M.curve 0) ∪ ⋃ k, K k := fun t z hz hm hcos h => by
      rcases h with h | h
      · exact hm (mem_iUnion.2 ⟨0, h⟩)
      · obtain ⟨k, hk⟩ := mem_iUnion.1 h
        obtain ⟨rfl, hlt⟩ := hband k _ hk i (t, z) hz rfl
        exact lt_asymm hcos hlt
    have hz : ∀ {t z : ℝ} {a b : ℝ × ℝ}, |a.1| + |a.2| < 1 → |b.1| + |b.2| < 1 →
        wave a t < z → z < wave b t → |z| < 1 := fun {t z a b} ha hb h1 h2 => abs_lt.2
      ⟨by linarith [(abs_lt.1 (hwave ha t)).1], by linarith [(abs_lt.1 (hwave hb t)).2]⟩
    obtain ⟨⟨t, z, h1, h2, hm, hcos⟩, t', z', h1', h2', hm', hcos'⟩ :=
      exists_between hG hv hv' hne hε M.dense_compl_curves i
    exact ⟨⟨t, z, h1, h2, hnot t z (hz hv hv' h1 h2) hm hcos⟩,
      t', z', h1', h2', hnot t' z' (hz hv' hv h1' h2') hm' hcos'⟩
  filter_upwards [eventually_ncard_regionTriangle Δ (show (0 : Fin 3) ≠ 1 by decide)
    (show (1 : Fin 3) ≠ 2 by decide) (show (0 : Fin 3) ≠ 2 by decide) (p := 4) (by norm_num)
    (by norm_num) hadm τ hT' hdisj hsecond hthird hx' hθ hy' hPw hPdense hPoff₃
    (fun z hz k hk => hz.1 (mem_iUnion.2 ⟨k, hk⟩)) hJ hlim hL hLlim] with m hm _
  rw [← hm]
  refine congrArg Set.ncard ?_
  exact rigidTriangles_eq_of_waves (M := M) hG hv hsum hne h1 h2 subset_rfl hwit
    (disjoint_left.2 fun z hz => hoffK z (Or.inr hz)) htest hw₀
    (fun z hz hzE => hzero z ⟨hzE, hz⟩) Δ hPw hPoff hPE (hL m)

end Signs

variable {D : BasedDiagram} {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface} {a : ℝ}
  {i₀ : Fin D.d} {u₀ ρ : ℝ} {q : ℝ → ℝ}

/-- A tuple of a torus has an order in which its entries are on the circles. -/
private theorem exists_perm_of_mk_mem_torus {b : Fin D.d → Circle → D.Surface}
    {r : Fin D.d → D.Surface} (h : SymmetricProductSpace.mk r ∈ torus (range ∘ b)) :
    ∃ τ : Equiv.Perm (Fin D.d), ∀ k, r k ∈ range (b (τ k)) := by
  obtain ⟨p, hp, hpr⟩ := h
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hpr
  exact ⟨σ, fun k => hp (σ k)⟩

/-- **The counts of a small finger.**  Near the complex structure there is one rigid triangle
through the top crossings from each generator to its image under a short shift, and back. -/
theorem hasFingerCounts_of_isTangencyAt [Fact ((1 : ℝ≥0∞) ≤ 4)] (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower (bandCurve G 0))
    (hG : IsBandFamily (range D.w ∪ Q) G)
    (W : IsTangencyAt G (fun _ u => a * Real.sin u) (fun i => D.lower i ∘ Circle.exp) i₀ u₀ q ρ) :
    HasFingerCounts D G a := by
  have ha : a ≠ 0 := fun h => by simpa [h] using W.birth
  have hKc : IsClosed (range D.w ∪ Q) := ((finite_range D.w).union hQ).isClosed
  obtain ⟨δ, hδ, ε, hε, hev⟩ := W.exists_fingerRegions hG D.isCurveFamily_lower
    (isCircleSystem_comp_exp D.lower_isSmoothEmbedding D.lower_disjoint fun i => disjoint_empty _)
  have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), |c * a| * 3 < 1 := by
    have h : Tendsto (fun c : ℝ => |c * a| * 3) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    exact nhdsWithin_le_nhds (h.eventually_lt_const one_pos)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev, hsmall, self_mem_nhdsWithin] with c hreg hca (hc0 : 0 < c) hX hxX hY hxY T hT
  have hne : ((-(c * a), 0) : ℝ × ℝ) ≠ (c * a, 0) := fun e =>
    mul_ne_zero hc0.ne' ha (by linarith [congrArg Prod.fst e])
  have habs := abs_nonneg (c * a)
  have hv : |c * a| + |(0 : ℝ)| < 1 := by rw [abs_zero]; linarith
  have hv' : |-(c * a)| + |(0 : ℝ)| < 1 := by rw [abs_neg, abs_zero]; linarith
  have htwo : |c * a - -(c * a)| = 2 * |c * a| := by
    rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_two]
  have hwit₁ : IsCircleWitness (range D.w) Q D.lower (bandCurve G (-(c * a), 0)) :=
    hwit.move hKc subset_rfl (hG.isSmoothCircleIsotopy_bandCurve (v := 0) (by simp) hv')
  have hwit₂ : IsCircleWitness (range D.w) Q D.lower (bandCurve G (c * a, 0)) :=
    hwit.move hKc subset_rfl (hG.isSmoothCircleIsotopy_bandCurve (v := 0) (by simp) hv)
  have key := fun k i p hp => hreg rfl rfl hT k i p hp
  constructor
  · intro hXY h3 hadm Δ
    refine Signs.exists_nhds_forall_ncard_waves hG hv' ?_ hne rfl rfl hwit₁ hadm Δ hε
      (R := IsTranslateBy D.lower T) ?_
    · simp only [htwo, abs_neg, sub_zero, abs_zero, add_zero]
      linarith
    · rintro ⟨x, hx⟩ y ⟨r, hr, rfl, hy⟩
      obtain ⟨τ, hτ⟩ := exists_perm_of_mk_mem_torus hx.2
      exact ⟨τ, r, T ∘ r, rfl, hy.symm, fun k => (key k (τ k) (r k) ⟨hr k, hτ k⟩).2.1⟩
  · intro hYX h3 hadm Δ
    refine Signs.exists_nhds_forall_ncard_waves hG hv ?_ hne.symm rfl rfl hwit₂ hadm Δ hε
      (R := fun x y => IsTranslateBy D.lower T y x) ?_
    · rw [abs_sub_comm]
      simp only [htwo, sub_zero, abs_zero, add_zero]
      linarith
    · rintro x ⟨y, hy⟩ ⟨r, hr, rfl, hx⟩
      obtain ⟨τ, hτ⟩ := exists_perm_of_mk_mem_torus hy.2
      exact ⟨τ, T ∘ r, r, hx.symm, rfl, fun k => (key k (τ k) (r k) ⟨hr k, hτ k⟩).2.2⟩

/-- **The triangle maps of a small finger** of a based diagram, from systems for
triangles on admissible triples and signed ends. -/
theorem hasHatFingerMaps_of_signedEnds [Fact ((1 : ℝ≥0∞) ≤ 4)]
    (hbase : ∀ {N : FarFloer.Based.MultiDiagram 3} (Δ : FarFloer.Based.MultiAnalyticData N),
      N.IsAdmissible → HasTamedTriangleBase Δ 0 1 2)
    (hends : HasHatSignedEnds) (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower (bandCurve G 0))
    (hG : IsBandFamily (range D.w ∪ Q) G)
    (W : IsTangencyAt G (fun _ u => a * Real.sin u) (fun i => D.lower i ∘ Circle.exp) i₀ u₀ q ρ) :
    HasHatFingerMaps D G a :=
  hasHatFingerMaps_of_counts hbase hends hQ hwit hG W
    (hasFingerCounts_of_isTangencyAt hQ hwit hG W)

end FurtherProofs.DInvariant.FarFloer.Based

end
