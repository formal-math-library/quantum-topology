import Canon.Lemmas.FloerApplications.Based.Isotopy.BandPairRealisation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Signs.Finger.Proofs.LensWindow
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Finger.Proofs.Bigon

/-!
# The bigons at the top of a band pair

In positive coordinates each lens of a band pair stands on the core and rises at the corner at
angle zero: the first in the bands, the second in the bands turned by half a turn about that
corner.  So from the generator of these corners to the one with the other corner in a single band
there are two bigons of index one, one in each lens of that band, and these are the only
non-negative domains of index one from the top that vanish at the basepoints.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Based.Isotopy.IsBandPair.neg`: the bands turned about their
  corners.
* `FurtherProofs.DInvariant.FarFloer.Based.Isotopy.IsBandPair.exists_bigon`: the bigon in a lens.
* `FurtherProofs.DInvariant.FarFloer.Based.Isotopy.IsBandPair.exists_eq_lens`: there are no
  others. -/

open Set Filter Topology Function HeegaardFloer Manifold3

open FurtherProofs.DInvariant.FloerAnalysis.Surgery (lensSet closedLensSet)

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Based.Isotopy

open _root_.FarFloer.Based _root_.FarFloer.Based.Isotopy

open FurtherProofs.DInvariant

open _root_.FloerAnalysis FloerAnalysis.Isotopy

variable {D : BasedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface}

namespace IsBandPair

variable (h : FarFloer.Based.Isotopy.IsBandPair D G)

include h

/-- The bands turned by half a turn about their corners are a band pair with the same top. -/
theorem neg : FarFloer.Based.Isotopy.IsBandPair D fun i p => G i (-p) := by
  have hlens : ∀ u, lensHeight (-u) = -lensHeight u := fun u => by
    simp [lensHeight, neg_div]
  refine ⟨⟨fun i => ?_, fun i j p q hp hq he => ?_, fun i p hp => ?_⟩, fun i => ?_, fun i => ?_,
    fun i => ?_⟩
  · refine ⟨?_, fun u y => ?_, fun p hp => ?_, fun p q hp hq he => ?_⟩
    · exact (h.bands.isBand i).contMDiff.comp contDiff_neg.contMDiff
    · show G i (-(u + 2 * π), -y) = G i (-u, -y)
      rw [← (h.bands.isBand i).periodic (-(u + 2 * π)) (-y)]
      congr 2
      ring
    · exact (FarFloer.Signs.isLocalDiffeomorphAt_band_comp (h.bands.isBand i) (e := 1)
        (Or.inl rfl) (iff_of_true (h.positive i) rfl) contDiff_neg (hasFDerivAt_id p).neg
        (by simpa using hp) (by simp)).1
    · obtain ⟨h2, k, hk⟩ := (h.bands.isBand i).injective (-p) (-q) (by simpa using hp)
        (by simpa using hq) he
      simp only [Prod.fst_neg, Prod.snd_neg, neg_inj] at h2 hk
      exact ⟨h2, -k, by push_cast; linarith⟩
  · exact h.bands.eq_of_apply_eq i j (-p) (-q) (by simpa using hp) (by simpa using hq) he
  · exact h.bands.notMem i (-p) (by simpa using hp)
  · refine ((h.bands.isBand i).isPositiveAt_comp (A := fun q : ℝ × ℝ => -q)
      differentiableAt_id.neg (by simp) ?_).2 (h.positive i)
    rw [(show HasFDerivAt (fun q : ℝ × ℝ => -q) (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) (0, 0) from
      (hasFDerivAt_id _).neg).fderiv]
    simp
  · rw [h.lower i, ← neg_surjective.range_comp fun u => G i (u, 0)]
    simp only [comp_def, Prod.neg_mk, neg_zero]
  · rw [h.upper i, ← neg_surjective.range_comp fun u => G i (u, lensHeight u)]
    simp only [comp_def, Prod.neg_mk, hlens]

/-- The lens of the turned band is the second lens. -/
theorem bandLens_neg (i : Fin D.d) :
    bandLens (fun p => G i (-p)) = bandLenses (G i) false := by
  have hper := (h.bands.isBand i).periodic_int
  rw [show bandLenses (G i) false = bandLens (flipBand (G i)) from if_neg (by simp)]
  have key : ∀ p ∈ lensModel, (π - p.1, p.2) ∈ lensModel ∧
      flipBand (G i) (π - p.1, p.2) = G i (-p) := fun p ⟨⟨h1, h2⟩, h3, h4⟩ => by
    refine ⟨⟨⟨by linarith, by linarith⟩, h3, ?_⟩, ?_⟩
    · show p.2 < lensHeight (π - p.1)
      rwa [lensHeight, Real.sin_pi_sub]
    · show G i (π - p.1 + π, -p.2) = G i (-p.1, -p.2)
      rw [← hper 1 (-p.1) (-p.2)]
      congr 2
      push_cast
      ring
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, key p hp⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hp', he⟩ := key p hp
    refine ⟨_, hp', ?_⟩
    show G i (-(π - p.1, p.2)) = flipBand (G i) p
    rw [← (key _ hp').2, sub_sub_cancel]

/-- The first lens of a band in positive coordinates. -/
theorem isLensWindow (i : Fin D.d) :
    Surgery.IsLensWindow D (G i) (-(π / 2)) (3 * π / 2) (1 / 2) 0 π lensHeight i i := by
  have hπ := Real.pi_pos
  have hdiff : ∀ p ∈ Ioo (-(π / 2)) (3 * π / 2) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (G i) p ∧
        0 < HS.bandArea (G i) (G i p) p := fun p hp => by
    have := FarFloer.Signs.isLocalDiffeomorphAt_band_comp (h.bands.isBand i) (e := 1)
      (Or.inl rfl) (iff_of_true (h.positive i) rfl) (φ := fun q => q) contDiff_id
      (p := p) (hasFDerivAt_id p) (by
        have := abs_lt.2 ⟨hp.2.1, hp.2.2⟩
        linarith) (by simp)
    exact this
  have hmem : ∀ p ∈ Ioo (-(π / 2)) (3 * π / 2) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2),
      |p.2| ≤ 1 / 2 := fun p hp => (abs_lt.2 hp.2).le
  refine ⟨fun p hp => (hdiff p hp).1, fun p hp q hq he => ?_, fun p hp => (hdiff p hp).2,
    by linarith, hπ, by linarith, Real.contDiff_sin.div_const 4, by simp [lensHeight],
    by simp [lensHeight], ?_, ?_, fun s hs => ?_, fun s _ => ?_,
    fun p hp => h.mem_lower_iff i (hmem p hp), fun p hp => h.mem_upper_iff i (hmem p hp),
    fun s _ => ?_, fun s _ => ?_⟩
  · obtain ⟨h2, k, hk⟩ := (h.bands.isBand i).injective p q ((hmem p hp).trans_lt (by norm_num))
      ((hmem q hq).trans_lt (by norm_num)) he
    obtain ⟨h1, h1'⟩ := hp.1
    obtain ⟨h3, h3'⟩ := hq.1
    have hk1 : (k : ℝ) < 1 := by nlinarith
    have hk2 : (-1 : ℝ) < k := by nlinarith
    obtain rfl : k = 0 := by
      have : k < 1 := by exact_mod_cast hk1
      have : -1 < k := by exact_mod_cast hk2
      omega
    exact Prod.ext (by simpa [sub_eq_zero, eq_comm] using hk) h2
  · have : HasDerivAt lensHeight (Real.cos 0 / 4) 0 := (Real.hasDerivAt_sin 0).div_const 4
    rw [this.deriv]
    norm_num
  · have : HasDerivAt lensHeight (Real.cos π / 4) π := (Real.hasDerivAt_sin π).div_const 4
    rw [this.deriv]
    norm_num
  · exact div_pos (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2) (by norm_num)
  · exact (le_abs_self _).trans_lt (abs_lensHeight_lt s)
  · rw [h.lower i]
    exact ⟨s, rfl⟩
  · rw [h.upper i]
    exact ⟨s, rfl⟩

variable {R : FarFloer.Based.Isotopy.PairRealisation D}
  (hR : ∀ c, (R.table.crossing c : D.Surface) = G c.1 (Isotopy.cornerAngle c.2, 0) ∧
    R.table.region c = bandLenses (G c.1) c.2)

include hR

/-- **The bigon in a lens**: from the top to the generator with the other corner in its band. -/
theorem exists_bigon (c : Fin D.d × Bool) :
    FarFloer.Based.Cells.HasNoFlatDomainsBelow D ((R.table.region c).indicator 1) ∧
      (∃ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (R.generator fun _ => true).1 (R.generator (update (fun _ => true) c.1 false)).1,
        IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ ((R.table.region c).indicator 1) ∧
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1) ∧
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 (R.generator fun _ => true).1
        (R.generator (update (fun _ => true) c.1 false)).1 ((R.table.region c).indicator 1) := by
  classical
  obtain ⟨i, s⟩ := c
  -- positive coordinates in which the lens rises at the top
  obtain ⟨G', h', h0, hπ',
      hreg⟩ : ∃ G' : Fin D.d → ℝ × ℝ → D.Surface, FarFloer.Based.Isotopy.IsBandPair D G' ∧
      G' i (0, 0) = G i (0, 0) ∧ G' i (π, 0) = G i (π, 0) ∧
      G' i '' lensSet 0 π lensHeight = R.table.region (i, s) := by
    rw [(hR (i, s)).2]
    cases s
    · refine ⟨_, h.neg, by simp, ?_, (h.bandLens_neg i)⟩
      simp only [Prod.neg_mk, neg_zero]
      rw [← (h.bands.isBand i).periodic (-π) 0]
      congr 2
      ring
    · exact ⟨G, h, rfl, rfl, (if_pos rfl).symm⟩
  have W := h'.isLensWindow i
  rw [← hreg]
  have hpts : ∀ x : Fin D.d → Bool, SymmetricProductSpace.points (R.generator x).1 =
      (Finset.univ : Finset (Fin D.d)).val.map (R.tuple x) := fun x => by
    show SymmetricProductSpace.points (SymmetricProductSpace.mk (R.tuple x)) = _
    rw [SymmetricProductSpace.points_mk, ← Fin.univ_val_map]
  have hcons : ∀ x : Fin D.d → Bool, (∀ k ≠ i, x k = true) →
      SymmetricProductSpace.points (R.generator x).1 = R.tuple x i ::ₘ
        ((Finset.univ : Finset (Fin D.d)).val.erase i).map (R.tuple fun _ => true) := fun x hx => by
    rw [hpts x, ← Multiset.cons_erase (Finset.mem_univ_val i), Multiset.map_cons,
      Multiset.erase_cons_head]
    refine congrArg _ (Multiset.map_congr rfl fun k hk => ?_)
    have hki : k ≠ i := ((Finset.univ : Finset (Fin D.d)).nodup.mem_erase_iff.1 hk).1
    simp only [FarFloer.Based.Isotopy.PairRealisation.tuple, hx k hki]
  have hx := hcons (fun _ => true) fun _ _ => rfl
  have hy := hcons (update (fun _ => true) i false) fun k hk => update_of_ne hk _ _
  rw [show R.tuple (fun _ => true) i = G' i (0, 0) from
    ((hR (i, true)).1.trans (by simp [Isotopy.cornerAngle])).trans h0.symm] at hx
  rw [show R.tuple (update (fun _ => true) i false) i = G' i (π, 0) by
    rw [hπ']
    simp only [FarFloer.Based.Isotopy.PairRealisation.tuple, update_self]
    exact (hR (i, false)).1.trans (by simp [Isotopy.cornerAngle])] at hy
  exact ⟨W.hasNoFlatDomainsBelow, W.exists_class hx hy⟩

omit h hR in
/-- A function supported in one listed region is the spread of one value. -/
theorem indicator_eq_spread (c : Fin D.d × Bool) :
    EqOn ((R.table.region c).indicator 1) (R.table.spread (Pi.single c (1 : ℤ)))
      (offCurves (range ∘ D.lower) (range ∘ D.upper)) := fun p _ => by
  classical
  by_cases hp : ∃ n, p ∈ R.table.region n
  · obtain ⟨n, hn⟩ := hp
    rw [R.table.spread_apply _ hn]
    by_cases hnc : n = c
    · subst hnc
      rw [indicator_of_mem hn, Pi.single_eq_same, Pi.one_apply]
    · rw [indicator_of_notMem fun hc => hnc (R.table.region_eq hn hc),
        Pi.single_eq_of_ne hnc]
  · rw [indicator_of_notMem fun hc => hp ⟨c, hc⟩, RegionTable.spread, dif_neg hp]

omit h hR in
/-- **No other domains**: a non-negative domain of index one from the top that vanishes at the
basepoints is a lens, and ends at the other corner in its band. -/
theorem exists_eq_lens {y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (R.generator fun _ => true).1 y.1} {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hw : ∀ m, f (D.w m) = 0)
    (hnn : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) :
    ∃ c : Fin D.d × Bool, y = R.generator (update (fun _ => true) c.1 false) ∧
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ ((R.table.region c).indicator 1) := by
  classical
  obtain ⟨b, rfl⟩ := R.bijective_generator.surjective y
  have hconst : ∀ z ∉ curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper),
      ∀ q ∈ connectedComponentIn
        (curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper))ᶜ z, f q = f z :=
    fun z hz q hq => hf.eq_of_mem_connectedComponentIn (fun k => (D.isClosed_circles k).1)
      (fun k => (D.isClosed_circles k).2) hz hq
  have heq := R.table.eqOn_spread hconst (forall_mem_range.2 hw)
  set u := fun n => regionValue f (R.table.region n)
  have hu0 : ∀ n, 0 ≤ u n := fun n => by
    obtain ⟨p, hp⟩ := R.table.region_nonempty n
    have hpo := RegionTable.mem_offCurves (R.table.region_mem n) hp
    have := (heq hpo).trans (R.table.spread_apply u hp)
    exact this ▸ hnn p hpo
  have hfu : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (R.table.spread u) := fun p hp n => by
    rw [← heq hp]; exact hf p hp n
  have hpair := (R.hasCorners_spread_iff u _ b).1
    (hfu.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper D.crosses)
  have hsum : (1 : ℤ) = ∑ i, pairValue u i := R.index_eq hfu hμ
  have hnn' : ∀ i, 0 ≤ pairValue u i := fun i => add_nonneg (hu0 _) (hu0 _)
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, pairValue u i ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [← hsum]; exact one_ne_zero)
  have hsplit := Finset.add_sum_erase Finset.univ (pairValue u) (Finset.mem_univ i)
  have hrest : 0 ≤ ∑ k ∈ Finset.univ.erase i, pairValue u k := Finset.sum_nonneg fun k _ => hnn' k
  have hi1 : pairValue u i = 1 := by
    have := hnn' i
    omega
  have hoth : ∀ k ≠ i, pairValue u k = 0 := fun k hk =>
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn' k).1 (by omega) k
      (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
  have hb : b = update (fun _ => true) i false := by
    funext k
    have := hpair k
    by_cases hk : k = i
    · subst hk
      rw [update_self]
      cases hbk : b k <;> simp [choiceDiff, hbk, hi1] at this ⊢
    · rw [update_of_ne hk]
      cases hbk : b k <;> simp [choiceDiff, hbk, hoth k hk] at this ⊢
  obtain ⟨s, hs, hs'⟩ : ∃ s, u (i, s) = 1 ∧ u (i, !s) = 0 := by
    have h1 := hu0 (i, true)
    have h2 := hu0 (i, false)
    simp only [pairValue] at hi1
    by_cases ht : u (i, true) = 1
    · exact ⟨true, ht, by simp only [Bool.not_true]; omega⟩
    · exact ⟨false, by omega, by simp only [Bool.not_false]; omega⟩
  have hu : u = Pi.single (i, s) 1 := by
    funext ⟨k, t⟩
    by_cases hkt : (k, t) = (i, s)
    · rw [hkt, Pi.single_eq_same, hs]
    rw [Pi.single_eq_of_ne hkt]
    by_cases hk : k = i
    · subst hk
      obtain rfl : t = !s := by
        cases t <;> cases s <;> simp at hkt ⊢
      exact hs'
    · have := hoth k hk
      have := hu0 (k, true)
      have := hu0 (k, false)
      simp only [pairValue] at *
      cases t <;> omega
  refine ⟨(i, s), congrArg R.generator hb, fun p hp n => ?_⟩
  rw [indicator_eq_spread (R := R) (i, s) hp, ← hu]
  exact hfu p hp n

end IsBandPair

end FurtherProofs.DInvariant.FarFloer.Based.Isotopy

end
