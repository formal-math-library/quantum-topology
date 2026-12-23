/-
Away from boundedly many heights a twisted curve of a birth is nearly constant.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.CurveMap
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.Equicontinuity

/-!
# Quiet heights of twisted curves

The square integral of the density of a twisted curve of a birth with bounded multiplicities is
bounded, so it can exceed a given amount in boundedly many disjoint windows of height two only.
With the heights at which the twist changes, boundedly many too, they are the only ones at which the
moving map has a large image over discs of a fixed radius.  The moving tuples are nearly constant at
the others.

## Main results

* `BorderedFloer.Isotopy.exists_moving_small_of_static`: small energy where the twist is static.
* `BorderedFloer.Isotopy.TwistedDiagram.IsBirth.exists_quiet_heights`: the boundedly many heights.
* `BorderedFloer.Isotopy.TwistedDiagram.IsBirth.exists_quiet_matched`: the same for the moving
  tuples.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal Real
open Set Filter MeasureTheory HeegaardFloer FloerAnalysis Metric

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {G : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {e : H.Surface → G}
  {J : H.StructureFamily}

/-- **Small energy, small image where the twist is static.**  For every `ε` there is `η` such that
for `l ≥ 1` and a twisted curve with a density the following holds.  If the density has square
integral at most `(l - 1) η² / 8π` at the heights within one of that of `z`, which are beyond the
moving part of the twist, then every preconnected part of the interior over the disc about `z` of
radius `e^{-2l} / 4` has an image of diameter at most `ε` under the moving map. -/
theorem exists_moving_small_of_static {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (he : Continuous e) (hinj : Function.Injective e) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ l : ℝ, 1 ≤ l → ∀ (x y : H.Generator)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (X : Type)
      (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X) (Pm Pp E : Set X)
      (u : X → H.Surface) (v : X → ℂ), IsSimpleCurve H J x y ρs Pm Pp E u v →
      ∀ (B : Set ℂ) (ρ : ℂ → ℝ≥0∞), IsDensity H e Pm Pp u v B ρ →
      ∀ z : ℂ, |H.twist.height| + 1 ≤ |z.im| →
      ∫⁻ w in {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1} ∩ {w | |w.im - z.im| < 1}, ρ w ^ 2 ≤
          ENNReal.ofReal ((l - 1) * η ^ 2 / (8 * π)) →
      ∀ P : Set X, IsPreconnected P → P ⊆ (𝓡∂ 2).interior X →
        MapsTo v P (ball z (Real.exp (-l) * (Real.exp (-l) / 4))) → ∀ p ∈ P, ∀ q ∈ P,
          dist (e (H.moving Pm Pp u v p)) (e (H.moving Pm Pp u v q)) ≤ ε := by
  obtain ⟨η, hη, hsmall⟩ := exists_moving_small hJ he hinj hε
  refine ⟨η, hη, fun l hl x y ρs X _ _ Pm Pp E u v h B ρ hρ z hz hE P hP hPi hPv p hp q hq => ?_⟩
  have := h.source.1
  have := h.source.2
  set c := Real.exp (-l)
  have hc : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hcc : c * (c / 4) < c / 4 := mul_lt_of_lt_one_left (by positivity) hc1
  have hwin : ∀ (a : ℂ) (R : ℝ), a.im = z.im → R ≤ 1 →
      ∫⁻ w in {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1} ∩ ball a R, ρ w ^ 2 ≤
        ENNReal.ofReal ((l - 1) * η ^ 2 / (8 * π)) := fun a R ha hR =>
    (lintegral_mono_set (inter_subset_inter_right _ fun w hw => show |w.im - z.im| < 1 by
      have h1 := Complex.abs_im_le_norm (w - a)
      rw [Complex.sub_im, ha] at h1
      exact h1.trans_lt ((mem_ball_iff_norm.1 hw).trans_le hR))).trans hE
  have hv : ∀ r ∈ P, dist (v r) z < c / 4 ∧ (v r).re ∈ Ioo (0 : ℝ) 1 := fun r hr =>
    ⟨(mem_ball.1 (hPv hr)).trans hcc, h.isStripMap.re_mem_Ioo fun hb =>
      (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hPi hr, hb⟩⟩
  have hzre := abs_lt.1 ((Complex.sub_re (v p) z ▸ Complex.abs_re_le_norm (v p - z)).trans_lt
    (dist_eq_norm (v p) z ▸ (hv p hp).1))
  have hdist : ∀ a : ℝ, dist z (a + z.im * Complex.I) = |z.re - a| := fun a => by
    rw [dist_eq_norm, show z - (a + z.im * Complex.I) = ((z.re - a : ℝ) : ℂ) by
      apply Complex.ext <;> simp, Complex.norm_real, Real.norm_eq_abs]
  -- the two edges
  have hedge : ∀ a : ℝ, a = 0 ∨ a = 1 → |z.re - a| ≤ c / 4 →
      dist (e (H.moving Pm Pp u v p)) (e (H.moving Pm Pp u v q)) ≤ ε := fun a ha hza => by
    refine hsmall l hl x y ρs X _ _ Pm Pp E u v h B ρ hρ (a + z.im * Complex.I) (1 / 2)
      (by norm_num) ?_ (hwin _ _ (by simp) (by norm_num)) P hP hPi (fun r hr => mem_ball.2
        ((dist_triangle _ z _).trans_lt (hdist a ▸ by linarith [(hv r hr).1]))) p hp q hq
    rcases ha with rfl | rfl
    · refine .inl ⟨by simp, by norm_num, fun t ht => H.twist.apply_eq_of_re_eq (by simp) ?_⟩
      have h0 := le_abs_self H.twist.height
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at ht ⊢
      obtain ⟨h1, h2⟩ := abs_lt.1 ht
      rcases le_abs.1 hz with h3 | h3
      · exact .inl ⟨by linarith, by linarith⟩
      · exact .inr ⟨by linarith, by linarith⟩
    · exact .inr (.inl ⟨by simp, le_rfl⟩)
  rcases le_or_gt z.re (c / 4) with h0 | h0
  · exact hedge 0 (.inl rfl) (by rw [sub_zero]; exact abs_le.2 ⟨by linarith [(hv p hp).2.1], h0⟩)
  rcases le_or_gt (1 - z.re) (c / 4) with h1 | h1
  · exact hedge 1 (.inr rfl) (abs_le.2 ⟨by linarith, by linarith [(hv p hp).2.2]⟩)
  · exact hsmall l hl x y ρs X _ _ Pm Pp E u v h B ρ hρ z (c / 4) (by positivity)
      (.inr (.inr ⟨h0.le, by linarith⟩)) (hwin _ _ rfl (by linarith)) P hP hPi hPv p hp q hq

/-- Off the neighbourhoods of radius two of boundedly many heights a density on the strip has little
energy within distance one. -/
private theorem exists_finset_energy {ρ : ℂ → ℝ≥0∞} {C : ℝ≥0} {a : ℝ} (ha : 0 < a)
    (hρ : ∫⁻ z in {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1}, ρ z ^ 2 ≤ C) :
    ∃ T : Finset ℝ, T.card ≤ ⌈C / a⌉₊ ∧ ∀ t : ℝ, (∀ s ∈ T, 2 ≤ |t - s|) →
      ∫⁻ w in {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1} ∩ {w | |w.im - t| < 1}, ρ w ^ 2 ≤
        ENNReal.ofReal a := by
  classical
  set W : ℝ → Set ℂ := fun t => {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1} ∩ {w | |w.im - t| < 1}
  have hWm : ∀ t, MeasurableSet (W t) := fun t =>
    ((isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_lt (by fun_prop) continuous_const)).measurableSet
  -- separated heights with much energy
  let Bad : Finset ℝ → Prop := fun T => (∀ t ∈ T, ENNReal.ofReal a < ∫⁻ w in W t, ρ w ^ 2) ∧
    (T : Set ℝ).Pairwise fun a b => 2 ≤ |a - b|
  have hbound : ∀ T, Bad T → T.card ≤ ⌈C / a⌉₊ := fun T ⟨hT, hsep⟩ => by
    have hdisj : (T : Set ℝ).PairwiseDisjoint W := fun a ha b hb hne => disjoint_left.2
      fun w hwa hwb => by
        have h1 : |w.im - a| < 1 := hwa.2
        have h2 : |w.im - b| < 1 := hwb.2
        have := hsep ha hb hne
        linarith [abs_sub_le a w.im b, abs_sub_comm a w.im]
    have hsum : ENNReal.ofReal (T.card * a) ≤ ENNReal.ofReal C := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
        ← Finset.sum_const, ENNReal.ofReal_coe_nnreal]
      refine (Finset.sum_le_sum fun t ht => (hT t ht).le).trans ?_
      rw [← lintegral_biUnion_finset hdisj fun t _ => hWm t]
      exact (lintegral_mono_set (iUnion₂_subset fun t _ => inter_subset_left)).trans hρ
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hsum
    exact_mod_cast ((le_div_iff₀ ha).2 h2).trans (Nat.le_ceil _)
  set P : ℕ → Prop := fun m => ∃ T, Bad T ∧ T.card = m
  obtain ⟨T, hT, hcard⟩ : P (Nat.findGreatest P ⌈C / a⌉₊) :=
    Nat.findGreatest_spec (P := P) (Nat.zero_le _) ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  refine ⟨T, hbound T hT, fun t ht => ?_⟩
  by_contra! hbad
  have htT : t ∉ T := fun h' => by
    have := ht _ h'
    rw [sub_self, abs_zero] at this
    linarith
  have hT' : Bad (insert t T) := by
    refine ⟨fun s hs => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hs with rfl | hs
      · exact hbad
      · exact hT.1 s hs
    · rw [Finset.coe_insert]
      exact hT.2.insert fun b hb _ => ⟨ht b hb, by rw [abs_sub_comm]; exact ht b hb⟩
  have h1 := Nat.le_findGreatest (P := P) (hbound _ hT') ⟨_, hT', rfl⟩
  rw [Finset.card_insert_of_notMem htT, ← hcard] at h1
  omega

/-- A number at distance at least two from finitely many is large. -/
private theorem exists_finset_le_abs (h : ℝ) :
    ∃ T : Finset ℝ, ∀ t : ℝ, (∀ s ∈ T, 2 ≤ |t - s|) → h ≤ |t| := by
  classical
  refine ⟨(Finset.Icc (-⌈|h|⌉) ⌈|h|⌉).image fun i : ℤ => (i : ℝ), fun t ht => ?_⟩
  by_contra! hlt
  have h1 := abs_lt.1 (hlt.trans_le ((le_abs_self h).trans (Int.le_ceil |h|)))
  have h2 := ht ⌊t⌋ (Finset.mem_image.2 ⟨_, Finset.mem_Icc.2
    ⟨Int.le_floor.2 (by push_cast; exact h1.1.le), Int.floor_le_iff.2 (by linarith)⟩, rfl⟩)
  rw [abs_of_nonneg (by linarith [Int.floor_le t])] at h2
  linarith [Int.lt_floor_add_one t]

/-- **Quiet heights.**  There is a radius and for every `ε` a number such that every twisted curve
of a birth with multiplicities at most `M` has at most that many heights off whose neighbourhoods of
radius two the twist is static and the moving map takes every part over a disc of that radius to a
set of diameter at most `ε`. -/
theorem TwistedDiagram.IsBirth.exists_quiet_heights (hH : H.IsBirth)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : H.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g) {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, G) 1 e) (hinj : Function.Injective e) (M : ℕ) :
    ∃ δ > 0, ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ (x y : H.Generator)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
      (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X)
      (Pm Pp E : Set X) (u : X → H.Surface) (v : X → ℂ) (n : H.Surface → ℤ),
      IsSimpleCurve H J x y ρs Pm Pp E u v → H.IsDomain Pm Pp u v n →
      (∀ a ∉ H.alphaSet ∪ H.betaSet, n a ≤ M) →
      ∃ T : Finset ℝ, T.card ≤ K ∧ ∀ z : ℂ, (∀ t ∈ T, 2 ≤ |z.im - t|) →
        |H.twist.height| + 1 ≤ |z.im| ∧ ∀ P : Set X, IsPreconnected P → P ⊆ (𝓡∂ 2).interior X →
          MapsTo v P (ball z δ) → ∀ p ∈ P, ∀ q ∈ P,
            dist (e (H.moving Pm Pp u v p)) (e (H.moving Pm Pp u v q)) ≤ ε := by
  classical
  obtain ⟨C, hC⟩ := hH.exists_density hg hJ he M
  obtain ⟨T₀, hT₀⟩ := exists_finset_le_abs (|H.twist.height| + 1)
  refine ⟨Real.exp (-2) * (Real.exp (-2) / 4), by positivity, fun ε hε => ?_⟩
  obtain ⟨η, hη, hsmall⟩ := exists_moving_small_of_static hJ he.continuous hinj hε
  set a := (2 - 1) * η ^ 2 / (8 * π)
  have ha : 0 < a := by positivity
  refine ⟨⌈C / a⌉₊ + T₀.card, fun x y ρs X _ _ Pm Pp E u v n h hn hM => ?_⟩
  obtain ⟨B, ρ, hρ, hρE⟩ := hC x y ρs X _ _ Pm Pp E u v n h hn hM
  obtain ⟨T, hTK, hT⟩ := exists_finset_energy ha hρE
  refine ⟨T ∪ T₀, (Finset.card_union_le _ _).trans (Nat.add_le_add_right hTK _), fun z hz => ?_⟩
  have hz0 := hT₀ z.im fun t ht => hz t (Finset.mem_union_right _ ht)
  exact ⟨hz0, hsmall 2 one_le_two x y ρs X _ _ Pm Pp E u v h B ρ hρ z hz0
    (hT z.im fun t ht => hz t (Finset.mem_union_left _ ht))⟩

/-- **Quiet heights of tautological maps.**  Off the neighbourhoods of radius two of boundedly
many heights the twist is static and the moving tuples of a tautological map at points less than a
fixed radius apart are matched up to `ε`. -/
theorem TwistedDiagram.IsBirth.exists_quiet_matched (hH : H.IsBirth)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : H.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g) {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, G) 1 e) (hinj : Function.Injective e) (M : ℕ) :
    ∃ δ > 0, ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ (x y : H.Generator)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
      (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)),
      IsCurveMap H J x y ρs M w → ∃ T : Finset ℝ, T.card ≤ K ∧ ∀ p ∈ Strips.closedStrip,
        (∀ t ∈ T, 2 ≤ |p.2 - t|) → |H.twist.height| + 1 ≤ |p.2| ∧
          ∀ p' ∈ Strips.closedStrip, dist p p' < δ → Strips.IsMatched e ε
            (SymmetricProductSpace.map (H.twist (p.1 + p.2 * Complex.I)) (stripForm w p))
            (SymmetricProductSpace.map (H.twist (p'.1 + p'.2 * Complex.I)) (stripForm w p')) := by
  obtain ⟨δ, hδ, hall⟩ := hH.exists_quiet_heights hg hJ he hinj M
  refine ⟨δ / 4, by positivity, fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := hall ε hε
  refine ⟨K, fun x y ρs w hw => ?_⟩
  obtain ⟨X, _, _, Pm, Pp, E, u, v, n, h, hn, hM, hT⟩ := hw
  have hs := isSimpleCurve_of_isCurve h
  obtain ⟨T, hTK, hquiet⟩ := hK x y ρs X _ _ Pm Pp E u v n hs hn hM
  refine ⟨T, hTK, fun p hp hpT => ?_⟩
  obtain ⟨h1, h2⟩ := hquiet (p.1 + p.2 * Complex.I) fun t ht => by simpa using hpT t ht
  refine ⟨by simpa using h1, fun p' hp' hpp => isMatched_map_of_image_small h hT he.continuous
    H.twist.contMDiff_toFun.continuous hδ hp (fun P hP hPi hPv q hq r hr => ?_) hp' hpp⟩
  have h3 := h2 P hP hPi hPv q hq r hr
  rwa [TwistedDiagram.moving_of_notMem fun h' => hs.notMem_of_mem_interior (hPi hq) (.inl h'),
    TwistedDiagram.moving_of_notMem fun h' => hs.notMem_of_mem_interior (hPi hr) (.inl h')] at h3

end BorderedFloer.Isotopy
