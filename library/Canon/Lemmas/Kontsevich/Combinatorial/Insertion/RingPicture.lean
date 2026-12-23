/-
A small ring round a descending point of a closed tangle, as a tangle and as a meridian.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.RingLevels
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.RingTube
import Canon.Lemmas.Kontsevich.Combinatorial.LinkBox
import Canon.Lemmas.Knot.Cobordism.Shift

/-!
# A ring put round a descending point

Inside any band of heights round a regular level through a descending point of a component of a
closed tangle there is a ring round the strand such that the link with the ring is the link with
a meridian of that component added.

## Main results

* `Kontsevich.Insertion.exists_ringPicture`.
-/

open Set TangleB Filter
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Kontsevich.Insertion

variable {k : ℕ}

/-- The coordinates of the point with given coordinates are these. -/
theorem toBoxSpace_ofBoxSpace (q : ℝ × ℝ × ℝ) : toBoxSpace (ofBoxSpace q) = q := by simp

/-- The point with the coordinates of a point is the point. -/
theorem ofBoxSpace_toBoxSpace (p : EuclideanSpace ℝ (Fin 3)) : ofBoxSpace (toBoxSpace p) = p :=
  toBoxSpace_injective (toBoxSpace_ofBoxSpace _)

/-- The places of the points of a regular level persist on the levels near it. -/
theorem eventually_places {T : TangleB 0 k} {z : ℝ} {l : List Bool}
    (hl : T.IsLevelWord 0 T.width z l) :
    ∀ᶠ z' in 𝓝 z, ∀ d : Fin k, ∀ n : ℕ,
      (∃ p ∈ range (T.circle d), p.2.2 = z ∧
        {q ∈ T.carrier | q.2.2 = z ∧ q.1 < p.1}.ncard = n) →
      ∃ p ∈ range (T.circle d), p.2.2 = z' ∧
        {q ∈ T.carrier | q.2.2 = z' ∧ q.1 < p.1}.ncard = n := by
  have key : ∀ dn : Fin k × Fin l.length, ∀ᶠ z' in 𝓝 z,
      (∃ p ∈ range (T.circle dn.1), p.2.2 = z ∧
        {q ∈ T.carrier | q.2.2 = z ∧ q.1 < p.1}.ncard = dn.2) →
      ∃ p ∈ range (T.circle dn.1), p.2.2 = z' ∧
        {q ∈ T.carrier | q.2.2 = z' ∧ q.1 < p.1}.ncard = dn.2 := fun dn => by
    by_cases hp : ∃ p ∈ range (T.circle dn.1), p.2.2 = z ∧
        {q ∈ T.carrier | q.2.2 = z ∧ q.1 < p.1}.ncard = dn.2
    · exact (eventually_exists_place hl hp).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hp
  filter_upwards [eventually_all.2 key] with z' hz' d n hp
  have hn : n < l.length := by
    obtain ⟨p, ⟨t, rfl⟩, rfl, hcard⟩ := hp
    have hj : (T.circle d t, deriv (T.circle d) t) ∈ T.jets := Or.inr ⟨d, t, rfl⟩
    obtain ⟨h0, h1⟩ := T.fst_mem_Ioo_of_mem_jets hj
    obtain ⟨L, R, he, hL, -⟩ := hl.eventually_place h0 h1
    rw [ncard_left_eq T, hL.ncard_levelJets] at hcard
    rw [he, List.length_append, List.length_cons]
    omega
  exact hz' (d, ⟨n, hn⟩) hp

/-- **A ring round a descending point.** In any band of heights round a regular level through a
descending point of the component `i` there is a ring round the strand; the points of the level
keep their places in the band, and the link with the ring is, up to isotopy, the link with a
meridian of `i` added. -/
theorem exists_ringPicture (T : TangleB 0 k) {i : Fin k} {τ₀ lo hi : ℝ} {L R : List Bool}
    (hl : T.IsLevelWord 0 T.width (T.circle i τ₀).2.2 (L ++ true :: R))
    (hL : {q ∈ T.carrier | q.2.2 = (T.circle i τ₀).2.2 ∧ q.1 < (T.circle i τ₀).1}.ncard =
      L.length) (hlo : lo < (T.circle i τ₀).2.2) (hhi : (T.circle i τ₀).2.2 < hi) :
    ∃ (T' : TangleB 0 (k + 1)) (a b c ρ u v : ℝ),
      IsRingPicture T T' i τ₀ a b c ρ u v L R ∧
      lo < (T.circle i (τ₀ + ρ)).2.2 ∧ (T.circle i (τ₀ - ρ)).2.2 < hi ∧
      (∀ s, |s| ≤ ρ → ∀ d n,
        (∃ p ∈ range (T.circle d), p.2.2 = (T.circle i τ₀).2.2 ∧
          {q ∈ T.carrier | q.2.2 = (T.circle i τ₀).2.2 ∧ q.1 < p.1}.ncard = n) →
        ∃ p ∈ range (T.circle d), p.2.2 = (T.circle i (τ₀ + s)).2.2 ∧
          {q ∈ T.carrier | q.2.2 = (T.circle i (τ₀ + s)).2.2 ∧ q.1 < p.1}.ncard = n) ∧
      ∃ M Lp, (circleLink3 T).IsotopicB M ∧ Knot.Link.HasMeridian M i Lp ∧
        Lp.IsotopicB (circleLink3 T') := by
  obtain ⟨u, v, hu0, hu, hv, hv1, hband⟩ := exists_strandBand hl hL
  set g : ℝ → ℝ × ℝ × ℝ := fun s => T.circle i (τ₀ + s) with hg
  have hgc : Continuous g :=
    (T.circle_contDiff i).continuous.comp (continuous_const.add continuous_id)
  have hg0 : g 0 = T.circle i τ₀ := by simp [hg]
  obtain ⟨-, -, hy1, hy2, -, -⟩ := T.circle_mem_openBox i τ₀
  obtain ⟨η, hη, hηu, hηv, hη1, hη2⟩ : ∃ η > 0, u + 2 * η < (T.circle i τ₀).1 ∧
      (T.circle i τ₀).1 + 2 * η < v ∧ -1 + 2 * η < (T.circle i τ₀).2.1 ∧
      (T.circle i τ₀).2.1 + 2 * η < 1 := by
    refine ⟨min (min ((T.circle i τ₀).1 - u) (v - (T.circle i τ₀).1))
      (min ((T.circle i τ₀).2.1 + 1) (1 - (T.circle i τ₀).2.1)) / 3, ?_, ?_, ?_, ?_, ?_⟩
    · exact div_pos (lt_min (lt_min (by linarith) (by linarith))
        (lt_min (by linarith) (by linarith))) three_pos
    all_goals
      have h1 := min_le_left (min ((T.circle i τ₀).1 - u) (v - (T.circle i τ₀).1))
        (min ((T.circle i τ₀).2.1 + 1) (1 - (T.circle i τ₀).2.1))
      have h2 := min_le_right (min ((T.circle i τ₀).1 - u) (v - (T.circle i τ₀).1))
        (min ((T.circle i τ₀).2.1 + 1) (1 - (T.circle i τ₀).2.1))
      simp only [le_min_iff] at h1 h2
      obtain ⟨h1, h1'⟩ := h1
      obtain ⟨h2, h2'⟩ := h2
      linarith
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), u + η < (g s).1 ∧ (g s).1 < v - η ∧ -1 + η < (g s).2.1 ∧
      (g s).2.1 < 1 - η ∧ lo < (g s).2.2 ∧ (g s).2.2 < hi ∧
      ∀ d n, (∃ p ∈ range (T.circle d), p.2.2 = (T.circle i τ₀).2.2 ∧
          {q ∈ T.carrier | q.2.2 = (T.circle i τ₀).2.2 ∧ q.1 < p.1}.ncard = n) →
        ∃ p ∈ range (T.circle d), p.2.2 = (g s).2.2 ∧
          {q ∈ T.carrier | q.2.2 = (g s).2.2 ∧ q.1 < p.1}.ncard = n := by
    have ht : Tendsto g (𝓝 0) (𝓝 (T.circle i τ₀)) := hg0 ▸ hgc.tendsto 0
    have hx := (continuous_fst.tendsto _).comp ht
    have hy := ((continuous_fst.comp continuous_snd).tendsto _).comp ht
    have hz := ((continuous_snd.comp continuous_snd).tendsto _).comp ht
    filter_upwards [hx.eventually (eventually_gt_nhds
        (show u + η < (T.circle i τ₀).1 from by linarith)),
      hx.eventually (eventually_lt_nhds (show (T.circle i τ₀).1 < v - η from by linarith)),
      hy.eventually (eventually_gt_nhds (show -1 + η < (T.circle i τ₀).2.1 from by linarith)),
      hy.eventually (eventually_lt_nhds (show (T.circle i τ₀).2.1 < 1 - η from by linarith)),
      hz.eventually (eventually_gt_nhds hlo), hz.eventually (eventually_lt_nhds hhi),
      hz.eventually (eventually_places hl)] with s e1 e2 e3 e4 e5 e6 e7
    exact ⟨e1, e2, e3, e4, e5, e6, e7⟩
  obtain ⟨δ, hδ, hsδ⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨ρ, hρb, hρ⟩ := (hband.and (Ioo_mem_nhdsGT hδ)).exists
  have hin : ∀ s, |s| ≤ ρ → dist s (0 : ℝ) < δ := fun s hs => by
    rw [Real.dist_eq, sub_zero]; exact hs.trans_lt hρ.2
  set M : Link3 k := (circleLink3 T).shift fun _ => 2 * π * τ₀ with hM
  have hMc : ∀ d t, M d t = ofBoxSpace (T.circle d (τ₀ + t / (2 * π))) := fun d t => by
    rw [hM, Knot.Link.shift_apply, circleLink3_apply]
    congr 2
    field_simp
    ring
  have hdown : deriv (M i) 0 2 < 0 := by
    have hd : HasDerivAt (fun t => ofBoxSpace (T.circle i (τ₀ + t / (2 * π))))
        (ofBoxSpace ((1 / (2 * π)) • deriv (T.circle i) τ₀)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => τ₀ + t / (2 * π)) (1 / (2 * π)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).div_const (2 * π)).const_add τ₀
      have h2 : HasDerivAt (T.circle i) (deriv (T.circle i) τ₀) (τ₀ + 0 / (2 * π)) := by
        simpa using ((T.circle_contDiff i).differentiable (by simp) τ₀).hasDerivAt
      exact ofBoxSpace.hasFDerivAt.comp_hasDerivAt 0 (h2.scomp 0 h1)
    rw [show (M i : ℝ → EuclideanSpace ℝ (Fin 3)) = _ from funext (hMc i), hd.deriv]
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul, ofBoxSpace_apply]
    refine mul_neg_of_pos_of_neg (by positivity) ?_
    have := (hρb.1 0 (by simpa using hρ.1.le)).1
    simpa using this
  obtain ⟨a, ha0, ha, Lp, hLp, hlast⟩ := exists_hasMeridian_ringPoint M i hdown
    (δ := min (min (η / 2) (1 / 2)) ρ) (lt_min (lt_min (half_pos hη) (by norm_num)) hρ.1)
  simp only [le_min_iff] at ha
  obtain ⟨⟨haη, ha2⟩, haρ⟩ := ha
  have hb : 0 < a / (2 * π) := by positivity
  have hbρ : a / (2 * π) < ρ := by
    refine lt_of_lt_of_le (div_lt_self ha0 ?_) haρ
    linarith [Real.two_le_pi]
  have key : ∀ θ, ringPoint (M i) a θ =
      ofBoxSpace (ringCurve g a (a / (2 * π)) (a ^ 2) (θ / (2 * π))) := fun θ => by
    rw [ringPoint, hMc, ringCurve, map_add, show 2 * π * (θ / (2 * π)) = θ by field_simp,
      show -(a * Real.sin θ) / (2 * π) = -(a / (2 * π) * Real.sin θ) by ring]
    congr 1
    rw [ofBoxSpace_apply]
    ext m
    fin_cases m <;> simp
    ring
  set G : Link3 (k + 1) := Lp.shift (Fin.snoc (fun _ => -(2 * π * τ₀)) 0) with hG
  have hGc : ∀ d t, G (Fin.castSucc d) t = ofBoxSpace (T.circle d (t / (2 * π))) := fun d t => by
    rw [hG, Knot.Link.shift_apply, Fin.snoc_castSucc, hLp.1, hMc]
    congr 2
    field_simp
    ring
  have hGl : ∀ t, G (Fin.last k) t =
      ofBoxSpace (ringCurve g a (a / (2 * π)) (a ^ 2) (t / (2 * π))) := fun t => by
    rw [hG, Knot.Link.shift_apply, Fin.snoc_last, add_zero, hlast, key]
  let L2 : Knot.Link 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) (k + 1) :=
    G.map toBoxSpace toBoxSpace.contDiff.contMDiff toBoxSpace_injective fun x => by
      rw [mfderiv_eq_fderiv, toBoxSpace.fderiv]
      exact toBoxSpace_injective
  have hL2c : ∀ d t, L2 (Fin.castSucc d) t = T.circle d (t / (2 * π)) := fun d t => by
    show toBoxSpace (G (Fin.castSucc d) t) = _
    rw [hGc, toBoxSpace_ofBoxSpace]
  have hL2l : ∀ t, L2 (Fin.last k) t = ringCurve g a (a / (2 * π)) (a ^ 2) (t / (2 * π)) :=
    fun t => by
      show toBoxSpace (G (Fin.last k) t) = _
      rw [hGl, toBoxSpace_ofBoxSpace]
  have hbox : ∀ d t, L2 d t ∈ TangleB.openBox T.width T.height := fun d t => by
    induction d using Fin.lastCases with
    | cast d => rw [hL2c]; exact T.circle_mem_openBox d _
    | last =>
      rw [hL2l, ringCurve]
      set θ := 2 * π * (t / (2 * π))
      have hs : |-(a / (2 * π) * Real.sin θ)| ≤ ρ := by
        rw [abs_neg, abs_mul, abs_of_pos hb]
        exact (mul_le_of_le_one_right hb.le (Real.abs_sin_le_one θ)).trans hbρ.le
      obtain ⟨e1, e2, e3, e4, -, -, -⟩ := hsδ (hin _ hs)
      obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ :=
        T.circle_mem_openBox i (τ₀ + -(a / (2 * π) * Real.sin θ))
      have hc1 : |a * Real.cos θ| ≤ a := by
        rw [abs_mul, abs_of_pos ha0]
        exact mul_le_of_le_one_right ha0.le (Real.abs_cos_le_one θ)
      have hs1 : |a * Real.sin θ| ≤ a := by
        rw [abs_mul, abs_of_pos ha0]
        exact mul_le_of_le_one_right ha0.le (Real.abs_sin_le_one θ)
      have ha3 : a ^ 2 ≤ a / 2 := by nlinarith
      have ha4 := sq_nonneg a
      obtain ⟨hc1, hc1'⟩ := abs_le.1 hc1
      obtain ⟨hs1, hs1'⟩ := abs_le.1 hs1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [hg, Prod.fst_add, Prod.snd_add, add_zero] at * <;> linarith
  set T' := TangleB.ofLink T.width T.height T.width_pos T.height_pos L2 hbox with hT'
  have hc' : ∀ d t, T'.circle d t = L2 d (2 * π * t) := fun d t => rfl
  have hdiv : ∀ t : ℝ, 2 * π * t / (2 * π) = t := fun t => by field_simp
  refine ⟨T', a, a / (2 * π), a ^ 2, ρ, u, v,
    ⟨fun d => funext fun t => by rw [hc', hL2c, hdiv],
      funext fun t => by rw [hc', hL2l, hdiv], rfl, rfl, hb, hbρ, by positivity, by nlinarith, hu0,
      hv1, fun s hs => ⟨(hρb.1 s hs).1, fun e he => ?_⟩, fun z hz => ?_⟩, ?_, ?_,
    fun s hs d n hp => (hsδ (hin s hs)).2.2.2.2.2.2 d n hp, M, Lp, ?_, hLp, ?_⟩
  · obtain ⟨e1, e2, -⟩ := hsδ (hin s hs)
    obtain ⟨he1, he2⟩ := abs_le.1 he
    simp only [hg] at e1 e2
    constructor <;> linarith
  · obtain ⟨h1, h2, -, h4⟩ := hρb.2 z hz
    exact ⟨h1, h2, h4⟩
  · exact (hsδ (hin ρ (abs_of_pos hρ.1).le)).2.2.2.2.1
  · have := (hsδ (hin (-ρ) (by rw [abs_neg, abs_of_pos hρ.1]))).2.2.2.2.2.1
    simpa [hg, sub_eq_add_neg] using this
  · exact Knot.Link.isotopic_shift _ fun d t => Knot.Link.shift_apply _ _ d t
  · refine (Knot.Link.isotopic_shift _ fun d t => Knot.Link.shift_apply _ _ d t).trans
      (Knot.Link.IsotopicB.of_eq (L := G) (Knot.Link.ext fun d t => ?_))
    rw [circleLink3_apply, hc', show 2 * π * (t / (2 * π)) = t by field_simp]
    exact (ofBoxSpace_toBoxSpace (G d t)).symm

end Kontsevich.Insertion
