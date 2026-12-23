/-
Turned potentials of all heights read at the least height.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.MovedMap
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Potential

/-!
# Turned families at one height

Stretches carry the least height to every height.  A potential of the least height, read at the
dual of a height `k`, turned and read back at the least height, is a family of potentials with
limits at the four ends that are uniform in `k`, continuous in `k` and the point.  So the scaled
terms change uniformly little with `k` and the moved operators are norm continuous.

## Main definitions

* `FloerTheory.RectangleSigns.turnRange`: the heights with both heights at least a fifth.
* `FloerTheory.RectangleSigns.stretch`, `FloerTheory.RectangleSigns.unstretch`: the stretches.
* `FloerTheory.RectangleSigns.turnPoint`, `FloerTheory.RectangleSigns.turnInverse`,
  `FloerTheory.RectangleSigns.turnRate₀`: the moved turn, its inverse and its factor.
* `FloerTheory.RectangleSigns.turnedMember`: the family of potentials.

## Main results

* `FloerTheory.RectangleSigns.HasEndLimits.moved`: the limits of moved families.
* `FloerTheory.RectangleSigns.HasEndLimits.eventually_close`: uniform closeness.
* `FloerTheory.RectangleSigns.eventually_turnedMember_close`: **the turned family changes little**.
-/

open scoped ComplexConjugate
open MeasureTheory Set Filter Topology FloerAnalysis FloerAnalysis.Punctured
open FloerAnalysis.Orientation Complex
open FloerAnalysis.Gauge (mulI)
open HeegaardFloer (strip)
open scoped Real ENNReal ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {k : ℝ} {φ : Fin 4 → Fin d → ℝ}

/-- The heights whose two heights are at least a fifth. -/
def turnRange : Set ℝ :=
  Icc (1 / 5) (dualHeight (1 / 5))

/-- The dual height decreases. -/
theorem dualHeight_le_dualHeight {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    dualHeight b ≤ dualHeight a := by
  have h : Real.exp (-(π * dualHeight a)) ≤ Real.exp (-(π * dualHeight b)) := by
    rw [exp_neg_dualHeight ha, exp_neg_dualHeight (ha.trans_le hab)]
    have : Real.exp (-(π * b)) ≤ Real.exp (-(π * a)) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    linarith
  nlinarith [Real.exp_le_exp.1 h, Real.pi_pos]

/-- **The range**: both heights are at least a fifth. -/
theorem mem_turnRange_iff : k ∈ turnRange ↔ 1 / 5 ≤ k ∧ 1 / 5 ≤ dualHeight k := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
  · have := dualHeight_le_dualHeight (pos_of_fifth_le h.1) h.2
    rwa [dualHeight_dualHeight (by norm_num)] at this
  · have := dualHeight_le_dualHeight (by norm_num : (0 : ℝ) < 1 / 5) h.2
    rwa [dualHeight_dualHeight (pos_of_fifth_le h.1)] at this

/-- The dual height is continuous on the range. -/
theorem continuousOn_dualHeight_turnRange : ContinuousOn dualHeight turnRange :=
  contDiffOn_dualHeight.continuousOn.mono fun _ hk => pos_of_fifth_le hk.1

/-- The stretch from the least height to the height `K`. -/
def stretch (K t : ℝ) : ℝ :=
  t + (K - 1 / 5) * Real.smoothTransition (20 * t - 1)

/-- Its inverse. -/
def unstretch (K : ℝ) : ℝ → ℝ :=
  Function.invFun (stretch K)

/-- Stretches are moves. -/
theorem isHeightMove_stretch_unstretch {K : ℝ} (hK : 1 / 5 ≤ K) :
    IsHeightMove (1 / 5) K (stretch K) ∧ IsHeightMove K (1 / 5) (unstretch K) :=
  ⟨isHeightMove_stretch hK, (isHeightMove_stretch hK).inverse⟩

/-- The speed of a stretch. -/
theorem deriv_stretch (K t : ℝ) :
    deriv (stretch K) t =
      1 + (K - 1 / 5) * deriv (fun t => Real.smoothTransition (20 * t - 1)) t :=
  ((hasDerivAt_id t).add (((Real.smoothTransition.contDiff (n := 1)).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
      |>.differentiable (by simp) t).hasDerivAt.const_mul (K - 1 / 5))).deriv

/-- The speed of an inverse stretch. -/
theorem deriv_unstretch {K : ℝ} (hK : 1 / 5 ≤ K) (t : ℝ) :
    deriv (unstretch K) t = (deriv (stretch K) (unstretch K t))⁻¹ := by
  obtain ⟨hs, hu⟩ := isHeightMove_stretch_unstretch hK
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← ((hs.hasDerivAt (unstretch K t)).comp t (hu.hasDerivAt t)).deriv,
    show stretch K ∘ unstretch K = id from funext hs.apply_invFun, deriv_id]

/-- Stretches depend continuously on the height and the time. -/
theorem continuous_stretch :
    Continuous (fun p : ℝ × ℝ => stretch p.1 p.2) ∧
      Continuous fun p : ℝ × ℝ => deriv (stretch p.1) p.2 := by
  have hχ : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (20 * t - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h₁ := hχ.continuous
  have h₂ := hχ.continuous_deriv (by simp)
  simp only [deriv_stretch, stretch]
  exact ⟨by fun_prop, by fun_prop⟩

/-- So do their inverses. -/
theorem continuousOn_unstretch :
    ContinuousOn (fun p : ℝ × ℝ => unstretch p.1 p.2) (Ici (1 / 5) ×ˢ univ) := by
  rintro ⟨K, t⟩ ⟨hK, -⟩
  obtain ⟨hs, -⟩ := isHeightMove_stretch_unstretch (show 1 / 5 ≤ K from hK)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have ht : stretch K (unstretch K t) = t := hs.apply_invFun t
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (K, t), stretch p.1 (unstretch K t - ε / 2) < p.2 ∧
      p.2 < stretch p.1 (unstretch K t + ε / 2) :=
    (((continuous_stretch.1.comp (continuous_fst.prodMk continuous_const)).continuousAt.eventually_lt
        continuous_snd.continuousAt (by
          simpa [ht] using hs.strictMono (show unstretch K t - ε / 2 < unstretch K t by linarith)))).and
      (continuous_snd.continuousAt.eventually_lt
        (continuous_stretch.1.comp (continuous_fst.prodMk continuous_const)).continuousAt (by
          simpa [ht] using hs.strictMono (show unstretch K t < unstretch K t + ε / 2 by linarith)))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with p hp hp'
  obtain ⟨hs', -⟩ := isHeightMove_stretch_unstretch (show 1 / 5 ≤ p.1 from hp.1)
  have e := hs'.apply_invFun p.2
  have h₁ := hs'.strictMono.lt_iff_lt.1 (hp'.1.trans_eq e.symm)
  have h₂ := hs'.strictMono.lt_iff_lt.1 (e.trans_lt hp'.2)
  rw [Real.dist_eq, abs_lt]
  simp only [unstretch] at h₁ h₂ ⊢
  exact ⟨by linarith, by linarith⟩

/-- The speeds of the inverses are continuous. -/
theorem continuousOn_deriv_unstretch :
    ContinuousOn (fun p : ℝ × ℝ => deriv (unstretch p.1) p.2) (Ici (1 / 5) ×ˢ univ) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => (deriv (stretch p.1) (unstretch p.1 p.2))⁻¹)
      (Ici (1 / 5) ×ˢ univ) :=
    (continuous_stretch.2.comp_continuousOn (continuousOn_fst.prodMk continuousOn_unstretch)).inv₀
      fun p hp => ((isHeightMove_stretch_unstretch (show 1 / 5 ≤ p.1 from hp.1)).1.deriv_pos _).ne'
  exact hc.congr fun p hp => deriv_unstretch hp.1 _

/-- Late on an inverse stretch is a translation. -/
theorem unstretch_eq_sub {K : ℝ} (hK : 1 / 5 ≤ K) {t : ℝ} (ht : K ≤ t) :
    unstretch K t = t - (K - 1 / 5) := by
  obtain ⟨hs, -⟩ := isHeightMove_stretch_unstretch hK
  refine hs.strictMono.injective ((hs.apply_invFun t).trans ?_)
  rw [stretch, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- A moved term in the coordinate at a puncture where the move is a translation. -/
theorem cornerPullTerm_moveTerm {g : ℝ → ℝ} {c D : ℝ}
    (hD : ∀ y < D, Real.exp (2 * π * y) ≤ (1 / 30 : ℝ) ^ 2)
    (hc : ∀ s : ℝ, |s - c| ≤ 1 / 40 → g s = s + (g c - c))
    (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) {w : ℝ × ℝ} (hw : w.1 ∈ Icc (0 : ℝ) 1)
    (hw' : w.2 < min D 0) :
    cornerPullTerm c (fun _ => mulI d) (moveTerm g B) w =
      cornerPullTerm (g c) (fun _ => mulI d) B w := by
  have hexp : Real.exp (2 * π * w.2) < (1 / 20 : ℝ) ^ 2 :=
    (hD _ (lt_of_lt_of_le hw' (min_le_left _ _))).trans_lt (by norm_num)
  obtain ⟨-, -, hsz, -⟩ := cornerInv_below c hw (lt_of_lt_of_le hw' (min_le_right _ _))
  have hlt : |(holoMap (cornerInv c) w).2 - c| < 1 / 40 :=
    not_le.1 fun h' => (cornerSize_lower h').not_gt (hsz ▸ hexp)
  have hd : deriv g (holoMap (cornerInv c) w).2 = 1 := by
    rw [EventuallyEq.deriv_eq (f := fun t => t + (g c - c))
      (((continuous_id.sub continuous_const).abs.continuousAt.eventually_lt
        continuousAt_const hlt).mono fun t ht => hc t (le_of_lt ht)), deriv_add_const, deriv_id'']
  have hy := IsHeightMove.movePoint_cornerInv (g := g) hc hw hexp
  have hk := cornerDeriv_translate c (g c - c) (holoMap (cornerInv c) w)
  rw [add_sub_cancel] at hk
  have hpt : holoMap (cornerInv (g c)) w =
      ((holoMap (cornerInv c) w).1, (holoMap (cornerInv c) w).2 + (g c - c)) := by
    rw [← hy, movePoint, hc _ hlt.le]
  simp only [cornerPullTerm, moveTerm, hd, one_smul, hy]
  rw [hpt, hk]

/-- **The limits at the ends of a moved family.** -/
theorem HasEndLimits.moved {ι : Type*} {l : Filter ι} {h H c : ι → ℝ} {g : ι → ℝ → ℝ} {T c₀ : ℝ}
    {B : ι → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hB : HasEndLimits H φ B l)
    (hg : ∀ᶠ i in l, IsHeightMove (h i) (H i) (g i)) (hc : Tendsto c l (𝓝 c₀))
    (hfar : ∀ᶠ i in l, ∀ t, T ≤ t → g i t = t + c i) :
    HasEndLimits h φ (fun i => moveTerm (g i) (B i)) l := by
  obtain ⟨D, hD⟩ := exists_depth (ε := (1 / 30 : ℝ) ^ 2) (by norm_num)
  constructor
  · have hlim := hB.top.comp (tendsto_end_point (f := fun q => (q.2.1, q.2.2 + c q.1))
      (eventually_abscissa_mem (l := l) atTop)
      ((tendsto_height atTop).atTop_add (hc.comp tendsto_fst)))
    refine hlim.congr' ?_
    filter_upwards [(tendsto_fst).eventually hfar,
      (tendsto_height atTop).eventually (eventually_gt_atTop T)] with q hq hq'
    have hd : deriv (g q.1) q.2.2 = 1 := by
      rw [EventuallyEq.deriv_eq (f := fun t => t + c q.1)
        ((eventually_gt_nhds hq').mono fun t ht => hq t ht.le), deriv_add_const, deriv_id'']
    simp [moveTerm, movePoint, hd, hq _ hq'.le]
  · refine hB.bot.congr' ?_
    filter_upwards [(tendsto_fst).eventually hg,
      (tendsto_height atBot).eventually (eventually_lt_atBot (1 / 20))] with q hq hq'
    have hd : deriv (g q.1) q.2.2 = 1 := by
      rw [EventuallyEq.deriv_eq (f := id) ((eventually_lt_nhds hq').mono fun t ht =>
        hq.low t ht.le), deriv_id]
    simp [moveTerm, movePoint, hd, hq.low _ hq'.le]
  · refine hB.first.congr' ?_
    filter_upwards [(tendsto_fst).eventually hg, eventually_abscissa_mem atBot,
      (tendsto_height atBot).eventually (eventually_lt_atBot (min D 0))] with q hq hq₁ hq'
    have h0 : g q.1 0 = 0 := hq.low 0 (by norm_num)
    rw [cornerPullTerm_moveTerm hD (fun s hs => by
      rw [h0, hq.low s (by linarith [(abs_le.1 hs).2])]; ring) (B q.1) hq₁ hq', h0]
  · refine hB.second.congr' ?_
    filter_upwards [(tendsto_fst).eventually hg, eventually_abscissa_mem atBot,
      (tendsto_height atBot).eventually (eventually_lt_atBot (min D 0))] with q hq hq₁ hq'
    have hH : g q.1 (h q.1) = H q.1 := by
      rw [hq.high _ (by simp)]
      ring
    rw [cornerPullTerm_moveTerm hD (fun s hs => by rw [hH]; exact hq.high s hs) (B q.1) hq₁ hq',
      hH]

/-- A uniform limit high up gives one bound for all parameters. -/
theorem exists_eventually_norm_sub_le {ι : Type*} {l : Filter ι} {m : Filter ℝ}
    {G : ι → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : Tendsto (fun q : ι × ℝ × ℝ => G q.1 q.2) (l ×ˢ (𝓟 (Icc (0 : ℝ) 1) ×ˢ m)) (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ m, ∀ᶠ i in l, ∀ x : ℝ × ℝ, x.1 ∈ Icc (0 : ℝ) 1 → x.2 ∈ V → ‖G i x - L‖ ≤ ε := by
  obtain ⟨P, hP, S, hS, hsub⟩ := mem_prod_iff.1 (h (Metric.closedBall_mem_nhds L hε))
  obtain ⟨I, hI, V, hV, hIV⟩ := mem_prod_iff.1 hS
  refine ⟨V, hV, mem_of_superset hP fun i hi x hx hx' => ?_⟩
  have := hsub (mk_mem_prod hi (hIV (mk_mem_prod (mem_principal.1 hI hx) hx')))
  exact (dist_eq_norm (G i x) L).ge.trans (Metric.mem_closedBall.1 this)

/-- Near a puncture the scaled difference of two terms is that in the coordinate there. -/
theorem scale_mul_norm_sub_le {C : Finset ℝ} {c : ℝ} (hc : c ∈ C) (hC : IsSpaced C) {x : ℝ × ℝ}
    (hx : x ∈ puncturedStrip C) (A A' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    scale C x * ‖A x - A' x‖ ≤
      ‖cornerPullTerm c (fun _ => mulI d) A (holoMap (cornerMap c) x) -
        cornerPullTerm c (fun _ => mulI d) A' (holoMap (cornerMap c) x)‖ := by
  obtain ⟨-, -, -, hinv, -⟩ := cornerMap_near hC hc hx
  set κ := cornerDeriv c (equivRealProdCLM.symm x)
  have hκ : κ ≠ 0 := by
    refine div_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.2 fun h => hx.2 c hc ?_)
    simp [cornerSize, ← h]
  rw [cornerPullTerm_mulI, cornerPullTerm_mulI, hinv,
    show conj κ⁻¹ • A x - conj κ⁻¹ • A' x = conj κ⁻¹ • (A x - A' x) from (smul_sub _ _ _).symm,
    norm_smul, RCLike.norm_conj,
    norm_inv, le_inv_mul_iff₀ (norm_pos_iff.2 hκ), ← mul_assoc, mul_comm ‖κ‖]
  exact mul_le_of_le_one_left (norm_nonneg _) (scale_mul_norm_cornerDeriv_le hc x)

/-- **A continuous family with uniform limits changes uniformly little.** -/
theorem HasEndLimits.eventually_close {h k₀ : ℝ} (hh : 1 / 5 ≤ h) {U : Set ℝ} (hk₀ : k₀ ∈ U)
    {F : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hF : HasEndLimits (fun _ => h) φ F (𝓝[U] k₀))
    (hc : ContinuousOn (fun p : ℝ × ℝ × ℝ => F p.1 p.2)
      (U ×ˢ puncturedStrip ({0, h} : Finset ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in 𝓝[U] k₀, ∀ x ∈ interior strip,
      scale ({0, h} : Finset ℝ) x * ‖F k x - F k₀ x‖ ≤ ε := by
  have he : 0 < ε / 2 := half_pos hε
  obtain ⟨V₃, hV₃, h₃⟩ := exists_eventually_norm_sub_le hF.top he
  obtain ⟨V₀, hV₀, h₀⟩ := exists_eventually_norm_sub_le hF.bot he
  obtain ⟨V₁, hV₁, h₁⟩ := exists_eventually_norm_sub_le
    (G := fun i => cornerPullTerm 0 (fun _ => mulI d) (F i)) hF.first he
  obtain ⟨V₂, hV₂, h₂⟩ := exists_eventually_norm_sub_le
    (G := fun i => cornerPullTerm h (fun _ => mulI d) (F i)) hF.second he
  obtain ⟨T₃, hT₃⟩ := mem_atTop_sets.1 hV₃
  obtain ⟨T₀, hT₀⟩ := mem_atBot_sets.1 hV₀
  obtain ⟨T₁, hT₁⟩ := mem_atBot_sets.1 hV₁
  obtain ⟨T₂, hT₂⟩ := mem_atBot_sets.1 hV₂
  set S := puncturedStrip ({0, h} : Finset ℝ)
  set T := min T₁ T₂
  set K : Set (ℝ × ℝ) := {x | x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ Icc T₀ T₃ ∧
    ∀ c ∈ ({0, h} : Finset ℝ), Real.exp (2 * π * T) ≤ cornerSize c (equivRealProdCLM.symm x)}
  have hKS : K ⊆ S := fun x hx => ⟨⟨hx.1, trivial⟩, fun c hc' h0 => by
    have := hx.2.2 c hc'
    linarith [Real.exp_pos (2 * π * T)]⟩
  have hKc : IsCompact K := by
    refine (isCompact_Icc.prod (isCompact_Icc (a := T₀) (b := T₃))).of_isClosed_subset ?_
      fun x hx => ⟨hx.1, hx.2.1⟩
    simp only [K, ofPred_and, ofPred_forall]
    exact (isClosed_Icc.preimage continuous_fst).inter ((isClosed_Icc.preimage continuous_snd).inter
      (isClosed_iInter fun c => isClosed_iInter fun _ =>
        isClosed_le continuous_const (contDiff_cornerSize c).continuous))
  have hmid : ∀ᶠ k in 𝓝 k₀, ∀ x ∈ K, x ∈ S → k ∈ U → ‖F k x - F k₀ x‖ ≤ ε := by
    refine hKc.eventually_forall_of_forall_eventually fun x hx => ?_
    rw [nhds_prod_eq]
    have hcx : Tendsto (fun p : ℝ × ℝ × ℝ => F p.1 p.2) (𝓝[U ×ˢ S] (k₀, x)) (𝓝 (F k₀ x)) :=
      hc (k₀, x) ⟨hk₀, hKS hx⟩
    have hcx' : Tendsto (fun p : ℝ × ℝ × ℝ => F k₀ p.2) (𝓝[U ×ˢ S] (k₀, x)) (𝓝 (F k₀ x)) :=
      hcx.comp (tendsto_nhdsWithin_iff.2
        ⟨(((continuous_const (y := k₀)).prodMk continuous_snd).tendsto (k₀, x)).mono_left
          nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun p hp => ⟨hk₀, hp.2⟩⟩)
    have hd := (hcx.sub hcx').norm
    rw [sub_self, norm_zero] at hd
    have := eventually_nhdsWithin_iff.1 (hd.eventually (eventually_le_nhds hε))
    rw [nhds_prod_eq] at this
    filter_upwards [this] with p hp hpS hpU
    exact hp ⟨hpU, hpS⟩
  filter_upwards [h₀, h₁, h₂, h₃, nhdsWithin_le_nhds hmid, self_mem_nhdsWithin]
    with k k0 k1 k2 k3 km hkU x hx
  have hxs : x ∈ S := interior_strip_subset hx
  obtain ⟨a0, a1, a2, a3⟩ :=
    (h₀.and (h₁.and (h₂.and h₃))).self_of_nhdsWithin hk₀
  obtain ⟨hs0, hs1, -⟩ := scale_spec ({0, h} : Finset ℝ) x
  have hpair : ∀ {A A' L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, ‖A - L‖ ≤ ε / 2 → ‖A' - L‖ ≤ ε / 2 →
      ‖A - A'‖ ≤ ε := fun {A A' L} h h' =>
    (norm_sub_le_norm_sub_add_norm_sub A L A').trans (by rw [norm_sub_rev L]; linarith)
  have hcorner : ∀ c ∈ ({0, h} : Finset ℝ),
      cornerSize c (equivRealProdCLM.symm x) < Real.exp (2 * π * T) →
      scale ({0, h} : Finset ℝ) x * ‖F k x - F k₀ x‖ ≤ ε := by
    intro c hc' hlt
    obtain ⟨hw, hwe, -, -, -⟩ := cornerMap_near (isSpaced_pair hh) hc' hxs
    refine (scale_mul_norm_sub_le hc' (isSpaced_pair hh) hxs _ _).trans ?_
    rw [← hwe, Real.exp_lt_exp] at hlt
    have hle : (holoMap (cornerMap c) x).2 ≤ T := by nlinarith [Real.pi_pos]
    rcases Finset.mem_insert.1 hc' with rfl | hc''
    · exact hpair (k1 _ hw (hT₁ _ (hle.trans (min_le_left _ _))))
        (a1 _ hw (hT₁ _ (hle.trans (min_le_left _ _))))
    · rw [Finset.mem_singleton] at hc''
      subst hc''
      exact hpair (k2 _ hw (hT₂ _ (hle.trans (min_le_right _ _))))
        (a2 _ hw (hT₂ _ (hle.trans (min_le_right _ _))))
  by_cases hnear : ∃ c ∈ ({0, h} : Finset ℝ),
      cornerSize c (equivRealProdCLM.symm x) < Real.exp (2 * π * T)
  · obtain ⟨c, hc', hlt⟩ := hnear
    exact hcorner c hc' hlt
  push Not at hnear
  refine (mul_le_of_le_one_left (norm_nonneg _) hs1).trans ?_
  rcases lt_or_ge x.2 T₀ with hlow | hlow
  · exact hpair (k0 x hxs.1.1 (hT₀ _ hlow.le)) (a0 x hxs.1.1 (hT₀ _ hlow.le))
  rcases lt_or_ge T₃ x.2 with hhigh | hhigh
  · exact hpair (k3 x hxs.1.1 (hT₃ _ hhigh.le)) (a3 x hxs.1.1 (hT₃ _ hhigh.le))
  exact km x ⟨hxs.1.1, ⟨hlow, hhigh⟩, hnear⟩ hxs hkU

/-- The moved turn at the parameter `k`. -/
def turnPoint (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  movePoint (unstretch (dualHeight p.1)) (holoMap (turnStrip p.1) (movePoint (stretch p.1) p.2))

/-- The moved inverse turn. -/
def turnInverse (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  movePoint (unstretch p.1) (holoMap (turnBack p.1) (movePoint (stretch (dualHeight p.1)) p.2))

/-- The factor of the moved turn on terms of order zero. -/
def turnRate₀ (p : ℝ × ℝ × ℝ) : ℂ :=
  (deriv (stretch p.1) p.2.2 *
      deriv (unstretch (dualHeight p.1)) (holoMap (turnStrip p.1) (movePoint (stretch p.1) p.2)).2 :
    ℝ) * conj (turnDeriv p.1 (equivRealProdCLM.symm (movePoint (stretch p.1) p.2)))

/-- The potential `C` of the least height, read at the dual height, turned and read back. -/
def turnedMember (k : ℝ) (C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  moveTerm (stretch k) (turnedPotential k (moveTerm (unstretch (dualHeight k)) C))

/-- Its values. -/
theorem turnedMember_apply (k : ℝ) (C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    turnedMember k C x = turnRate₀ (k, x) • C (turnPoint (k, x)) := by
  ext v i
  simp [turnedMember, moveTerm, turnedPotential_apply, turnRate₀, turnPoint]
  ring

/-- The turned point of the stretched point, up to the edges. -/
theorem continuousOn_turnedStretch :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => holoMap (turnStrip p.1) (movePoint (stretch p.1) p.2))
        (turnRange ×ˢ puncturedStrip ({0, 1 / 5} : Finset ℝ)) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ =>
          turnDeriv p.1 (equivRealProdCLM.symm (movePoint (stretch p.1) p.2)))
        (turnRange ×ˢ puncturedStrip ({0, 1 / 5} : Finset ℝ)) := by
  set S : Set (ℝ × ℝ × ℝ) := turnRange ×ˢ puncturedStrip ({0, 1 / 5} : Finset ℝ)
  set y : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, movePoint (stretch p.1) p.2) with hydef
  have hy : ContinuousOn y S := by
    have := continuous_stretch.1
    simp only [hydef, movePoint]
    exact Continuous.continuousOn (by fun_prop)
  have hm : MapsTo y S {p | p.2 ∈ puncturedStrip ({0, p.1} : Finset ℝ)} := fun p hp =>
    (isHeightMove_stretch hp.1.1).mapsTo_puncturedStrip hp.2
  have h₁ := ContinuousOn.comp (g := fun p : ℝ × ℝ × ℝ => holoMap (turnStrip p.1) p.2) (f := y)
    continuousOn_turnStrip_family hy hm
  have h₂ := ContinuousOn.comp
    (g := fun p : ℝ × ℝ × ℝ => turnDeriv p.1 (equivRealProdCLM.symm p.2)) (f := y)
    continuousOn_turnDeriv_family hy hm
  simp only [Function.comp_def, hydef] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The moved turn and its factor are continuous up to the edges. -/
theorem continuousOn_turnPoint :
    (ContinuousOn turnPoint (turnRange ×ˢ puncturedStrip ({0, 1 / 5} : Finset ℝ)) ∧
      MapsTo turnPoint (turnRange ×ˢ puncturedStrip ({0, 1 / 5} : Finset ℝ))
        (puncturedStrip ({0, 1 / 5} : Finset ℝ))) ∧
    ContinuousOn turnRate₀ (turnRange ×ˢ puncturedStrip ({0, 1 / 5} : Finset ℝ)) := by
  set S : Set (ℝ × ℝ × ℝ) := turnRange ×ˢ puncturedStrip ({0, 1 / 5} : Finset ℝ)
  obtain ⟨hz, hT⟩ := continuousOn_turnedStretch
  set z : ℝ × ℝ × ℝ → ℝ × ℝ :=
    fun p => holoMap (turnStrip p.1) (movePoint (stretch p.1) p.2) with hzdef
  set pair : ℝ × ℝ × ℝ → ℝ × ℝ := fun p => (dualHeight p.1, (z p).2) with hpdef
  have hH : ContinuousOn (fun p : ℝ × ℝ × ℝ => dualHeight p.1) S :=
    ContinuousOn.comp (g := dualHeight) (f := fun p : ℝ × ℝ × ℝ => p.1)
      continuousOn_dualHeight_turnRange continuousOn_fst fun p hp => hp.1
  have hpair : ContinuousOn pair S :=
    hH.prodMk (Continuous.comp_continuousOn (g := Prod.snd) (f := z) continuous_snd hz)
  have hmem : MapsTo pair S (Ici (1 / 5) ×ˢ univ) := fun p hp =>
    ⟨(mem_turnRange_iff.1 hp.1).2, trivial⟩
  have hu := ContinuousOn.comp (g := fun p : ℝ × ℝ => unstretch p.1 p.2) (f := pair)
    continuousOn_unstretch hpair hmem
  have hu' := ContinuousOn.comp (g := fun p : ℝ × ℝ => deriv (unstretch p.1) p.2) (f := pair)
    continuousOn_deriv_unstretch hpair hmem
  simp only [Function.comp_def, hpdef] at hu hu'
  have hz₁ : ContinuousOn (fun p => (z p).1) S :=
    Continuous.comp_continuousOn (g := Prod.fst) (f := z) continuous_fst hz
  refine ⟨⟨hz₁.prodMk hu, fun p hp => ?_⟩, ?_⟩
  · exact (isHeightMove_stretch_unstretch (mem_turnRange_iff.1 hp.1).2).2.mapsTo_puncturedStrip
      (mapsTo_turnStrip_puncturedStrip (pos_of_fifth_le hp.1.1)
        ((isHeightMove_stretch hp.1.1).mapsTo_puncturedStrip hp.2))
  · have hpt : Continuous fun p : ℝ × ℝ × ℝ => ((p.1, p.2.2) : ℝ × ℝ) := by fun_prop
    have h₁ : ContinuousOn (fun p : ℝ × ℝ × ℝ => deriv (stretch p.1) p.2.2) S :=
      (Continuous.comp (g := fun q : ℝ × ℝ => deriv (stretch q.1) q.2) continuous_stretch.2
        hpt).continuousOn
    have h₂ := Continuous.comp_continuousOn (g := Complex.ofReal) continuous_ofReal (h₁.mul hu')
    have h₃ := Continuous.comp_continuousOn (g := fun w : ℂ => conj w) continuous_conj hT
    simp only [Function.comp_def, Pi.mul_apply] at h₂ h₃
    exact h₂.mul h₃

/-- The moved turn carries the open strip to itself and the moved inverse undoes it. -/
theorem turnPoint_openStrip {k : ℝ} (hk : k ∈ turnRange) {x : ℝ × ℝ} (hx : x ∈ openStrip) :
    turnPoint (k, x) ∈ openStrip ∧ turnInverse (k, x) ∈ openStrip ∧
      turnInverse (k, turnPoint (k, x)) = x := by
  obtain ⟨hk', hH⟩ := mem_turnRange_iff.1 hk
  have hz : ∀ g : ℝ → ℝ, movePoint g x ∈ openStrip := fun g => ⟨hx.1, trivial⟩
  have ht := mapsTo_holoMap (mapsTo_turnStrip (k := k)) (hz (stretch k))
  have hb := mapsTo_holoMap (mapsTo_turnBack (k := k)) (hz (stretch (dualHeight k)))
  refine ⟨⟨ht.1, trivial⟩, ⟨hb.1, trivial⟩, ?_⟩
  have hs := (isHeightMove_stretch_unstretch hH).1
  have hs' := (isHeightMove_stretch_unstretch hk').1
  simp only [turnInverse, turnPoint]
  set y := movePoint (stretch k) x
  have hy : equivRealProdCLM.symm y ∈ complexStrip :=
    mem_interior_strip_iff.1 (interior_strip_eq_openStrip.symm ▸ hz (stretch k))
  have e : movePoint (stretch (dualHeight k))
      (movePoint (unstretch (dualHeight k)) (holoMap (turnStrip k) y)) = holoMap (turnStrip k) y :=
    Prod.ext rfl (hs.apply_invFun _)
  rw [e]
  simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply, turnBack_turnStrip hy,
    ContinuousLinearEquiv.apply_symm_apply, y]
  exact Prod.ext rfl (hs'.invFun_apply _)

/-- The moved inverse turn is continuous on the open strip. -/
theorem continuousOn_turnInverse : ContinuousOn turnInverse (turnRange ×ˢ openStrip) := by
  set S : Set (ℝ × ℝ × ℝ) := turnRange ×ˢ openStrip
  have hy : ContinuousOn (fun p : ℝ × ℝ × ℝ => movePoint (stretch (dualHeight p.1)) p.2) S :=
    (continuousOn_fst.comp continuousOn_snd fun p _ => mem_univ _).prodMk
      (continuous_stretch.1.comp_continuousOn ((continuousOn_dualHeight_turnRange.comp
        continuousOn_fst fun p hp => hp.1).prodMk (continuousOn_snd.comp continuousOn_snd
          fun p _ => mem_univ _)))
  have hyc : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      equivRealProdCLM.symm (movePoint (stretch (dualHeight p.1)) p.2)) S :=
    equivRealProdCLM.symm.continuous.comp_continuousOn hy
  have hy0 : MapsTo (fun p : ℝ × ℝ × ℝ =>
      equivRealProdCLM.symm (movePoint (stretch (dualHeight p.1)) p.2)) S complexStrip :=
    fun p hp => mem_interior_strip_iff.1 (interior_strip_eq_openStrip.symm ▸
      (show movePoint (stretch (dualHeight p.1)) p.2 ∈ openStrip from ⟨hp.2.1, trivial⟩))
  have hm : ContinuousOn (cornerMap 0) complexStrip := fun z hz =>
    (hasDerivAt_cornerMap hz).continuousAt.continuousWithinAt
  have hb : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      holoMap (turnBack p.1) (movePoint (stretch (dualHeight p.1)) p.2)) S :=
    equivRealProdCLM.continuous.comp_continuousOn ((hm.comp hyc hy0).add
      ((continuous_ofReal.comp_continuousOn continuousOn_fst).mul continuousOn_const))
  exact (continuous_fst.comp_continuousOn hb).prodMk (continuousOn_unstretch.comp
    (f := fun p : ℝ × ℝ × ℝ =>
      ((p.1, (holoMap (turnBack p.1) (movePoint (stretch (dualHeight p.1)) p.2)).2) : ℝ × ℝ))
    (continuousOn_fst.prodMk (continuous_snd.comp_continuousOn hb))
    fun p hp => ⟨hp.1.1, trivial⟩)

/-- **The turned family changes little**, scaled. -/
theorem eventually_turnedMember_close {C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hC : IsRectanglePotential (1 / 5) φ C) {k₀ : ℝ} (hk₀ : k₀ ∈ turnRange) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in 𝓝[turnRange] k₀, ∀ x ∈ interior strip,
      scale ({0, 1 / 5} : Finset ℝ) x * ‖turnedMember k C x - turnedMember k₀ C x‖ ≤ ε := by
  set l := 𝓝[turnRange] k₀
  have hkl : Tendsto (fun k : ℝ => k) l (𝓝 k₀) := tendsto_id'.2 nhdsWithin_le_nhds
  have hHl : Tendsto dualHeight l (𝓝 (dualHeight k₀)) := continuousOn_dualHeight_turnRange k₀ hk₀
  have hmem : ∀ᶠ k in l, 1 / 5 ≤ k ∧ 1 / 5 ≤ dualHeight k :=
    eventually_mem_nhdsWithin.mono fun k hk => mem_turnRange_iff.1 hk
  have h₁ : HasEndLimits dualHeight φ (fun k => moveTerm (unstretch (dualHeight k)) C) l :=
    (hC.hasEndLimits (by norm_num) l).moved (g := fun k => unstretch (dualHeight k))
      (c := fun k => -(dualHeight k - 1 / 5)) (T := dualHeight k₀ + 1)
      (hmem.mono fun k hk => (isHeightMove_stretch_unstretch hk.2).2)
      (hHl.sub_const _).neg
      ((hmem.and (hHl.eventually_le_const (lt_add_one (dualHeight k₀)))).mono fun k hk t ht => by
        rw [unstretch_eq_sub hk.1.2 (hk.2.trans ht)]
        ring)
  have h₂ : HasEndLimits (fun k => k) (turnedEnds φ)
      (fun k => turnedPotential k (moveTerm (unstretch (dualHeight k)) C)) l :=
    h₁.turned (K := fun k => k) hkl (pos_of_fifth_le hk₀.1)
  have h₃ : HasEndLimits (fun _ => (1 / 5 : ℝ)) (turnedEnds φ) (fun k => turnedMember k C) l :=
    h₂.moved (h := fun _ => (1 / 5 : ℝ)) (g := stretch) (c := fun k => k - 1 / 5) (T := 1 / 10)
      (hmem.mono fun k hk => isHeightMove_stretch hk.1) (hkl.sub_const _)
      (Eventually.of_forall fun k t ht => by
        rw [stretch, Real.smoothTransition.one_of_one_le (by linarith)]
        ring)
  refine h₃.eventually_close le_rfl hk₀ ?_ hε
  obtain ⟨⟨hp, hm⟩, hr⟩ := continuousOn_turnPoint
  have hCc : ContinuousOn C (puncturedStrip ({0, 1 / 5} : Finset ℝ)) := hC.continuousOn_term
  refine (hr.smul (ContinuousOn.comp (g := C) hCc hp hm)).congr fun p _ => ?_
  exact turnedMember_apply p.1 C p.2

end FloerTheory.RectangleSigns

end
