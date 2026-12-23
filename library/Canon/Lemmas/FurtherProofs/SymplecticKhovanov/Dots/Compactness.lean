/-
Compactness for discs with a condition on the centre.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.DiscClasses
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.FiniteStrips
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GluedMember
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Sorting
import Canon.Lemmas.HeegaardFloer.StandardPath
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.MemberCharts

/-!
# Breaking of discs with a condition

A sequence of discs of a confined pair whose centres satisfy a condition has a subsequence that
converges to a chain of discs, and the condition holds at the centre of one of them.  For a regular
value this disc lowers the degree by at least two, so discs with the condition are finitely many
where the degree falls by two, and break at most once where it falls by three.

## Main results

* `SeidelSmith.IsConfinedPair.exists_marked_chain`: the chain with the condition.
* `SeidelSmith.IsConfinedPair.finite_members`: finitely many discs with the condition.
* `SeidelSmith.IsConfinedPair.exists_tendsto_or_isSplicedAt`: **breaking**.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

variable {W : Type*} [MetricSpace W] {f : ℕ → ℝ × ℝ → W} {m : ℕ} {p : Fin (m + 1) → W}
  {v : Fin m → ℝ × ℝ → W} {c : ℕ → Fin m → ℝ}

/-- A member of a chain whose times converge is a limit of the maps themselves. -/
theorem IsChainLimit.eventually_dist_lt (h : IsChainLimit f m p v c) (k : Fin m) {a : ℝ}
    (ha : Tendsto (fun n => c n k) atTop (𝓝 a))
    (hv : ContinuousOn (v k) (Icc (0 : ℝ) 1 ×ˢ univ)) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ stripBox (-R) R, dist (f n z) (v k (z.1, z.2 - a)) < ε := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hv.mono (prod_mono subset_rfl (subset_univ (Icc (-(|R| + |a| + 1)) (|R| + |a| + 1))))))
    (ε / 2) (half_pos hε)
  filter_upwards [h.tendsto k (|R| + |a| + 1) _ (half_pos hε),
    Metric.tendsto_nhds.1 ha (min δ 1) (lt_min hδ one_pos)] with n hn hna z hz
  have h1 := (abs_lt.1 (hna.trans_le (min_le_right _ _)))
  have hz2 : |z.2| ≤ |R| := (abs_le.2 hz.2).trans (le_abs_self R)
  have h2 := abs_le.1 hz2
  have h3 := abs_le.1 (le_refl |a|)
  have hz' : (z.1, z.2 - c n k) ∈ stripBox (-(|R| + |a| + 1)) (|R| + |a| + 1) :=
    ⟨hz.1, by constructor <;> simp only <;> linarith⟩
  have h4 := hn _ hz'
  rw [sub_add_cancel] at h4
  have h5 := hu _ hz' (z.1, z.2 - a) ⟨hz.1, by constructor <;> simp only <;> linarith⟩ (by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
    have : |c n k - a| < δ := hna.trans_le (min_le_left _ _)
    rwa [show z.2 - c n k - (z.2 - a) = -(c n k - a) by ring, abs_neg])
  linarith [dist_triangle (f n z) (v k (z.1, z.2 - c n k)) (v k (z.1, z.2 - a))]

/-- Along a subsequence of a chain the times of one member converge or the maps converge on bounded
parts of the strip to a point between the members. -/
theorem IsChainLimit.exists_subseq_dist_lt (h : IsChainLimit f m p v c) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ((∃ k a, Tendsto (fun n => c (ψ n) k) atTop (𝓝 a)) ∨
      ∃ j, ∀ T : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ stripBox (-T) T, dist (f (ψ n) z) (p j) < ε) := by
  obtain ⟨a, -, ψ, hψ, hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun n i => (c n i : EReal)) fun _ => mem_univ (_ : Fin m → EReal)
  have ha : ∀ i, Tendsto (fun n => (c (ψ n) i : EReal)) atTop (𝓝 (a i)) := tendsto_pi_nhds.1 hlim
  refine ⟨ψ, hψ, ?_⟩
  by_cases hfin : ∃ i, a i ≠ ⊥ ∧ a i ≠ ⊤
  · obtain ⟨k, hk1, hk2⟩ := hfin
    exact Or.inl ⟨k, _, ((EReal.tendsto_toReal hk2 hk1).comp (ha k)).congr fun n => by simp⟩
  push Not at hfin
  have hsort : ∀ i j, i < j → a i ≠ ⊥ → a j ≠ ⊥ := fun i j hij hi hj => by
    obtain ⟨L, -, hL⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.2 hi)
    obtain ⟨n, h1, h2, h3⟩ := (((ha i).eventually_const_lt hL).and
      (((h.gap i j hij).comp hψ.tendsto_atTop).eventually_gt_atTop 0 |>.and
        ((hj ▸ ha j).eventually_lt_const (EReal.bot_lt_coe L)))).exists
    have h4 := EReal.coe_lt_coe_iff.1 h1
    have h5 := EReal.coe_lt_coe_iff.1 h3
    simp only [Function.comp_apply] at h2
    linarith
  obtain ⟨k, hk⟩ : ∃ k : Fin (m + 1), ∀ i : Fin m, i.castSucc < k ↔ a i = ⊥ := by
    by_cases hall : ∀ i, a i = ⊥
    · exact ⟨Fin.last m, fun i => iff_of_true i.castSucc_lt_last (hall i)⟩
    push Not at hall
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun i => a i ≠ ⊥) id (by
        obtain ⟨i, hi⟩ := hall
        exact ⟨i, by simp [hi]⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq] at hi₀ hmin
    refine ⟨i₀.castSucc, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · by_contra hi'
      exact (hmin i hi').not_gt (Fin.castSucc_lt_castSucc_iff.1 hi)
    · refine Fin.castSucc_lt_castSucc_iff.2 (lt_of_not_ge fun hle => ?_)
      rcases hle.eq_or_lt with rfl | hlt
      · exact hi₀ hi
      · exact hsort i₀ i hlt hi₀ hi
  refine Or.inr ⟨k, fun T ε hε => ?_⟩
  obtain ⟨R, hR⟩ := h.neck ε hε
  have hlow : ∀ᶠ n in atTop, ∀ i : Fin m, i.castSucc < k → c (ψ n) i + R ≤ -T :=
    eventually_all.2 fun i => by
      by_cases hi : i.castSucc < k
      · have hi' := (hk i).1 hi
        filter_upwards [(hi' ▸ ha i).eventually_lt_const (EReal.bot_lt_coe (-T - R))] with n hn _
        linarith [EReal.coe_lt_coe_iff.1 hn]
      · exact Eventually.of_forall fun n h => absurd h hi
  have hhigh : ∀ᶠ n in atTop, ∀ i : Fin m, k ≤ i.castSucc → T ≤ c (ψ n) i - R :=
    eventually_all.2 fun i => by
      by_cases hi : k ≤ i.castSucc
      · have hi' : a i = ⊤ := hfin i fun hb => hi.not_gt ((hk i).2 hb)
        filter_upwards [(hi' ▸ ha i).eventually_const_lt (EReal.coe_lt_top (T + R))] with n hn _
        linarith [EReal.coe_lt_coe_iff.1 hn]
      · exact Eventually.of_forall fun n h => absurd h hi
  filter_upwards [hψ.tendsto_atTop.eventually hR, hlow, hhigh] with n hn h1 h2 z hz
  exact hn k z ⟨hz.1, mem_univ _⟩ (fun i hi => (h1 i hi).trans hz.2.1) fun i hi =>
    hz.2.2.trans (h2 i hi)

/-- Along a subsequence of a chain the times of one member converge or the maps converge to a point
between the members. -/
theorem IsChainLimit.exists_subseq_tendsto (h : IsChainLimit f m p v c) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ((∃ k a, Tendsto (fun n => c (ψ n) k) atTop (𝓝 a)) ∨
      ∃ j, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        Tendsto (fun n => f (ψ n) z) atTop (𝓝 (p j))) := by
  obtain ⟨ψ, hψ, h | ⟨j, hj⟩⟩ := h.exists_subseq_dist_lt
  · exact ⟨ψ, hψ, Or.inl h⟩
  · exact ⟨ψ, hψ, Or.inr ⟨j, fun z hz => Metric.tendsto_nhds.2 fun ε hε =>
      (hj |z.2| ε hε).mono fun n hn => hn z ⟨hz.1, abs_le.1 le_rfl⟩⟩⟩

end FloerAnalysis

namespace SeidelSmith

/-- A function that decreases at each of `m` steps, at one of them by at least two, decreases by
more than `m`. -/
theorem natCast_lt_sub_of_forall_lt {m : ℕ} {f : Fin (m + 1) → ℤ}
    (hf : ∀ i : Fin m, f i.succ < f i.castSucc) {k : Fin m} (hk : f k.succ + 2 ≤ f k.castSucc) :
    (m : ℤ) < f 0 - f (Fin.last m) := by
  have h := natCast_le_sub_of_forall_lt (f := fun i => f i + if k.castSucc < i then 1 else 0)
    fun i => by
      have h1 := hf i
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      rcases eq_or_ne i k with rfl | hi
      · simp
        omega
      · have h2 : (k : ℕ) ≠ i := fun h => hi (Fin.ext h.symm)
        split_ifs <;> omega
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_zero, Fin.val_last, k.isLt, if_true,
    Nat.not_lt_zero, if_false] at h
  omega

namespace IsConfinedPair

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {deg : X → ℤ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {K : Set X} {e : X → W} {θ : W → W →L[ℝ] ℝ} {gα gβ : W → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {x z : X} {c : ℂ}
  (hL : IsConfinedPair Tα Tβ J e θ gα gβ K) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hreg : HasRegularDiscs p Tα Tβ J deg) (h : PointCondition d X) (hc : IsClosed (h.fibre c))
  (hr : h.IsRegularValue p Tα Tβ J c)
include hL hreg hr

omit [FiniteDimensional ℝ W] in
/-- A disc with the condition lowers the degree by at least two. -/
theorem add_two_le {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsDiscBetween Tα Tβ J x z u)
    (huc : stripForm u PointCondition.centre ∈ h.fibre c) : deg z + 2 ≤ deg x := by
  have : T2Space X := hL.isClosedEmbedding.isEmbedding.t2Space
  obtain ⟨n, hn, hdeg⟩ := hreg x z u hu
  have := h.two_le hL.straight hL.tamedPath hu hn (hr x z u hu huc)
  omega

include hp hp' hc

/-- **The chain with the condition.** -/
theorem exists_marked_chain {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
    (hu : ∀ n, IsDiscBetween Tα Tβ J x z (u n))
    (huc : ∀ n, stripForm (u n) PointCondition.centre ∈ h.fibre c) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ (m : ℕ) (q : Fin (m + 1) → X)
      (v : Fin m → C(closedBall (0 : ℂ) 1, X)) (t : ℕ → Fin m → ℝ) (k : Fin m),
      q 0 = x ∧ q (Fin.last m) = z ∧ (m : ℤ) < deg x - deg z ∧
      (∀ i, IsDiscBetween Tα Tβ J (q i.castSucc) (q i.succ) (v i) ∧
        deg (q i.succ) < deg (q i.castSucc)) ∧
      stripForm (v k) PointCondition.centre ∈ h.fibre c ∧ (∀ n, t n k = 0) ∧
      IsChainLimit (fun n a => e (stripForm (u (j n)) a)) m (e ∘ q)
        (fun i a => e (stripForm (v i) a)) t := by
  have : T2Space X := hL.isClosedEmbedding.isEmbedding.t2Space
  obtain ⟨j, hj, m, q, v, t, rfl, rfl, hv, hlim⟩ := hL.exists_chain hu
  have hlt := fun i => hL.straight.degree_lt hL.tamedPath hp hp' hreg (hv i).1 (hv i).2
  have hq : ∀ i, q i ∈ Tα ∩ Tβ := fun i => by
    induction i using Fin.cases with
    | zero => exact (hu 0).left_mem
    | succ i => exact (hv i).1.right_mem
  -- the condition is closed
  have hclosed {r : ℕ → ℕ} {a : X} (ha : Tendsto (fun n =>
      e (stripForm (u (r n)) PointCondition.centre)) atTop (𝓝 (e a))) : a ∈ h.fibre c :=
    hc.mem_of_tendsto (hL.isClosedEmbedding.isInducing.tendsto_nhds_iff.2 ha)
      (Eventually.of_forall fun n => huc _)
  obtain ⟨ψ, hψ, ⟨k, a, ha⟩ | ⟨i, hi⟩⟩ := hlim.exists_subseq_tendsto
  · -- the member at time zero
    have hcont : ContinuousOn (fun a => e (stripForm (v k) a)) (Icc (0 : ℝ) 1 ×ˢ univ) :=
      hL.isClosedEmbedding.continuous.comp_continuousOn (StripDisc.continuousOn_stripForm _)
    have hg : ∀ b ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        stripForm (translate (-a) (v k)) b = stripForm (v k) (b.1, b.2 - a) := fun b hb => by
      rw [Continuation.stripForm_translate _ _ hb, sub_eq_add_neg]
    have hbox (R : ℝ) (ε : ℝ) (hε : ε > 0) : ∀ᶠ n in atTop, ∀ b ∈ stripBox (-R) R,
        dist (e (stripForm (u (j (ψ n))) (b.1, b.2 + 0)))
          (e (stripForm (translate (-a) (v k)) b)) < ε := by
      filter_upwards [(hlim.comp_strictMono hψ).eventually_dist_lt k ha hcont R hε] with n hn b hb
      rw [hg b ⟨hb.1, mem_univ _⟩, add_zero]
      exact hn b hb
    have hcond : stripForm (translate (-a) (v k)) PointCondition.centre ∈ h.fibre c := by
      refine hclosed (r := j ∘ ψ) (Metric.tendsto_nhds.2 fun ε hε => ?_)
      filter_upwards [hbox 0 ε hε] with n hn
      simpa using hn PointCondition.centre ⟨by norm_num [PointCondition.centre],
        by simp [PointCondition.centre]⟩
    have hdisc : ∀ i, IsDiscBetween Tα Tβ J (q i.castSucc) (q i.succ)
        (Function.update v k (translate (-a) (v k)) i) := fun i => by
      rcases eq_or_ne i k with rfl | hi
      · rw [Function.update_self]
        exact (hv i).1.translate hL.tamedPath.1 _
      · rw [Function.update_of_ne hi]
        exact (hv i).1
    have hk := hdisc k
    rw [Function.update_self] at hk
    refine ⟨j ∘ ψ, hj.comp hψ, m, q, _, _, k, rfl, rfl,
      natCast_lt_sub_of_forall_lt (f := deg ∘ q) hlt (hL.add_two_le hreg h hr hk hcond),
      fun i => ⟨hdisc i, hlt i⟩, by rwa [Function.update_self], fun n => Function.update_self _ _ _,
      ((hlim.comp_strictMono hψ).retime k (c' := fun _ => 0) (by simpa using ha) hbox
        hcont).2.congr fun i b _ => ?_⟩
    rcases eq_or_ne i k with rfl | hi
    · simp only [Function.update_self]
    · simp only [Function.update_of_ne hi]
  · -- a constant disc does not satisfy the condition
    have hcond : q i ∈ h.fibre c := hclosed (r := j ∘ ψ) (hi _
      ⟨by norm_num [PointCondition.centre], mem_univ _⟩)
    have := hL.add_two_le hreg h hr (u := ContinuousMap.const _ (q i)) ⟨hq i, hq i, ⟨fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ _ => (hq i).1, fun _ _ _ => (hq i).2⟩,
      PlaneModel.isHolomorphicDisk_constDisk _ _⟩ (by
        rwa [show PointCondition.centre = ((⟨1 / 2, by norm_num⟩ : Icc (0 : ℝ) 1).1, 0) from rfl,
          ← GLUB.apply_stripPointIn])
    omega

/-- **Finitely many discs** between two points whose degree falls by two satisfy the condition. -/
theorem finite_members (hxz : deg x - deg z = 2) :
    {u | IsDiscBetween Tα Tβ J x z u ∧ stripForm u PointCondition.centre ∈ h.fibre c}.Finite := by
  have he := hL.isClosedEmbedding.isEmbedding
  have : T2Space X := he.t2Space
  by_contra hinf
  let f := Set.Infinite.natEmbedding _ hinf
  obtain ⟨j, hj, m, q, v, t, k, rfl, rfl, hm, hv, hk, ht, hlim⟩ :=
    hL.exists_marked_chain hp hp' hreg h hc hr (u := fun n => (f n).1) (fun n => (f n).2.1)
      fun n => (f n).2.2
  obtain rfl : m = 1 := by have := k.isLt; omega
  obtain rfl : k = 0 := Subsingleton.elim _ _
  have hlim' := hlim.tendsto_translate he.isInducing
  simp only [ht, FarFloer.Signs.translate_zero_eq] at hlim'
  obtain ⟨n, hn, hdeg⟩ := hreg _ _ _ (hv 0).1
  obtain rfl : n = 0 + 2 := by
    have : (n : ℤ) = 2 := hdeg.trans hxz
    omega
  obtain ⟨Φ, hΦ⟩ := h.exists_chart hL.straight hL.tamedPath hp hp' (hreg.hasFredholmDiscs hp hp')
    ⟨v 0, (hv 0).1, hk⟩ hn (hr _ _ _ (hv 0).1 hk)
  have hev := (tendsto_nhdsWithin_iff.2 ⟨hlim', Eventually.of_forall fun n =>
    (f (j n)).2⟩).eventually (TR.isolated_of_chart Φ hΦ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact (hj N.lt_succ_self).ne (f.injective (Subtype.ext
    ((hN N le_rfl).trans (hN (N + 1) (Nat.le_succ N)).symm)))

/-- **Breaking with a condition.**  A sequence of discs with the condition whose degree falls by
three subconverges or breaks into a rigid disc and a disc with the condition. -/
theorem exists_tendsto_or_isSplicedAt (hx : x ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    (hxz : deg x - deg z = 3) {χ : WhitneyClass Tα Tβ x z} (w : ℕ → h.members J c χ) :
    (∃ q, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun n => w (k n)) atTop (𝓝 q)) ∨
    ∃ y u v, ∃ hu : IsDiscBetween Tα Tβ J x y u, ∃ hv : IsDiscBetween Tα Tβ J y z v,
      χ = juxtapose (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩) ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧
        ((deg x - deg y = 1 ∧ deg y - deg z = 2 ∧ stripForm v PointCondition.centre ∈ h.fibre c ∧
          ∀ ε > 0, ∀ᶠ n in atTop, ∃ r, GLUB.IsSplicedAt (GLUB.stripCurve e u)
            (GLUB.stripCurve e v) ε r 0 (GLUB.stripCurve e (w (k n)).1)) ∨
        deg x - deg y = 2 ∧ deg y - deg z = 1 ∧ stripForm u PointCondition.centre ∈ h.fibre c ∧
          ∀ ε > 0, ∀ᶠ n in atTop, ∃ r, GLUB.IsSplicedAt (GLUB.stripCurve e u)
            (GLUB.stripCurve e v) ε 0 r (GLUB.stripCurve e (w (k n)).1)) := by
  have he := hL.isClosedEmbedding.isEmbedding
  have : T2Space X := he.t2Space
  have hmem := fun {u : C(closedBall (0 : ℂ) 1, X)} =>
    mem_moduliSpace_iff (u := u) hL.tamedPath.1 hx hz (φ := χ)
  choose hw hφ using fun n => hmem.1 (w n).2.1
  obtain ⟨j, hj, m, q, v, t, k, rfl, rfl, hm, hv, hk, ht, hlim⟩ :=
    hL.exists_marked_chain hp hp' hreg h hc hr hw fun n => (w n).2.2
  have hk2 := hL.add_two_le hreg h hr (hv k).1 hk
  match m, k with
  | 1, 0 =>
    have hlim' := hlim.tendsto_translate he.isInducing
    simp only [ht, FarFloer.Signs.translate_zero_eq] at hlim'
    obtain ⟨n, hn⟩ :=
      (hlim'.eventually (hL.straight.eventually_mk_eq hL.tamedPath (hv 0).1)).exists
    have hvφ := hmem.2 ⟨(hv 0).1, (hn (hw (j n)).isWhitneyDisk).symm.trans (hφ (j n))⟩
    exact Or.inl ⟨⟨v 0, hvφ, hk⟩, j, hj, tendsto_subtype_rng.2 hlim'⟩
  | 2, k =>
    have hnear := fun {ε : ℝ} (hε : 0 < ε) => GLUA.eventually_isSplicedAt_of_isChainLimit hlim
      (f₁ := GLUB.stripCurve e (v 0)) (f₂ := GLUB.stripCurve e (v 1)) (r₁ := 0) (r₂ := 0)
      (fun s t => by rw [add_zero]; exact congrArg e (GLUB.apply_stripPointIn _ s t))
      (fun s t => by rw [add_zero]; exact congrArg e (GLUB.apply_stripPointIn _ s t)) hε
    have hcurve : ∀ n, GLUB.stripCurve e (w (j n)).1 = fun (s : Icc (0 : ℝ) 1) t =>
        e (stripForm (w (j n)).1 (↑s, t)) := fun n =>
      funext fun s => funext fun t => congrArg e (GLUB.apply_stripPointIn _ s t)
    have h₀ : deg (q 1) < deg (q 0) := (hv 0).2
    have h₁ : deg (q (Fin.last 2)) < deg (q 1) := (hv 1).2
    refine Or.inr ⟨q 1, v 0, v 1, (hv 0).1, (hv 1).1, ?_, j, hj, ?_⟩
    · obtain ⟨ε, hε, H⟩ :=
        hL.straight.exists_forall_mk_eq_juxtapose hL.tamedPath he (hv 0).1 (hv 1).1
      obtain ⟨n, hn⟩ := (hnear hε).exists
      exact (hφ (j n)).symm.trans (H _ _ _ _ ((hcurve n).symm ▸ hn))
    · obtain rfl | rfl : k = 1 ∨ k = 0 := by omega
      · have hk' : deg (q (Fin.last 2)) + 2 ≤ deg (q 1) := hk2
        refine Or.inl ⟨by omega, by omega, hk, fun ε hε => ?_⟩
        filter_upwards [hnear hε] with n hn
        rw [ht n] at hn
        exact ⟨_, hcurve n ▸ (add_zero (0 : ℝ) ▸ hn)⟩
      · have hk' : deg (q 1) + 2 ≤ deg (q 0) := hk2
        refine Or.inr ⟨by omega, by omega, hk, fun ε hε => ?_⟩
        filter_upwards [hnear hε] with n hn
        rw [ht n] at hn
        exact ⟨_, hcurve n ▸ (add_zero (0 : ℝ) ▸ hn)⟩
  | m + 3, k => omega

end IsConfinedPair

end SeidelSmith
