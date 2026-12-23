/-
Discs with two positive chords over a thin knot whose strands rest near one slice.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.RestTurns

/-!
# Products over strands at rest

Near one slice the strands of a thin knot rest at points of which, of any three, the middle one is
outside of the line through the two others.  Then a disc of the quadric with a chord from the centre
to the knot at this slice and a chord back to the centre has at most one short chord between them.

## Main results

* `KnotContact.IsEdgedPath.isSineLift_edge`: a disc with an edge on the fibre as a sine, which is
  real on the edge.
* `KnotContact.Thin.exists_margin_of_rest_mixed`
-/

open Filter Set Braid Braid.ClosedBraid
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- The third coordinate of a disc with an edge on the fibre as a sine, which is real on the
edge. -/
theorem IsEdgedPath.isSineLift_edge {w : ℂ → Fin 3 → ℂ} {l : ℕ} {x : Fin (l + 1) → ℝ}
    {Q : (Fin 3 → ℝ) → Fin 3 → ℂ} {lift : ℝ → Fin 3 → ℝ} {s t : Fin (l + 1) → Fin 3 → ℝ}
    (h : IsEdgedPath w x Q lift s t) (hw : ∀ y ∈ upperHalf, ∑ i, w y i ^ 2 = 1)
    {Λ : (Fin 3 → ℝ) → ℂ} (hΛ : Continuous Λ) (hQ : ∀ v, Q v 2 = Complex.sin (Λ v)) :
    IsSineLift (fun z => w z 2) x
      (fun y => if y < x (Fin.last l) then Λ (lift y) else (Real.arcsin (w y 2).re : ℂ))
      (Fin.snoc (fun j => Λ (s j)) (Real.arcsin (Q (t (Fin.last l)) 2).re : ℂ) : Fin (l + 2) → ℂ)
      (Fin.snoc (fun j => Λ (t j)) (Real.arcsin (Q (s 0) 2).re : ℂ) : Fin (l + 2) → ℂ) := by
  have hle (i) : x i ≤ x (Fin.last l) := h.strictMono.monotone (Fin.le_last i)
  have hcont : ContinuousOn (fun z => w z 2) upperHalf :=
    (continuous_apply 2).comp_continuousOn h.continuousOn
  have harcsin : Continuous fun a : ℂ => (Real.arcsin a.re : ℂ) := by fun_prop
  have hedge : Continuous fun y : ℝ => (Real.arcsin (w y 2).re : ℂ) :=
    harcsin.comp (hcont.comp_continuous Complex.continuous_ofReal ofReal_mem_upperHalf)
  have hlift := h.toIsLeftPath.comp hΛ
  have heq {F : Filter ℝ} {c : ℂ} (hF : ∀ᶠ y in F, y < x (Fin.last l))
      (h1 : Tendsto (fun y => Λ (lift y)) F (𝓝 c)) : Tendsto (fun y =>
        if y < x (Fin.last l) then Λ (lift y) else (Real.arcsin (w y 2).re : ℂ)) F (𝓝 c) :=
    h1.congr' (hF.mono fun y hy => (if_pos hy).symm)
  have heq' {F : Filter ℝ} {c : ℂ} (hF : ∀ᶠ y in F, x (Fin.last l) < y)
      (h1 : Tendsto (fun y : ℝ => (Real.arcsin (w y 2).re : ℂ)) F (𝓝 c)) : Tendsto (fun y =>
        if y < x (Fin.last l) then Λ (lift y) else (Real.arcsin (w y 2).re : ℂ)) F (𝓝 c) :=
    h1.congr' (hF.mono fun y hy => (if_neg hy.not_gt).symm)
  exact {
    strictMono := h.strictMono
    continuousOn := hcont
    differentiableOn := differentiableOn_pi.1 h.differentiableOn 2
    tendsto := (hQ (s 0)).symm ▸ ((continuous_apply 2).tendsto _).comp h.tendsto
    continuousAt := fun y hy => by
      rcases lt_or_gt_of_ne (hy (Fin.last l)) with h1 | h1
      · rw [ContinuousAt, if_pos h1]
        exact heq (eventually_lt_nhds h1) (hlift.continuousAt y h1 hy)
      · rw [ContinuousAt, if_neg h1.not_gt]
        exact heq' (eventually_gt_nhds h1) (hedge.tendsto y)
    sin_eq := fun y hy => by
      split_ifs with h1
      · rw [h.eq y h1 hy, hQ]
      · have h2 (i) : w y i = (w y i).re :=
          Complex.ext rfl (by simpa using h.im_eq_zero y (not_lt.1 h1) i)
        have h3 := hw y (ofReal_mem_upperHalf y)
        rw [Fin.sum_univ_three, h2 0, h2 1, h2 2] at h3
        have h4 : (w y 0).re ^ 2 + (w y 1).re ^ 2 + (w y 2).re ^ 2 = 1 := by exact_mod_cast h3
        have h5 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2
          (show (w y 2).re * (w y 2).re ≤ 1 by nlinarith))
        rw [← Complex.ofReal_sin, Real.sin_arcsin h5.1 h5.2, ← h2]
    tendsto_atBot := heq (eventually_lt_atBot _) hlift.tendsto_atBot
    tendsto_atTop := by
      rw [Fin.snoc_last]
      exact heq' (eventually_gt_atTop _) ((harcsin.tendsto _).comp
        ((((continuous_apply 2).tendsto _).comp h.tendsto).comp
          (tendsto_ofReal_cocompact tendsto_abs_atTop_atTop)))
    tendsto_left := fun i => by
      rw [Fin.snoc_castSucc]
      exact heq (by
        filter_upwards [self_mem_nhdsWithin] with y (hy : y < x i) using hy.trans_le (hle i))
        (hlift.tendsto_left i)
    tendsto_right := fun i => by
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, Fin.snoc_last, ← h.eq_cut]
        exact heq' self_mem_nhdsWithin ((hedge.tendsto _).mono_left nhdsWithin_le_nhds)
      | cast i =>
        rw [Fin.succ_castSucc, Fin.snoc_castSucc]
        exact heq (nhdsWithin_le_nhds (eventually_lt_nhds
          (h.strictMono (Fin.castSucc_lt_last i)))) (hlift.tendsto_right i) }

namespace Thin

open Compactness (Chord stripCylinder)

variable {n m : ℕ}

/-- The covectors at the ends of chords to and from the origin are nearly level. -/
theorem IsSteep.eventually_level_end (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      ∀ (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K 0) (Θ : (Fin 3 → ℝ) → ℝ),
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ (c : LinkChord K 0) (b : Bool), (if b then c.IsFromKnot else c.IsToKnot) →
      ∀ f : S.FramedChord, f.IsOver (c.cylinder b) → ∀ A : Fin 3 → ℤ, ∃ ψ, |ψ| < δ ∧
        ∃ k : ℤ, Θ (f.left + turns A) = (bif b then Real.pi - ψ else ψ) + 2 * Real.pi * k := by
  filter_upwards [IsSteep.eventually_level (n := n) (m := m) C hδ]
    with ε hlevel ρ r z h K i₀ hK S Θ hΘ c b hc f hf A
  have hne {q : Phase} (hq : q ∈ unitConormal K) : q.1 ≠ 0 := fun h0 => by
    obtain ⟨s, hs, -⟩ := hq
    exact S.ne s (hs.trans h0)
  have hnorm : ‖c.start.2‖ = 1 := (Chord.ofLinkChord c).norm_start
  have h1 := hf.curve_ends.1
  have h2 := fun h0 => (f.torusPoint_left h0 A).trans h1
  have h3 := hΘ (f.left + turns A)
  rw [h1] at h2
  cases b
  · have h2 := h2 (hne hc.2)
    have h4 : c.finish.1 = c.length • c.finish.2 := by
      show c.start.1 + c.length • c.start.2 = _
      rw [hc.1.1, zero_add]
      rfl
    rw [h2] at h3
    exact (hlevel h i₀ _ _ _ _ hnorm h3
      (((hK _).symm.trans (congrArg Prod.fst h2)).trans h4)).1 c.length_pos
  · have h2 := h2 (hne hc.1)
    have h4 : c.start.1 = -c.length • c.start.2 := by
      have h5 : c.start.1 + c.length • c.start.2 = 0 := hc.2.1
      rw [neg_smul, eq_neg_iff_add_eq_zero, h5]
    rw [h2] at h3
    exact (hlevel h i₀ _ _ _ _ hnorm h3
      (((hK _).symm.trans (congrArg Prod.fst h2)).trans h4)).2 (neg_neg_of_pos c.length_pos)

variable {y : Fin n → ℂ}

/-- **Products over strands at rest have at most one short chord.**  Near the slice `θ₀` the strands
rest at the points `y i`, up to small common waves, and of any three strands the middle one is
outside of the line through the two others.  A disc of the quadric with a chord from the origin to
the knot at this slice, a chord back to the origin, and short ones between them has at most one
short chord, which goes up or down as the covector turns, and the covector does not turn back on any
arc. -/
theorem exists_margin_of_rest_mixed (hy : Function.Injective fun i => (y i).im)
    (hout : ∀ i j l, (y i).im < (y j).im → (y j).im < (y l).im →
      0 < ((y i - y j) * star (y l - y j)).im) :
    ∃ η > 0, ∀ {m : ℕ} (_ : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ} (_ : ContDiff ℝ ∞ k₀)
      (_ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (_ : ∀ a ≤ 4, k₀ a = 1), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} (_ : IsSteep m C ρ r z) {θ₀ : ℝ}
        {B s₀ : ℝ → ℝ}
        (_ : ∀ θ ∈ Icc (θ₀ - 2 * Real.pi / m) (θ₀ + 2 * Real.pi / m),
          |B θ| ≤ η ∧ |s₀ θ - 1| ≤ η ∧ ∀ i, (r i θ + z i θ * Complex.I : ℂ) = B θ + s₀ θ * y i)
        (_ : ∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0)
        (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K 0) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ (l : ℕ) (x : Fin (l + 1) → ℝ) (u : ℂ → Phase) (c : LinkChord K 0)
        (e : Fin (l + 1) → LinkChord K 0) (b : Fin (l + 1) → Bool),
      IsDisc (conormalCone K ∪ fibreCone 0) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (c.cylinder false) (fun i => (e i).cylinder (b i)) →
      c.IsToKnot →
      (∀ i : Fin l, (e i.castSucc).IsPure ∧ b i.castSucc = false ∧ (e i.castSucc).length < 1) →
      b (Fin.last l) = true → (e (Fin.last l)).IsFromKnot →
      ∀ (f : S.FramedChord) (g : Fin (l + 1) → S.FramedChord) (A : Fin (l + 2) → Fin 3 → ℤ),
      f.IsOver (c.cylinder false) → (∀ i, (g i).IsOver ((e i).cylinder (b i))) →
      S.HasClasses u x g f A → ∀ s t : Fin (l + 1) → Fin 3 → ℝ,
      s = Fin.cons f.left (fun i : Fin l => (g i.castSucc).right) →
      t = (fun j => (g j).left + turns (A j.castSucc)) →
      ∑ j, n * (t j 0 - s j 0) = 0 → (∃ q : ℤ, n * s 0 0 = θ₀ + 2 * Real.pi * q) → ∀ δ : ℤˣ,
      |∑ j, (Θ (t j) - Θ (s j)) - δ * Real.pi| < 1 →
        l ≤ 1 ∧ (∀ i : Fin l, 0 < δ * (e i.castSucc).start.2 2) ∧
          ∀ j, 0 < δ * (Θ (t j) - Θ (s j)) := by
  obtain ⟨η, hη, H⟩ := exists_margin_of_isSineLift hy hout
  obtain ⟨M, hM0, hM⟩ : ∃ M ≥ 0, ∀ i, ‖y i‖ ≤ M :=
    ⟨∑ i, ‖y i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun i =>
      Finset.single_le_sum (f := fun i => ‖y i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)⟩
  refine ⟨min (η / (1 + M)) (1 / 2), lt_min (by positivity) (by norm_num),
    fun {m} hm C {k₀} hk hk₀ h1 => ?_⟩
  obtain ⟨D, hD⟩ := IsSteep.eventually_mixed_turns (n := n) hm C hk hk₀ h1
  filter_upwards [hD, H D, IsSteep.eventually_places hm C hM,
    IsSteep.eventually_level_end (n := n) (m := m) C (lt_min hη one_pos)]
    with ε hturn hmargin hplaces hlevel ρ r z h θ₀ B s₀ hrest hcrit K i₀ hK S Θ hΘ hΘ' l x u c e b
      hu hc he hb hlast f g A hf hg hA s t hs ht hsum hstart δ hδ
  obtain ⟨w, lift, Λ, Ψ, hw, hang, hst, hw1, hΛ, -, hshort, -, σ, hpart⟩ :=
    hturn h hcrit K i₀ hK S Θ hΘ hΘ' l x u c e b hu hc (fun i => ⟨(he i).1, (he i).2.1⟩)
      (by simpa [hb] using hlast) f g A hf hg hA s t hs ht
  obtain ⟨σ', -, -, hends, -⟩ := hshort hb fun i => (he i).2.2
  have hover (i : Fin l) : (g i.castSucc).IsOver (stripCylinder
      (.ofReebChord ((e i.castSucc).toReebChord (he i).1), false)) := by
    have h2 := hg i.castSucc
    rwa [(he i).2.1] at h2
  obtain ⟨hclose, cc, Q, hQ, hcc, hcorner⟩ := hplaces h K 0 i₀ hK S Θ hΘ hΘ'
    (fun i => .ofReebChord ((e i.castSucc).toReebChord (he i).1)) (fun i => g i.castSucc) hover
    (fun i => (he i).2.2) (fun i => A i.castSucc.castSucc) (s := s) (t := t)
    (fun i => by rw [hs, Fin.cons_succ]) (fun i => by rw [ht]) (min_le_right _ _) hrest hstart
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hstep : Real.pi / (2 * m) + 1 / (4 * m) ≤ 2 * Real.pi / m := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hm']
    nlinarith [Real.pi_gt_three, mul_pos hm' hm']
  -- the level ends
  obtain ⟨ψ₀, hψ₀, k₀', hs0⟩ := hlevel h K i₀ hK S Θ hΘ' c false (by simpa using hc) f hf 0
  obtain ⟨ψ₁, hψ₁, k₁, ht1⟩ := hlevel h K i₀ hK S Θ hΘ' (e (Fin.last l)) true (by simpa using hlast)
    (g (Fin.last l)) (hb ▸ hg (Fin.last l)) (A (Fin.last l).castSucc)
  rw [turns_zero, add_zero, cond_false, show f.left = s 0 by rw [hs, Fin.cons_zero]] at hs0
  rw [cond_true, show (g (Fin.last l)).left + turns (A (Fin.last l).castSucc) = t (Fin.last l) by
    rw [ht]] at ht1
  have htotal : |ψ₀ + ∑ i, (Θ (t i) - Θ (s i)) - δ * Real.pi| ≤ η := by
    obtain ⟨N, hN⟩ := exists_int_sum (a := fun j => Θ (s j)) (b := fun j => Θ (t j)) hclose
    have h2 := eq_half_turn (S := ∑ i, (Θ (t i) - Θ (s i))) (ψ := ψ₀ + ψ₁) (N := N + k₁ - k₀')
      (by rw [hN, hs0, ht1]; push_cast; ring)
      ((abs_add_le _ _).trans (by
        linarith [hψ₀.le.trans (min_le_right _ _), hψ₁.le.trans (min_le_right _ _)])) hδ
    rw [h2, show ψ₀ + (δ * Real.pi - (ψ₀ + ψ₁)) - δ * Real.pi = -ψ₁ by ring, abs_neg]
    exact hψ₁.le.trans (min_le_left _ _)
  have hpath (i : Fin (l + 1)) (y' : ℝ) (hy' : y' ∈ cutArc x i.castSucc) :
      ∃ (φ : ℝ) (W : ℂ), ‖W - y (cc i)‖ ≤ η ∧
        ‖(if y' < x (Fin.last l) then Λ (lift y') else (Real.arcsin (w y' 2).re : ℂ)) -
          (φ + Real.arsinh ((1 + ε * W) * Complex.exp (-φ * Complex.I)).im * Complex.I)‖ ≤
            D * ε ^ 2 := by
    have h2 := hy' i
    rw [if_neg (lt_irrefl _)] at h2
    rw [if_pos (h2.trans_le (hu.strictMono.monotone (Fin.le_last i)))]
    have h3 := hpart i y' hy'
    rw [hsum, mul_zero, zero_add, mem_Icc, ← abs_le, abs_mul, ← Int.cast_abs,
      Int.isUnit_iff_abs_eq.1 σ.isUnit, Int.cast_one, one_mul, abs_le] at h3
    have h4 := abs_le.1 ((hang.abs_sub_le (lift y')).trans
      (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)))
    have h5 := hcc i (n * lift y' 0 - Q i * (2 * Real.pi))
      ⟨by linarith [hQ i, h3.1, h4.2], by linarith [hQ i, h3.2, h4.1]⟩
    rw [sub_add_cancel] at h5
    exact ⟨_, _, h5.trans ((le_div_iff₀ (by positivity)).1 (min_le_left _ _)), (hΛ (lift y')).1⟩
  have hreal {v : Fin 3 → ℝ} (hv : Real.sin (2 * m * (n * v 0)) = 0)
      (hv' : (quadricPoint (torusPoint K S.normal (v 0) (v 1)) 2).im = 0) {ψ : ℝ}
      (hψ : |ψ| < min η 1)
      (h2 : ∃ k : ℤ, Θ v = ψ + 2 * Real.pi * k ∨ Θ v = Real.pi - ψ + 2 * Real.pi * k) :
      |Real.arcsin (quadricPoint (torusPoint K S.normal (v 0) (v 1)) 2).re| ≤ η := by
    have h3 : (quadricPoint (torusPoint K S.normal (v 0) (v 1)) 2).re =
        Real.sin (Θ v) * Real.cosh (Λ v).im ∧
        (quadricPoint (torusPoint K S.normal (v 0) (v 1)) 2).im =
          Real.cos (Θ v) * Real.sinh (Λ v).im := by
      rw [hang.eq_sin v, Complex.sin_eq, ((hΛ v).2 hv).1]
      simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
        ← Complex.ofReal_cosh]
    obtain ⟨h4, h5⟩ := lt_min_iff.1 hψ
    have h6 := abs_lt.1 h5
    have h7 : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have h8 : Real.sin (Θ v) = Real.sin ψ ∧ Real.cos (Θ v) ≠ 0 := by
      obtain ⟨k, h2 | h2⟩ := h2 <;>
        rw [h2, mul_comm, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
      · exact ⟨rfl, h7.ne'⟩
      · rw [Real.sin_pi_sub, Real.cos_pi_sub]
        exact ⟨rfl, neg_ne_zero.2 h7.ne'⟩
    rw [h3.1, Real.sinh_eq_zero.1 ((mul_eq_zero.1 (h3.2.symm.trans hv')).resolve_left h8.2),
      Real.cosh_zero, mul_one, h8.1, Real.arcsin_sin (by linarith [Real.pi_gt_three])
        (by linarith [Real.pi_gt_three])]
    exact h4.le
  obtain ⟨h2, h3, h4⟩ := hmargin (hw.isSineLift_edge hw1 hang.continuous.1 hang.eq_sin)
    (Fin.castSucc_injective _) cc δ ψ₀ (hψ₀.le.trans (min_le_left _ _)) hpath
    (fun i => by
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, ((hΛ (s i)).2 (hst i).1).1,
        ((hΛ (t i)).2 (hst i).2).1]
      exact ⟨((hΛ _).2 (hst i).1).2, ((hΛ _).2 (hst i).2).2⟩)
    (fun i hi => by
      induction i using Fin.lastCases with
      | cast i => exact absurd ⟨i, rfl⟩ hi
      | last =>
        rw [Fin.snoc_last, Fin.snoc_last]
        refine ⟨⟨Complex.ofReal_im _, hreal (hst _).2 ?_ hψ₁ ⟨k₁, .inr ht1⟩⟩,
          ⟨Complex.ofReal_im _, hreal (hst 0).1 (hw.im_top_eq_zero 2) hψ₀ ⟨k₀', .inl hs0⟩⟩,
          fun y' hy' => ?_⟩
        · rw [← hw.eq_cut]
          exact hw.im_eq_zero _ le_rfl 2
        · have h2 := hy' (Fin.last l)
          rw [if_pos (Fin.castSucc_lt_last _)] at h2
          rw [if_neg h2.not_gt, Complex.ofReal_im])
    ⟨k₀', by rw [Fin.snoc_castSucc, ((hΛ (s 0)).2 (hst 0).1).1, hs0]; ring⟩
    (by simpa only [Fin.snoc_castSucc, fun i => ((hΛ (s i)).2 (hst i).1).1,
      fun i => ((hΛ (t i)).2 (hst i).2).1] using htotal)
    (fun i => by
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, ((hΛ _).2 (hst _).1).1, ((hΛ _).2 (hst _).2).1]
      exact hclose i) fun i => by
      rw [Fin.snoc_castSucc, ((hΛ _).2 (hst _).1).1]
      have h2 := hends 0 i.castSucc
      have h3 := hends i.succ (Fin.last l)
      have h4 := Finset.sum_add_sum_compl (Finset.Iic i.castSucc) fun j => n * (t j 0 - s j 0)
      rw [show Finset.Icc 0 i.castSucc = Finset.Iic i.castSucc by ext; simp] at h2
      rw [hsum, show (Finset.Iic i.castSucc)ᶜ = Finset.Icc i.succ (Fin.last l) by
        ext; simp [Fin.le_last, Fin.castSucc_lt_iff_succ_le]] at h4
      have h5 : 0 < 1 / (4 * m : ℝ) := by positivity
      refine hcorner i ?_
      obtain rfl | rfl := Int.units_eq_one_or σ' <;> push_cast at h2 h3 <;>
        constructor <;> linarith
  simp only [Fin.snoc_castSucc, fun i => ((hΛ (s i)).2 (hst i).1).1,
    fun i => ((hΛ (t i)).2 (hst i).2).1] at h3 h4
  refine ⟨h2, fun i => ?_, h4⟩
  obtain ⟨a, ha, -, h5⟩ := hΘ' (g i.castSucc).right
  rw [(torusPoint_ends (hover i)).1] at h5
  have h6 := h3 i
  rw [hs, Fin.cons_succ] at h6
  refine (mul_pos ha h6).trans_eq ?_
  rw [mul_left_comm, ← h5]
  rfl

end Thin

end KnotContact

end
