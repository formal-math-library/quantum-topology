/-
A closed cochain along the two edges of a strip which holds one puncture.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Lambda.Relation
import Canon.Lemmas.FloerAnalysis.CLS.CirclePosition
import Canon.Lemmas.FloerAnalysis.CLS.Sides
import Canon.Lemmas.FloerAnalysis.SURG.BandVelocity

/-!
# One puncture in a strip

In band coordinates of orientation `o` let the strip between two lines hold one of the finitely
many points left out of a surface.  The lines bound the strip, so the values of a closed cochain on
them differ by `o` times its value round that point.

## Main results

* `FloerTheory.NegativeDefinite.loopValue_lines_sub`: the difference.
-/

open Set Function Metric Filter AlgebraicTopology FloerAnalysis FloerAnalysis.Isotopy HeegaardFloer
  HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {Γ : ℝ × ℝ → S} (hΓ : IsBand Γ)
include hΓ

omit [RiemannSurface S] [CompactSpace S] in
/-- The open strips are open. -/
theorem isOpen_image_strip {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) :
    IsOpen (Γ '' (univ ×ˢ Ioo a b)) :=
  (isBandSystem (n := Unit) (G := fun _ => Γ) (fun _ => hΓ)
    fun _ _ _ _ _ _ _ => rfl).isOpen_image ()
    _ (isOpen_univ.prod isOpen_Ioo) (prod_mono subset_rfl (Ioo_subset_Ioo ha hb))

omit [RiemannSurface S] [CompactSpace S] in
/-- The closed strips are compact. -/
theorem isCompact_image_strip (a b : ℝ) : IsCompact (Γ '' (univ ×ˢ Icc a b)) := by
  have e : Γ '' (univ ×ˢ Icc a b) = Γ '' (Icc 0 (2 * π) ×ˢ Icc a b) := by
    refine subset_antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl))
    rintro _ ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩
    have hp : Periodic (fun u => Γ (u, y)) (2 * π) := fun u => hΓ.periodic u y
    obtain ⟨u, hu, he⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos t
    exact ⟨(u, y), ⟨Ico_subset_Icc_self hu, hy⟩, he.symm⟩
  rw [e]
  exact (isCompact_Icc.prod isCompact_Icc).image hΓ.contMDiff.continuous

/-- **The difference along the edges of a strip with one puncture.** -/
theorem loopValue_lines_sub {o : ℤ} (ho : o = 1 ∨ o = -1)
    (hor : ∀ p : ℝ × ℝ, |p.2| < 1 →
      0 < (o : ℝ) * (conj (bandDeriv Γ p (1, 0)) * bandDeriv Γ p (0, 1)).im)
    {d : ℝ} (hd0 : 0 < d) (hd : d < 1) {E : Finset S} {q : S} (hq : q ∈ E)
    (hqd : q ∈ Γ '' (univ ×ˢ Ioo (-d) d))
    (hEd : ∀ p ∈ E, p ≠ q → p ∉ Γ '' (univ ×ˢ Icc (-d) d)) {r : S → ℝ}
    (hr : ∀ p ∈ E, 0 < r p ∧ closedBall (chartAt ℂ p p) (r p) ⊆ (chartAt ℂ p).target)
    (hdisj : (E : Set S).PairwiseDisjoint
      fun p => (chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) (r p))
    (hdc : ∀ p ∈ E, ∀ t, Γ (t, -d) ∉ (chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) (r p) ∧
      Γ (t, d) ∉ (chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) (r p))
    {φ : singularCochain ↥(E : Set S)ᶜ ℚ 1} (hφ : singularCoboundary ℚ ↥(E : Set S)ᶜ ℚ 1 φ = 0)
    {γn γp : C(Circle, ↥(E : Set S)ᶜ)} (hγn : ∀ t, (γn (Circle.exp t) : S) = Γ (t, -d))
    (hγp : ∀ t, (γp (Circle.exp t) : S) = Γ (t, d)) {ρ : E → C(Circle, ↥(E : Set S)ᶜ)}
    (hρ : ∀ (p : E) z, (ρ p z : S) = coordCircle (p : S) (r p) z) :
    loopValue φ γn - loopValue φ γp = (o : ℚ) * loopValue φ (ρ ⟨q, hq⟩) := by
  classical
  set c : Bool → Circle → S := fun b z => if b then (γp z : S) else γn z with hcdef
  set h : Bool → ℝ := fun b => if b then d else -d with hhdef
  have hch : ∀ b t, c b (Circle.exp t) = Γ (t, h b) := by
    rintro (_ | _) t
    exacts [hγn t, hγp t]
  have hh : ∀ b, |h b| < 1 := by
    rintro (_ | _) <;> simp [hhdef, abs_of_pos hd0, hd]
  have hline : ∀ {t t' : ℝ} {y y' : ℝ}, |y| < 1 → |y'| < 1 → Γ (t, y) = Γ (t', y') → y = y' :=
    fun hy hy' e => (hΓ.injective (_, _) (_, _) hy hy' e).1
  have hcm : ∀ b, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c b (Circle.exp θ) := fun b => by
    simp only [hch b]
    exact (hΓ.contMDiff.comp ((contMDiff_id.prodMk_space contMDiff_const :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (t, h b)))).of_le (by simp)
  have hvel : ∀ b t, velocity (c b) (Circle.exp t) = bandDeriv Γ (t, h b) (1, 0) := fun b t =>
    hΓ.velocity_eq (hcm b) (q := fun u => (u, h b))
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (h b))) (Eventually.of_forall (hch b))
  have hci : ∀ b, Injective (c b) := fun b z z' e => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t', rfl⟩ := Circle.exp_surjective z'
    rw [hch, hch] at e
    obtain ⟨-, k, hk⟩ := hΓ.injective _ _ (hh b) (hh b) e
    exact Circle.exp_eq_exp.2 ⟨k, by simp only at hk; linarith⟩
  have hv0 : ∀ b z, velocity (c b) z ≠ 0 := fun b z e => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have := hor (t, h b) (hh b)
    rw [← hvel, e] at this
    simp at this
  have hdisc : ∀ z z', c false z ≠ c true z' := fun z z' e => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t', rfl⟩ := Circle.exp_surjective z'
    rw [hch, hch] at e
    have := hline (hh false) (hh true) e
    simp only [hhdef, Bool.false_eq_true, ↓reduceIte] at this
    linarith
  have harr : IsArrangement c := by
    refine ⟨hci, hcm, hv0, ?_⟩
    rintro (_ | _) (_ | _) hne
    exacts [absurd rfl hne, finite_empty.subset fun p hp => by
      obtain ⟨⟨z, rfl⟩, z', e⟩ := hp; exact hdisc z z' e.symm, finite_empty.subset fun p hp => by
      obtain ⟨⟨z, rfl⟩, z', e⟩ := hp; exact hdisc z' z e, absurd rfl hne]
  -- the indicator of the strip
  set W : Set S := Γ '' (univ ×ˢ Ioo (-d) d) with hW
  set g : S → ℤ := fun p => if p ∈ W then 1 else 0 with hgdef
  have hWo : IsOpen W := isOpen_image_strip hΓ (by linarith) hd.le
  have hWc : IsClosed (Γ '' (univ ×ˢ Icc (-d) d)) := (isCompact_image_strip hΓ _ _).isClosed
  have hedge : ∀ p ∈ Γ '' (univ ×ˢ Icc (-d) d), p ∉ W → ∃ b, p ∈ range (c b) := by
    rintro _ ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ hW'
    rcases hy.1.eq_or_lt with e | e
    · exact ⟨false, Circle.exp t, by rw [hch]; simp [hhdef, e]⟩
    rcases hy.2.eq_or_lt with e' | e'
    · simp only at e'
      exact ⟨true, Circle.exp t, by rw [hch]; simp [hhdef, e']⟩
    · exact absurd ⟨(t, y), ⟨mem_univ _, e, e'⟩, rfl⟩ hW'
  have hloc : ∀ p ∉ ⋃ b, range (c b), ∀ᶠ p' in 𝓝 p, g p' = g p := fun p hp => by
    by_cases hpW : p ∈ W
    · filter_upwards [hWo.mem_nhds hpW] with p' hp'
      simp [hgdef, hpW, hp']
    · have hpK : p ∉ Γ '' (univ ×ˢ Icc (-d) d) := fun hK => by
        obtain ⟨b, hb⟩ := hedge p hK hpW
        exact hp (mem_iUnion.2 ⟨b, hb⟩)
      filter_upwards [hWc.isOpen_compl.mem_nhds hpK] with p' hp'
      simp [hgdef, hpW, show p' ∉ W from fun hh' =>
        hp' (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) hh')]
  have hjump : ∀ b θ, HasJump g (c b) θ (if b then -o else o) := fun b θ => by
    have hmem : c b (Circle.exp θ) ∈ (chartAt ℂ (c b (Circle.exp θ))).source := mem_chart_source ℂ _
    have hev : ∀ᶠ y in 𝓝 (c b (Circle.exp θ)), y ∉ range (c b) → ∀ᶠ z in 𝓝 y, g z = g y := by
      have hco : (range (c !b))ᶜ ∈ 𝓝 (c b (Circle.exp θ)) := by
        refine
          ((isCompact_range (show Continuous (c !b) from ?_)).isClosed.isOpen_compl.mem_nhds ?_)
        · exact isQuotientMap_exp.continuous_iff.2 (hcm !b).continuous
        · rintro ⟨z, e⟩
          cases b
          exacts [hdisc _ _ e.symm, hdisc _ _ e]
      filter_upwards [hco] with y hy hyb
      refine hloc y fun hu => ?_
      obtain ⟨b', hb'⟩ := mem_iUnion.1 hu
      cases b <;> cases b'
      exacts [hyb hb', hy hb', hy hb', hyb hb']
    obtain ⟨n, -, hn⟩ := exists_eventually_hasJump (hci b) (hcm b) (hv0 b) hmem hev
    obtain ⟨hJ, hpath⟩ := hn.self_of_nhds
    set σ : ℝ → S := fun ε => Γ (θ, h b + ε) with hσ
    have hσ0 : σ 0 = c b (Circle.exp θ) := by simp [hσ, hch]
    have hσd : HasDerivAt (fun ε => chartAt ℂ (c b (Circle.exp θ)) (σ ε))
        (bandDeriv Γ (θ, h b) (0, 1)) 0 := by
      rw [hch]
      exact (hΓ.hasFDerivAt_bandDeriv (θ, h b)).comp_hasDerivAt_of_eq (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) θ).prodMk ((hasDerivAt_id (0 : ℝ)).const_add (h b))) (by simp)
    have hsign : 0 < (o : ℝ) * (conj (coordVelocity (c b) (c b (Circle.exp θ)) (Circle.exp θ)) *
        bandDeriv Γ (θ, h b) (0, 1)).im := by
      rw [coordVelocity, tangentCoordChange_self (mem_extChartAt_source _), hvel]
      exact hor (θ, h b) (hh b)
    have hval : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g (σ ε) - g (σ (-ε)) = if b then -1 else 1 := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min d (1 - d) from lt_min hd0 (by linarith))]
        with ε hε
      have hd1 : ε < d := hε.2.trans_le (min_le_left _ _)
      have hd2 : ε < 1 - d := hε.2.trans_le (min_le_right _ _)
      have key : ∀ y, |y| < 1 → (Γ (θ, y) ∈ W ↔ y ∈ Ioo (-d) d) := fun y hy =>
        ⟨fun ⟨⟨t, y'⟩, ⟨_, hy'⟩, e⟩ => hline (t := t) (t' := θ)
          (abs_lt.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩) hy e ▸ hy',
          fun hy' => ⟨(θ, y), ⟨mem_univ _, hy'⟩, rfl⟩⟩
      have hg : ∀ y, |y| < 1 → g (Γ (θ, y)) = if y ∈ Ioo (-d) d then 1 else 0 := fun y hy => by
        simp only [hgdef, key y hy]
      cases b <;> simp only [hσ, hhdef, Bool.false_eq_true, ↓reduceIte]
      · rw [hg _ (abs_lt.2 ⟨by linarith [hε.1], by linarith [hε.1]⟩),
          hg _ (abs_lt.2 ⟨by linarith, by linarith [hε.1]⟩),
          if_pos ⟨by linarith [hε.1], by linarith⟩,
          if_neg fun h' => by linarith [h'.1, hε.1]]
        norm_num
      · rw [hg _ (abs_lt.2 ⟨by linarith [hε.1], by linarith⟩),
          hg _ (abs_lt.2 ⟨by linarith [hε.1], by linarith [hε.1]⟩),
          if_neg fun h' => by linarith [h'.2, hε.1], if_pos ⟨by linarith, by linarith [hε.1]⟩]
        norm_num
    obtain ⟨hpos, hneg⟩ := hpath σ hσ0
      (hΓ.contMDiff.continuous.comp
        (by fun_prop : Continuous fun ε : ℝ => (θ, h b + ε))).continuousAt
      _ hσd
    have hn' : n = if b then -o else o := by
      rcases ho with rfl | rfl
      · obtain ⟨ε, h1, h2⟩ := ((hpos (by simpa using hsign)).and hval).exists
        rw [← h1, h2]
      · obtain ⟨ε, h1, h2⟩ := ((hneg (by simpa using hsign)).and hval).exists
        rw [← neg_neg n, ← h1, h2]
        cases b <;> norm_num
    exact hn' ▸ hJ
  have hrel := sum_jump_loopValue_eq harr hloc (fun b θ _ => hjump b θ) hr hdisj
    (fun p hp b => disjoint_left.2 fun y hy ⟨z, hz⟩ => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [hch] at hz
      cases b
      exacts [(hdc p hp t).1 (hz ▸ hy), (hdc p hp t).2 (hz ▸ hy)])
    hφ (γ := fun b => if b then γp else γn) (by rintro (_ | _) z <;> rfl) hρ
  rw [Fintype.sum_bool, Finset.sum_eq_single_of_mem ⟨q, hq⟩ (Finset.mem_univ _) fun p _ hp => by
    have : (p : S) ∉ W := fun h' => hEd p p.2 (fun e => hp (Subtype.ext e))
      (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) h')
    simp [hgdef, this]] at hrel
  simp only [hgdef, show q ∈ W from hqd, ↓reduceIte, one_smul, Bool.false_eq_true,
    zsmul_eq_mul, Int.cast_neg] at hrel
  rcases ho with rfl | rfl <;> push_cast at hrel ⊢ <;> linarith

end FloerTheory.NegativeDefinite

end
