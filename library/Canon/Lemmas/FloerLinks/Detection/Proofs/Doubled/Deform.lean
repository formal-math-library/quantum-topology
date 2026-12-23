/-
Lemmas only: the part between two copies of a sheet is deformed into one of its signed sides.
-/
import Canon.Lemmas.FloerLinks.Detection.Doubled.Carrier
import Canon.Lemmas.FloerLinks.Detection.Doubled.Gauge
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.LoopRetraction
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Between two copies of a sheet

Between two copies of a sheet let one map move along the imaginary part keeping the height, and
near the edge another along the height keeping the imaginary part, both keeping the suture function
there.  Then in the rounded cut the part between the copies is pushed first up to a small height and
then out to the upper copy.  So it is deformed into the side of positive suture function, and the
points of this side are joined in it to the end.

## Main results

* `FloerLinks.Detection.exists_doubledRim`: the place of the upper copy over a height.
* `FloerLinks.Detection.isLoopCarrier_doubled`
-/

open Set

noncomputable section

namespace FloerLinks.Detection

variable {δ ε : ℝ}

/-- The gauge is at most four and positive between the ends. -/
theorem doubledGauge_bounds (hδ : 0 < δ) (hδ₁ : δ ^ 2 ≤ 1) {f : ℝ} (hf : |f| < δ) :
    0 < doubledGauge δ f ∧ doubledGauge δ f ≤ 4 := by
  obtain ⟨a, ⟨ha, haδ⟩, e⟩ : ∃ a, (0 ≤ a ∧ a < δ) ∧ doubledGauge δ a = doubledGauge δ f := by
    rcases le_total 0 f with h | h
    · exact ⟨f, ⟨h, lt_of_abs_lt hf⟩, rfl⟩
    · exact ⟨-f, ⟨neg_nonneg.2 h, (neg_le_abs f).trans_lt hf⟩, doubledGauge_neg δ f⟩
  rw [← e]
  refine ⟨(doubledGauge_self δ).ge.trans_lt (doubledGauge_lt hδ hδ₁ ha haδ le_rfl), ?_⟩
  rcases ha.eq_or_lt with rfl | h
  · exact (doubledGauge_zero hδ.ne').le
  · exact ((doubledGauge_lt hδ hδ₁ le_rfl h haδ.le).trans_eq (doubledGauge_zero hδ.ne')).le

/-- **The upper copy over a height** where the gauge times the height is `ε`. -/
theorem exists_doubledRim (hδ : 0 < δ) (hδ₁ : δ ^ 2 ≤ 1) (hε : 0 < ε) :
    ∃ γ : ℝ → ℝ, ContinuousOn γ (Ici (ε / 4)) ∧ ∀ h, ε / 4 ≤ h →
      (0 ≤ γ h ∧ γ h < δ) ∧ doubledGauge δ (γ h) * h = ε ∧
        ∀ f, |f| < δ → (ε ≤ doubledGauge δ f * h ↔ |f| ≤ γ h) ∧
          (doubledGauge δ f * h = ε ↔ |f| = γ h) := by
  classical
  set U := doubledGauge δ
  have hanti : StrictAntiOn U (Icc 0 δ) := fun a ha b hb hab =>
    doubledGauge_lt hδ hδ₁ ha.1 hab hb.2
  have hsurj : Icc 0 4 ⊆ U '' Icc 0 δ := by
    have := intermediate_value_Icc' hδ.le (continuous_doubledGauge hδ.ne').continuousOn
    rwa [doubledGauge_self, doubledGauge_zero hδ.ne'] at this
  have himg : U '' Icc 0 δ = Icc 0 4 := by
    refine Subset.antisymm (image_subset_iff.2 fun a ha => ?_) hsurj
    refine ⟨(doubledGauge_self δ).ge.trans (hanti.antitoneOn ha (right_mem_Icc.2 hδ.le) ha.2), ?_⟩
    exact (hanti.antitoneOn (left_mem_Icc.2 hδ.le) ha ha.1).trans_eq (doubledGauge_zero hδ.ne')
  have hcont : Continuous fun a : Icc 0 δ => (⟨U a, himg ▸ mem_image_of_mem U a.2⟩ : Icc (0:ℝ) 4) :=
    ((continuous_doubledGauge hδ.ne').comp continuous_subtype_val).subtype_mk _
  let e : Icc 0 δ ≃ Icc (0 : ℝ) 4 := Equiv.ofBijective
    (fun a : Icc 0 δ => (⟨U a, himg ▸ mem_image_of_mem U a.2⟩ : Icc (0 : ℝ) 4))
    ⟨fun a b hab => Subtype.ext (hanti.injOn a.2 b.2 (congrArg Subtype.val hab)),
      fun y => by
        obtain ⟨a, ha, h⟩ := hsurj y.2
        exact ⟨⟨a, ha⟩, Subtype.ext h⟩⟩
  let g : Icc (0 : ℝ) 4 → ℝ := fun y => (e.symm y : ℝ)
  have hg : Continuous g := continuous_subtype_val.comp
    (Continuous.homeoOfEquivCompactToT2 (f := e) hcont).symm.continuous
  have hproj : ∀ h, ε / 4 ≤ h → ε / h ∈ Icc (0 : ℝ) 4 := fun h hh => by
    have h0 : 0 < h := (by linarith : (0 : ℝ) < ε / 4).trans_le hh
    exact ⟨(div_pos hε h0).le, (div_le_iff₀ h0).2 (by linarith)⟩
  refine ⟨fun h => g (projIcc 0 4 (by norm_num) (ε / h)), ?_, fun h hh => ?_⟩
  · refine hg.comp_continuousOn (continuous_projIcc.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun h hh => ?_))
    exact ((by linarith : (0 : ℝ) < ε / 4).trans_le hh).ne'
  have h0 : 0 < h := (by linarith : (0 : ℝ) < ε / 4).trans_le hh
  simp only [projIcc_of_mem _ (hproj h hh)]
  set y : Icc (0 : ℝ) 4 := ⟨ε / h, hproj h hh⟩
  have hmem : g y ∈ Icc 0 δ := (e.symm y).2
  have hU : U (g y) = ε / h := congrArg Subtype.val (e.apply_symm_apply y)
  have hlt : g y < δ := hmem.2.lt_of_ne fun hd => by
    rw [hd, show U δ = 0 from doubledGauge_self δ] at hU
    exact (div_pos hε h0).ne hU
  refine ⟨⟨hmem.1, hlt⟩, by rw [hU, div_mul_cancel₀ _ h0.ne'], fun f hf => ?_⟩
  have hf' : |f| ∈ Icc 0 δ := ⟨abs_nonneg f, hf.le⟩
  have habs : U |f| = U f := by
    rcases abs_choice f with h | h <;> simp [U, h]
  rw [← div_le_iff₀ h0, ← eq_div_iff h0.ne', ← hU, ← habs]
  exact ⟨hanti.le_iff_ge hmem hf', (hanti.injOn.eq_iff hf' hmem)⟩

variable {X : Type*} [TopologicalSpace X]

/-- **Between the copies the positive side carries the loops.** -/
theorem isLoopCarrier_doubled {H f T : X → ℝ} {W Q : Set X} {Φ Ψ : ℝ → X → X} {h₁ B : ℝ}
    (hH : Continuous H) (hf : Continuous f) (hΦ : Continuous fun p : ℝ × X => Φ p.1 p.2)
    (hΨ : Continuous fun p : ℝ × X => Ψ p.1 p.2) (hδ : 0 < δ) (hδ₁ : δ ^ 2 ≤ 1) (hε : 0 < ε)
    (hW : ∀ x ∈ W, 0 ≤ H x ∧ |f x| < δ) (hT : ∀ x ∈ W, |T x| ≤ B)
    (hΦ₀ : ∀ x, Φ 0 x = x) (hΨ₀ : ∀ x, Ψ 0 x = x)
    (hflow : ∀ x ∈ W, ∀ t, |f x + t| < δ → Φ t x ∈ W ∧ f (Φ t x) = f x + t ∧
      H (Φ t x) = H x ∧ (H x ≤ h₁ → T (Φ t x) = T x))
    (hlift : ∀ x ∈ W, H x ≤ h₁ → ∀ d, H x + d ∈ Icc 0 h₁ → Ψ d x ∈ W ∧ f (Ψ d x) = f x ∧
      H (Ψ d x) = H x + d ∧ T (Ψ d x) = T x)
    (hh₁ : ε / 4 ≤ h₁)
    (hbig : ∀ g, 0 ≤ g → g < δ → doubledGauge δ g * h₁ = ε → B < h₁ * doubledSlope δ g)
    (hQ : IsPathConnected Q) (hQW : ∀ x ∈ Q, x ∈ W ∧ ε ≤ doubledGauge δ (f x) * H x)
    (hclosed : ∀ S, IsPreconnected S → (S ∩ Q).Nonempty →
      S ⊆ {x ∈ W | ε ≤ doubledGauge δ (f x) * H x} → S ⊆ Q) :
    IsLoopCarrier Q {x ∈ Q | doubledGauge δ (f x) * H x = ε ∧
      0 ≤ T x + H x * doubledSlope δ (f x)} := by
  set U := doubledGauge δ
  set s := doubledSlope δ
  obtain ⟨γ, hγc, hγ⟩ := exists_doubledRim hδ hδ₁ hε
  have hbd : ∀ x ∈ W, 0 < U (f x) ∧ U (f x) ≤ 4 := fun x hx =>
    doubledGauge_bounds hδ hδ₁ (hW x hx).2
  have hlow : ∀ x ∈ W, ε ≤ U (f x) * H x → ε / 4 ≤ H x := fun x hx h => by
    have := mul_le_mul_of_nonneg_right (hbd x hx).2 (hW x hx).1
    linarith
  -- the rim is higher over higher points, and the slope there is large
  have hγmono : ∀ {h k}, ε / 4 ≤ h → h ≤ k → γ h ≤ γ k := fun {h k} hh hk => by
    obtain ⟨⟨g0, g1⟩, hU, -⟩ := hγ h hh
    obtain ⟨-, -, hiff⟩ := hγ k (hh.trans hk)
    have habs : |γ h| < δ := by rwa [abs_of_nonneg g0]
    have := ((hiff _ habs).1).1 (hU.ge.trans
      (mul_le_mul_of_nonneg_left hk (doubledGauge_bounds hδ hδ₁ habs).1.le))
    rwa [abs_of_nonneg g0] at this
  have hsteep : ∀ h, h₁ ≤ h → B < h * s (γ h) := fun h hh => by
    obtain ⟨⟨a0, a1⟩, hUa, -⟩ := hγ h₁ hh₁
    obtain ⟨⟨b0, b1⟩, -, -⟩ := hγ h (hh₁.trans hh)
    have hs : s (γ h₁) ≤ s (γ h) := by
      rcases b0.eq_or_lt with e | hpos
      · rw [show γ h₁ = γ h from le_antisymm (hγmono hh₁ hh) (e ▸ a0)]
      have hm := mul_doubledSlope_le hδ₁ a0 (hγmono hh₁ hh) b1
      exact le_of_mul_le_mul_left (hm.trans (mul_le_mul_of_nonneg_right (hγmono hh₁ hh)
        (doubledSlope_nonneg hδ₁ b0 b1))) hpos
    exact (hbig _ a0 a1 hUa).trans_le (mul_le_mul hh hs (doubledSlope_nonneg hδ₁ a0 a1)
      ((by linarith : (0 : ℝ) < ε / 4).le.trans (hh₁.trans hh)))
  let a : ℝ → ℝ := fun t => min (2 * t) 1
  let b : ℝ → ℝ := fun t => max (2 * t - 1) 0
  let z : ℝ × X → X := fun p => Ψ (a p.1 * max (h₁ - H p.2) 0) p.2
  let G : ℝ × X → X := fun p => Φ (b p.1 * (γ (H (z p)) - f (z p))) (z p)
  -- the two stages stay between the copies in the cut
  have hstage : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Q, z (t, x) ∈ W ∧ H x ≤ H (z (t, x)) ∧
      ε ≤ U (f (z (t, x))) * H (z (t, x)) ∧ (1 ≤ 2 * t → h₁ ≤ H (z (t, x))) := by
    intro t ht x hx
    obtain ⟨hxW, hxε⟩ := hQW x hx
    have ha : a t ∈ Icc (0 : ℝ) 1 := ⟨le_min (by linarith [ht.1]) zero_le_one, min_le_right _ _⟩
    show Ψ (a t * max (h₁ - H x) 0) x ∈ W ∧ _
    rcases le_total h₁ (H x) with hle | hle
    · have hz : z (t, x) = x := by
        show Ψ (a t * max (h₁ - H x) 0) x = x
        rw [max_eq_right (sub_nonpos.2 hle), mul_zero, hΨ₀]
      rw [hz, max_eq_right (sub_nonpos.2 hle), mul_zero, hΨ₀]
      exact ⟨hxW, le_rfl, hxε, fun _ => hle⟩
    have hd : H x + a t * max (h₁ - H x) 0 ∈ Icc 0 h₁ := by
      rw [max_eq_left (sub_nonneg.2 hle)]
      have h2 := mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.2 hle)
      exact ⟨add_nonneg (hW x hxW).1 (mul_nonneg ha.1 (sub_nonneg.2 hle)), by linarith⟩
    obtain ⟨hzW, hzf, hzH, -⟩ := hlift x hxW hle _ hd
    have hge : H x ≤ H (z (t, x)) := by
      show H x ≤ H (Ψ _ x)
      rw [hzH]
      exact le_add_of_nonneg_right (mul_nonneg ha.1 (le_max_right _ _))
    refine ⟨hzW, hge, ?_, fun h2 => ?_⟩
    · show ε ≤ U (f (Ψ _ x)) * H (Ψ _ x)
      rw [hzf]
      exact hxε.trans (mul_le_mul_of_nonneg_left hge (hbd x hxW).1.le)
    · show h₁ ≤ H (Ψ _ x)
      rw [hzH, show a t = 1 from min_eq_right h2, one_mul, max_eq_left (sub_nonneg.2 hle)]
      linarith
  have hpush : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Q, G (t, x) ∈ W ∧
      ε ≤ U (f (G (t, x))) * H (G (t, x)) ∧ H (G (t, x)) = H (z (t, x)) ∧
        (t = 1 → f (G (t, x)) = γ (H (z (t, x)))) := by
    intro t ht x hx
    obtain ⟨hzW, -, hzε, -⟩ := hstage t ht x hx
    have hh := hlow _ hzW hzε
    obtain ⟨⟨g0, g1⟩, -, hiff⟩ := hγ _ hh
    have hfz := ((hiff _ (hW _ hzW).2).1).1 hzε
    have hb : b t ∈ Icc (0 : ℝ) 1 := ⟨le_max_right _ _, max_le (by linarith [ht.2]) zero_le_one⟩
    set w := z (t, x)
    obtain ⟨hl, hr⟩ := abs_le.1 hfz
    have hnew : |f w + b t * (γ (H w) - f w)| ≤ γ (H w) := by
      have := mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.2 hr)
      have := mul_nonneg hb.1 (sub_nonneg.2 hr)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    obtain ⟨hGW, hGf, hGH, -⟩ := hflow w hzW _ (hnew.trans_lt g1)
    refine ⟨hGW, ?_, hGH, fun h1 => ?_⟩
    · show ε ≤ U (f (Φ _ w)) * H (Φ _ w)
      rw [hGf, hGH]
      exact ((hiff _ (hnew.trans_lt g1)).1).2 hnew
    · show f (Φ _ w) = γ (H w)
      rw [hGf, h1]
      norm_num [b]
  have hzc : Continuous z := hΨ.comp ((((continuous_const.mul continuous_fst).min
    continuous_const).mul ((continuous_const.sub (hH.comp continuous_snd)).max
      continuous_const)).prodMk continuous_snd)
  have hG : ContinuousOn G (Icc 0 1 ×ˢ Q) := by
    refine hΦ.comp_continuousOn (ContinuousOn.prodMk (ContinuousOn.mul ?_ (ContinuousOn.sub ?_ ?_))
      hzc.continuousOn)
    · exact (((continuous_const.mul continuous_fst).sub continuous_const).max
        continuous_const).continuousOn
    · exact hγc.comp (hH.comp hzc).continuousOn fun p hp =>
        hlow _ (hstage p.1 hp.1 p.2 hp.2).1 (hstage p.1 hp.1 p.2 hp.2).2.2.1
    · exact (hf.comp hzc).continuousOn
  have hG0 : ∀ x ∈ Q, G (0, x) = x := fun x _ => by
    simp [G, z, a, b, hΦ₀, hΨ₀]
  have hGQ : MapsTo G (Icc 0 1 ×ˢ Q) Q := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    refine hclosed ((fun r => G (r, x)) '' Icc 0 1) (isPreconnected_Icc.image _
      (hG.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr => ⟨hr, hx⟩))
      ⟨x, ⟨0, left_mem_Icc.2 zero_le_one, hG0 x hx⟩, hx⟩ ?_ ⟨t, ht, rfl⟩
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨(hpush r hr x hx).1, (hpush r hr x hx).2.1⟩
  have hone := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have hfixed : ∀ x ∈ Q, h₁ ≤ H x → f x = γ (H x) → ∀ t, G (t, x) = x := fun x _ hle he t => by
    have hz : z (t, x) = x := by
      show Ψ (a t * max (h₁ - H x) 0) x = x
      rw [max_eq_right (sub_nonpos.2 hle), mul_zero, hΨ₀]
    show Φ (b t * (γ (H (z (t, x))) - f (z (t, x)))) (z (t, x)) = x
    rw [hz, ← he, sub_self, mul_zero, hΦ₀]
  have hend : ∀ x ∈ Q, G (1, x) ∈ Q ∧ h₁ ≤ H (G (1, x)) ∧ f (G (1, x)) = γ (H (G (1, x))) ∧
      U (f (G (1, x))) * H (G (1, x)) = ε ∧ 0 ≤ T (G (1, x)) + H (G (1, x)) * s (f (G (1, x))) := by
    intro x hx
    obtain ⟨hW1, -, hH1, hf1⟩ := hpush 1 hone x hx
    have hle : h₁ ≤ H (G (1, x)) := hH1 ▸ (hstage 1 hone x hx).2.2.2 (by norm_num)
    have he : f (G (1, x)) = γ (H (G (1, x))) := (hf1 rfl).trans (by rw [hH1])
    refine ⟨hGQ ⟨hone, hx⟩, hle, he, by rw [he]; exact (hγ _ (hh₁.trans hle)).2.1, ?_⟩
    rw [he]
    linarith [(abs_le.1 (hT _ hW1)).1, hsteep _ hle]
  set A := {x ∈ Q | doubledGauge δ (f x) * H x = ε ∧ 0 ≤ T x + H x * doubledSlope δ (f x)}
  set top := {x ∈ Q | h₁ ≤ H x ∧ f x = γ (H x) ∧ U (f x) * H x = ε ∧ 0 ≤ T x + H x * s (f x)}
  have htop : top ⊆ A := fun x hx => ⟨hx.1, hx.2.2.2⟩
  have hcomp : ∀ x ∈ Q, connectedComponentIn Q x ⊆ Q := fun x _ => connectedComponentIn_subset Q x
  suffices hjoin : ∀ x ∈ A, ∃ y ∈ top, JoinedIn A x y by
    have hpc := Collar.isPathConnected_inter_of_retraction hG hGQ hG0 hend
      (fun x hx t _ => hfixed x hx.1 hx.2.1 hx.2.2.1 t) htop (fun x hx => hx.1) hjoin hQ
      subset_rfl hcomp
    have hAQ : A ∩ Q = A := inter_eq_left.2 fun x hx => hx.1
    refine ⟨hAQ ▸ hpc, fun a ha p hp => ?_⟩
    obtain ⟨q, hq, F, hF⟩ := Collar.exists_loop_of_retraction hG hGQ hG0 hend
      (fun x hx t _ => hfixed x hx.1 hx.2.1 hx.2.2.1 t) htop (fun x hx => hx.1) hjoin subset_rfl
      hcomp ⟨ha, ha.1⟩ p hp
    exact ⟨q, hAQ ▸ hq, F, hF⟩
  rintro x ⟨hx, hxe, hxs⟩
  obtain ⟨hxW, hxε⟩ := hQW x hx
  obtain ⟨⟨g0, g1⟩, -, hiff⟩ := hγ _ (hlow x hxW hxε)
  have habs : |f x| = γ (H x) := ((hiff _ (hW x hxW).2).2).1 hxe
  rcases le_or_gt h₁ (H x) with hle | hlt
  · -- such a point is on the upper copy
    have he : f x = γ (H x) := by
      rcases abs_choice (f x) with h | h
      · rwa [h] at habs
      · exfalso
        rw [h] at habs
        rw [show f x = -γ (H x) by linarith, doubledSlope_neg] at hxs
        linarith [(abs_le.1 (hT x hxW)).2, hsteep _ hle,
          mul_neg (H x) (doubledSlope δ (γ (H x)))]
    exact ⟨x, ⟨hx, hle, he, hxe, hxs⟩, JoinedIn.refl ⟨hx, hxe, hxs⟩⟩
  obtain ⟨⟨c0, c1⟩, hc, -⟩ := hγ h₁ hh₁
  have hfc : |f x| ≤ γ h₁ := habs ▸ hγmono (hlow x hxW hxε) hlt.le
  obtain ⟨hfl, hfr⟩ := abs_le.1 hfc
  set g : ℝ → ℝ := fun t => f x + t * (γ h₁ - f x)
  set k : ℝ → ℝ := fun t => ε / U (g t)
  let P : ℝ → X := fun t => Φ (g t - f x) (Ψ (k t - H x) x)
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ γ h₁ ∧ f x ≤ g t := fun t ht => by
    have := mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.2 hfr)
    have := mul_nonneg ht.1 (sub_nonneg.2 hfr)
    exact ⟨abs_le.2 ⟨by simp only [g]; linarith, by simp only [g]; linarith⟩,
      by simp only [g]; linarith⟩
  have hk : ∀ t ∈ Icc (0 : ℝ) 1, k t ∈ Icc 0 h₁ ∧ U (g t) * k t = ε := fun t ht => by
    obtain ⟨hgt, -⟩ := hg t ht
    obtain ⟨hU, -⟩ := doubledGauge_bounds hδ hδ₁ (hgt.trans_lt c1)
    refine ⟨⟨(div_pos hε hU).le, ?_⟩, mul_div_cancel₀ _ hU.ne'⟩
    rw [show k t = ε / U (g t) from rfl, div_le_iff₀ hU, mul_comm]
    exact ((hγ h₁ hh₁).2.2 _ (hgt.trans_lt c1)).1.2 hgt
  have hP : ∀ t ∈ Icc (0 : ℝ) 1, P t ∈ W ∧ f (P t) = g t ∧ H (P t) = k t ∧ T (P t) = T x :=
    fun t ht => by
    obtain ⟨hzW, hzf, hzH, hzT⟩ := hlift x hxW hlt.le (k t - H x)
      (by rw [add_sub_cancel]; exact (hk t ht).1)
    rw [add_sub_cancel] at hzH
    obtain ⟨hW', hf', hH', hT'⟩ := hflow _ hzW (g t - f x)
      (by rw [hzf, add_sub_cancel]; exact (hg t ht).1.trans_lt c1)
    exact ⟨hW', hf'.trans (by rw [hzf, add_sub_cancel]), hH'.trans hzH,
      (hT' (hzH.trans_le (hk t ht).1.2)).trans hzT⟩
  have hPA : ∀ t ∈ Icc (0 : ℝ) 1, U (f (P t)) * H (P t) = ε ∧
      0 ≤ T (P t) + H (P t) * s (f (P t)) := fun t ht => by
    obtain ⟨-, hPf, hPH, hPT⟩ := hP t ht
    refine ⟨by rw [hPf, hPH]; exact (hk t ht).2, ?_⟩
    rw [hPf, hPH, hPT]
    have hUx : 0 < U (f x) := (hbd x hxW).1
    have hrat := doubledSlope_div_le hδ hδ₁ (neg_lt.1 ((neg_le_abs _).trans_lt (hW x hxW).2))
      (hg t ht).2 (lt_of_le_of_lt (le_abs_self _) ((hg t ht).1.trans_lt c1))
    have e1 : H x * s (f x) = ε * (s (f x) / U (f x)) := by
      rw [← (hxe : U (f x) * H x = ε)]
      field_simp
      rfl
    have e2 : k t * s (g t) = ε * (s (g t) / U (g t)) := by simp only [k]; ring
    have := mul_le_mul_of_nonneg_left hrat hε.le
    linarith
  have hgc : Continuous g := by fun_prop
  have hkc : ContinuousOn k (Icc 0 1) := continuousOn_const.div
    ((continuous_doubledGauge hδ.ne').comp hgc).continuousOn fun t ht =>
      (doubledGauge_bounds hδ hδ₁ ((hg t ht).1.trans_lt c1)).1.ne'
  have hPc : ContinuousOn P (Icc 0 1) := hΦ.comp_continuousOn
    ((hgc.sub continuous_const).continuousOn.prodMk (hΨ.comp_continuousOn
      ((hkc.sub continuousOn_const).prodMk continuousOn_const)))
  have hzero := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have hP0 : P 0 = x := by
    have hk0 : k 0 = H x := by
      simp only [k, g, zero_mul, add_zero]
      rw [← hxe, mul_div_cancel_left₀ _ (hbd x hxW).1.ne']
    show Φ (g 0 - f x) (Ψ (k 0 - H x) x) = x
    rw [hk0, sub_self, hΨ₀]
    simp [g, hΦ₀]
  have hPQ : ∀ t ∈ Icc (0 : ℝ) 1, P t ∈ Q := fun t ht =>
    hclosed (P '' Icc 0 1) (isPreconnected_Icc.image _ hPc) ⟨x, ⟨0, hzero, hP0⟩, hx⟩
      (by rintro _ ⟨r, hr, rfl⟩; exact ⟨(hP r hr).1, (hPA r hr).1.ge⟩) ⟨t, ht, rfl⟩
  obtain ⟨-, hPf1, hPH1, -⟩ := hP 1 hone
  have hg1 : g 1 = γ h₁ := by simp [g]
  have hk1 : k 1 = h₁ := by
    simp only [k, hg1]
    rw [← hc, mul_div_cancel_left₀ _
      (doubledGauge_bounds hδ hδ₁ (by rwa [abs_of_nonneg c0])).1.ne']
  refine ⟨P 1, ⟨hPQ 1 hone, by rw [hPH1, hk1], by rw [hPf1, hg1, hPH1, hk1], hPA 1 hone⟩, ?_⟩
  refine ⟨⟨⟨fun t => P t, hPc.comp_continuous continuous_subtype_val fun t => t.2⟩, hP0, rfl⟩,
    fun t => ⟨hPQ t t.2, hPA t t.2⟩⟩

end FloerLinks.Detection

end
