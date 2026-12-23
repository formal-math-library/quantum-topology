/-
The row of the basepoint z of a sweep and the points across the first strand of its cluster.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductCut
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductPush
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductThird

/-!
# The row of a sweep

In the row of the basepoint `z`, at the height a quarter, the second curve first comes at the slot
of the window zero, and the band of the push runs along the row there.  So `z` is joined to the
point beside the slot on its side without meeting the lower circles or the families of a sweep, and
that point to the one on the other side meeting only the second family, all fixed by the push.
These two points have the label zero in the third step, except when the finger ends in that window.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.band_eq_windowParam_iff`: the band of the push in the
  row.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_row`: the row and the two points.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.row_label`: their label in the third step.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (abs_wave_le)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
  {F : WindingFrame S (t + 1)} {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ κ ν ρ' : ℝ} {γ δ : Circle → S} {i : ℤ}
  {Z : Set S} {G : ℝ × ℝ → S} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}

/-- **The band of the push in the row of `z`**: at the parameters of the height a quarter it runs
along that height, the angle moving with the height in the band. -/
theorem IsTwistedSystem.band_eq_windowParam_iff
    (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
    (hG : IsCurveBand T ι q
      (stackedLevel (n + q * m) a₀ δ₀ (angleStrands σ (twistLevel q n m a ε (b + c)))) ρ' G)
    {s v : ℝ} (hv : |v| < 1) (k : ℤ) :
    G (windowParam a₀ δ₀ q k (1 / 4), v) = F.band F.μ (s, 1 / 4) ↔
      ∃ l : ℤ, σ (s, 1 / 4) = σ (twistLevel q n m a ε (b + c) ((n + q * m) * k) (1 / 4), 1 / 4) +
        ρ' * v + l * (2 * π) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.second.strands.pos.ne'
  have e := IsAngleStrands.stackedLevel_band (N := n + q * m)
    (A := angleStrands σ (twistLevel q n m a ε (b + c))) (a₀ := a₀) D.second.frame.pos
    D.second.frame.le_one k (θ := 1 / 4) (by norm_num)
  rw [angleStrands_middle (by norm_num)] at e
  rw [← D.second.injective.eq_iff, hG.apply_eq _ hv,
    D.second.frame.level_band (s, 1 / 4) (by norm_num)]
  change torusPoint T _ _ = torusPoint T _ _ ↔ _
  rw [torusPoint_eq_iff, windowParam, mul_div_cancel₀ _ hq, e]
  constructor
  · rintro ⟨-, l, hl⟩
    exact ⟨-l, by push_cast; linarith⟩
  · rintro ⟨l, hl⟩
    exact ⟨⟨k, by ring⟩, -l, by push_cast; linarith⟩

/-- **The row misses** the lower circles, the cores and the two new families. -/
theorem IsTwistedSystem.zRow_notMem
    (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
    (hfree : ∀ j, ∀ y ∈ Icc F.s₀ (F.s₀ + π), y ∉ F.level F.μ j)
    (hκ : 0 ≤ κ) (hν : 0 < ν) (hκν : κ + ν < 1 / 8) {s : ℝ}
    (hs : s ∈ Ico F.s₀ (F.s₀ + π + η))
    (hfix : e (F.band F.μ (s, 1 / 4)) = F.band F.μ (s, 1 / 4)) :
    F.band F.μ (s, 1 / 4) ∉ circleSet F.lower ∪ circleSet F.core ∪ circleSet (dipFamily F κ) ∪
      circleSet (pushedFamily F κ ν e) := by
  have hr : |(1 / 4 : ℝ)| < 1 := by norm_num
  obtain ⟨⟨-, hfp⟩, -, hgp⟩ := moveHeight_spec κ ν F.s₀
  have hm := fun x => moveHeight_mem hκ hν.le hκν F.s₀ x
  have hfb : ∀ x, |dipHeight κ F.s₀ x| < 1 := fun x => (hm x).1.trans (by norm_num)
  have hgb : ∀ x, |lowHeight κ ν F.s₀ x| < 1 := fun x => (hm x).2.1.trans (by norm_num)
  rintro (((h | h) | h) | h)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    have hlev := ((F.isRadial F.μ).mem_iff j (s, 1 / 4) hr).1 hj
    rcases le_or_gt s (F.s₀ + π) with hle | hgt
    · exact hfree j s ⟨hs.1, hle⟩ hlev
    · have := D.first.gap.level j s hlev 1
      rw [Int.cast_one, one_mul, abs_of_pos (by linarith)] at this
      linarith [hs.2]
  · rw [← waveFamily_core] at h
    have := eq_height_of_mem_waveFamily (h := fun _ => (0 : ℝ)) (by norm_num) (fun _ => rfl)
      (fun _ => by norm_num) hr h
    norm_num at this
  · have := eq_height_of_mem_waveFamily (by norm_num [dipWave]) hfp hfb hr h
    have hd := (productHeight_mem (δ := ν) hκ hν.le (s - (F.s₀ + π))).1.2
    unfold dipHeight at this
    linarith
  · refine notMem_waveFamily (F := F) (v := lowWave) (by norm_num [lowWave]) (fun hh => ?_)
      (fun ⟨u, hu⟩ => ?_) h
    · obtain ⟨j, hj, p, hp, hpe⟩ := mem_iUnion₂.1 hh
      exact hj (F.band_disjoint j F.μ p (s, 1 / 4) (hp.trans_lt (by norm_num)) hr hpe)
    · have h1 : F.band F.μ (s, 1 / 4) ∈ range (graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) :=
        ⟨u, e.injective (hu.trans hfix.symm)⟩
      have := ((F.isBand F.μ).mem_range_graphCircle_iff hgp hgb hr).1 h1
      linarith [(hm s).2.2]

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

/-- The strands at the height a quarter, by their residues and turns. -/
theorem IsTwistedSystem.exists_slot (j : ℤ) :
    ∃ r : ℝ, 0 ≤ r ∧ b + c + r < F.s₀ + π ∧ ∃ k : ℤ,
      twistLevel q n m a ε (b + c) j (1 / 4) = b + c + π + r + k * (2 * π) := by
  refine ⟨ε * ((j % q : ℤ) : ℝ), mul_nonneg D.width_pos.le (by
    exact_mod_cast Int.emod_nonneg j (by exact_mod_cast D.second.strands.pos.ne')), ?_,
    j / q - a - 1, ?_⟩
  · have := (D.strandOffset_mem j).2
    simp only [strandOffset] at this
    linarith [D.lt_half]
  · rw [twistLevel_offset (b + c) F.s₀ j (by norm_num), strandOffset]
    ring

/-- **Left of the first slot the row is off the translates and out of the box of the push**, if
the push avoids `z`: the band of the push only moves from a slot towards the next `z`. -/
theorem IsTwistedSystem.row_left
    (hG : IsCurveBand T ι q
      (stackedLevel (n + q * m) a₀ δ₀ (angleStrands σ (twistLevel q n m a ε (b + c)))) ρ' G)
    (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hz : F.zPoint ∈ Z) {s : ℝ}
    (hs : s ∈ Ico F.s₀ (b + c + π)) :
    F.band F.μ (s, 1 / 4) ∉ circleSet (fractionalFamily F δ) ∧
      e (F.band F.μ (s, 1 / 4)) = F.band F.μ (s, 1 / 4) := by
  have hι := D.second.injective
  have W := D.second.frame
  have hπ := Real.pi_pos
  refine ⟨fun h => ?_, P.fixes _ ?_⟩
  · rw [← waveFamily_translate] at h
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    rcases eq_or_ne j F.μ with rfl | hjμ
    swap
    · exact band_notMem_wave (by norm_num) δ hjμ (by norm_num) hj
    rw [waveFamily_self] at hj
    obtain ⟨l, hl⟩ := (D.second.curve.band_mem_middle_iff D.second.strands W hι
      (by norm_num)).1 hj
    obtain ⟨r, hr, hr', k, hk⟩ := D.exists_slot l
    rw [hl, hk] at hs
    have : (k : ℝ) * (2 * π) < 0 := by linarith [hs.2]
    have hk0 : (k : ℝ) ≤ -1 := by
      have : k < 0 := by
        by_contra h
        have : (0 : ℝ) ≤ k := by exact_mod_cast not_lt.1 h
        nlinarith
      exact_mod_cast (by omega : k ≤ -1)
    nlinarith [hs.1]
  rintro ⟨p, hp, hpe⟩
  obtain ⟨hspan, hp1⟩ := fingerBox_subset hp
  obtain ⟨k, hk⟩ := hG.exists_windowParam W D.second.strands.pos hp1 (by norm_num) hpe
  have hp0 : 0 < p.2 := by linarith [hp.2.1]
  obtain ⟨l, hl⟩ := (D.band_eq_windowParam_iff hG hp1 k).1 (by rw [← hk]; exact hpe)
  obtain ⟨r, hr, hr', k', hk'⟩ := D.exists_slot ((n + q * m) * k)
  rw [hk'] at hl
  have hmono := strictMono_angle W hι (u := 1 / 4) (by norm_num)
  have hadd := fun x (j : ℤ) => angle_add_int_mul W x (1 / 4) j
  set x₁ := b + c + π + r + (k' : ℝ) * (2 * π) + (l : ℝ) * (2 * π)
  have hσ : σ (s, 1 / 4) = σ (x₁, 1 / 4) + ρ' * p.2 := by
    rw [hl]
    simp only [x₁, hadd]
    ring
  have hlt : x₁ < s := hmono.lt_iff_lt.1 (by
    show σ (x₁, 1 / 4) < σ (s, 1 / 4)
    nlinarith [hG.pos])
  -- the band does not get to the next `z`
  set z₁ := F.s₀ + ((k' + l + 1 : ℤ) : ℝ) * (2 * π)
  have hx₁z : x₁ < z₁ := by
    simp only [x₁, z₁]
    push_cast
    linarith
  have hsz : s < z₁ := by
    by_contra hle
    set v := (σ (z₁, 1 / 4) - σ (x₁, 1 / 4)) / ρ'
    have hv0 : 0 ≤ v := div_nonneg (by
      have : σ (x₁, 1 / 4) < σ (z₁, 1 / 4) := hmono hx₁z
      linarith) hG.pos.le
    have hvp : v ≤ p.2 := by
      rw [div_le_iff₀ hG.pos]
      have : σ (z₁, 1 / 4) ≤ σ (s, 1 / 4) := hmono.monotone (not_lt.1 hle)
      linarith
    have hv1 : |v| < 1 := abs_lt.2 ⟨by linarith, by linarith [(abs_lt.1 hp1).2]⟩
    have hzv : G (windowParam a₀ δ₀ q k (1 / 4), v) = F.band F.μ (z₁, 1 / 4) :=
      (D.band_eq_windowParam_iff hG hv1 k).2 ⟨l, by
        rw [hk', mul_div_cancel₀ _ hG.pos.ne']
        have := hadd (b + c + π + r + (k' : ℝ) * (2 * π)) l
        simp only [x₁] at this ⊢
        linarith⟩
    exact P.misses (windowParam a₀ δ₀ q k (1 / 4), v) (hk ▸ hspan) hv1 (by
      rw [hzv, (F.isBand F.μ).periodic_int]
      exact hz)
  simp only [x₁] at hlt
  simp only [z₁] at hsz
  push_cast at hsz
  rcases lt_trichotomy (k' + l) 0 with h | h | h
  · have : (k' : ℝ) + l ≤ -1 := by exact_mod_cast (by omega : k' + l ≤ -1)
    nlinarith [hs.1]
  · have : (k' : ℝ) + l = 0 := by exact_mod_cast h
    nlinarith [hs.2]
  · have : (1 : ℝ) ≤ (k' : ℝ) + l := by exact_mod_cast (by omega : (1 : ℤ) ≤ k' + l)
    nlinarith [hs.2, D.radius_lt]

/-- **The row of `z` and the two points across its first slot.**  With `y` the parameter of the
height a quarter in the window zero, for every small `v > 0` a preconnected set joins `z` to
`G (y, -v)` off all families of a sweep, and the segment from there to `G (y, v)` meets only the
translates, both fixed by the push; the points beside the slot fit the products of the three
steps, in the row on either side of the slot. -/
theorem IsTwistedSystem.exists_row
    (hG : IsCurveBand T ι q
      (stackedLevel (n + q * m) a₀ δ₀ (angleStrands σ (twistLevel q n m a ε (b + c)))) ρ' G)
    (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hz : F.zPoint ∈ Z)
    (hfree : ∀ j, ∀ y ∈ Icc F.s₀ (F.s₀ + π), y ∉ F.level F.μ j)
    (hκ : 0 ≤ κ) (hν : 0 < ν) (hκν : κ + ν < 1 / 8) :
    ∃ ρ ∈ Ioo (0 : ℝ) (1 / 4),
      (∀ v ∈ Ioc 0 ρ, ∃ R : Set S, IsPreconnected R ∧ F.zPoint ∈ R ∧
        G (windowParam a₀ δ₀ q 0 (1 / 4), -v) ∈ R ∧
        ∀ x ∈ R, e x = x ∧ x ∉ circleSet F.lower ∪ circleSet F.core ∪
          circleSet (dipFamily F κ) ∪ circleSet (pushedFamily F κ ν e) ∪
          circleSet (fractionalFamily F δ)) ∧
      (∀ v : ℝ, |v| ≤ ρ →
        e (G (windowParam a₀ δ₀ q 0 (1 / 4), v)) = G (windowParam a₀ δ₀ q 0 (1 / 4), v) ∧
        G (windowParam a₀ δ₀ q 0 (1 / 4), v) ∉ circleSet F.lower ∪ circleSet F.core ∪
          circleSet (dipFamily F κ) ∪ circleSet (pushedFamily F κ ν e)) ∧
      ∀ v : ℝ, v ≠ 0 → |v| ≤ ρ → ∀ p, p = G (windowParam a₀ δ₀ q 0 (1 / 4), v) →
        (∃ s, (0 < v ↔ b + c + π < s) ∧ p = F.band F.μ (s, 1 / 4)) ∧
        p ∉ F.band F.μ '' {u | u.1 - (F.s₀ + π) ∈ Icc (-1) 2 ∧ |u.2| ≤ 1 / 8} ∧
        p ∉ F.band F.μ '' {u | u.1 - (F.s₀ + π) ∈ Icc (-1) (3 / 4) ∧ |u.2 + 1 / 8| ≤ ν} ∧
        (∃ s r, |r| < 1 / 2 ∧ p = F.band F.μ (s, r) ∧ r ∉ uIcc 0 (dipHeight κ F.s₀ s) ∧
          p ∉ circleSet (fractionalFamily F δ)) ∧
        (∃ s r, |r| < 1 / 2 ∧ p = F.band F.μ (s, r) ∧
          r ∉ uIcc (dipHeight κ F.s₀ s) (lowHeight κ ν F.s₀ s) ∧
          p ∉ circleSet (fractionalFamily F δ)) ∧
        p ∈ tripleOutside F (fractionalFamily F δ) F.core (dipFamily F κ) ∧
        p ∈ tripleOutside F (fractionalFamily F δ) (dipFamily F κ) (pushedFamily F κ ν e) ∧
        p ∈ tripleOutside F (fractionalFamily F δ)
          (waveFamily F (0, 1 / 16) (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
          F.core := by
  have W := D.second.frame
  have hmono := strictMono_angle W D.second.injective (u := 1 / 4) (by norm_num)
  set y := windowParam a₀ δ₀ q 0 (1 / 4) with hy
  set x₀ := b + c + π with hx₀
  have hx₀s : F.s₀ < x₀ := by linarith [D.radius_lt, Real.pi_pos]
  have hx₀U : x₀ < F.s₀ + π + η := by
    have : (0 : ℝ) ≤ ε * q := mul_nonneg D.width_pos.le q.cast_nonneg
    linarith [D.lt_gap, D.neg]
  have hA : σ (F.s₀, 1 / 4) < σ (x₀, 1 / 4) := hmono hx₀s
  have hB : σ (x₀, 1 / 4) < σ (F.s₀ + π + η, 1 / 4) := hmono hx₀U
  set w := min (σ (x₀, 1 / 4) - σ (F.s₀, 1 / 4))
    (σ (F.s₀ + π + η, 1 / 4) - σ (x₀, 1 / 4)) / (2 * ρ')
  have hw : 0 < w := div_pos (lt_min (by linarith) (by linarith)) (by linarith [hG.pos])
  set ρ := min w (1 / 8)
  have hρ : ρ ∈ Ioo (0 : ℝ) (1 / 4) :=
    ⟨lt_min hw (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  -- the levels of the points beside the slot
  have hrow : ∀ v : ℝ, |v| ≤ ρ → ∃ s ∈ Ioo F.s₀ (F.s₀ + π + η),
      G (y, v) = F.band F.μ (s, 1 / 4) ∧ (0 < v ↔ x₀ < s) ∧ (v < 0 → s < x₀) := by
    intro v hv
    have hvw : |v| * (2 * ρ') ≤ min (σ (x₀, 1 / 4) - σ (F.s₀, 1 / 4))
        (σ (F.s₀ + π + η, 1 / 4) - σ (x₀, 1 / 4)) :=
      (le_div_iff₀ (by linarith [hG.pos])).1 (hv.trans (min_le_left _ _))
    rw [le_min_iff] at hvw
    obtain ⟨s, hs, he⟩ := intermediate_value_Ioo (a := F.s₀) (b := F.s₀ + π + η) (by linarith)
      (W.contDiff_angle.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (show σ (x₀, 1 / 4) + ρ' * v ∈ Ioo (σ (F.s₀, 1 / 4)) (σ (F.s₀ + π + η, 1 / 4)) from
        ⟨by nlinarith [neg_abs_le v, hG.pos], by nlinarith [le_abs_self v, hG.pos]⟩)
    simp only [comp_apply, id] at he
    refine ⟨s, hs, (D.band_eq_windowParam_iff hG (hv.trans_lt (by linarith [hρ.2])) 0).2
      ⟨((a + 1 : ℕ) : ℤ), ?_⟩, ⟨fun h => hmono.lt_iff_lt.1 ?_, fun h => ?_⟩,
      fun h => hmono.lt_iff_lt.1 ?_⟩
    · rw [he, mul_zero, twistLevel_offset (b + c) F.s₀ 0 (by norm_num), strandOffset,
        angle_add_int_mul W, show F.s₀ + π + (b + c - F.s₀ + ε * (((0 : ℤ) % q : ℤ) : ℝ)) = x₀ by
          simp [hx₀]; ring]
      push_cast
      simp
      ring
    · show σ (x₀, 1 / 4) < σ (s, 1 / 4)
      rw [he]; nlinarith [hG.pos]
    · by_contra hle
      have h1 : σ (x₀, 1 / 4) < σ (s, 1 / 4) := hmono h
      rw [he] at h1
      nlinarith [hG.pos]
    · show σ (s, 1 / 4) < σ (x₀, 1 / 4)
      rw [he]; nlinarith [hG.pos]
  -- the push fixes the band near its axis
  have hfix : ∀ v : ℝ, |v| ≤ ρ → e (G (y, v)) = G (y, v) := fun v hv =>
    P.fixes _ fun ⟨p, hp, hpe⟩ => by
      have h := (P.isBand.injective p (y, v) (fingerBox_subset hp).2
        (hv.trans_lt (by linarith [hρ.2])) hpe).1
      simp only at h
      linarith [hp.2.1, (abs_le.1 hv).2, hρ.2]
  have hoff : ∀ v : ℝ, |v| ≤ ρ → G (y, v) ∉ circleSet F.lower ∪ circleSet F.core ∪
      circleSet (dipFamily F κ) ∪ circleSet (pushedFamily F κ ν e) := fun v hv => by
    obtain ⟨s, hs, he, -⟩ := hrow v hv
    rw [he]
    exact D.zRow_notMem hfree hκ hν hκν (Ioo_subset_Ico_self hs) (he ▸ hfix v hv)
  refine ⟨ρ, hρ, fun v hv => ?_, fun v hv => ⟨hfix v hv, hoff v hv⟩, ?_⟩
  · obtain ⟨s, hs, he, -, hlt⟩ := hrow (-v) (by rw [abs_neg, abs_of_pos hv.1]; exact hv.2)
    have hlt' := hlt (neg_lt_zero.2 hv.1)
    refine ⟨(fun x => F.band F.μ (x, 1 / 4)) '' Icc F.s₀ s, isPreconnected_Icc.image _
      ((F.isBand F.μ).contMDiff.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn,
      ⟨F.s₀, ⟨le_rfl, hs.1.le⟩, rfl⟩, ⟨s, ⟨hs.1.le, le_rfl⟩, he.symm⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := D.row_left hG P hz (s := x) ⟨hx.1, hx.2.trans_lt hlt'⟩
    exact ⟨h2, fun h => h.elim
      (D.zRow_notMem hfree hκ hν hκν ⟨hx.1, hx.2.trans_lt hs.2⟩ h2) h1⟩
  intro v hv0 hv p hp
  obtain ⟨s, -, he, hside, -⟩ := hrow v hv
  have hpA : p ∉ circleSet (fractionalFamily F δ) := fun h =>
    hv0 ((P.mem_translates_iff (p := (y, v)) (hv.trans_lt (by linarith [hρ.2]))).1 (hp ▸ h))
  have hps : p = F.band F.μ (s, 1 / 4) := hp.trans he
  have hoff' := hp ▸ hoff v hv
  simp only [mem_union, not_or] at hoff'
  obtain ⟨⟨⟨-, hcore⟩, hdip⟩, hpush⟩ := hoff'
  have hd := (productHeight_mem (δ := ν) hκ hν.le (s - (F.s₀ + π))).1.2
  have hl := (moveHeight_mem hκ hν.le hκν F.s₀ s).2.2
  have hrect : ∀ {P : ℝ × ℝ → Prop}, (∀ u, P u → |u.2| < 1 ∧ u.2 ≠ 1 / 4) →
      p ∉ F.band F.μ '' {u | P u} := fun hP ⟨u, hu, hue⟩ =>
    (hP u hu).2 ((F.isBand F.μ).injective u (s, 1 / 4) (hP u hu).1 (by norm_num)
      (hue.trans hps)).1
  have htun : ∀ j, j ≠ F.μ → ∀ x : ℝ × ℝ, |x.2| < 1 → tunnelBand F j x ≠ p := by
    intro j hj x hx h
    refine hj (F.band_disjoint j F.μ _ _ ?_ (by norm_num) (h.trans hps))
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith [abs_nonneg x.2]
  refine ⟨⟨s, hside, hps⟩, hrect fun u hu => ?_, hrect fun u hu => ?_,
    ⟨s, 1 / 4, by norm_num, hps, fun h => ?_, hpA⟩,
    ⟨s, 1 / 4, by norm_num, hps, fun h => ?_, hpA⟩,
    ⟨fun h => h.elim (fun h => h.elim hpA hcore) hdip, htun⟩,
    ⟨fun h => h.elim (fun h => h.elim hpA hdip) hpush, htun⟩,
    ⟨fun h => h.elim (fun h => h.elim hpA hpush) hcore, htun⟩⟩
  · obtain ⟨h1, h2⟩ := abs_le.1 hu.2
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, fun h => by linarith⟩
  · obtain ⟨h1, h2⟩ := abs_le.1 hu.2
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, fun h => by linarith⟩
  · rw [mem_uIcc] at h
    unfold dipHeight at h
    rcases h with h | h <;> linarith [h.1, h.2]
  · rw [mem_uIcc] at h
    unfold dipHeight at h
    rcases h with h | h <;> linarith [h.1, h.2]

/-- **The label of the two points in the third step**: they are beside the meridian's window of
the finger if `q` divides `i + 1`, and else out of its span. -/
theorem IsTwistedSystem.row_label (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hν : 0 < ν)
    (hν' : ν < 1 / 8) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) (1 / 4)) {w : Fin 3 → S}
    (hw₁ : w 1 = G (windowParam a₀ δ₀ q 0 (1 / 4), -v))
    (hw₂ : w 2 = G (windowParam a₀ δ₀ q 0 (1 / 4), v))
    (hout : ∀ k, k ≠ 0 → w k ∈ tripleOutside F (fractionalFamily F δ)
      (waveFamily F (0, 1 / 16) (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))) F.core) :
    ((if (q : ℤ) ∣ i + 1 then (1 : ℤ) else 0) = 1 ∧ ∃ y₀ ρ : ℝ,
        y₀ ∈ Ioo (windowParam a₀ δ₀ q i (-(1 / 8) - ν)) (windowParam a₀ δ₀ q (i + 1) 0) ∧
        ρ ∈ Ioo (0 : ℝ) (1 / 4) ∧ w 1 = G (y₀, -ρ) ∧ w 2 = G (y₀, ρ)) ∨
      ((if (q : ℤ) ∣ i + 1 then (1 : ℤ) else 0) = 0 ∧ ∀ k, k ≠ 0 →
        w k ∈ tripleOutside F (fractionalFamily F δ)
          (waveFamily F (0, 1 / 16) (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
          F.core ∧
        w k ∉ G '' (fingerSpan a₀ δ₀ q i ν ×ˢ Ioo (-(1 / 4)) (1 / 2))) := by
  have hq : 0 < q := D.second.strands.pos
  have hδ := D.second.frame.pos
  have hδ₁ := D.second.frame.le_one
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hπ := Real.pi_gt_three
  set y := windowParam a₀ δ₀ q 0 (1 / 4) with hy
  have hshift : ∀ k : ℤ, y + k * (2 * π) = windowParam a₀ δ₀ q (k * q) (1 / 4) := fun k => by
    simp only [hy, windowParam]
    push_cast
    field_simp
    ring
  by_cases hdvd : (q : ℤ) ∣ i + 1
  · obtain ⟨k, hk⟩ := hdvd
    refine Or.inl ⟨if_pos ⟨k, hk⟩, y + k * (2 * π), v, ?_, hv, ?_, ?_⟩
    · rw [hshift, show k * (q : ℤ) = i + 1 by rw [hk]; ring]
      simp only [windowParam, mem_Ioo, div_lt_div_iff_of_pos_right hq']
      push_cast
      constructor <;> nlinarith
    · rw [P.isBand.periodic_int, hw₁]
    · rw [P.isBand.periodic_int, hw₂]
  · refine Or.inr ⟨if_neg hdvd, fun k hk => ⟨hout k hk, ?_⟩⟩
    rintro ⟨p, ⟨hp1, hp2⟩, hpe⟩
    obtain ⟨u, hu, hue⟩ : ∃ u : ℝ, |u| < 1 ∧ w k = G (y, u) := by
      fin_cases k
      · exact absurd rfl hk
      · exact ⟨-v, abs_lt.2 ⟨by linarith [hv.2], by linarith [hv.1]⟩, hw₁⟩
      · exact ⟨v, abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩, hw₂⟩
    obtain ⟨-, l, hl⟩ := P.isBand.injective p (y, u)
      (abs_lt.2 ⟨by linarith [hp2.1], by linarith [hp2.2]⟩) hu (hpe.trans hue)
    simp only at hl
    rw [show p.1 = y + (l : ℝ) * (2 * π) by linarith, hshift] at hp1
    rcases windowParam_mem_span hq hδ hδ₁ hν hν' (by norm_num) hp1 with ⟨-, h⟩ | ⟨h, -⟩
    · linarith
    · exact hdvd ⟨l, by rw [← h]; ring⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
