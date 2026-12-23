/-
Places off the families of the last step of a sweep.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductTipAnnulus
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepQuadruples
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedFrame

/-!
# Places of the last quadruple of a sweep

In the middle of the band of the meridian, from the radius of the longitude to the last strand and
above the highest value of the lowered height, the quadruple of the last step meets only the
strands, outside the box of the finger.  About the tip of the finger it meets only the pushed
segment, the meridian and the axis.  Its upper families miss the compact sets of a far picture.

## Main results

* `KnotFloer.SurgeryFormula.notMem_iUnion_last`, `notMem_other_last`: the four families.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.apply_windowParam`: the second curve over a window.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.row_notMem`, `exists_of_row_mem`: the row.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.tip_notMem`: about the tip.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.disjoint_compact_last`: the compact sets.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Isotopy (IsBand wave periodic_wave abs_wave_le)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : WindingFrame S (t + 1)}
  {κ ν : ℝ} {δ : Circle → S}

/-- Off the four families. -/
theorem notMem_iUnion_last {e : S → S} {x : S}
    (hx : x ∉ circleSet F.lower ∪ circleSet (pushedFamily F κ ν e) ∪ circleSet F.core)
    (hδ : x ∉ circleSet (fractionalFamily F δ)) :
    x ∉ ⋃ i, circleSet (waveFamilies F ![(1 / 4, 0), lowWave, 0]
      ![δ, e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀), F.core F.μ] i) := by
  rw [mem_iUnion, not_exists, waveFamilies_third]
  intro i
  fin_cases i
  exacts [fun h => hx (Or.inl (Or.inl h)), hδ, fun h => hx (Or.inl (Or.inr h)),
    fun h => hx (Or.inr h)]

/-- On one curve off the other three families. -/
theorem notMem_other_last {e : S → S} {x : S} (k : Fin 3)
    (h0 : x ∉ circleSet F.lower) (h1 : k ≠ 0 → x ∉ circleSet (fractionalFamily F δ))
    (h2 : k ≠ 1 → x ∉ circleSet (pushedFamily F κ ν e)) (h3 : k ≠ 2 → x ∉ circleSet F.core) :
    x ∉ ⋃ j ∈ {j : Fin 4 | j ≠ k.succ}, circleSet (waveFamilies F ![(1 / 4, 0), lowWave, 0]
      ![δ, e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀), F.core F.μ] j) := by
  rw [waveFamilies_third]
  intro h
  obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 h
  fin_cases j
  · exact h0 hm
  · exact h1 (fun e => hj (by subst e; rfl)) hm
  · exact h2 (fun e => hj (by subst e; rfl)) hm
  · exact h3 (fun e => hj (by subst e; rfl)) hm

variable [RiemannSurface S] {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ : Circle → S} {i : ℤ} {Z : Set S}
  {G : ℝ × ℝ → S} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} {Λ : ℝ → ℝ} {ρ : ℝ}

/-- The pushed family is a curve family. -/
theorem IsFingerPush.isCurveFamily_pushed (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hκ : 0 ≤ κ)
    (hν : 0 < ν) (hκν : κ + ν < 1 / 8) : CurveFamily.IsCurveFamily (pushedFamily F κ ν e) := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨-, hs, hp⟩ := moveHeight_spec κ ν F.s₀
  have hb : ∀ s, |lowHeight κ ν F.s₀ s| < 1 := fun s =>
    ((moveHeight_mem hκ hν.le hκν F.s₀ s).2.1).trans (by norm_num)
  exact isCurveFamily_waveFamily (by norm_num [lowWave])
    (((F.isBand F.μ).isSmoothEmbedding_graph hs hp hb).diffeomorph_comp e)
    (P.missesTunnels_pushed hb)

omit [RiemannSurface S] in
/-- In the band of the push the second family is the axis. -/
theorem IsFingerPush.notMem_second (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) {y u : ℝ}
    (hu : |u| < 1) (hu0 : u ≠ 0) : G (y, u) ∉ circleSet (fractionalFamily F δ) := fun h => by
  obtain ⟨k, v, hv⟩ := mem_iUnion.1 h
  obtain ⟨x, rfl⟩ := Circle.exp_surjective v
  rcases eq_or_ne k F.μ with rfl | hne
  · rw [fractionalFamily_self, P.apply_zero] at hv
    exact hu0 (P.isBand.injective (x, 0) (y, u) (by simp) hu hv).1.symm
  · rw [fractionalFamily_exp δ hne] at hv
    exact absurd (hv ▸ band_mem_halfBands hne (p := (x, translateHeight x))
      ((translateHeight_spec.2.2 x).trans (by norm_num))) (P.tunnels (y, u) hu)

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

omit [RiemannSurface S] in
/-- **The second curve over a window** runs at the offset of its residue. -/
theorem apply_windowParam (l : ℤ) {θ : ℝ} (hθ : |θ| ≤ 1 / 4) :
    δ (Circle.exp (windowParam a₀ δ₀ q l θ)) =
      F.band F.μ (b + c + π + ε * (((n + q * m) * l % q : ℤ) : ℝ), θ) := by
  rw [windowParam, D.second.curve.apply_exp_band D.second.strands D.second.frame D.second.injective
    l (hθ.trans (by norm_num)), twistLevel_offset (b + c) F.s₀ _ hθ, (F.isBand F.μ).periodic_int]
  congr 2
  rw [strandOffset]
  ring

omit [RiemannSurface S] in
/-- The residue of the window of a residue. -/
theorem mul_strandWindow_emod {r : ℤ} (hr : 0 ≤ r ∧ r < q) :
    (n + q * m) * strandWindow q (n + q * m) r % q = r := by
  have h := strandWindow_spec D.second.strands.coprime r
  rw [show (n + q * m) * strandWindow q (n + q * m) r =
    r + -strandTurns q (n + q * m) r * q by linarith, Int.add_mul_emod_self_right]
  exact Int.emod_eq_of_lt hr.1 hr.2

omit [RiemannSurface S] in
/-- **The row is off the lower circles**, if the first half of the meridian after the longitude
is. -/
theorem row_level (hfree : ∀ j, ∀ y ∈ Icc F.s₀ (F.s₀ + π), y ∉ F.level F.μ j) {s : ℝ}
    (hs : s ∈ Icc F.s₀ (b + ε * q + π)) (j : Fin (t + 1)) : s ∉ F.level F.μ j := fun hm => by
  rcases le_or_gt s (F.s₀ + π) with h | h
  · exact hfree j s ⟨hs.1, h⟩ hm
  · have := D.second.gap.level j s hm 1
    rw [Int.cast_one, one_mul, abs_of_pos (by linarith)] at this
    linarith [hs.2, D.lt_gap]

omit [RiemannSurface S] in
/-- The strands of the row lie in it, half a step from its ends. -/
theorem strand_mem_row {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ q) :
    F.s₀ ≤ b + c + π + ε * r - ε / 2 ∧ b + c + π + ε * r - ε / 2 ≤ b + ε * q + π := by
  have hε := D.width_pos
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast D.second.strands.pos
  have h2 : ε * r ≤ ε * q := mul_le_mul_of_nonneg_left h1 hε.le
  have h3 : ε * 1 ≤ ε * q := mul_le_mul_of_nonneg_left hq hε.le
  have h4 := D.width_le
  have h5 : (0 : ℝ) ≤ ε * r := mul_nonneg hε.le h0
  constructor <;> linarith [D.radius_lt, D.neg]

omit [RiemannSurface S] in
/-- **The second family in the row** is at the strands. -/
theorem exists_of_row_mem {s θ : ℝ} (hs : s ∈ Icc F.s₀ (b + ε * q + π)) (hθ : |θ| ≤ 1 / 4)
    (hm : F.band F.μ (s, θ) ∈ circleSet (fractionalFamily F δ)) :
    ∃ r : ℤ, 0 ≤ r ∧ r < q ∧ s = b + c + π + ε * r := by
  have hπ := Real.pi_pos
  have hq : (0 : ℤ) < q := by exact_mod_cast D.second.strands.pos
  obtain ⟨k, hk⟩ := mem_iUnion.1 hm
  rcases eq_or_ne k F.μ with rfl | hne
  swap
  · rw [← waveFamily_translate] at hk
    exact absurd hk (band_notMem_wave (by norm_num) δ hne (p := (s, θ))
      (hθ.trans_lt (by norm_num)))
  rw [fractionalFamily_self] at hk
  obtain ⟨j, hj⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
    D.second.injective (hθ.trans (by norm_num))).1 hk
  rw [twistLevel_offset (b + c) F.s₀ j hθ] at hj
  obtain ⟨ho1, ho2⟩ := D.strandOffset_mem j
  set l : ℤ := j / q - a - 1
  have hl : l = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : (l : ℝ) ≤ -1 := by exact_mod_cast (show l ≤ -1 by omega)
      nlinarith [hs.1, D.lt_half]
    · have : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
      nlinarith [hs.2, D.lt_half]
  refine ⟨j % q, Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq, ?_⟩
  rw [hj, hl, strandOffset]
  push_cast
  ring

variable (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hκ : 0 ≤ κ) (hν : 0 < ν)
  (hκν : κ + ν < 1 / 8)

include P hκ hν hκν

omit [RiemannSurface S] P in
/-- **Below the zone of the finger** the points of the band are out of its box. -/
theorem band_notMem_box (hGb : IsCurveBand T ι q Λ ρ G) {s θ : ℝ}
    (hθ : θ ∈ Ico (-(1 / 8) : ℝ) (-(1 / 24))) :
    F.band F.μ (s, θ) ∉ G '' fingerBox a₀ δ₀ q i ν := by
  rintro ⟨p, hp, hpe⟩
  obtain ⟨hsp, hp2⟩ := fingerBox_subset hp
  have hθ1 : |θ| < 1 := abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  obtain ⟨k, hk⟩ := hGb.exists_windowParam D.second.frame D.second.strands.pos hp2 hθ1 hpe
  rcases windowParam_mem_span D.second.strands.pos D.second.frame.pos D.second.frame.le_one hν
      (by linarith) (θ := θ) (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) (hk ▸ hsp)
    with ⟨-, h⟩ | ⟨-, h⟩
  · linarith [hθ.1]
  · linarith [hθ.2]

omit [RiemannSurface S] in
/-- **The row** meets neither the lower circles nor the pushed family nor the cores outside the
box. -/
theorem row_notMem (hfree : ∀ j, ∀ y ∈ Icc F.s₀ (F.s₀ + π), y ∉ F.level F.μ j) {s θ : ℝ}
    (hs : s ∈ Icc F.s₀ (b + ε * q + π)) (hθ : θ ∈ Ioo (-(1 / 8) + ν) 0)
    (hbox : F.band F.μ (s, θ) ∉ G '' fingerBox a₀ δ₀ q i ν) :
    F.band F.μ (s, θ) ∉
      circleSet F.lower ∪ circleSet (pushedFamily F κ ν e) ∪ circleSet F.core := by
  have hθ1 : |θ| < 1 := abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  rintro ((h | h) | h)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact D.row_level hfree hs k (((F.isRadial F.μ).mem_iff k (s, θ) hθ1).1 hk)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    rcases eq_or_ne k F.μ with rfl | hne
    swap
    · exact band_notMem_wave (by norm_num [lowWave]) _ hne (p := (s, θ)) hθ1 hk
    rw [pushedFamily, waveFamily_self] at hk
    obtain ⟨u, hu⟩ := hk
    obtain ⟨y, rfl⟩ := Circle.exp_surjective u
    obtain ⟨-, -, hgp⟩ := moveHeight_spec κ ν F.s₀
    have h1 := e.injective (hu.trans (P.fixes _ hbox).symm)
    rw [graphCircle, Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hgp)] at h1
    have hb := (productHeight_mem hκ hν.le (y - (F.s₀ + π))).2
    have h2 := ((F.isBand F.μ).injective (y, lowHeight κ ν F.s₀ y) (s, θ)
      (((moveHeight_mem hκ hν.le hκν F.s₀ y).2.1).trans (by norm_num)) hθ1 h1).1
    simp only [lowHeight] at h2
    linarith [hb.2, hθ.1]
  · exact F.band_notMem_core (j := F.μ) (p := (s, θ)) hθ1 hθ.2.ne h

variable (hGb : IsCurveBand T ι q Λ ρ G)
  (hlev : ∀ j, ∀ s ∈ F.level F.μ j, ∀ θ ∈ Icc (-(1 / 4) : ℝ) 0, F.band F.μ (s, θ) ∈ Z)

include hGb hlev

omit [RiemannSurface S] in
/-- **About the tip** between the meridian and the end of the box the four families are the
pushed segment and the axis. -/
theorem tip_notMem {y u : ℝ}
    (hy : y ∈ Ioo (windowParam a₀ δ₀ q (i + 1) 0) (windowParam a₀ δ₀ q (i + 1) (-(1 / 24))))
    (hu : |u| < 1) :
    G (y, u) ∉ circleSet F.lower ∪ circleSet F.core ∧
      (u ≠ 0 → G (y, u) ∉ circleSet (fractionalFamily F δ)) ∧
      (y ≠ fingerEdge a₀ δ₀ q i ν u → G (y, u) ∉ circleSet (pushedFamily F κ ν e)) := by
  have hq := D.second.strands.pos
  have hδ := D.second.frame.pos
  have hδ1 := D.second.frame.le_one
  have hν8 : ν < 1 / 8 := by linarith
  obtain ⟨h01, h12, -, -, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν8
  have hys : y ∈ fingerSpan a₀ δ₀ q i ν := ⟨by linarith [hy.1], hy.2.le⟩
  obtain ⟨-, h2, h3⟩ := P.mem_families_iff hq hδ hδ1 hν hν8 (p := (y, u)) hys hu
  refine ⟨fun h => h.elim (fun h => ?_) fun h => hy.1.ne' (h3.1 h),
    P.notMem_second hu, fun hne h => hne (h2.1 h)⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 h
  obtain ⟨s, θ, hθ, hse⟩ : G (y, u) ∈ belowCore F κ ν :=
    (P.mem_belowCore_iff (p := (y, u)) hys hu).2 (Or.inr hy.1)
  have hlow : -(1 / 2) < lowHeight κ ν F.s₀ s :=
    (abs_lt.1 (moveHeight_mem hκ hν.le hκν F.s₀ s).2.1).1
  have hθ' : |θ| < 1 := abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  rw [hse] at hk
  have hm := ((F.isRadial F.μ).mem_iff k (s, θ) hθ').1 hk
  have hθ'' : |θ| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  obtain ⟨l, hl⟩ := hGb.exists_windowParam D.second.frame hq (p := (y, u)) hu hθ' hse
  simp only at hl
  rcases windowParam_mem_span hq hδ hδ1 hν hν8 hθ'' (hl ▸ hys) with ⟨rfl, -⟩ | ⟨-, hθl⟩
  · have hlt := hy.1
    rw [hl, windowParam, windowParam,
      div_lt_div_iff_of_pos_right (by exact_mod_cast hq : (0 : ℝ) < q)] at hlt
    push_cast at hlt
    nlinarith [hθ.1, Real.pi_gt_three]
  · exact P.misses (y, u) hys hu (hse ▸ hlev k s hm θ ⟨by linarith, hθ.2.le⟩)

omit hGb hlev

variable {d : ℕ} {cs : Fin d → Circle → S} {Q Kc C : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S}
  {z : Finset S} {p : S} {R : Set ℝ}

omit [RiemannSurface S] in
/-- **The upper families miss the compact sets** of a far picture in whose gap the slots are. -/
theorem disjoint_compact_last (Pic : IsFarPicture F cs Q Kc C circ lo hi ch qf z p R)
    (Gap : IsFarGap T φT ι F σ (Kc ∪ C) R η) (hKC : Kc ∪ C ⊆ Z) (j : Fin 3) :
    Disjoint (circleSet (waveFamily F (![(1 / 4, 0), lowWave, 0] j)
      (![δ, ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀), F.core F.μ] j))) (Kc ∪ C) := by
  have hcurve : ∀ u, δ u ∉ Kc ∪ C := fun u hu => by
    rcases D.second.curve.apply_cases D.second.strands D.second.frame D.second.injective u with
      ⟨s, θ, hθ, he⟩ | ⟨l, a', he⟩
    · exact Pic.strip F.μ (s, θ) hθ (he ▸ hu)
    · obtain ⟨k, hk⟩ := D.second.slots l
      exact Gap.avoid a' _ hk _ hu (he.trans (torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, k, by ring⟩))
  obtain ⟨-, -, hgp⟩ := moveHeight_spec κ ν F.s₀
  refine disjoint_left.2 fun x hx hKCx => ?_
  obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  rcases eq_or_ne k F.μ with rfl | hne
  · rw [waveFamily_self] at hKCx
    fin_cases j
    · exact hcurve _ hKCx
    · change e (graphCircle (F.band F.μ) (lowHeight κ ν F.s₀) (Circle.exp s)) ∈ _ at hKCx
      rw [show e (graphCircle (F.band F.μ) (lowHeight κ ν F.s₀) (Circle.exp s)) = _ from
        e.injective (P.apply_eq_self (Or.inr (hKC hKCx))), graphCircle,
        Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hgp)] at hKCx
      exact Pic.strip F.μ (s, _)
        (((moveHeight_mem hκ hν.le hκν F.s₀ s).2.1).le.trans (by norm_num)) hKCx
    · change F.core F.μ (Circle.exp s) ∈ _ at hKCx
      rw [F.core_exp] at hKCx
      exact Pic.strip F.μ (s, 0) (by norm_num) hKCx
  · rw [waveFamily_exp _ _ hne] at hKCx
    refine Pic.strip k (s, _) ((abs_wave_le _ s).trans ?_) hKCx
    fin_cases j <;> norm_num [lowWave]

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
