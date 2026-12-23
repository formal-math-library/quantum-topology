/-
The three quadruples of the sweep of a move of the basepoint.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.SweepAngles
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductPush
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductPushLower
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductThird
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.WaveQuadruple

/-!
# The quadruples of a sweep

Each step of the move of the basepoint joins two of the cores, the dipped family and the pushed
family.  With the lower circles and the translates of the second curve each pair is a quadruple:
the waves of the tunnels and the heights at the meridian cross off the angles of the lower
circles, the second curve meets both heights only beside the opposite radius, where they are
constant and different, and the finger meets the meridian only inside its band, which misses the
points of the meridian on the lower circles.

## Main results

* `KnotFloer.SurgeryFormula.IsMoveTriple.isWaveQuadruple`: three pairs with the lower circles.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_fingerPush_crosses`: a finger transverse to the
  lower circles.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.isWaveQuadruple_first`, `isWaveQuadruple_second`,
  `isWaveQuadruple_third`: the three quadruples.
* `KnotFloer.SurgeryFormula.waveFamilies_first`, `waveFamilies_second`, `waveFamilies_third`:
  their families.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Isotopy (wave periodic_wave abs_wave_le)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : WindingFrame S (t + 1)}

/-- The families of the first step. -/
theorem waveFamilies_first (κ : ℝ) (δ : Circle → S) :
    waveFamilies F ![(1 / 4, 0), 0, dipWave]
        ![δ, F.core F.μ, graphCircle (F.band F.μ) (dipHeight κ F.s₀)] =
      ![F.lower, fractionalFamily F δ, F.core, dipFamily F κ] := by
  funext i
  fin_cases i
  exacts [rfl, waveFamily_translate δ, waveFamily_core, rfl]

/-- The families of the second step. -/
theorem waveFamilies_second (κ ν : ℝ) (δ : Circle → S) (e : S → S) :
    waveFamilies F ![(1 / 4, 0), dipWave, lowWave] ![δ, graphCircle (F.band F.μ) (dipHeight κ F.s₀),
        e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)] =
      ![F.lower, fractionalFamily F δ, dipFamily F κ, pushedFamily F κ ν e] := by
  funext i
  fin_cases i
  exacts [rfl, waveFamily_translate δ, rfl, rfl]

/-- The families of the third step. -/
theorem waveFamilies_third (κ ν : ℝ) (δ : Circle → S) (e : S → S) :
    waveFamilies F ![(1 / 4, 0), lowWave, 0]
        ![δ, e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀), F.core F.μ] =
      ![F.lower, fractionalFamily F δ, pushedFamily F κ ν e, F.core] := by
  funext i
  fin_cases i
  exacts [rfl, waveFamily_translate δ, rfl, waveFamily_core]

/-- The waves of the sweep cross off the lower circles. -/
theorem wave_ne_of_mem_level
    (htun : ∀ j, j ≠ F.μ → ∀ i, ∀ y ∈ F.level j i,
      Real.cos y ≠ 0 ∧ 8 * Real.sin y ≠ Real.cos y ∧ 4 * Real.sin y ≠ Real.cos y)
    {v v' : ℝ × ℝ} (hv : v ∈ ({0, (1 / 4, 0), (0, 1 / 32), (0, 1 / 16)} : Set (ℝ × ℝ)))
    (hv' : v' ∈ ({0, (1 / 4, 0), (0, 1 / 32), (0, 1 / 16)} : Set (ℝ × ℝ))) (hne : v ≠ v')
    {j i : Fin (t + 1)} (hj : j ≠ F.μ) {y : ℝ} (hy : y ∈ F.level j i) :
    wave v y ≠ wave v' y := by
  obtain ⟨h₁, h₂, h₃⟩ := htun j hj i y hy
  refine wave_ne_wave (fun h => ?_) h₁ h₂ h₃ hv hv' hne
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h
  exact F.zero_notMem j i k hj (hk ▸ hy)

/-- A crossing of two graphs of the band of the meridian is off the lower circles if the heights
differ at their levels. -/
theorem graph_notMem_lower {f g : ℝ → ℝ} (hfp : Periodic f (2 * π)) (hgp : Periodic g (2 * π))
    (hfb : ∀ s, |f s| < 1) (hgb : ∀ s, |g s| < 1)
    (hne : ∀ i, ∀ y ∈ F.level F.μ i, f y ≠ g y) {u w : Circle}
    (he : graphCircle (F.band F.μ) f u = graphCircle (F.band F.μ) g w) :
    graphCircle (F.band F.μ) f u ∉ circleSet F.lower := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨r, rfl⟩ := Circle.exp_surjective w
  rw [graphCircle, graphCircle, Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hfp),
    Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hgp)] at he
  rw [graphCircle, Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hfp)]
  obtain ⟨h2, k, hk⟩ := (F.isBand F.μ).injective (s, f s) (r, g r) (hfb s) (hgb r) he
  simp only at h2 hk
  intro hm
  obtain ⟨i, hi⟩ := mem_iUnion.1 hm
  refine hne i s (((F.isRadial F.μ).mem_iff i (s, f s) (hfb s)).1 hi) ?_
  rw [h2, show s = r + k * (2 * π) by linarith, hgp.int_mul k]

variable [RiemannSurface S] {va vb vc : ℝ × ℝ} {γa γb γc : Circle → S}

omit [RiemannSurface S] in
/-- **Three pairs and the lower circles** are in general position if the curves cross the lower
circles, the waves cross off them and so do the curves, which have no common point. -/
theorem IsMoveTriple.isWaveQuadruple (h : IsMoveTriple F va vb vc γa γb γc)
    (hwave : ∀ v ∈ ({va, vb, vc} : Set (ℝ × ℝ)), ∀ v' ∈ ({va, vb, vc} : Set (ℝ × ℝ)), v ≠ v' →
      ∀ l, l ≠ F.μ → ∀ k, ∀ y ∈ F.level l k, wave v y ≠ wave v' y)
    (hla : ∀ k u w, F.lower k u = γa w →
      ((starRingEnd ℂ) (velocity (F.lower k) u) * velocity γa w).im ≠ 0)
    (hlb : ∀ k u w, F.lower k u = γb w →
      ((starRingEnd ℂ) (velocity (F.lower k) u) * velocity γb w).im ≠ 0)
    (hlc : ∀ k u w, F.lower k u = γc w →
      ((starRingEnd ℂ) (velocity (F.lower k) u) * velocity γc w).im ≠ 0)
    (hab : ∀ u w, γa u = γb w → γa u ∉ circleSet F.lower)
    (hac : ∀ u w, γa u = γc w → γa u ∉ circleSet F.lower)
    (hbc : ∀ u w, γb u = γc w → γb u ∉ circleSet F.lower)
    (h3 : range γa ∩ range γb ∩ range γc = ∅) :
    IsWaveQuadruple F ![va, vb, vc] ![γa, γb, γc] := by
  have hv : Injective ![va, vb, vc] := fun i j e => by
    by_contra hne
    fin_cases i <;> fin_cases j <;>
      first
        | exact hne rfl
        | exact h.first.ne e
        | exact h.first.ne e.symm
        | exact h.second.ne e
        | exact h.second.ne e.symm
        | exact h.third.ne e
        | exact h.third.ne e.symm
  have hsw : ∀ {c c' : Circle → S}, (∀ u w, c u = c' w →
      ((starRingEnd ℂ) (velocity c u) * velocity c' w).im ≠ 0) → ∀ u w, c' u = c w →
      ((starRingEnd ℂ) (velocity c' u) * velocity c w).im ≠ 0 := fun hx u w he hz =>
    hx w u he.symm (by
      rw [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hz ⊢
      linarith)
  have hsl : ∀ {c c' : Circle → S}, (∀ u w, c u = c' w → c u ∉ circleSet F.lower) →
      ∀ u w, c' u = c w → c' u ∉ circleSet F.lower := fun hx u w he => he ▸ hx w u he.symm
  exact {
    small := fun i => by
      fin_cases i
      exacts [h.first.small, h.first.small', h.second.small']
    injective := hv
    smooth := fun i => by
      fin_cases i
      exacts [h.first.smooth, h.first.smooth', h.second.smooth']
    misses := fun i => by
      fin_cases i
      exacts [h.first.misses, h.first.misses', h.second.misses']
    crosses := fun i j hij => by
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, h.first.crosses, h.third.crosses,
        hsw h.first.crosses, absurd rfl hij, h.second.crosses,
        hsw h.third.crosses, hsw h.second.crosses, absurd rfl hij]
    crosses_lower := fun i => by
      fin_cases i
      exacts [hla, hlb, hlc]
    wave_level := fun i j hij l hl s hs k hk => by
      refine hwave _ ?_ _ ?_ (hv.ne hij) l hl k s hk hs <;>
        simp only [mem_insert_iff, mem_singleton_iff]
      · fin_cases i <;> simp
      · fin_cases j <;> simp
    wave_three := fun s hs => by
      obtain ⟨h1, h2⟩ := hs
      simp only [wave, Matrix.cons_val] at h1 h2
      have hd := h.det
      simp only [Prod.fst_sub, Prod.snd_sub] at hd
      set D := (vb.1 - va.1) * (vc.2 - va.2) - (vb.2 - va.2) * (vc.1 - va.1)
      have e1 : D * Real.sin s = 0 := by
        simp only [D]
        linear_combination (vb.2 - va.2) * h2 + ((vb.2 - va.2) - (vc.2 - va.2)) * h1
      have e2 : D * Real.cos s = 0 := by
        simp only [D]
        linear_combination -(vb.1 - va.1) * h2 + ((vc.1 - va.1) - (vb.1 - va.1)) * h1
      have := Real.sin_sq_add_cos_sq s
      rw [(mul_eq_zero.1 e1).resolve_left hd, (mul_eq_zero.1 e2).resolve_left hd] at this
      norm_num at this
    curve_lower := fun i j hij => by
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, hab, hac, hsl hab, absurd rfl hij, hbc,
        hsl hac, hsl hbc, absurd rfl hij]
    curve_three := h3
    preconnected := fun i => by
      fin_cases i
      exacts [h.first.preconnected, h.first.preconnected', h.second.preconnected'] }

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ}
  {m a : ℕ} {ε b c η φ κ ν : ℝ} {γ δ : Circle → S} {i : ℤ} {Z : Set S} {G : ℝ × ℝ → S}
  {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

/-- The second curve crosses the lower circles. -/
theorem im_lower_second_ne_zero (j : Fin (t + 1)) (u w : Circle) (he : F.lower j u = δ w) :
    ((starRingEnd ℂ) (velocity (F.lower j) u) * velocity δ w).im ≠ 0 := by
  have h := D.second.curve.crosses_lower_family D.second.strands D.second.frame D.second.injective
    D.second.gap D.second.slots D.second.steep j F.μ u w (by rwa [fractionalFamily_self])
  rwa [fractionalFamily_self] at h

omit [RiemannSurface S] in
/-- In the middle of the band the second curve is off the lower circles. -/
theorem windowParam_notMem_lower (l : ℤ) {θ : ℝ} (hθ : |θ| ≤ 1 / 4) :
    δ (Circle.exp (windowParam a₀ δ₀ q l θ)) ∉ circleSet F.lower := by
  rw [windowParam, D.second.curve.apply_exp_band D.second.strands D.second.frame D.second.injective
    l (hθ.trans (by norm_num))]
  intro hm
  obtain ⟨k, hk⟩ := mem_iUnion.1 hm
  have h := ((F.isRadial F.μ).mem_iff k (_, θ) (hθ.trans_lt (by norm_num))).1 hk
  simp only at h
  rw [twistLevel_middle (abs_le.1 hθ)] at h
  refine D.second.free ((n + q * m) * l) k ?_
  rwa [twistLevel_middle (by norm_num)]

/-- **A finger transverse to the lower circles**, in a narrower band. -/
theorem exists_fingerPush_crosses (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hκ : 0 ≤ κ)
    (hν : 0 < ν) (hκν : κ + ν < 1 / 8) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∃ e' : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      IsFingerPush F a₀ δ₀ q i κ ν δ Z (fun p => G (p.1, r * p.2)) e' ∧
      CurveFamily.Crosses F.lower (pushedFamily F κ ν e') :=
  P.exists_crosses_lower D.second.strands.pos D.second.frame.pos D.second.frame.le_one hν
    (by linarith) D.second.curve.isSmoothEmbedding D.im_lower_second_ne_zero
    (D.windowParam_notMem_lower i (abs_le.2 ⟨by linarith, by linarith⟩))
    (D.windowParam_notMem_lower (i + 1) (by norm_num))
    fun s => ((moveHeight_mem hκ hν.le hκν F.s₀ s).2.1).trans (by norm_num)

omit [RiemannSurface S] in
/-- A crossing of the second curve with a graph is off the lower circles, if the graph leaves the
middle only off the second family. -/
theorem second_notMem_lower {h : ℝ → ℝ} (hper : Periodic h (2 * π))
    (hclear : ∀ s, |h s| ≤ 1 / 4 ∨ F.band F.μ (s, h s) ∉ circleSet (fractionalFamily F δ))
    {u w : Circle} (he : δ u = graphCircle (F.band F.μ) h w) : δ u ∉ circleSet F.lower := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective w
  rw [graphCircle, Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hper)] at he
  have hθ : |h s| ≤ 1 / 4 := (hclear s).resolve_right fun hn => hn (mem_iUnion.2
    ⟨F.μ, u, by rw [fractionalFamily_self]; exact he⟩)
  obtain ⟨l, rfl, -⟩ := D.second.curve.exists_window_of_eq D.second.strands D.second.frame
    D.second.injective (hθ.trans (by norm_num)) he
  exact D.windowParam_notMem_lower l hθ

omit [RiemannSurface S] in
/-- A crossing of the second curve with a graph lies beside the opposite radius, where the dipped
height is an eighth below the meridian and the lowered one `ν` lower. -/
theorem heights_at_second (hb8 : b + ε * q ≤ F.s₀ + 1 / 8) {h : ℝ → ℝ}
    (hper : Periodic h (2 * π))
    (hclear : ∀ s, |h s| ≤ 1 / 4 ∨ F.band F.μ (s, h s) ∉ circleSet (fractionalFamily F δ))
    {u : Circle} {s : ℝ} (he : δ u = graphCircle (F.band F.μ) h (Circle.exp s)) :
    dipHeight κ F.s₀ s = -(1 / 8) ∧ lowHeight κ ν F.s₀ s = -(1 / 8) - ν := by
  rw [graphCircle, Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hper)] at he
  have hθ : |h s| ≤ 1 / 4 := (hclear s).resolve_right fun hn => hn (mem_iUnion.2
    ⟨F.μ, u, by rw [fractionalFamily_self]; exact he⟩)
  obtain ⟨l, -, k, hk⟩ := D.second.curve.exists_window_of_eq D.second.strands D.second.frame
    D.second.injective (hθ.trans (by norm_num)) he
  obtain ⟨o, ho, k', hk'⟩ := D.exists_offset_middle hb8 ((n + q * m) * l) hθ
  obtain ⟨⟨-, hdp⟩, -, hlp⟩ := moveHeight_spec κ ν F.s₀
  have hs : s = F.s₀ + π + o + ((k' + k : ℤ) : ℝ) * (2 * π) := by
    rw [hk, hk']; push_cast; ring
  rw [hs, hdp.int_mul (k' + k), hlp.int_mul (k' + k)]
  simp only [dipHeight, lowHeight, add_sub_cancel_left]
  have hc : cosineHump (1 / 4) (3 / 4) o = 0 := cosineHump_eq_zero (by norm_num)
    (by rw [abs_of_neg (by linarith [ho.2])]; linarith [ho.2])
    (by rw [abs_of_neg (by linarith [ho.2])]; linarith [ho.1, Real.pi_gt_three])
  obtain ⟨h1, h2⟩ := productHeight_of_le (κ := κ) (δ := ν) (u := o) (by linarith [ho.1])
    (by linarith [ho.2])
  exact ⟨h1, by rw [h2, hc]; ring⟩

variable (htun : ∀ j, j ≠ F.μ → ∀ i, ∀ y ∈ F.level j i,
    Real.cos y ≠ 0 ∧ 8 * Real.sin y ≠ Real.cos y ∧ 4 * Real.sin y ≠ Real.cos y)
  (hmer : ∀ i, ∀ y ∈ F.level F.μ i, cosineHump (2 / 5) 2 (y - (F.s₀ + π)) ≠ 2 / 3 ∧
    cosineHump (1 / 4) (3 / 4) (y - (F.s₀ + π)) ≠ 1 / 2)
  (hb8 : b + ε * q ≤ F.s₀ + 1 / 8) (hκ : 0 ≤ κ)

include htun hmer hb8 hκ

/-- **The quadruple of the first step.** -/
theorem isWaveQuadruple_first (hκ' : κ < 1 / 8)
    (hclear : ∀ s, |dipHeight κ F.s₀ s| ≤ 1 / 4 ∨
      F.band F.μ (s, dipHeight κ F.s₀ s) ∉ circleSet (fractionalFamily F δ)) :
    IsWaveQuadruple F ![(1 / 4, 0), 0, dipWave]
      ![δ, F.core F.μ, graphCircle (F.band F.μ) (dipHeight κ F.s₀)] := by
  obtain ⟨⟨hs, hp⟩, -⟩ := moveHeight_spec κ 0 F.s₀
  have hb1 : ∀ s, |dipHeight κ F.s₀ s| < 1 := fun s =>
    ((moveHeight_mem hκ le_rfl (by linarith) F.s₀ s).1).trans (by norm_num)
  have hc1 : ∀ s : ℝ, |(fun _ : ℝ => (0 : ℝ)) s| < 1 := fun _ => by norm_num
  have hc4 : ∀ s, |(fun _ : ℝ => (0 : ℝ)) s| ≤ 1 / 4 ∨
      F.band F.μ (s, (0 : ℝ)) ∉ circleSet (fractionalFamily F δ) := fun _ => Or.inl (by norm_num)
  refine (D.isMoveTriple_first hκ hκ' hclear).isWaveQuadruple
    (fun v hv v' hv' hne l hl k y hy => wave_ne_of_mem_level htun ?_ ?_ hne hl hy)
    D.im_lower_second_ne_zero
    (fun k u w he => F.im_lower_graph_ne_zero F.μ contDiff_const (fun _ => rfl) hc1 he)
    (fun k u w he => F.im_lower_graph_ne_zero F.μ hs hp hb1 he)
    (fun u w he => D.second_notMem_lower (h := fun _ => 0) (fun _ => rfl) hc4 he)
    (fun u w he => D.second_notMem_lower hp hclear he)
    (fun u w he => graph_notMem_lower (f := fun _ => 0) (fun _ => rfl) hp hc1 hb1
      (fun i y hy => (dippedHeight_ne_zero hκ (hmer i y hy).1).symm) he) ?_
  · rcases hv with rfl | rfl | rfl <;> simp [dipWave]
  · rcases hv' with rfl | rfl | rfl <;> simp [dipWave]
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨⟨⟨u, rfl⟩, v, hv⟩, w, hw⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective w
  obtain ⟨r, rfl⟩ := Circle.exp_surjective v
  have hd := (D.heights_at_second (κ := κ) (ν := 0) hb8 hp hclear hw.symm).1
  rw [graphCircle, Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hp)] at hw
  rw [F.core_exp] at hv
  have h0 : (0 : ℝ) = dipHeight κ F.s₀ s :=
    ((F.isBand F.μ).injective (r, 0) (s, _) (by simp) (hb1 s) (hv.trans hw.symm)).1
  linarith

variable (hν : 0 < ν)

include hν

/-- **The quadruple of the second step.** -/
theorem isWaveQuadruple_second (hκν : κ + ν < 1 / 16)
    (hclear : ∀ s, |dipHeight κ F.s₀ s| ≤ 1 / 4 ∨
      F.band F.μ (s, dipHeight κ F.s₀ s) ∉ circleSet (fractionalFamily F δ))
    (hclear' : ∀ s, |lowHeight κ ν F.s₀ s| ≤ 1 / 4 ∨
      F.band F.μ (s, lowHeight κ ν F.s₀ s) ∉ circleSet (fractionalFamily F δ))
    (hfix : ∀ p ∈ circleSet (fractionalFamily F δ) ∪
      range (graphCircle (F.band F.μ) (dipHeight κ F.s₀)) ∪ halfBands F ∪
      range (graphCircle (F.band F.μ) fun _ => -(1 / 16)), e p = p)
    (hlow : CurveFamily.Crosses F.lower (pushedFamily F κ ν e)) :
    IsWaveQuadruple F ![(1 / 4, 0), dipWave, lowWave] ![δ,
      graphCircle (F.band F.μ) (dipHeight κ F.s₀),
      ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)] := by
  obtain ⟨⟨hfs, hfp⟩, hgs, hgp⟩ := moveHeight_spec κ ν F.s₀
  have hm := fun s => moveHeight_mem hκ hν.le (hκν.trans (by norm_num)) F.s₀ s
  have hfb : ∀ s, |dipHeight κ F.s₀ s| < 1 := fun s => (hm s).1.trans (by norm_num)
  have hgb : ∀ s, |lowHeight κ ν F.s₀ s| < 1 := fun s => (hm s).2.1.trans (by norm_num)
  have hback : ∀ {x : S}, e x = x → ∀ {w},
      x = (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) w →
      x = graphCircle (F.band F.μ) (lowHeight κ ν F.s₀) w := fun hx _ he =>
    e.injective (hx.trans he)
  have hδfix : ∀ u, e (δ u) = δ u := fun u => hfix _ (Or.inl (Or.inl (Or.inl
    (mem_iUnion.2 ⟨F.μ, u, congrFun (fractionalFamily_self δ) u⟩))))
  refine (D.isMoveTriple_second hκ hν hκν hclear hclear' e hfix).isWaveQuadruple
    (fun v hv v' hv' hne l hl k y hy => wave_ne_of_mem_level htun ?_ ?_ hne hl hy)
    D.im_lower_second_ne_zero
    (fun k u w he => F.im_lower_graph_ne_zero F.μ hfs hfp hfb he)
    (fun k u w he => ?_)
    (fun u w he => D.second_notMem_lower hfp hclear he)
    (fun u w he => D.second_notMem_lower hgp hclear' (hback (hδfix u) he))
    (fun u w he => graph_notMem_lower hfp hgp hfb hgb
      (fun i y hy => (loweredHeight_ne_dippedHeight hν (hmer i y hy).2).symm)
      (hback (hfix _ (Or.inl (Or.inl (Or.inr (mem_range_self u))))) he)) ?_
  · rcases hv with rfl | rfl | rfl <;> simp [dipWave, lowWave]
  · rcases hv' with rfl | rfl | rfl <;> simp [dipWave, lowWave]
  · have := hlow k F.μ u w (by rwa [pushedFamily, waveFamily_self])
    rwa [pushedFamily, waveFamily_self] at this
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨⟨⟨u, rfl⟩, v, hv⟩, w, hw⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective v
  obtain ⟨r, rfl⟩ := Circle.exp_surjective w
  have h1 := (D.heights_at_second (κ := κ) (ν := ν) hb8 hfp hclear hv.symm).1
  have hw' := hback (hδfix u) hw.symm
  have h2 := (D.heights_at_second (κ := κ) (ν := ν) hb8 hgp hclear' hw').2
  have he := hv.trans hw'
  rw [graphCircle, graphCircle, Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hfp),
    Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hgp)] at he
  have h0 : dipHeight κ F.s₀ s = lowHeight κ ν F.s₀ r :=
    ((F.isBand F.μ).injective (s, _) (r, _) (hfb s) (hgb r) he).1
  linarith

omit hmer hb8 in
/-- **The quadruple of the third step**, for a finger whose band misses the points of the
meridian on the lower circles. -/
theorem isWaveQuadruple_third (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hκν : κ + ν < 1 / 8)
    (hclear : ∀ s, |lowHeight κ ν F.s₀ s| ≤ 1 / 4 ∨
      F.band F.μ (s, lowHeight κ ν F.s₀ s) ∉ circleSet (fractionalFamily F δ))
    (hZ : circleSet F.lower ∩ range (F.core F.μ) ⊆ Z)
    (hlow : CurveFamily.Crosses F.lower (pushedFamily F κ ν e)) :
    IsWaveQuadruple F ![(1 / 4, 0), lowWave, 0]
      ![δ, ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀), F.core F.μ] := by
  obtain ⟨-, hgs, hgp⟩ := moveHeight_spec κ ν F.s₀
  have hm := fun s => moveHeight_mem hκ hν.le hκν F.s₀ s
  have hgb : ∀ s, |lowHeight κ ν F.s₀ s| < 1 := fun s => (hm s).2.1.trans (by norm_num)
  have hc1 : ∀ s : ℝ, |(fun _ : ℝ => (0 : ℝ)) s| < 1 := fun _ => by norm_num
  have hδfix : ∀ u, e (δ u) = δ u := fun u => P.apply_eq_self (Or.inl (Or.inl ⟨u, rfl⟩))
  refine (D.isMoveTriple_third P hκ hν hκν hclear).isWaveQuadruple
    (fun v hv v' hv' hne l hl k y hy => wave_ne_of_mem_level htun ?_ ?_ hne hl hy)
    D.im_lower_second_ne_zero
    (fun k u w he => ?_)
    (fun k u w he => F.im_lower_graph_ne_zero F.μ contDiff_const (fun _ => rfl) hc1 he)
    (fun u w he => D.second_notMem_lower hgp hclear (e.injective ((hδfix u).trans he)))
    (fun u w he => D.second_notMem_lower (h := fun _ => 0) (fun _ => rfl)
      (fun _ => Or.inl (by norm_num)) he)
    (fun u w he hmem => ?_) ?_
  · rcases hv with rfl | rfl | rfl <;> simp
  · rcases hv' with rfl | rfl | rfl <;> simp
  · have := hlow k F.μ u w (by rw [pushedFamily, waveFamily_self]; exact he)
    rw [pushedFamily, waveFamily_self] at this
    exact this
  · have hν8 : ν < 1 / 8 := by linarith
    obtain ⟨x, hx, -, hpt⟩ := P.mem_core_pushed D.second.strands.pos D.second.frame.pos
      D.second.frame.le_one hν hν8 (fun s => (hm s).2.2.ne) hgb ⟨w, he.symm⟩ ⟨u, rfl⟩
    obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) D.second.strands.pos
      D.second.frame.pos D.second.frame.le_one hν hν8
    exact P.misses (windowParam a₀ δ₀ q (i + 1) 0, x) ⟨by linarith, by linarith⟩ hx
      (hpt ▸ hZ ⟨hmem, w, he.symm⟩)
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨⟨⟨u, rfl⟩, v, hv⟩, w, hw⟩
  have hv' := e.injective ((hδfix u).trans hv.symm)
  obtain ⟨s, rfl⟩ := Circle.exp_surjective v
  obtain ⟨r, rfl⟩ := Circle.exp_surjective w
  rw [hv', graphCircle, Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hgp),
    F.core_exp] at hw
  have h0 : (0 : ℝ) = lowHeight κ ν F.s₀ s :=
    ((F.isBand F.μ).injective (r, 0) (s, _) (by simp) (hgb s) hw).1
  linarith [(hm s).2.2]

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
