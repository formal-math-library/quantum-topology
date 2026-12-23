/-
The pair of a family of waves with a fractional curve and the cores is flat.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.CircleWindows
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepFamilies
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductPairs

/-!
# A family of waves and the cores

Let a fractional curve stand for the meridian beside the graphs of a small non-zero wave over the
other cores.  The ends of a disc of this family and the cores are common points of members of one
index; at the meridian they are strands over the core.  The edge on the curve passes no window on
a horizontal circle and the lifts close up, so both ends are one and the disc jumps across neither
curve there.  So it has one value at all marked points, the two basepoints among them.

## Main results

* `KnotFloer.SurgeryFormula.IsFractionalSystem.isMovePair_wave_core`: the pair.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.wave_core_flat`: one value at the marked points.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.eq_of_wave_core_class`: at the two basepoints.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (wave abs_wave_le)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsFractionalSystem

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S}
  (D : IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b η L γ)

include D

omit [Nonempty S] in
/-- The curve crosses the core of the meridian. -/
theorem crosses_core {u w : Circle} (e : γ u = F.core F.μ w) :
    ((starRingEnd ℂ) (velocity γ u) * velocity (F.core F.μ) w).im ≠ 0 := by
  have h := D.curve.crosses_family_core D.strands D.frame D.injective D.gap D.slots F.μ F.μ u w
  rw [fractionalFamily_self] at h
  exact h e

variable {v : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 4) (hv0 : v ≠ 0)
  (hpre : IsPreconnected (circleSet (waveFamily F v γ))ᶜ)

include hv hv0 hpre

omit [Nonempty S] in
/-- **The pair.**  The family of the wave and the cores are a pair of families of waves. -/
theorem isMovePair_wave_core : IsMovePair F v 0 γ (F.core F.μ) where
  small := hv
  small' := by simp
  ne := hv0
  smooth := D.curve.isSmoothEmbedding
  smooth' := F.isSmoothEmbedding_core F.μ
  misses := D.missesTunnels
  misses' := missesTunnels_core F
  crosses _ _ := D.crosses_core
  preconnected := hpre
  preconnected' := by rw [waveFamily_core]; exact F.core_isPreconnected

variable (hε : 0 < ε) (hεη : |b - F.s₀| + ε * q ≤ η / 2) (hι : Topology.IsEmbedding ι)

include hε hεη hι

/-- **The pair is flat**: a domain has one value at all marked points. -/
theorem wave_core_flat {x y : SymmetricProductSpace S (t + 1)}
    {ψ : WhitneyClass (torus (range ∘ waveFamily F v γ)) (torus (range ∘ F.core)) x y} {g : S → ℤ}
    (hg : IsDomain (range ∘ waveFamily F v γ) (range ∘ F.core) ψ g)
    {z z' : S} (hz : z ∈ tunnelOutside F (waveFamily F v γ) F.core)
    (hz' : z' ∈ tunnelOutside F (waveFamily F v γ) F.core) : g z = g z' := by
  have hP := D.isMovePair_wave_core hv hv0 hpre
  have hfam := hP.isCurveFamily
  have hW : IsWavePair F ((2 : ℝ) • v) ((2 : ℝ) • (0 : ℝ × ℝ)) (waveFamily F v γ) F.core := by
    simpa only [waveFamily_core] using hP.isWavePair
  obtain ⟨f, sa, ea, sb, eb, hconst, hmult, ha, hb, hsum⟩ :=
    exists_disc_edges hfam F.isCurveFamily_core ψ
  have hgf : ∀ {w}, w ∈ tunnelOutside F (waveFamily F v γ) F.core → g w = f w :=
    fun {w} hw =>
      (hmult w (fun h => hw.1 (Or.inl h)) (fun h => hw.1 (Or.inr h)) _).1 ((hg w hw.1 _).2 rfl)
  rw [hgf hz, hgf hz']
  have hindex : ∀ i j u w, waveFamily F v γ i u = F.core j w → i = j := fun i j u w e =>
    (waveFamily_core_cases (hv.trans (by norm_num)) D.missesTunnels e).1
  have hx := eq_of_mk_eq hindex (s := fun k => Circle.exp (sa k))
    (e := fun k => Circle.exp (eb k)) (ha.start.trans hb.finish.symm)
  have hy := eq_of_mk_eq hindex (s := fun k => Circle.exp (ea k))
    (e := fun k => Circle.exp (sb k)) (ha.finish.trans hb.start.symm)
  obtain ⟨M, hM⟩ := exists_isBandLifts F
  have h2 : ∀ s u, M F.μ (s + 2 * π, u) = M F.μ (s, u) + 2 * π := fun s u => by
    rw [hM.period, if_pos rfl]
  obtain ⟨R, hR⟩ := exists_isGapLift D.frame hι D.gap (hM.continuous F.μ) (hM.lift F.μ)
  obtain ⟨H, hH⟩ := D.exists_isFractionalLift hε hεη (hM.continuous F.μ) (hM.lift F.μ) h2 hR
  have hlγ : ∀ k, IsCircleLift F.map (waveFamily F v γ k)
      (update (fun k s => M k (s, wave v s)) F.μ H k) := fun k => by
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [update_self, waveFamily_self]
      exact hH.isLift
    · rw [update_of_ne hk]
      exact ⟨(hM.continuous k).comp (continuous_id.prodMk
        (Isotopy.contDiff_wave v).continuous), fun s => by
          rw [waveFamily_exp v γ hk s, hM.lift]⟩
  have hlβ : ∀ k, IsCircleLift F.map (F.core k) fun s => M k (s, 0) := fun k =>
    ⟨(hM.continuous k).comp (continuous_id.prodMk continuous_const),
      fun s => by rw [F.core_exp, hM.lift]⟩
  have hlift : H (ea F.μ) - H (sa F.μ) + (M F.μ (eb F.μ, 0) - M F.μ (sb F.μ, 0)) = 0 := by
    have h := hsum F.map _ _ hlγ hlβ
    rw [← Finset.sum_add_distrib, Fintype.sum_eq_single F.μ fun j hj => ?_] at h
    · simpa only [update_self] using h
    have key : ∀ {r r' : ℝ}, waveFamily F v γ j (Circle.exp r) = F.core j (Circle.exp r') →
        M j (r, wave v r) = M j (r', 0) := fun {r r'} e => by
      rw [waveFamily_exp v γ hj, F.core_exp] at e
      exact hM.congr hj ((abs_wave_le v r).trans_lt (hv.trans_lt (by norm_num))) (by simp) e
    simp only [update_of_ne hj, key (hx j), key (hy j)]
    ring
  -- no window is passed below the core
  have hline : ∀ r, F.band F.μ (r, -(3 / 5)) ∉ circleSet F.core := fun r =>
    F.band_notMem_core (j := F.μ) (p := (r, -(3 / 5))) (by norm_num) (by norm_num)
  have hfree : ∀ j, j ≠ F.μ → ∀ u r, waveFamily F v γ j u ≠ F.band F.μ (r, -(3 / 5)) := by
    intro j hj u r e
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [waveFamily_exp v γ hj] at e
    exact hj (F.band_disjoint j F.μ _ _
      ((abs_wave_le v s).trans_lt (hv.trans_lt (by norm_num))) (by norm_num) e)
  have hpass := D.crossCount_eq_zero_of_circle hfam (waveFamily_self v γ) hfree
    F.isCurveFamily_core (θ₁ := -(3 / 5)) (by norm_num) hline hconst (s₁ := sa F.μ)
    (s₂ := ea F.μ) fun u hu => by
      rw [← waveFamily_self (F := F) v γ] at hu ⊢
      exact ha.jump F.μ u fun h => (mem_iUnion.1 h).elim hu
  rw [show a₀ - δ₀ * -(3 / 5 : ℝ) = a₀ + δ₀ * (3 / 5) by ring] at hpass
  obtain ⟨e₁, e₂⟩ : sa F.μ = ea F.μ ∧ sb F.μ = eb F.μ := by
    have h0 : |(0 : ℝ)| ≤ 3 / 4 := by norm_num
    have key : ∀ {s r : ℝ}, waveFamily F v γ F.μ (Circle.exp s) = F.core F.μ (Circle.exp r) →
        ∃ W l : ℤ, r = L (N * W + l * q) 0 ∧ (q : ℝ) * s = a₀ + W * (2 * π) - δ₀ * 0 ∧
          ⌊((q : ℝ) * s - (a₀ + δ₀ * (3 / 5))) / (2 * π)⌋ = W - 1 ∧
          H s = M F.μ (r, 0) - l * (2 * π) := by
      intro s r h
      rw [waveFamily_self, F.core_exp] at h
      obtain ⟨j, hj⟩ := (D.curve.band_mem_middle_iff D.strands D.frame D.injective h0).1 ⟨_, h⟩
      obtain ⟨W, l, ej, ey, fe⟩ := D.exists_strand_window (θ := 0) (by norm_num) (by norm_num)
        (D.curve.isSmoothEmbedding.isEmbedding.injective
          (h.trans (by rw [hj, D.apply_strandParam j h0])))
      exact ⟨W, l, ej ▸ hj, ey, fe, by rw [hH.apply_strand D h0 ej ey hM, ← hj]⟩
    obtain ⟨W, l, hr, ey, fe, He⟩ := key (hx F.μ)
    obtain ⟨V, k, hr', ez, ge, He'⟩ := key (hy F.μ)
    rw [He, He'] at hlift
    rw [crossCount, fe, ge] at hpass
    obtain rfl : V = W := by omega
    obtain rfl : k = l := by
      have h1 : ((l - k : ℤ) : ℝ) * (2 * π) = 0 := by push_cast; linarith
      have h2 : ((l - k : ℤ) : ℝ) = 0 :=
        (mul_eq_zero.1 h1).resolve_right Real.two_pi_pos.ne'
      have h3 : l - k = 0 := by exact_mod_cast h2
      omega
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.strands.pos.ne'
    exact ⟨mul_left_cancel₀ hq (ey.trans ez.symm), hr'.trans hr.symm⟩
  refine hW.eq_of_hasJump_zero hconst (fun θ hθ => ?_) (fun θ hθ => ?_) hz hz'
  · have := ha.jump F.μ θ hθ
    rwa [e₁, crossCount_self] at this
  · have := hb.jump F.μ θ hθ
    rwa [e₂, crossCount_self] at this

/-- **One multiplicity at the two basepoints** for every class of the pair, when both are off the
curve. -/
theorem eq_of_wave_core_class (hwγ : F.wPoint ∉ range γ) (hzγ : F.zPoint ∉ range γ)
    {x y : SymmetricProductSpace S (t + 1)}
    (ψ : WhitneyClass (torus (range ∘ waveFamily F v γ)) (torus (range ∘ F.core)) x y) {m k : ℤ}
    (hm : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ waveFamily F v γ)
      (range ∘ F.core) F.wPoint ψ m)
    (hk : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ waveFamily F v γ)
      (range ∘ F.core) F.zPoint ψ k) : k = m := by
  have hmem : ∀ r : ℝ, |r| = 1 / 4 → F.band F.μ (F.s₀, r) ∉ range γ →
      F.band F.μ (F.s₀, r) ∈ tunnelOutside F (waveFamily F v γ) F.core := by
    intro r hr hγ
    have hr1 : |r| < 1 := hr ▸ by norm_num
    have hr0 : r ≠ 0 := fun h => by rw [h] at hr; norm_num at hr
    refine ⟨?_, fun j hj p hp e => ?_⟩
    · simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
      refine ⟨fun l h => ?_, fun l h => F.notMem_core hr1 hr0 (mem_iUnion.2 ⟨l, h⟩)⟩
      rcases eq_or_ne l F.μ with rfl | hl
      · exact hγ (by simpa [waveFamily_self] using h)
      · obtain ⟨u, hu⟩ := h
        obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        rw [waveFamily_exp v γ hl] at hu
        exact hl (F.band_disjoint l F.μ _ _
          ((abs_wave_le v s).trans_lt (hv.trans_lt (by norm_num))) hr1 hu)
    · exact hj (F.band_disjoint j F.μ _ _
        (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith) hr1 e)
  have hw := hmem _ (by norm_num) hwγ
  have hz := hmem _ (by norm_num) hzγ
  obtain ⟨g, hg⟩ := exists_isDomain ψ
  rw [(hg F.zPoint hz.1 k).1 hk, (hg F.wPoint hw.1 m).1 hm]
  exact D.wave_core_flat hv hv0 hpre hε hεη hι hg hz hw

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsFractionalSystem
