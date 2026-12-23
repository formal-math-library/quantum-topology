/-
The parity of graphs with two zeros over the circles of a system vanishes.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.Parity.Diffeomorphism
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.Parity.EvenHat

/-!
# The parity of graphs with two zeros

When the circles of one system are graphs with two simple zeros over those of the other, in disjoint
bands, the two systems are a band pair in other coordinates once the basepoint is moved off the
bands.  So their parity vanishes.

## Main results

* `FloerAnalysis.Isotopy.exists_isTwoCrossing`: two simple zeros give a twice crossing function.
* `FloerAnalysis.Isotopy.exists_isBandPair_graph`: graphs with two zeros form a band pair.
* `FloerAnalysis.MinusParity.parity_eq_zero_of_isGraphOver`: the parity vanishes.
-/

open scoped Manifold ContDiff ENNReal Topology Real
open Set Function Filter Canon HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

namespace Isotopy

open _root_.FloerAnalysis.Isotopy

/-- A periodic function which in a period vanishes simply at `0` and at `p` only is twice
crossing. -/
theorem exists_isTwoCrossing {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hper : Periodic φ (2 * π)) {p : ℝ}
    (hp : p ∈ Ioo 0 (2 * π)) (hd0 : deriv φ 0 ≠ 0) (hdp : deriv φ p ≠ 0)
    (hzero : ∀ t ∈ Ico 0 (2 * π), φ t = 0 ↔ t = 0 ∨ t = p) :
    ∃ a b, IsTwoCrossing φ a b := by
  suffices key : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → Periodic ψ (2 * π) → 0 < deriv ψ 0 →
      deriv ψ p ≠ 0 → (∀ t ∈ Ico 0 (2 * π), ψ t = 0 ↔ t = 0 ∨ t = p) →
      IsTwoCrossing ψ 0 p by
    rcases lt_or_gt_of_ne hd0 with h | h
    · have h' := (key (fun t => -φ t) hφ.neg (fun t => by simp [hper t])
        (by rw [deriv.fun_neg]; linarith) (by rw [deriv.fun_neg]; exact neg_ne_zero.2 hdp)
        fun t ht => by rw [neg_eq_zero]; exact hzero t ht).neg_fun
      simp only [neg_neg] at h'
      exact ⟨_, _, h'⟩
    · exact ⟨0, p, key φ hφ hper h hdp hzero⟩
  intro ψ hψ hψp hd hdp hz
  have h00 : ψ 0 = 0 := (hz 0 ⟨le_rfl, Real.two_pi_pos⟩).2 (.inl rfl)
  have hT : ψ (2 * π) = 0 := by simpa [h00] using hψp 0
  have hder : HasDerivAt ψ (deriv ψ 0) 0 := ((hψ.differentiable (by simp)) 0).hasDerivAt
  have hderT : HasDerivAt ψ (deriv ψ 0) (2 * π) := by
    have h := periodic_deriv hψp 0
    rw [zero_add] at h
    exact h ▸ ((hψ.differentiable (by simp)) (2 * π)).hasDerivAt
  -- the sign is constant between two zeros
  have hsign : ∀ {u v s t : ℝ}, (∀ θ ∈ Ioo u v, ψ θ ≠ 0) → s ∈ Ioo u v → t ∈ Ioo u v →
      0 < ψ s → 0 < ψ t := fun hne hs ht hpos => by
    by_contra hle
    obtain ⟨θ, hθ, hθ0⟩ := isPreconnected_Ioo.intermediate_value ht hs hψ.continuous.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hle, hpos.le⟩)
    exact hne θ hθ hθ0
  have hne₁ : ∀ θ ∈ Ioo 0 p, ψ θ ≠ 0 := fun θ hθ h0 => by
    rcases (hz θ ⟨hθ.1.le, hθ.2.trans hp.2⟩).1 h0 with h | h
    exacts [hθ.1.ne' h, hθ.2.ne h]
  have hne₂ : ∀ θ ∈ Ioo p (2 * π), ψ θ ≠ 0 := fun θ hθ h0 => by
    rcases (hz θ ⟨(hp.1.trans hθ.1).le, hθ.2⟩).1 h0 with h | h
    exacts [(hp.1.trans hθ.1).ne' h, hθ.1.ne' h]
  obtain ⟨s, hs, hs0⟩ : ∃ s ∈ Ioo 0 p, 0 < ψ s := by
    have h1 := ((hasDerivAt_iff_tendsto_slope.1 hder).eventually (lt_mem_nhds hd)).filter_mono
      (nhdsGT_le_nhdsNE 0)
    obtain ⟨s, hs, hsI⟩ := (h1.and (Ioo_mem_nhdsGT hp.1)).exists
    refine ⟨s, hsI, ?_⟩
    rw [slope_def_field, h00, sub_zero, sub_zero] at hs
    exact (div_pos_iff_of_pos_right hsI.1).1 hs
  obtain ⟨t, ht, ht0⟩ : ∃ t ∈ Ioo p (2 * π), ψ t < 0 := by
    have h1 := ((hasDerivAt_iff_tendsto_slope.1 hderT).eventually (lt_mem_nhds hd)).filter_mono
      (nhdsLT_le_nhdsNE (2 * π))
    obtain ⟨t, ht, htI⟩ := (h1.and (Ioo_mem_nhdsLT hp.2)).exists
    refine ⟨t, htI, ?_⟩
    rw [slope_def_field, hT, sub_zero] at ht
    by_contra hle
    exact absurd ht (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (not_lt.1 hle)
      (sub_nonpos.2 htI.2.le)))
  refine ⟨hψ, hψp, hp.1, by linarith [hp.2], h00, (hz p ⟨hp.1.le, hp.2⟩).2 (.inr rfl), hd.ne',
    hdp, fun θ hθ => hsign hne₁ hs hθ hs0, fun θ hθ => ?_⟩
  rw [zero_add] at hθ
  rcases lt_or_gt_of_ne (hne₂ θ hθ) with h | h
  exacts [h, absurd (hsign hne₂ hθ ht h) (not_lt.2 ht0.le)]

/-- **Graphs with two zeros form a band pair**: the lower circles are the cores and the upper ones
the graphs of twice crossing functions. -/
theorem exists_isBandPair_graph {D : PointedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface}
    (hG : IsBandFamily (range D.w) G) {g : Fin D.d → ℝ → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hgp : ∀ i, Periodic (g i) (2 * π)) (hgb : ∀ i t, |g i t| < 1)
    (hcross : ∀ i, ∃ a b, IsTwoCrossing (g i) a b)
    (hl : ∀ i, range (D.lower i) = range fun u => G i (u, 0))
    (hu : ∀ i, range (D.upper i) = range fun u => G i (u, g i u)) :
    ∃ G', IsBandPair D G' := by
  classical
  choose a b hab using hcross
  have hex := fun i => exists_sineCoordinates (f := fun _ => 0) contDiff_const (hg i)
    (fun _ => rfl) (hgp i) (fun _ => by simp) (hgb i) (a := a i) (b := b i)
    (by simpa using hab i) (c := 1 / 4) (by norm_num)
  choose Φ A hΦ hmono hsurj hΦd hshift hΦ0 hΦπ hA hA1 hAb hAp hAi hAs hAd hA0 hAr using hex
  have hb : ∀ i, IsBand (G i ∘ A i) := fun i =>
    (hG.isBand i).comp (hA i) (hAb i) (hAp i) (hAi i) (hAd i)
  refine ⟨fun i => if IsPositiveAt (G i ∘ A i) 0 then G i ∘ A i else flipBand (G i ∘ A i),
    ⟨⟨fun i => ?_, fun i j p q _ _ he => ?_, fun i p _ => ?_⟩, fun i => ?_, fun i => ?_,
      fun i => ?_⟩⟩
  · split_ifs
    exacts [hb i, (hb i).flipBand]
  · split_ifs at he <;> exact hG.eq_of_apply_eq i j _ _ (hAb i _) (hAb j _) he
  · split_ifs <;> exact hG.notMem i _ (hAb i _)
  · split_ifs with h
    exacts [h, (hb i).isPositive_flipBand.2 h]
  · have e : (range fun u => (G i ∘ A i) (u, 0)) = range (D.lower i) := by
      simp only [comp_apply, hA0, hl]
      exact (hsurj i).range_comp fun t => G i (t, 0)
    rw [← e]
    split_ifs
    exacts [rfl, (range_flipBand (k := fun _ => 0) fun _ => neg_zero).symm]
  · have e : (range fun u => (G i ∘ A i) (u, lensHeight u)) = range (D.upper i) := by
      simp only [comp_apply, show ∀ u, lensHeight u = 1 / 4 * Real.sin u from fun u => by
        rw [lensHeight]; ring, hAr, hu]
      exact (hsurj i).range_comp fun t => G i (t, g i t)
    rw [← e]
    split_ifs
    exacts [rfl, (range_flipBand fun u => (lensHeight_add_pi u).symm).symm]

end Isotopy

namespace MinusParity

open _root_.FloerAnalysis.MinusParity

/-- **The parity of graphs with two zeros vanishes**: when a diagram with one basepoint carries
two systems of which one is made of graphs with two zeros over the other, the parity of each
generator is zero. -/
theorem parity_eq_zero_of_isGraphOver [Fact (1 ≤ (3 : ℝ≥0∞))] {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {D : PointedDiagram}
    {β γ : Fin D.d → SimpleClosedCurve (𝓡 2) F} {Z : Fin D.d → F} (hg : IsGraphOver β γ Z)
    (e : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ D.Surface) (hβ : ∀ i, range (D.lower i) = e '' (β i).range)
    (hγ : ∀ i, range (D.upper i) = e '' (γ i).range) (hk : D.k = 1) (A : AnalyticData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hr : D.IsMinusRegular 3 J) (x : D.Generator) :
    Degeneration.parity D.lower D.upper J x = 0 := by
  classical
  obtain ⟨E, f, hE, hdis, hfs⟩ := hg
  choose hcore hf hper hgraph _ _ hd0 p hp hdp hzero using hfs
  have hbdd : ∀ i, ∃ M, 0 < M ∧ ∀ t, |f i t| < M := fun i => by
    obtain ⟨M, hM⟩ := ((hper i).compact_of_continuous one_ne_zero
      (hf i).continuous).isBounded.exists_norm_le
    have h0 : 0 ≤ M := (norm_nonneg _).trans (hM _ ⟨0, rfl⟩)
    exact ⟨M + 1, by linarith, fun t => (hM _ ⟨t, rfl⟩).trans_lt (lt_add_one M)⟩
  choose M hM0 hM using hbdd
  have hT := Real.two_pi_pos
  set L : Fin D.d → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun i =>
    ((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (M i • ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hL' : ∀ i r, L i r = (r.1 / (2 * π), M i * r.2) := fun i r => by
    simp [hL, div_eq_inv_mul]
  set G : Fin D.d → ℝ × ℝ → D.Surface := fun i r => e (E i (L i r)) with hG
  -- a point of a band over the strip has height below `M`
  have hinj : ∀ {i j : Fin D.d} {u v : ℝ × ℝ}, e (E i u) = e (E j v) → i = j :=
    fun {i j u v} h => by
    by_contra hij
    exact disjoint_left.1 (hdis hij) ⟨u, rfl⟩ ⟨v, (e.injective h).symm⟩
  set j₀ : Fin D.d := ⟨0, D.d_pos⟩
  set q : D.Surface := e (E j₀ (0, M j₀)) with hq
  have hband : ∀ i, Isotopy.IsBand (G i) := fun i => by
    refine ⟨e.contMDiff.comp ((hE i).contMDiff.comp (L i).contDiff.contMDiff), fun s t => ?_,
      fun r _ => ?_, fun u v _ _ h => ?_⟩
    · simp only [hG, hL']
      rw [show (s + 2 * π) / (2 * π) = s / (2 * π) + 1 by field_simp, (hE i).periodic]
    · refine IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) D.Surface
        (IsLocalDiffeomorphAt.comp (𝓡 2) F ?_ ((hE i).isLocalDiffeomorph (L i r)))
        (e.isLocalDiffeomorph _)
      refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (Eventually.of_forall fun y => (L i).contDiff.contMDiff y) ?_
      rw [mfderiv_eq_fderiv, (L i).fderiv]
      show Bijective fun v : ℝ × ℝ => L i v
      rw [funext (hL' i)]
      refine bijective_iff_has_inverse.2 ⟨fun v : ℝ × ℝ => (2 * π * v.1, v.2 / M i),
        fun v : ℝ × ℝ => ?_, fun v : ℝ × ℝ => ?_⟩
      all_goals exact Prod.ext (by field_simp) (by field_simp [(hM0 i).ne'])
    · obtain ⟨h2, m, h1⟩ := (hE i).injective_mod _ _ (e.injective h)
      simp only [hL'] at h1 h2
      refine ⟨mul_left_cancel₀ (hM0 i).ne' h2, -m, ?_⟩
      field_simp at h1
      push_cast
      linarith
  have hqG : ∀ i (r : ℝ × ℝ), |r.2| < 1 → G i r ≠ q := fun i r hr h => by
    obtain rfl := hinj h
    obtain ⟨h2, -⟩ := (hE j₀).injective_mod _ _ (e.injective h)
    simp only [hL'] at h2
    have := (abs_lt.1 hr).2
    nlinarith [hM0 j₀]
  set g : Fin D.d → ℝ → ℝ := fun i u => f i (u / (2 * π)) / M i with hgdef
  have hgb : ∀ i t, |g i t| < 1 := fun i t => by
    rw [hgdef, abs_div, abs_of_pos (hM0 i), div_lt_one (hM0 i)]
    exact hM i _
  have hsurj : Surjective fun u : ℝ => u / (2 * π) := fun v => ⟨v * (2 * π), by field_simp⟩
  have hcomp : ∀ s : Set F, ∀ k : ℝ → F, s = range k →
      e '' s = range fun u : ℝ => e (k (u / (2 * π))) := fun s k hs => by
    rw [hs, ← range_comp]
    exact (hsurj.range_comp (⇑e ∘ k)).symm
  have hlow : ∀ i, range (D.lower i) = range fun u => G i (u, 0) := fun i => by
    rw [hβ, hcomp _ _ (hcore i).symm]
    simp only [hG, hL', mul_zero]
  have hupp : ∀ i, range (D.upper i) = range fun u => G i (u, g i u) := fun i => by
    rw [hγ, hcomp _ _ (hgraph i).symm]
    simp only [hG, hL', hgdef, mul_div_cancel₀ _ (hM0 i).ne']
  have hqoff : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
    simp only [offCurves, mem_compl_iff, mem_union, curveUnion, mem_iUnion, comp_apply, hlow, hupp,
      mem_range, not_or, not_exists]
    exact ⟨fun i u h => hqG i (u, 0) (by simp) h, fun i u h => hqG i (u, g i u) (hgb i u) h⟩
  -- the band pair
  set D' := D.atPoint hk hqoff
  have hfam : Isotopy.IsBandFamily (range D'.w) G := ⟨hband,
    fun i j u v _ _ h => hinj h, fun i r hr => by
      rintro ⟨m, hm⟩
      exact hqG i r hr hm.symm⟩
  obtain ⟨G', hpair⟩ := Isotopy.exists_isBandPair_graph (D := D') hfam (g := g)
    (fun i => ((hf i).comp (contDiff_id.div_const _)).div_const _)
    (fun i u => by
      simp only [hgdef]
      rw [show (u + 2 * π) / (2 * π) = u / (2 * π) + 1 by field_simp, hper i])
    hgb (fun i => by
      have hd : ∀ u, deriv (g i) u = deriv (f i) (u / (2 * π)) / (2 * π) / M i := fun u => by
        refine HasDerivAt.deriv ?_
        have h1 := ((hf i).differentiable (by simp) (u / (2 * π))).hasDerivAt.comp u
          ((hasDerivAt_id u).div_const (2 * π))
        exact (h1.congr_deriv (by ring)).div_const (M i)
      refine Isotopy.exists_isTwoCrossing (p := 2 * π * p i)
        (((hf i).comp (contDiff_id.div_const _)).div_const _) (fun u => by
          simp only [hgdef]
          rw [show (u + 2 * π) / (2 * π) = u / (2 * π) + 1 by field_simp, hper i])
        ⟨mul_pos hT (hp i).1, mul_lt_of_lt_one_right hT (hp i).2⟩ ?_ ?_ fun t ht => ?_
      · rw [hd, zero_div]
        exact div_ne_zero (div_ne_zero (hd0 i) hT.ne') (hM0 i).ne'
      · rw [hd, mul_div_cancel_left₀ _ hT.ne']
        exact div_ne_zero (div_ne_zero (hdp i) hT.ne') (hM0 i).ne'
      · rw [hgdef, div_eq_zero_iff, or_iff_left (hM0 i).ne',
          hzero i _ ⟨div_nonneg ht.1 hT.le, (div_lt_one hT).2 ht.2⟩, div_eq_zero_iff,
          or_iff_left hT.ne', div_eq_iff hT.ne', mul_comm (p i)])
    hlow hupp
  obtain ⟨A'⟩ := Diag.nonempty_analyticData D'
  obtain ⟨K, ⟨hK, hKr⟩, -⟩ := A'.toNearlySymmetricData.exists_of_holdsForGenericPath
    (D'.holdsForGenericPath_isMinusRegular hk A') (D'.holdsForGenericPath_isMinusRegular hk A')
  rw [Degeneration.parity_eq_of_atPoint hk A A' hJ hr hK hKr x]
  exact hpair.parity_eq_zero hk A' hK hKr x

end MinusParity

end FurtherProofs.RationalSurgery.FloerAnalysis
