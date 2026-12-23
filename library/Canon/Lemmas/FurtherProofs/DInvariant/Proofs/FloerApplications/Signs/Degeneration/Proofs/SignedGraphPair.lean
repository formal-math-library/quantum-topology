import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedOrientations
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Degeneration.Proofs.BandPairVanishing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Degeneration.Proofs.SignedBiholomorphism

/-!
# The signed count of graphs with two zeros

Graphs with two zeros over the circles of a system are a band pair at a basepoint off their bands.
The signed count sees neither the path, nor the data, nor the basepoint, nor the system of
orientations, so it vanishes.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Signs.Degeneration.exists_isBandPair_atPoint_of_isGraphOver`:
  the band pair.
* `FurtherProofs.DInvariant.FarFloer.Signs.Degeneration.signedFull_eq_zero_of_isGraphOver`: the
  count vanishes.
* `FurtherProofs.DInvariant.FarFloer.Signs.Degeneration.signedFull_eq_zero_of_realisation`: at
  every realisation.
-/

open scoped Manifold ContDiff ENNReal Topology Real

open Set Function Filter Canon HeegaardFloer

open FloerAnalysis FloerAnalysis.MinusParity

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Signs.Degeneration

open _root_.FarFloer.Signs _root_.FarFloer.Signs.Degeneration

/-- **Graphs with two zeros are a band pair at another basepoint**, off their bands. -/
theorem exists_isBandPair_atPoint_of_isGraphOver {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {D : PointedDiagram}
    {β γ : Fin D.d → SimpleClosedCurve (𝓡 2) F} {Z : Fin D.d → F} (hg : IsGraphOver β γ Z)
    (e : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ D.Surface) (hβ : ∀ i, range (D.lower i) = e '' (β i).range)
    (hγ : ∀ i, range (D.upper i) = e '' (γ i).range) (hk : D.k = 1) :
    ∃ (q : D.Surface) (hq : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
      (G : Fin D.d → ℝ × ℝ → D.Surface), FloerAnalysis.Isotopy.IsBandPair (D.atPoint hk hq) G := by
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
  have hband : ∀ i, FloerAnalysis.Isotopy.IsBand (G i) := fun i => by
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
  have hfam : FloerAnalysis.Isotopy.IsBandFamily (range D'.w) G := ⟨hband,
    fun i j u v _ _ h => hinj h, fun i r hr => by
      rintro ⟨m, hm⟩
      exact hqG i r hr hm.symm⟩
  obtain ⟨G', hpair⟩ := FloerAnalysis.Isotopy.exists_isBandPair_graph (D := D') hfam (g := g)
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
      refine FloerAnalysis.Isotopy.exists_isTwoCrossing (p := 2 * π * p i)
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
  exact ⟨q, hqoff, G', hpair⟩

/-- **The signed count of graphs with two zeros vanishes.** -/
theorem signedFull_eq_zero_of_isGraphOver [Fact (1 ≤ (3 : ℝ≥0∞))] {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {D : PointedDiagram}
    {β γ : Fin D.d → SimpleClosedCurve (𝓡 2) F} {Z : Fin D.d → F} (hg : IsGraphOver β γ Z)
    (e : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ D.Surface) (hβ : ∀ i, range (D.lower i) = e '' (β i).range)
    (hγ : ∀ i, range (D.upper i) = e '' (γ i).range) (hk : D.k = 1) (A : AnalyticData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hr : D.IsMinusRegular 3 J) (s : TamedSystem D.lower D.upper)
    (x : D.Generator) : signedFull D.lower D.upper s J x = 0 := by
  obtain ⟨q, hq, G, hpair⟩ := exists_isBandPair_atPoint_of_isGraphOver hg e hβ hγ hk
  obtain ⟨A'⟩ := Diag.nonempty_analyticData (D.atPoint hk hq)
  obtain ⟨K, o', hK, hKr, h0⟩ := exists_signedFull_eq_zero_of_isBandPair hpair hk A'
    fun K o' hK hKr => hasSignedPairs_of_isMinusRegular A' hk (by norm_num) ENNReal.ofNat_ne_top
      hK hKr (fun _ h => h) o'
  exact ((signedFull_eq_of_atPoint hk A A' s hJ hr hK hKr x).trans
    (signedFull_eq_of_orientations (D := D.atPoint hk hq) A' hK (fun _ h => h)
      (fun K' hK' => isTamedPath_of_isPath hK') o' s x)).trans (h0 x)

/-- **The signed count vanishes at every realisation of graphs with two zeros**, for every system
of orientations of the tamed paths. -/
theorem signedFull_eq_zero_of_realisation {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {n : ℕ}
    (o : Canon.ManifoldOrientation (𝓡 2) F) (β γ : Fin n → SimpleClosedCurve (𝓡 2) F)
    (Z : Fin n → F) (hg : IsGraphOver β γ Z)
    (R : Realisation (fun C a b J => IsDiagramPath C a b J) o β γ Z)
    (s : TamedSystem R.a R.b) : signedFull R.a R.b s R.J R.x = 0 := by
  obtain ⟨C, e, he, a, b, ha, hb, -, J, hgood, x, -⟩ := R
  cases hgood with
  | intro D hk A J hJ hr =>
    exact signedFull_eq_zero_of_isGraphOver hg e ha.range_eq hb.range_eq hk A hJ hr s x

end FurtherProofs.DInvariant.FarFloer.Signs.Degeneration

end
