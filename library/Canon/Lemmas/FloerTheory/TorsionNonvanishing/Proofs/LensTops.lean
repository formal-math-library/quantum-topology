/-
Bands of two twice crossing graphs with the origin at their top crossing.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandPair
import Canon.Lemmas.FloerAnalysis.ISO.SineCoordinates

/-!
# The top of the lenses of two graphs

In positive bands in which two twice crossing graphs are the core and the graph of `sin / 4`, the
origin is the crossing at which the second graph rises through the first, seen in the orientation
of the surface: this is the top of the two lenses.

## Main results

* `FloerTheory.TorsionNonvanishing.exists_topBands`: such bands, with their origins.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Manifold3 FloerAnalysis FloerAnalysis.Isotopy

noncomputable section

namespace FloerTheory.TorsionNonvanishing

/-- A change of coordinates over the angle that carries the axis and the graph of `sin / 4` to
two graphs, the second rising through the first at the angle of the origin, has positive
determinant at the origin. -/
theorem det_pos_of_rising {f g : ℝ → ℝ} {a b : ℝ} (hcr : IsTwoCrossing (fun s => g s - f s) a b)
    (hf : ContDiff ℝ ∞ f) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦd : 0 < deriv Φ 0) (hΦ0 : Φ 0 = a)
    {A : ℝ × ℝ → ℝ × ℝ} (hA : ContDiff ℝ ∞ A) (hA0 : ∀ u, A (u, 0) = (Φ u, f (Φ u)))
    (hAr : ∀ u, A (u, 1 / 4 * Real.sin u) = (Φ u, g (Φ u))) :
    0 < (fderiv ℝ A (0, 0) (1, 0)).1 * (fderiv ℝ A (0, 0) (0, 1)).2 -
      (fderiv ℝ A (0, 0) (1, 0)).2 * (fderiv ℝ A (0, 0) (0, 1)).1 := by
  have hd : 0 < deriv (fun s => g s - f s) a := by
    refine lt_of_le_of_ne ?_ hcr.deriv_left.symm
    refine ge_of_tendsto (((hcr.contDiff.differentiable (by simp)) a).hasDerivAt.tendsto_slope
      |>.mono_left (nhdsGT_le_nhdsNE a)) ?_
    filter_upwards [Ioo_mem_nhdsGT hcr.lt] with s hs
    rw [slope_def_field, hcr.eq_zero_left, sub_zero]
    exact div_nonneg (hcr.pos s hs).le (by linarith [hs.1])
  set L := fderiv ℝ A (0, 0)
  have hAdiff : HasFDerivAt A L (0, 0) :=
    (hA.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hΦ' : HasDerivAt Φ (deriv Φ 0) 0 := ((hΦ.differentiable (by simp)) 0).hasDerivAt
  have hcurve : ∀ {k e : ℝ → ℝ} {k' e' : ℝ}, k 0 = 0 → HasDerivAt k k' 0 → HasDerivAt e e' a →
      (∀ u, A (u, k u) = (Φ u, e (Φ u))) → L (1, k') = (deriv Φ 0, e' * deriv Φ 0) :=
    fun {k e k' e'} hk0 hk he hAk => by
      have h1 := hAdiff.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).prodMk hk)
        (by simp [hk0])
      have h2 : HasDerivAt (fun u => (Φ u, e (Φ u))) (deriv Φ 0, e' * deriv Φ 0) 0 :=
        hΦ'.prodMk (he.comp_of_eq 0 hΦ' hΦ0.symm)
      exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => (hAk u).symm)).unique h2
  have hfd := ((hf.differentiable (by simp)) a).hasDerivAt
  have hgd : HasDerivAt g (deriv (fun s => g s - f s) a + deriv f a) a :=
    (((hcr.contDiff.differentiable (by simp)) a).hasDerivAt.add hfd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp)
  have e0 := hcurve (k := fun _ => 0) rfl (hasDerivAt_const 0 0) hfd hA0
  have e1 := hcurve (k := fun u => 1 / 4 * Real.sin u) (by simp)
    ((Real.hasDerivAt_sin 0).const_mul (1 / 4)) hgd hAr
  rw [Real.cos_zero, mul_one] at e1
  have e2 : L (0, 1) = (4 : ℝ) • (L (1, 1 / 4) - L (1, 0)) := by
    rw [← map_sub, ← map_smul]
    norm_num
  rw [e2, e0, e1]
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, sub_self,
    mul_zero, sub_zero, ← sub_mul, add_sub_cancel_right]
  positivity

open scoped Classical in
/-- **Bands of two twice crossing graphs with their tops at the origins.** -/
theorem exists_topBands {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {ι : Type*} {K : Set S} {G : ι → ℝ × ℝ → S} (hG : IsBandFamily K G) {f g : ι → ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hfp : ∀ i, Periodic (f i) (2 * π)) (hgp : ∀ i, Periodic (g i) (2 * π))
    (hfb : ∀ i s, |f i s| < 1) (hgb : ∀ i s, |g i s| < 1)
    {a b : ι → ℝ} (hab : ∀ i, IsTwoCrossing (fun s => g i s - f i s) (a i) (b i)) :
    ∃ H : ι → ℝ × ℝ → S, IsBandFamily K H ∧ (∀ i, IsPositiveAt (H i) 0) ∧
      (∀ i, (range fun u => H i (u, 0)) = range fun s => G i (s, f i s)) ∧
      (∀ i, (range fun u => H i (u, lensHeight u)) = range fun s => G i (s, g i s)) ∧
      ∀ i, H i (0, 0) = if IsPositiveAt (G i) 0 then G i (a i, f i (a i))
        else G i (b i, f i (b i)) := by
  choose Φ A hΦ _ hsurj hΦd _ hΦ0 hΦπ hA _ hAb hAp hAi _ hAd hA0 hAr using fun i =>
    exists_sineCoordinates (hf i) (hg i) (hfp i) (hgp i) (hfb i) (hgb i) (hab i)
      (c := 1 / 4) (by norm_num)
  have hband : ∀ i, IsBand (G i ∘ A i) := fun i =>
    (hG.isBand i).comp (hA i) (hAb i) (hAp i) (hAi i) (hAd i)
  have hp : ∀ i, IsPositiveAt (G i ∘ A i) 0 ↔ IsPositiveAt (G i) 0 := fun i =>
    (hG.isBand i).isPositiveAt_comp ((hA i).differentiable (by simp)).differentiableAt (hAb i _)
      (det_pos_of_rising (hab i) (hf i) (hΦ i) (hΦd i 0) (hΦ0 i) (hA i) (hA0 i) (hAr i))
  have he : ∀ {v : ℝ → ℝ} {k : ι → ℝ → ℝ} (i),
      (∀ u, A i (u, v u) = (Φ i u, k i (Φ i u))) →
      (range fun u => (G i ∘ A i) (u, v u)) = range fun s => G i (s, k i s) := fun {v k} i h => by
    simp only [comp_apply, h]
    exact (hsurj i).range_comp fun u => G i (u, k i u)
  refine ⟨fun i => if IsPositiveAt (G i) 0 then G i ∘ A i else flipBand (G i ∘ A i),
    ⟨fun i => ?_, fun i j p q _ _ e => ?_, fun i p _ => ?_⟩, fun i => ?_, fun i => ?_,
    fun i => ?_, fun i => ?_⟩ <;> try dsimp only at *
  · split_ifs
    exacts [hband i, (hband i).flipBand]
  · split_ifs at e <;> exact hG.eq_of_apply_eq i j _ _ (hAb i _) (hAb j _) e
  · split_ifs <;> exact hG.notMem i _ (hAb i _)
  · split_ifs with h
    exacts [(hp i).2 h, (hband i).isPositive_flipBand.2 fun h' => h ((hp i).1 h')]
  · have e := he (v := fun _ => 0) (k := f) i (hA0 i)
    split_ifs
    exacts [e, (range_flipBand (k := fun _ => 0) fun _ => neg_zero).trans e]
  · have e := he (v := lensHeight) (k := g) i fun u => by
      rw [lensHeight, show Real.sin u / 4 = 1 / 4 * Real.sin u by ring, hAr]
    split_ifs
    exacts [e, (range_flipBand fun u => (lensHeight_add_pi u).symm).trans e]
  · split_ifs
    · simp [hA0, hΦ0]
    · simp [flipBand, hA0, hΦπ]

end FloerTheory.TorsionNonvanishing

end
