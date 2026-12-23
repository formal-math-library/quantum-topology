/-
Small translates of disjoint circles off a closed set.
-/
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Triple

/-!
# Small translates off a closed set

The graphs of two small waves over the cores of bands cross transversally in two points in each
band and are homotopic off the other bands and the set the bands avoid: they are translates of
one another off it.

## Main definitions

* `FloerTheory.AbsoluteGrading.IsTranslatePair Q b c`: translates of one another off `Q`.

## Main results

* `FloerTheory.AbsoluteGrading.isTranslatePair_bandCurve`: the graphs of two waves.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.SmallTranslate
open FloerAnalysis.Isotopy (IsBand IsBandFamily bandCurve wave)

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {b : Fin d → Circle → S} {Q : Set S}

/-- The systems `b` and `c` are translates of one another off `Q`: they cross transversally, a
circle of `b` meets no circle of `c` but its partner, which it meets in two points and to which it
is homotopic off `Q` and the other circles of both systems. -/
structure IsTranslatePair (Q : Set S) (b c : Fin d → Circle → S) : Prop where
  /-- The crossings are transverse. -/
  transverse : IsTransversePair b c
  /-- Circles that are no partners are disjoint. -/
  disjoint : ∀ i j, j ≠ i → Disjoint (range (b i)) (range (c j))
  /-- Partners meet twice. -/
  meetTwice : ∀ i, (range (b i) ∩ range (c i)).ncard = 2
  /-- Partners are homotopic off `Q` and the other circles. -/
  homotopic : ∀ i, ∃ F : unitInterval × Circle → S, Continuous F ∧ (∀ u, F (0, u) = b i u) ∧
    (∀ u, F (1, u) = c i u) ∧ ∀ p, F p ∉ Q ∪ otherCircles b ∅ i ∪ otherCircles c ∅ i

/-- A nonzero pair of coefficients is the shift of a positive amplitude. -/
theorem exists_shift_eq {u : ℝ × ℝ} (hu : u ≠ 0) : ∃ r φ : ℝ, 0 < r ∧ shift r φ = u := by
  set w : ℂ := ⟨u.1, -u.2⟩
  have hw : w ≠ 0 := fun h => hu <| Prod.ext (congrArg Complex.re h) <| by
    have := congrArg Complex.im h
    simpa [w] using this
  exact ⟨‖w‖, w.arg, norm_pos_iff.2 hw, Prod.ext
    (Complex.norm_mul_cos_arg w) (by simp [shift, Complex.norm_mul_sin_arg, w])⟩

variable [RiemannSurface S]

/-- **The graphs of two small waves** are translates of one another. -/
theorem isTranslatePair_bandCurve {G : Fin d → ℝ × ℝ → S} (hB : IsBandFamily Q G) {v w : ℝ × ℝ}
    (hv : |v.1| + |v.2| < 1) (hw : |w.1| + |w.2| < 1) (hvw : v ≠ w) :
    IsTranslatePair Q (bandCurve G v) (bandCurve G w) := by
  have hlt : ∀ {u : ℝ × ℝ}, |u.1| + |u.2| < 1 → ∀ s, |wave u s| < 1 :=
    fun hu s => (Isotopy.abs_wave_le _ s).trans_lt hu
  have hrng : ∀ (u : ℝ × ℝ) j, range (bandCurve G u j) = range fun s => G j (s, wave u s) :=
    fun u j => hB.range_bandCurve u j
  obtain ⟨r, φ, hr, hrφ⟩ := exists_shift_eq (sub_ne_zero.2 hvw)
  have hmeet : ∀ i j s t, G i (s, wave v s) = G j (t, wave w t) →
      i = j ∧ Real.sin (t - φ) = 0 ∧ ∃ k : ℤ, s = t + k * (2 * π) := fun i j s t h => by
    obtain rfl := hB.eq_of_apply_eq i j (s, _) (t, _) (hlt hv s) (hlt hw t) h
    obtain ⟨h2, k, hk⟩ := (hB.isBand i).injective (s, _) (t, _) (hlt hv s) (hlt hw t) h
    simp only at hk
    replace h2 : wave v s = wave w t := h2
    obtain rfl : s = t + k * (2 * π) := by linarith
    rw [(Isotopy.periodic_wave v).int_mul k t, ← sub_eq_zero, ← Isotopy.wave_sub, ← hrφ, wave_shift,
      mul_eq_zero] at h2
    exact ⟨rfl, h2.resolve_left hr.ne', k, rfl⟩
  have hzero : ∀ t, Real.sin (t - φ) = 0 → wave v t = wave w t := fun t h => by
    rw [← sub_eq_zero, ← Isotopy.wave_sub, ← hrφ, wave_shift, h, mul_zero]
  refine ⟨fun i j s t hst => ?_, fun i j hij => ?_, fun i => ?_, fun i => ?_⟩
  · exact SmallTranslate.crossingSign_ne_zero <|
      (hB.isTransverse_waveGraph hv hw hvw).velocity_circleDescent
        (hB.isCircleSystem_waveGraph hv) (hB.isCircleSystem_waveGraph hw) i j s t hst
  · rw [hrng, hrng, disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact hij (hmeet i j s t ht.symm).1.symm
  · have hne : G i (φ, wave v φ) ≠ G i (φ + π, wave v (φ + π)) := fun h => by
      obtain ⟨-, k, hk⟩ := (hB.isBand i).injective _ _ (hlt hv _) (hlt hv _) h
      simp only at hk
      have h1 : ((2 * k : ℤ) : ℝ) * π = (-1 : ℤ) * π := by push_cast; linarith
      have h2 : (2 * k : ℤ) = -1 := Int.cast_injective (mul_right_cancel₀ Real.pi_ne_zero h1)
      omega
    have : range (bandCurve G v i) ∩ range (bandCurve G w i) =
        {G i (φ, wave v φ), G i (φ + π, wave v (φ + π))} := by
      rw [hrng, hrng]
      refine Subset.antisymm ?_ (insert_subset ⟨⟨φ, rfl⟩, φ, ?_⟩
        (singleton_subset_iff.2 ⟨⟨φ + π, rfl⟩, φ + π, ?_⟩))
      · rintro _ ⟨⟨s, rfl⟩, t, ht⟩
        obtain ⟨-, h0, k, rfl⟩ := hmeet i i s t ht.symm
        obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h0
        simp only [(Isotopy.periodic_wave v).int_mul k t, (hB.isBand i).periodic_int]
        rcases Int.even_or_odd m with ⟨l, rfl⟩ | ⟨l, rfl⟩
        · refine Or.inl ?_
          rw [show t = φ + l * (2 * π) by push_cast at hm; linarith,
            (Isotopy.periodic_wave v).int_mul, (hB.isBand i).periodic_int]
        · refine Or.inr ?_
          rw [mem_singleton_iff, show t = φ + π + l * (2 * π) by push_cast at hm; linarith,
            (Isotopy.periodic_wave v).int_mul, (hB.isBand i).periodic_int]
      · simp only [hzero φ (by simp)]
      · simp only [hzero (φ + π) (by simp)]
    rw [this, ncard_pair hne]
  · have hsm := Isotopy.contMDiff_circleDescent_family
      (c := fun p : ℝ × ℝ => G i (p.2, wave (v + p.1 • (w - v)) p.2))
      ((hB.isBand i).contMDiff.comp (contDiff_snd.prodMk (by
        simp only [wave, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        fun_prop)).contMDiff) fun τ θ => by
        simp only [Isotopy.periodic_wave _ θ, (hB.isBand i).periodic]
    refine ⟨fun p => bandCurve G (v + (p.1 : ℝ) • (w - v)) i p.2,
      hsm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd),
      fun u => by simp, fun u => by simp, fun p => ?_⟩
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.2
    have habs : ∀ x y : ℝ, |x + (p.1 : ℝ) * (y - x)| ≤ (1 - p.1) * |x| + p.1 * |y| := fun x y =>
      calc |x + (p.1 : ℝ) * (y - x)| = |(1 - p.1) * x + p.1 * y| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by
          rw [abs_mul, abs_mul, abs_of_nonneg p.1.2.1, abs_of_nonneg (sub_nonneg.2 p.1.2.2)])
    have hq : |(v + (p.1 : ℝ) • (w - v)).1| + |(v + (p.1 : ℝ) • (w - v)).2| < 1 := by
      have h₁ := habs v.1 w.1
      have h₂ := habs v.2 w.2
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul]
      rcases eq_or_lt_of_le p.1.2.1 with h | h
      · rw [← h]; simpa using hv
      · nlinarith [p.1.2.2]
    show bandCurve G (v + (p.1 : ℝ) • (w - v)) i p.2 ∉ _
    rw [← hθ, hB.bandCurve_exp hq]
    simp only [otherCircles, empty_union, mem_union, mem_iUnion, mem_ofPred_eq, exists_prop,
      not_or, not_exists, not_and]
    refine ⟨⟨hB.notMem i _ (hlt hq θ), fun j hj hm => ?_⟩, fun j hj hm => ?_⟩
    · rw [hrng] at hm
      obtain ⟨s, hs⟩ := hm
      exact hj (hB.eq_of_apply_eq j i (s, _) _ (hlt hv s) (hlt hq θ) hs)
    · rw [hrng] at hm
      obtain ⟨s, hs⟩ := hm
      exact hj (hB.eq_of_apply_eq j i (s, _) _ (hlt hw s) (hlt hq θ) hs)

end FloerTheory.AbsoluteGrading
