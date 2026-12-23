/-
A small translate of a diagram gives a triple of a cobordism without handles.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.SURG.WindingCurve
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Translate
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Triple.Basic

/-!
# The triple of a small translate

Two families of attaching circles and the graph of a small shift of the second form a triple
subordinate to a link with no component: each circle of the second family meets its translate in
two points and nothing else, and no common point of these lies on the first family.

## Main results

* `FloerAnalysis.SmallTranslate.IsSetting.isTwoHandleTriple`: the triple.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.SmallTranslate

open Isotopy (IsBand IsBandFamily bandCurve bandDeriv wave)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b : Fin d → Circle → S} {z : S} {G : Fin d → ℝ × ℝ → S} {L : Fin d → Fin d → Set ℝ}
  {φ η : ℝ}

omit [RiemannSurface S] in
/-- The velocities are independent where the sign of a crossing is not zero. -/
theorem crosses_of_isTransversePair (h : IsTransversePair a b) : CurveFamily.Crosses a b :=
  fun i j s t hst h0 => h i j s t hst (by simp [crossingSign, h0])

/-- The height of a small shift is small. -/
theorem abs_height_lt (hη : 0 ≤ η) (hη' : η ≤ 1 / 16) (s : ℝ) :
    |η * Real.sin (s - φ)| < 1 := by
  rw [abs_mul, abs_of_nonneg hη]
  exact (mul_le_of_le_one_right hη (Real.abs_sin_le_one _)).trans_lt (by linarith)

namespace IsSetting

variable (hS : IsSetting a b z G L φ)

include hS

omit [RiemannSurface S] in
/-- The point set of a translated circle. -/
theorem range_translate (j : Fin d) :
    range (bandCurve G (shift η φ) j) = range fun s => G j (s, η * Real.sin (s - φ)) := by
  simp only [hS.bands.range_bandCurve, wave_shift]

omit [RiemannSurface S] in
/-- A common point of a circle and a translated circle is in one band at a zero of the wave. -/
theorem exists_eq_of_upper_eq_translate (hη : 0 < η) (hη' : η ≤ 1 / 16) {i j : Fin d} {s t : ℝ}
    (h : G i (s, 0) = G j (t, η * Real.sin (t - φ))) :
    i = j ∧ Real.sin (t - φ) = 0 ∧ ∃ k : ℤ, s = t + k * (2 * π) := by
  have ht := abs_height_lt (φ := φ) hη.le hη' t
  obtain rfl := hS.bands.eq_of_apply_eq i j (s, 0) (t, _) (by simp) ht h
  obtain ⟨h2, k, hk⟩ := (hS.bands.isBand i).injective (s, 0) (t, _) (by simp) ht h
  simp only at h2 hk
  exact ⟨rfl, by simpa [hη.ne'] using h2.symm, k, by linarith⟩

/-- A circle and its translate meet in two opposite points of the band. -/
theorem range_inter_range (hη : 0 < η) (hη' : η ≤ 1 / 16) (i : Fin d) :
    range (b i) ∩ range (bandCurve G (shift η φ) i) = {G i (φ, 0), G i (φ + π, 0)} := by
  rw [← hS.core, hS.bands.range_bandCurve_zero, hS.range_translate]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨s, rfl⟩, t, ht⟩
    obtain ⟨-, h0, k, rfl⟩ := hS.exists_eq_of_upper_eq_translate hη hη' ht.symm
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h0
    simp only [(hS.bands.isBand i).periodic_int]
    rcases Int.even_or_odd m with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · refine Or.inl ?_
      rw [show t = φ + l * (2 * π) by push_cast at hm; linarith,
        (hS.bands.isBand i).periodic_int]
    · refine Or.inr ?_
      rw [mem_singleton_iff, show t = φ + π + l * (2 * π) by push_cast at hm; linarith,
        (hS.bands.isBand i).periodic_int]
  · rintro _ (rfl | rfl)
    · exact ⟨⟨φ, rfl⟩, φ, by simp⟩
    · exact ⟨⟨φ + π, rfl⟩, φ + π, by simp⟩

omit [RiemannSurface S] in
/-- The two common points of a circle and its translate differ. -/
theorem corner_ne (i : Fin d) : G i (φ, 0) ≠ G i (φ + π, 0) := by
  intro h
  obtain ⟨-, k, hk⟩ := (hS.bands.isBand i).injective _ _ (by simp) (by simp) h
  simp only at hk
  have h1 : ((2 * k : ℤ) : ℝ) * π = (-1 : ℤ) * π := by push_cast; linarith
  have h2 : (2 * k : ℤ) = -1 := Int.cast_injective (mul_right_cancel₀ Real.pi_ne_zero h1)
  omega

/-- The translate is a system of attaching circles. -/
theorem isAttachingFamily_translate (hb : IsAttachingFamily b z) (hη : 0 < η) (hη' : η ≤ 1 / 16)
    (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (he : ∀ j u, e (bandCurve G (shift η φ) j u) = b j u) :
    IsAttachingFamily (bandCurve G (shift η φ)) z := by
  have hv := (abs_shift_le hη.le φ).trans_lt (by linarith : 2 * η < 1)
  have hs := hS.bands.isCircleSystem_waveGraph hv
  refine ⟨hs.isSmoothEmbedding_circleDescent, fun i j hij => ?_, ?_, ?_⟩
  · show Disjoint (range (bandCurve G _ i)) (range (bandCurve G _ j))
    simp only [bandCurve, Manifold.range_circleDescent (hs.periodic _)]
    exact hs.disjoint hij
  · have : (Manifold3.circleSet (bandCurve G (shift η φ)))ᶜ =
        e.symm '' (Manifold3.circleSet b)ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_image, Manifold3.circleSet, mem_iUnion, mem_range]
      constructor
      · refine fun hx => ⟨e x, fun ⟨j, u, hu⟩ => hx ⟨j, u, e.injective ?_⟩,
          e.symm_apply_apply x⟩
        show e _ = e x
        rw [he, hu]
      · rintro ⟨y, hy, rfl⟩ ⟨j, u, hu⟩
        exact hy ⟨j, u, by rw [← he, hu, e.apply_symm_apply]⟩
    rw [this]
    exact hb.2.2.1.image _ e.symm.continuous.continuousOn
  · simp only [Manifold3.circleSet, mem_iUnion, hS.bands.range_bandCurve, mem_range, not_exists]
    exact fun i t h => hS.bands.notMem i _ ((Isotopy.abs_wave_le _ t).trans_lt hv) h

/-- **The triple of a small translate** is one of surgery on no component. -/
theorem isTwoHandleTriple (hT : Surface.IsOfType S d 0 0) (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b z) (hab : IsTransversePair a b) (hη : 0 < η) (hη' : η ≤ 1 / 16)
    (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (he : ∀ j u, e (bandCurve G (shift η φ) j u) = b j u) :
    IsTwoHandleTriple a b (bandCurve G (shift η φ)) z 0 := by
  set c := bandCurve G (shift η φ) with hcdef
  have hv := (abs_shift_le hη.le φ).trans_lt (by linarith : 2 * η < 1)
  have hc := hS.isAttachingFamily_translate hb hη hη' e he
  have hac : IsTransversePair a c := by
    intro i j u t hut
    obtain ⟨s, rfl⟩ := Circle.exp_surjective t
    have hs := hS.translate_exp hη.le hη' j s
    simp only [hcdef, hs] at hut
    have hp := abs_height_lt (φ := φ) hη.le hη' s
    obtain ⟨v, hv0, hva⟩ := (hS.radial j).exists_velocity_eq (hS.bands.isBand j)
      (Diag.isCurveFamily_of_isSmoothEmbedding ha.1 ha.2.1).velocity_ne_zero (p := (s, _)) hp hut
    have hvc : velocity (c j) (Circle.exp s) =
        bandDeriv (G j) (s, η * Real.sin (s - φ)) (1, η * Real.cos (s - φ)) :=
      (hS.bands.isBand j).velocity_eq
        (((hc.1 j).contMDiff.comp contMDiff_circleExp).of_le (by simp))
        (q := fun r => (r, η * Real.sin (r - φ)))
        ((hasDerivAt_id s).prodMk ((by simpa using ((Real.hasDerivAt_sin (s - φ)).comp s
          ((hasDerivAt_id s).sub_const φ)).const_mul η)))
        (Eventually.of_forall fun r => hS.translate_exp hη.le hη' j r)
    refine crossingSign_ne_zero ?_
    rw [hva, hvc]
    exact (hS.bands.isBand j).im_conj_mul_ne_zero hp (by simpa using hv0)
  have hbc : IsTransversePair b c := by
    intro i j s t hst
    refine crossingSign_ne_zero ?_
    have hb0 : b = bandCurve G 0 := hS.core.symm
    subst hb0
    exact (hS.bands.isTransverse_waveGraph (v := 0) (by simp) hv
      (Ne.symm (shift_ne_zero hη φ))).velocity_circleDescent
      (hS.bands.isCircleSystem_waveGraph (by simp)) (hS.bands.isCircleSystem_waveGraph hv)
      i j s t hst
  refine ⟨⟨hT, ha, hb, hc, hab, hac, hbc, ?_⟩, Equiv.refl _, ∅, rfl, fun i j hij => ?_,
    fun i hi => absurd hi (Finset.notMem_empty i), fun i _ => ⟨?_, ?_⟩⟩
  · refine eq_empty_of_forall_notMem fun x ⟨⟨hxa, hxb⟩, hxc⟩ => ?_
    simp only [Manifold3.circleSet, mem_iUnion] at hxa hxb hxc
    obtain ⟨i, hi⟩ := hxa
    obtain ⟨j, hj⟩ := hxb
    obtain ⟨k, hk⟩ := hxc
    rw [← hS.core, hS.bands.range_bandCurve_zero] at hj
    rw [hS.range_translate] at hk
    obtain ⟨s, rfl⟩ := hj
    obtain ⟨t, ht⟩ := hk
    obtain ⟨-, h0, l, rfl⟩ := hS.exists_eq_of_upper_eq_translate hη hη' ht.symm
    rw [(hS.radial j).mem_iff i _ (by simp)] at hi
    apply hS.phase j i _ hi
    rw [show t + l * (2 * π) - φ = t - φ + l * (2 * π) by ring, Real.sin_add_int_mul_two_pi, h0]
  · rw [← hS.core, hS.bands.range_bandCurve_zero, hS.range_translate, disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact hij (hS.exists_eq_of_upper_eq_translate hη hη' ht.symm).1.symm
  · show (range (b i) ∩ range (c i)).ncard = 2
    rw [hS.range_inter_range hη hη', ncard_pair (hS.corner_ne i)]
  · have hper : ∀ τ : ℝ, Periodic (fun θ => G i (θ, wave (τ • shift η φ) θ)) (2 * π) :=
      fun τ θ => by
        simp only [Isotopy.periodic_wave _ θ, (hS.bands.isBand i).periodic]
    have hsm := Isotopy.contMDiff_circleDescent_family
      (c := fun p : ℝ × ℝ => G i (p.2, wave (p.1 • shift η φ) p.2))
      ((hS.bands.isBand i).contMDiff.comp (contDiff_snd.prodMk (by
        simp only [Isotopy.wave, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        fun_prop)).contMDiff) hper
    refine ⟨fun p => bandCurve G ((p.1 : ℝ) • shift η φ) i p.2,
      hsm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd),
      fun u => ?_, ?_, ?_, fun p => ?_⟩
    · simp [hS.core]
    · simpa using (Diag.isCurveFamily_of_isSmoothEmbedding hc.1 hc.2.1).injective i
    · simp [hcdef]
    · obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.2
      have hq : |(((p.1 : ℝ) • shift η φ)).1| + |(((p.1 : ℝ) • shift η φ)).2| < 1 := by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
          abs_of_nonneg p.1.2.1, ← mul_add]
        exact (mul_le_of_le_one_left (by positivity) p.1.2.2).trans_lt hv
      have hp : bandCurve G ((p.1 : ℝ) • shift η φ) i p.2 =
          G i (θ, wave ((p.1 : ℝ) • shift η φ) θ) := by
        rw [← hθ, hS.bands.bandCurve_exp hq]
      have hw := (Isotopy.abs_wave_le ((p.1 : ℝ) • shift η φ) θ).trans_lt hq
      show bandCurve G ((p.1 : ℝ) • shift η φ) i p.2 ∉ _
      rw [hp]
      simp only [otherCircles, empty_union, mem_insert_iff, mem_union, mem_iUnion, mem_ofPred_eq,
        Equiv.refl_apply, exists_prop, not_or, not_exists, not_and]
      refine ⟨fun h => hS.bands.notMem i _ hw h, fun j hj hm => ?_, fun j hj hm => ?_⟩
      · rw [← hS.core, hS.bands.range_bandCurve_zero] at hm
        obtain ⟨s, hs⟩ := hm
        exact hj (hS.bands.eq_of_apply_eq j i (s, 0) _ (by simp) hw hs)
      · rw [hS.range_translate] at hm
        obtain ⟨s, hs⟩ := hm
        exact hj (hS.bands.eq_of_apply_eq j i (s, _) _ (abs_height_lt hη.le hη' s) hw hs)

end IsSetting

end FloerAnalysis.SmallTranslate

end
