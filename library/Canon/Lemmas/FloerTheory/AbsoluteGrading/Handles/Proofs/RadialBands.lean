/-
Thin bands about one family in which another family consists of fibres, and their pushes.
-/
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Translate
import Canon.Lemmas.FloerAnalysis.SURG.BandStraighten
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Thin radial bands

Crossing families have bands about the circles of the second in which the first consists of
fibres, and these bands can be taken inside any neighbourhood of the circles.  The push that
lowers the height of such bands by a small sine carries the graphs of the sine to the cores, keeps
every union of fibres and fixes what the bands avoid.

## Main results

* `FloerTheory.AbsoluteGrading.exists_radialBands`: thin radial bands.
* `FloerTheory.AbsoluteGrading.exists_translateDiffeomorph`: their push.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer FloerAnalysis FloerAnalysis.SmallTranslate
open FloerAnalysis.Isotopy (IsBand IsBandFamily bandCurve wave)

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- **Thin radial bands.**  All values of the bands avoid the given closed set. -/
theorem exists_radialBands [CompactSpace S] {a b : Fin d → Circle → S}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hda : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hdb : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hab : CurveFamily.Crosses a b) {z : S} (hzb : ∀ i, z ∉ range (b i)) {Q : Set S}
    (hQ : IsClosed Q) (hbQ : Disjoint (Manifold3.circleSet b) Q) :
    ∃ G L φ, IsSetting a b z G L φ ∧ ∀ i p, G i p ∉ Q := by
  obtain ⟨G, L, φ, hS⟩ := exists_isSetting ha hb hda hdb hab hzb
  have hGc : ∀ i, Continuous (G i) := fun i => (hS.bands.isBand i).contMDiff.continuous
  have key : ∀ i, ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ p ∈ Icc (0 : ℝ) (2 * π) ×ˢ Icc (-2 : ℝ) 2, G i (p.1, ε * p.2) ∉ Q := by
    intro i
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun ε (p : ℝ × ℝ) => G i (p.1, ε * p.2) ∉ Q) fun p _ => ?_
    have h0 : G i (p.1, (0 : ℝ) * p.2) ∉ Q := by
      rw [zero_mul]
      exact disjoint_left.1 hbQ (mem_iUnion.2 ⟨i, Circle.exp p.1, hS.upper_exp i p.1⟩)
    have hc : Continuous fun q : ℝ × ℝ × ℝ => G i (q.2.1, q.1 * q.2.2) := (hGc i).comp (by fun_prop)
    exact hc.continuousAt (x := ((0 : ℝ), p)) |>.preimage_mem_nhds (hQ.isOpen_compl.mem_nhds h0)
  obtain ⟨ε, hε, ⟨hε0, hε1⟩⟩ := (((eventually_all.2 key).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  set G' : Fin d → ℝ × ℝ → S := fun i p => G i (p.1, ε * Surgery.clampParam p.2) with hG'
  have hstrip : ∀ p : ℝ × ℝ, |p.2| < 1 → ε * Surgery.clampParam p.2 = ε * p.2 ∧ |ε * p.2| < 1 :=
    fun p hp => ⟨by rw [Surgery.clampParam_of_abs_le hp.le], by
      rw [abs_mul, abs_of_pos hε0]
      nlinarith [abs_nonneg p.2]⟩
  have hband : ∀ i, IsBand (G' i) := fun i =>
    { contMDiff := (hS.bands.isBand i).contMDiff.comp (contDiff_fst.prodMk
        (contDiff_const.mul (Surgery.contDiff_clampParam.comp contDiff_snd))).contMDiff
      periodic := fun s t => (hS.bands.isBand i).periodic s _
      isLocalDiffeomorphAt := fun p hp => by
        let M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
          (ContinuousLinearEquiv.smulLeft (Units.mk0 ε hε0.ne'))
        have hM : ∀ q : ℝ × ℝ, M q = (q.1, ε * q.2) := fun q => rfl
        refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          ((M.toDiffeomorph.isLocalDiffeomorph p).comp 𝓘(ℝ, ℂ) S
            ((hS.bands.isBand i).isLocalDiffeomorphAt (M p) (by rw [hM]; exact (hstrip p hp).2)))
          ?_
        filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
          (Iio_mem_nhds hp)] with q hq
        show G i (M q) = G i (q.1, ε * Surgery.clampParam q.2)
        rw [hM, (hstrip q hq).1]
      injective := fun p q hp hq h => by
        simp only [hG', (hstrip p hp).1, (hstrip q hq).1] at h
        obtain ⟨h2, k, hk⟩ := (hS.bands.isBand i).injective (p.1, _) (q.1, _) (hstrip p hp).2
          (hstrip q hq).2 h
        exact ⟨mul_left_cancel₀ hε0.ne' h2, k, hk⟩ }
  have hcore : ∀ i s, G' i (s, 0) = G i (s, 0) := fun i s => by
    simp [hG', Surgery.clampParam]
  refine ⟨G', L, φ,
    { bands := ⟨hband, fun i j p q hp hq h => ?_, fun i p hp => ?_⟩
      core := ?_
      radial := fun j => ⟨ha, fun i p hp => ?_, (hS.radial j).discrete⟩
      phase := hS.phase }, fun i p => ?_⟩
  · simp only [hG', (hstrip p hp).1, (hstrip q hq).1] at h
    exact hS.bands.eq_of_apply_eq i j _ _ (hstrip p hp).2 (hstrip q hq).2 h
  · simp only [hG', (hstrip p hp).1]
    exact hS.bands.notMem i _ (hstrip p hp).2
  · refine (funext fun i => funext fun u => ?_).trans hS.core
    simp [bandCurve, Manifold.circleDescent, Isotopy.waveGraph, wave, hcore]
  · simp only [hG', (hstrip p hp).1]
    exact (hS.radial j).mem_iff i _ (hstrip p hp).2
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, p.1 + k * (2 * π) ∈ Ico (0 : ℝ) (2 * π) := by
      refine ⟨-toIcoDiv Real.two_pi_pos 0 p.1, ?_⟩
      have h := toIcoMod_mem_Ico Real.two_pi_pos 0 p.1
      rw [zero_add, toIcoMod, zsmul_eq_mul] at h
      push_cast
      rwa [neg_mul, ← sub_eq_add_neg]
    have h := hε i (p.1 + k * (2 * π), Surgery.clampParam p.2)
      ⟨Ico_subset_Icc_self hk, abs_le.1 (Surgery.abs_clampParam_le _)⟩
    rwa [(hS.bands.isBand i).periodic_int] at h

/-- **The push of radial bands**: where it lowers the height by `η sin (s - φ)` it carries the
graphs to the cores; it keeps unions of fibres and fixes the points off the bands. -/
theorem exists_translateDiffeomorph {n : Type*} [Finite n] {K : Set S} {G : n → ℝ × ℝ → S}
    (hG : IsBandFamily K G) {η φ : ℝ} (hη : |η| ≤ 1 / 4) {pf : ℝ × ℝ → ℝ}
    (hpf : IsPush (1 / 2) pf) (hpf' : ∀ s t, |t| ≤ 1 / 4 → pf (s, t) = t - η * Real.sin (s - φ)) :
    ∃ e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) ∧
      (∀ i s, e (G i (s, η * Real.sin (s - φ))) = G i (s, 0)) ∧
      (∀ x, (∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ≠ x) → e x = x) ∧
      ∀ (A : Set S) (L : n → Set ℝ), (∀ i (p : ℝ × ℝ), |p.2| < 1 → (G i p ∈ A ↔ p.1 ∈ L i)) →
        e '' A = A := by
  obtain ⟨e, he, hfix, hdet⟩ := exists_pushDiffeomorph hG hpf
  have hh : ∀ s, |η * Real.sin (s - φ)| ≤ 1 / 4 := fun s => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hη
  refine ⟨e, hdet, fun i s => ?_, hfix, fun A L hA => ?_⟩
  · rw [he i _ ((hh s).trans_lt (by norm_num)), hpf' s _ (hh s), sub_self]
  · have key : ∀ x, e x ∈ A ↔ x ∈ A := fun x => by
      by_cases hx : ∀ k (p : ℝ × ℝ), |p.2| < 1 → G k p ≠ x
      · rw [hfix x hx]
      · push Not at hx
        obtain ⟨k, p, hp, rfl⟩ := hx
        rw [he k p hp, hA k _ hp, hA k _ (show |(p.1, pf p).2| < 1 from hpf.abs_lt_one hp)]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (key x).2 hx
    · exact fun hy => ⟨e.symm y, (key _).1 (by rwa [e.apply_symm_apply]), e.apply_symm_apply y⟩

end FloerTheory.AbsoluteGrading

end
