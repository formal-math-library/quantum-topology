/-
The ends of a chord of a threaded set.
-/
import Canon.Lemmas.Analysis.EndInverse
import Canon.Lemmas.Analysis.ReparamGluing
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Across

/-!
# The ends of a chord

A book function is real along a chord of phase zero and grows where the chord leaves it through its
ends.

## Main results

* `FurtherProofs.ContactClass.IsChord.exists_growth`: the function along the curve near an end.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π s : M → ℂ} {φ : M → ℝ} {Γ : Set M}
  {c : ℝ → M}

/-- **The book function near an end of a chord** of phase zero is real along the curve and grows
towards the outside. -/
theorem IsChord.exists_growth (h : IsChord L.carrier π φ Γ c 0)
    (hs : HalfTwist.IsBookFunction L π s) {a σ : ℝ} (ha : a = 0 ∧ σ = -1 ∨ a = 1 ∧ σ = 1) :
    ∃ G : ℝ → ℝ, TangleB.IsIncrDiffeo G ∧ G 0 = 0 ∧
      ∀ᶠ v : ℝ in 𝓝 0, s (c (a + σ * v)) = G v := by
  obtain ⟨η, hη, hc, hpos, -⟩ := h.exists_nhds
  have ha' : a ∈ Icc (0 : ℝ) 1 := by
    rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have hσ : σ ≠ 0 := by
    rcases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hca : c a ∈ L.carrier := by
    rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [h.apply_zero_mem, h.apply_one_mem]
  have hlin : Tendsto (fun v : ℝ => a + σ * v) (𝓝 0) (𝓝 a) := by
    have h1 : Continuous fun v : ℝ => a + σ * v := by fun_prop
    simpa using h1.tendsto 0
  have hcs : ∀ᶠ t in 𝓝 a, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c t := by
    filter_upwards [isOpen_Ioo.mem_nhds (show a ∈ Ioo (-η) (1 + η) from
      ⟨neg_lt_iff_pos_add.2 (add_pos_of_nonneg_of_pos ha'.1 hη), lt_add_of_le_of_pos ha'.2 hη⟩)]
          with t ht
    exact hc.contMDiffAt (isOpen_Ioo.mem_nhds ht)
  -- the function is real
  have hval : ∀ᶠ v : ℝ in 𝓝 0, ∃ r : ℝ, s (c (a + σ * v)) = r ∧ (0 < v → 0 < r) := by
    have h1 := (hcs.self_of_nhds.continuousAt.tendsto.comp hlin).eventually
      (h.phase_eq.filter_mono (nhds_le_nhdsSet (mem_image_of_mem c ha')))
    filter_upwards [h1, Ioo_mem_nhds (neg_neg_of_pos one_pos) one_pos,
      Ioo_mem_nhds (neg_neg_of_pos hη) hη] with v hv hv1 hvη
    rcases lt_trichotomy v 0 with h0 | rfl | h0
    · obtain ⟨h2, h3⟩ := h.page (a + σ * v) (by
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith [hv1.1])
      refine ⟨-‖s (c (a + σ * v))‖, ?_, fun h => absurd h h0.not_gt⟩
      rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h3
      conv_lhs => rw [hs.eq_mul _ h2, h3]
      simp
    · refine ⟨0, ?_, fun h => h⟩
      rw [mul_zero, add_zero]
      exact_mod_cast (hs.eq_zero_iff _).2 hca
    · obtain ⟨-, h2, h3⟩ := hpos (a + σ * v) (by
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨by linarith [hvη.2], by linarith⟩
        · exact Or.inr ⟨lt_add_of_pos_right _ (mul_pos zero_lt_one h0), by linarith [hvη.2]⟩)
      refine ⟨‖s (c (a + σ * v))‖, ?_, fun _ => norm_pos_iff.2 fun h0 =>
        h2 ((hs.eq_zero_iff _).1 h0)⟩
      rw [show φ (c (a + σ * v)) = 0 from hv, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h3
      conv_lhs => rw [hs.eq_mul _ h2, h3]
      simp
  let g : ℝ → ℝ := fun v => (s (c (a + σ * v))).re
  have hg : ∀ᶠ v : ℝ in 𝓝 0, s (c (a + σ * v)) = g v ∧ (0 < v → 0 < g v) := by
    filter_upwards [hval] with v hv
    obtain ⟨r, hr, hr'⟩ := hv
    have h1 : g v = r := by rw [show g v = (s (c (a + σ * v))).re from rfl, hr, Complex.ofReal_re]
    rw [h1]
    exact ⟨hr, hr'⟩
  have hg0 : g 0 = 0 := by
    rw [show g 0 = (s (c (a + σ * 0))).re from rfl, mul_zero, add_zero, (hs.eq_zero_iff _).2 hca,
      Complex.zero_re]
  have hgs : ∀ᶠ v in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ g v := by
    filter_upwards [hlin.eventually hcs] with v hv
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun v : ℝ => a + σ * v) v :=
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.contMDiffAt
    exact (Complex.reCLM.contMDiff.contMDiffAt.comp v
      ((hs.contMDiff _).comp v (hv.comp v h1))).contDiffAt
  -- it has a derivative at the end
  have hgd : 0 < deriv g 0 := by
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s (c a)
    let C : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c a
    let d : ℂ := D (C 1)
    have hd : d ≠ 0 := by
      obtain ⟨f, hf, hfd⟩ := h.transverse a (ha.imp And.left And.left)
      obtain ⟨κ, hκ, h1⟩ := hf.exists_mfderiv_eq (hs.isAcross hca)
      exact (h1 _).trans_ne (mul_ne_zero (Complex.ofReal_ne_zero.2 hκ.ne') hfd)
    have h1 : HasDerivAt (fun t => s (c t)) d a := by
      have h2 : HasFDerivAt (fun t => s (c t)) (D ∘L C) a :=
        (((hs.contMDiff (c a)).mdifferentiableAt (by simp)).hasMFDerivAt.comp a
          (hcs.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
      exact h2.hasDerivAt
    have h2 : HasDerivAt (fun v : ℝ => s (c (a + σ * v))) (σ • d) 0 := by
      have h3 : HasDerivAt (fun v : ℝ => a + σ * v) σ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add a
      exact HasDerivAt.scomp_of_eq (0 : ℝ) h1 h3 (by simp)
    have h3 : HasDerivAt g (σ • d).re 0 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
    have h4 := (h2.congr_of_eventuallyEq (hg.mono fun v hv => hv.1.symm)).unique h3.ofReal_comp
    rw [h3.deriv]
    have h5 : (σ • d).re ≠ 0 := fun h0 => smul_ne_zero hσ hd (by rw [h4, h0, Complex.ofReal_zero])
    refine h5.lt_or_gt.resolve_left fun h6 => ?_
    have h7 := MonotoneInterpolation.eventually_pos_of_deriv_pos (f := fun v => -g v)
      h3.fun_neg.differentiableAt (by simp [hg0]) (by
        rw [h3.fun_neg.deriv]
        exact neg_pos.2 h6)
    obtain ⟨v, hv, hv', hv0⟩ := (h7.and ((hg.filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin)).exists
    exact hv.not_ge (neg_nonpos.2 (hv'.2 hv0).le)
  obtain ⟨r, hr, G, hG, hGg⟩ := MonotoneInterpolation.exists_isIncrDiffeo_eqOn_of_eventually hgs hgd
  refine ⟨G, hG, ?_, ?_⟩
  · rw [hGg ⟨sub_nonpos.2 hr.le, add_nonneg (by norm_num) hr.le⟩, hg0]
  · filter_upwards [hg, Icc_mem_nhds (show 0 - r < 0 from sub_neg.2 hr) (show 0 < 0 + r from
      add_pos_of_nonneg_of_pos (by norm_num) hr)]
      with v hv hv'
    rw [hv.1, hGg hv']

end FurtherProofs.ContactClass
