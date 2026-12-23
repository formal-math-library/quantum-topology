/-
A strip pasted of a strip across an annulus and strips on either side of it.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.PolarStrip

/-!
# Pasted strips

A strip that begins at the outer circle of an annulus, a strip across the annulus and a strip that
begins at its inner circle are pasted into one strip if they are straight where they meet.

## Main results

* `FurtherProofs.ContactClass.IsTwistAnnulus.exists_pastedStrip`: the pasted strip.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A strip stays smooth if its coordinates are rescaled. -/
theorem contMDiffAt_rescale {g : ℝ × ℝ → M} {a b c : ℝ} {p : ℝ × ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ g (a + b * p.1, c * p.2)) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun p : ℝ × ℝ => g (a + b * p.1, c * p.2)) p :=
  ContMDiffAt.comp (f := fun p : ℝ × ℝ => ((a + b * p.1, c * p.2) : ℝ × ℝ)) p hg
    ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
      (contDiff_const.mul contDiff_snd)).contMDiff.contMDiffAt

/-- A strip stays immersed if its coordinates are rescaled. -/
theorem injective_mfderiv_rescale {g : ℝ × ℝ → M} {a b c : ℝ} {p : ℝ × ℝ} (hb : b ≠ 0)
    (hc : c ≠ 0) (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ g (a + b * p.1, c * p.2))
    (hd : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) g (a + b * p.1, c * p.2))) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun p : ℝ × ℝ => g (a + b * p.1, c * p.2)) p) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => ((a + b * p.1, c * p.2) : ℝ × ℝ))
      ((b • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    ((hasFDerivAt_fst.const_mul b).const_add a).prodMk (hasFDerivAt_snd.const_mul c)
  have h2 := ((hg.mdifferentiableAt (by simp)).hasMFDerivAt.comp p h1.hasMFDerivAt).mfderiv
  refine (congrArg (fun f : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => Injective f) h2).mpr
    (hd.comp fun v w hvw => ?_)
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hvw
  exact Prod.ext (mul_left_cancel₀ hb h3) (mul_left_cancel₀ hc h4)

/-- **Pasted strips.**  The strip `J` begins at the outer circle of the annulus and `J'` at its
inner circle, both straight and off the annulus and each other.  They are pasted into one strip
that crosses the annulus. -/
theorem IsTwistAnnulus.exists_pastedStrip [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {A : ℂ → M}
    (hA : IsTwistAnnulus o L π A) {e δ : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hδ : 0 < δ)
    (hδ4 : δ ≤ 1 / 4) {J J' : ℝ × ℝ → M}
    (hJc : ContinuousOn J (Icc 0 1 ×ˢ Icc (-1) 1)) (hJ'c : ContinuousOn J' (Icc 0 1 ×ˢ Icc (-1) 1))
    (hJi : InjOn J (Icc 0 1 ×ˢ Icc (-1) 1)) (hJ'i : InjOn J' (Icc 0 1 ×ˢ Icc (-1) 1))
    (hJs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ J (Ioo 0 1 ×ˢ Ioo (-1) 1))
    (hJ's : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ J' (Ioo 0 1 ×ˢ Ioo (-1) 1))
    (hJd : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) J p))
    (hJ'd : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) J' p))
    (hJ : ∀ s ∈ Icc 0 δ, ∀ u ∈ Icc (-1 : ℝ) 1, J (s, u) = polarStrip A 2 1 e (s, u))
    (hJ' : ∀ s ∈ Icc 0 δ, ∀ u ∈ Icc (-1 : ℝ) 1, J' (s, u) = polarStrip A 1 (-1) (-e) (s, u))
    (hJA : ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → J p ≠ A z)
    (hJ'A : ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → J' p ≠ A z)
    (hJJ' : ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ q ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      J p ≠ J' q) :
    ∃ F : ℝ × ℝ → M, ContinuousOn F (Icc 0 1 ×ˢ Icc (-1) 1) ∧ InjOn F (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F (Ioo 0 1 ×ˢ Ioo (-1) 1) ∧
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F p)) ∧
      (∀ p : ℝ × ℝ, p.1 < 1 / 3 → F p = J' (1 + -3 * p.1, -1 * p.2)) ∧
      (∀ p : ℝ × ℝ, 1 / 3 ≤ p.1 → p.1 ≤ 2 / 3 → F p = polarStrip A 0 3 e p) ∧
      ∀ p : ℝ × ℝ, 2 / 3 < p.1 → F p = J (-2 + 3 * p.1, 1 * p.2) := by
  let F : ℝ × ℝ → M := fun p => if p.1 < 1 / 3 then J' (1 + -3 * p.1, -1 * p.2) else
    if p.1 ≤ 2 / 3 then polarStrip A 0 3 e p else J (-2 + 3 * p.1, 1 * p.2)
  have hF1 : ∀ p : ℝ × ℝ, p.1 < 1 / 3 → F p = J' (1 + -3 * p.1, -1 * p.2) := fun p hp => if_pos hp
  have hF2 : ∀ p : ℝ × ℝ, 1 / 3 ≤ p.1 → p.1 ≤ 2 / 3 → F p = polarStrip A 0 3 e p :=
    fun p hp hp' => (if_neg (not_lt.2 hp)).trans (if_pos hp')
  have hF3 : ∀ p : ℝ × ℝ, 2 / 3 < p.1 → F p = J (-2 + 3 * p.1, 1 * p.2) := fun p hp =>
    (if_neg ((le_trans (by norm_num) hp.le).not_gt)).trans (if_neg (not_le.2 hp))
  have hmid : ∀ p : ℝ × ℝ, 1 / 3 - δ / 3 ≤ p.1 → p.1 ≤ 2 / 3 + δ / 3 → p.2 ∈ Icc (-1 : ℝ) 1 →
      F p = polarStrip A 0 3 e p := fun p hp hp' hu => by
    rcases lt_or_ge p.1 (1 / 3) with h | h
    · rw [hF1 p h, hJ' _ ⟨by linarith, by linarith⟩ _ ⟨by linarith [hu.2], by linarith [hu.1]⟩]
      exact polarStrip_congr (by ring) (by ring)
    rcases lt_or_ge (2 / 3) p.1 with h' | h'
    · rw [hF3 p h', hJ _ ⟨by linarith, by linarith⟩ _ (by rwa [one_mul])]
      exact polarStrip_congr (by ring) (by ring)
    · exact hF2 p h h'
  -- the pieces in their coordinates
  have hm1 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, p.1 < 1 / 3 →
      ((1 + -3 * p.1, -1 * p.2) : ℝ × ℝ) ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun p hp h =>
    ⟨⟨by linarith, by linarith [hp.1.1]⟩, by linarith [hp.2.2], by linarith [hp.2.1]⟩
  have hm3 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, 2 / 3 < p.1 →
      ((-2 + 3 * p.1, 1 * p.2) : ℝ × ℝ) ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun p hp h =>
    ⟨⟨by linarith, by linarith [hp.1.2]⟩, by linarith [hp.2.1], mul_le_of_le_one_right zero_le_one
        hp.2.2⟩
  have hsub : Ioc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ Icc 0 1 ×ˢ Icc (-1) 1 :=
    prod_mono Ioc_subset_Icc_self subset_rfl
  have hrad : ∀ p : ℝ × ℝ, 1 / 3 - δ / 3 ≤ p.1 → p.1 ≤ 2 / 3 + δ / 3 →
      0 + 3 * p.1 ∈ Ioo (1 / 2 : ℝ) 3 := fun p h h' => ⟨by linarith, by linarith⟩
  have hnorm : ∀ p : ℝ × ℝ, 1 / 3 ≤ p.1 → p.1 ≤ 2 / 3 →
      1 ≤ ‖((0 + 3 * p.1 : ℝ) : ℂ) * Complex.exp ((e * p.2 : ℝ) * Complex.I)‖ ∧
        ‖((0 + 3 * p.1 : ℝ) : ℂ) * Complex.exp ((e * p.2 : ℝ) * Complex.I)‖ ≤ 2 :=
    fun p h h' => by
      rw [norm_mul_exp (by linarith)]
      constructor <;> linarith
  -- near each point of the open box one of the pieces
  have hnear : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F p) := fun p hp => by
    have hcase : ∀ g : ℝ × ℝ → M, F =ᶠ[𝓝 p] g → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ g p →
        Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) g p) → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F p ∧
          Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F p) := fun g h h1 h2 =>
      ⟨h1.congr_of_eventuallyEq h, by rwa [h.mfderiv_eq]⟩
    have hO : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := isOpen_Ioo.prod isOpen_Ioo
    rcases lt_or_ge p.1 (1 / 3) with h | h
    · have h1 : ((1 + -3 * p.1, -1 * p.2) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 :=
        ⟨⟨by linarith, by linarith [hp.1.1]⟩, by linarith [hp.2.2], by linarith [hp.2.1]⟩
      have h2 := hJ's.contMDiffAt (hO.mem_nhds h1)
      exact hcase _ (eventually_of_mem ((isOpen_lt continuous_fst continuous_const).mem_nhds h) hF1)
        (contMDiffAt_rescale h2)
        (injective_mfderiv_rescale (by norm_num) (by norm_num) h2 (hJ'd _ h1))
    rcases lt_or_ge (2 / 3) p.1 with h' | h'
    · have h1 : ((-2 + 3 * p.1, 1 * p.2) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 :=
        ⟨⟨by linarith, by linarith [hp.1.2]⟩, by linarith [hp.2.1], mul_lt_of_lt_one_right
            zero_lt_one hp.2.2⟩
      have h2 := hJs.contMDiffAt (hO.mem_nhds h1)
      exact hcase _ (eventually_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds h')
        hF3) (contMDiffAt_rescale h2)
        (injective_mfderiv_rescale (by norm_num) (by norm_num) h2 (hJd _ h1))
    · have h1 := hrad p (by linarith) (le_add_of_le_of_nonneg h' (div_nonneg hδ.le (by norm_num)))
      refine hcase _ (eventually_of_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        (show p ∈ Ioo (1 / 3 - δ / 3) (2 / 3 + δ / 3) ×ˢ Ioo (-1 : ℝ) 1 from
          ⟨⟨sub_lt_iff_lt_add.2 (lt_add_of_le_of_pos h (div_pos hδ zero_lt_three)),
              lt_add_of_le_of_pos h' (div_pos hδ zero_lt_three)⟩, hp.2⟩)) fun q hq =>
              hmid q hq.1.1.le hq.1.2.le
            (Ioo_subset_Icc_self hq.2)) (hA.contMDiffAt_polarStrip h1)
        (hA.injective_mfderiv_polarStrip (by norm_num) he.ne' h1)
  refine ⟨F, ?_, ?_, fun p hp => (hnear p hp).1.contMDiffWithinAt, fun p hp => (hnear p hp).2,
    hF1, hF2, hF3⟩
  · have hsplit : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 = Icc (0 : ℝ) (1 / 3) ×ˢ Icc (-1 : ℝ) 1 ∪
        Icc (1 / 3 : ℝ) (2 / 3) ×ˢ Icc (-1 : ℝ) 1 ∪ Icc (2 / 3 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
      rw [← union_prod, ← union_prod, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [hsplit]
    have hcl : ∀ a b : ℝ, IsClosed (Icc a b ×ˢ Icc (-1 : ℝ) 1) := fun a b =>
      isClosed_Icc.prod isClosed_Icc
    refine (((hJ'c.comp (f := fun p : ℝ × ℝ => ((1 + -3 * p.1, -1 * p.2) : ℝ × ℝ)) (by fun_prop)
      fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, by linarith [hp.2.2],
        by linarith [hp.2.1]⟩).congr fun p hp => ?_).union_of_isClosed (ContinuousOn.congr
      (f := polarStrip A 0 3 e) (fun p hp => (hA.contMDiffAt_polarStrip (hrad p
        (by linarith [hp.1.1]) (by linarith [hp.1.2]))).continuousAt.continuousWithinAt)
        fun p hp => hF2 p hp.1.1 hp.1.2) (hcl _ _) (hcl _ _)).union_of_isClosed
      ((hJc.comp (f := fun p : ℝ × ℝ => ((-2 + 3 * p.1, 1 * p.2) : ℝ × ℝ)) (by fun_prop)
        fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2.1],
          mul_le_of_le_one_right zero_le_one hp.2.2⟩).congr fun p hp => ?_)
              ((hcl _ _).union (hcl _ _)) (hcl _ _)
    · rcases hp.1.2.lt_or_eq with h | h
      · exact hF1 p h
      · rw [hF2 p h.ge (h.trans_le (by norm_num))]
        refine Eq.trans ?_ (hJ' (1 + -3 * p.1) ⟨by linarith, by linarith⟩ (-1 * p.2)
          ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩).symm
        exact polarStrip_congr (by ring) (by ring)
    · rcases hp.1.1.lt_or_eq with h | h
      · exact hF3 p h
      · rw [hF2 p (le_of_le_of_eq (by norm_num) h) h.ge]
        refine Eq.trans ?_ (hJ (-2 + 3 * p.1) ⟨by linarith, by linarith⟩ (1 * p.2)
          ⟨by linarith [hp.2.1], mul_le_of_le_one_right zero_le_one hp.2.2⟩).symm
        exact polarStrip_congr (by ring) (by ring)
  · have key : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        p.1 ≤ q.1 → F p = F q → p = q := fun p hp q hq hpq heq => by
      rcases lt_or_ge p.1 (1 / 3) with h | h
      · rcases lt_or_ge q.1 (1 / 3) with h' | h'
        · rw [hF1 p h, hF1 q h'] at heq
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hJ'i (hsub (hm1 p hp h)) (hsub (hm1 q hq h')) heq)
          exact Prod.ext (by simpa using h1) (by simpa using h2)
        rcases lt_or_ge (2 / 3) q.1 with h'' | h''
        · rw [hF1 p h, hF3 q h''] at heq
          exact absurd heq.symm (hJJ' _ (hm3 q hq h'') _ (hm1 p hp h))
        · rw [hF1 p h, hF2 q h' h''] at heq
          exact absurd heq (hJ'A _ (hm1 p hp h) _ (hnorm q h' h'').1 (hnorm q h' h'').2)
      rcases lt_or_ge (2 / 3) q.1 with h' | h'
      · rcases lt_or_ge (2 / 3) p.1 with h'' | h''
        · rw [hF3 p h'', hF3 q h'] at heq
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hJi (hsub (hm3 p hp h'')) (hsub (hm3 q hq h')) heq)
          exact Prod.ext (by simpa using h1) (by simpa using h2)
        · rw [hF2 p h h'', hF3 q h'] at heq
          exact absurd heq.symm (hJA _ (hm3 q hq h') _ (hnorm p h h'').1 (hnorm p h h'').2)
      · rw [hF2 p h (hpq.trans h'), hF2 q (h.trans hpq) h'] at heq
        refine hA.eq_of_polarStrip_eq (by norm_num) he.ne' (hrad p (by linarith)
            (le_add_of_le_of_nonneg (hpq.trans h') (div_nonneg hδ.le (by norm_num))))
          (hrad q (by linarith) (le_add_of_le_of_nonneg h' (div_nonneg hδ.le (by norm_num)))) ?_ heq
        have h1 : |p.2 - q.2| ≤ 2 := abs_le.2
          ⟨by linarith [hp.2.1, hq.2.2], by linarith [hp.2.2, hq.2.1]⟩
        rw [abs_mul, abs_of_pos he]
        nlinarith [abs_nonneg (p.2 - q.2), Real.two_le_pi]
    intro p hp q hq heq
    rcases le_total p.1 q.1 with h | h
    · exact key p hp q hq h heq
    · exact (key q hq p hp h heq.symm).symm

end FurtherProofs.ContactClass

end
