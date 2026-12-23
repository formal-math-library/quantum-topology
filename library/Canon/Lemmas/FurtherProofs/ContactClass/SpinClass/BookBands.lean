/-
Bands about the circles of a diagram of an open book, in which the lower circles are low graphs.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.BookDiagram
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.BookTurns

/-!
# Bands of a diagram of an open book

The horizontal lines of a strip of the page with its half turn are doubled arcs.  A change of the
height makes the level arc the core of the band and the climbing arc a graph over it of small
height.

## Main results

* `FurtherProofs.ContactClass.isDoubledArc_turnBand`: the lines of the bands.
* `FurtherProofs.ContactClass.exists_heightChange`: the change of the height.
-/

open Set Function Filter FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- **A change of the height** after which the level arc at the height `c` is the core, and the
climbing arc the graph of a small function. -/
theorem exists_heightChange {c : ℝ} (hc : |c| < 1 / 4) : ∃ κ f : ℝ → ℝ,
    ContDiff ℝ ∞ κ ∧ (∀ u, deriv κ u ≠ 0) ∧ StrictMono κ ∧ (∀ u, |κ u| < 1) ∧ κ 0 = c ∧
      ContDiff ℝ ∞ f ∧ Periodic f (2 * π) ∧ (∀ t, |f t| ≤ 1 / 4) ∧
      ∀ t, κ (f t) = -Real.cos t / 2 := by
  have hbound : ∀ {m : ℝ}, |m| ≤ 1 / 2 → |Real.tan (Real.arcsin m)| ≤ 5 / 8 ∧ 0 < 1 - m ^ 2 ∧
      Real.sin (Real.arctan (Real.tan (Real.arcsin m))) = m := fun {m} hm => by
    obtain ⟨h1, h2⟩ := abs_le.1 hm
    have h3 : 3 / 4 ≤ 1 - m ^ 2 := by nlinarith
    have h4 : 4 / 5 ≤ √(1 - m ^ 2) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    refine ⟨?_, by linarith, ?_⟩
    · rw [Real.tan_arcsin, abs_div, abs_of_pos (by linarith : 0 < √(1 - m ^ 2)),
        div_le_iff₀ (by linarith)]
      linarith
    · rw [Real.arctan_tan (Real.neg_pi_div_two_lt_arcsin.2 (by linarith))
        (Real.arcsin_lt_pi_div_two.2 (by linarith)), Real.sin_arcsin (by linarith) (by linarith)]
  have hc' : |c| ≤ 1 / 2 := by linarith
  have hcos : ∀ t, |-Real.cos t / 2| ≤ 1 / 2 := fun t => by
    rw [abs_div, abs_neg, abs_two]
    linarith [Real.abs_cos_le_one t]
  set b := Real.tan (Real.arcsin c)
  have hd : ∀ u : ℝ, HasDerivAt (fun u => Real.sin (Real.arctan (5 * u + b)))
      (Real.cos (Real.arctan (5 * u + b)) * (1 / (1 + (5 * u + b) ^ 2) * 5)) u := fun u =>
    (Real.hasDerivAt_sin _).comp u ((Real.hasDerivAt_arctan _).comp u
      (((hasDerivAt_id u).const_mul 5).add_const b |>.congr_deriv (mul_one 5)))
  have hpos : ∀ u : ℝ, 0 < Real.cos (Real.arctan (5 * u + b)) * (1 / (1 + (5 * u + b) ^ 2) * 5) :=
    fun u => mul_pos (Real.cos_arctan_pos _) (by positivity)
  refine ⟨fun u => Real.sin (Real.arctan (5 * u + b)),
    fun t => (Real.tan (Real.arcsin (-Real.cos t / 2)) - b) / 5, ?_, fun u => ?_, ?_, fun u => ?_,
    ?_, ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · exact Real.contDiff_sin.comp (Real.contDiff_arctan.comp (by fun_prop))
  · rw [(hd u).deriv]
    exact (hpos u).ne'
  · exact strictMono_of_deriv_pos fun u => by
      rw [(hd u).deriv]
      exact hpos u
  · refine (sq_lt_one_iff_abs_lt_one _).1 ?_
    have h1 := Real.sin_sq_add_cos_sq (Real.arctan (5 * u + b))
    have h2 := pow_pos (Real.cos_arctan_pos (5 * u + b)) 2
    linarith
  · simp only [mul_zero, zero_add]
    exact (hbound hc').2.2
  · simp only [Real.tan_arcsin]
    have h1 : ContDiff ℝ ∞ fun t => -Real.cos t / 2 := Real.contDiff_cos.neg.div_const 2
    have h2 : ∀ t, 0 < 1 - (-Real.cos t / 2) ^ 2 := fun t => (hbound (hcos t)).2.1
    exact ((h1.div ((contDiff_const.sub (h1.pow 2)).sqrt fun t => (h2 t).ne')
      fun t => (Real.sqrt_pos.2 (h2 t)).ne').sub contDiff_const).div_const 5
  · simp only [Real.cos_add_two_pi]
  · have h1 := (hbound (hcos t)).1
    have h2 := (hbound hc').1
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5), div_le_iff₀ (by norm_num)]
    linarith [abs_sub (Real.tan (Real.arcsin (-Real.cos t / 2))) b]
  · simp only [mul_div_cancel₀ _ (by norm_num : (5 : ℝ) ≠ 0), sub_add_cancel]
    exact (hbound (hcos t)).2.2

/-- A band after a change of the height. -/
theorem isBand_heightChange {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}
    (hG : IsBand G) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκ' : ∀ u, deriv κ u ≠ 0)
    (hκi : Injective κ) (hκ1 : ∀ u, |κ u| < 1) : IsBand fun p : ℝ × ℝ => G (p.1, κ p.2) := by
  refine ⟨hG.contMDiff.comp (contDiff_fst.prodMk (hκ.comp contDiff_snd)).contMDiff,
    fun s t => hG.periodic s _, fun p _ => ?_, fun p q _ _ e => ?_⟩
  · have hd : HasFDerivAt (fun p : ℝ × ℝ => (p.1, κ p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (deriv κ p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      hasFDerivAt_fst.prodMk (HasDerivAt.comp_hasFDerivAt (f := Prod.snd) p
        (hκ.differentiable (by simp) _).hasDerivAt hasFDerivAt_snd)
    have hl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun p : ℝ × ℝ => (p.1, κ p.2)) p := by
      refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall
          (contDiff_fst.prodMk (hκ.comp contDiff_snd)).contMDiff) ?_
      rw [mfderiv_eq_fderiv, hd.fderiv]
      refine ⟨fun x y e => ?_, fun y =>
        ⟨(y.1, (deriv κ p.2)⁻¹ * y.2), Prod.ext rfl (mul_inv_cancel_left₀ (hκ' p.2) _)⟩⟩
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext e1 (mul_left_cancel₀ (hκ' p.2) e2)
    exact hl.comp _ _ (hG.isLocalDiffeomorphAt (p.1, κ p.2) (hκ1 p.2))
  · obtain ⟨h1, h2⟩ := hG.injective _ _ (hκ1 p.2) (hκ1 q.2) e
    exact ⟨hκi h1, h2⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {κ : Type*} {θ : M → ℂ} {T : Knot.Tube L} {δ : ℝ}
  {F : κ → ℝ × ℝ → M} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- **The lines of the bands** are doubled arcs. -/
theorem isDoubledArc_turnBand (h : FarFloer.Contact.IsStripSystem θ T δ F) {ε a : ℝ}
    (ha : ε * π = a) (hK : IsHalfTurn θ T (H a)) (i : κ) (v : ℝ) :
    IsDoubledArc θ T H ε fun t => turnBand (F i) (H a) (t, v) := by
  subst ha
  have hp := Real.pi_pos
  have hnear : ∀ a : ℝ, ∀ᶠ t in 𝓝 a, |t - a| < π * δ := fun a => by
    have h1 : Continuous fun t : ℝ => |t - a| := by fun_prop
    exact h1.tendsto a |>.eventually (Iio_mem_nhds (by simpa using mul_pos hp h.pos))
  have him := fun t => isImmersedAt_turnBand h hK i (t, v)
  have hline : ∀ t, HasFDerivAt (fun t : ℝ => (t, v)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) t :=
    fun t => (hasFDerivAt_id t).prodMk (hasFDerivAt_const v t)
  refine ⟨fun t => (him t).1.comp t (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt,
    fun t => by simp [turnBand], fun t h0 => ?_, fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
  · have h1 := (((him t).1.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      (hline t).hasMFDerivAt).mfderiv
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (turnBand (F i) (H (ε * π))) (t, v)
        ((1 : ℝ), (0 : ℝ)) = 0 :=
      (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1) h1).symm.trans h0
    have h3 : ((1 : ℝ), (0 : ℝ)) = 0 := (him t).2 (h2.trans (map_zero _).symm)
    simpa using congrArg Prod.fst h3
  · rcases turnBand_mem h hK i (t, v) with ⟨h0, -⟩ | ⟨-, h1⟩ | ⟨h0, -⟩
    · exact absurd h0 (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
    · exact h1
    · exact absurd h0 (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).le.not_gt
  · have hs : t / π ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hp.le, (div_le_one hp).2 ht.2⟩
    obtain ⟨h1, h2⟩ := turnBand_pi_mul h hK i hs v
    rw [mul_div_cancel₀ _ hp.ne'] at h1 h2
    rw [h1, ← h2, sub_eq_neg_add]
    simp [turnBand]
  · obtain ⟨j, t, c, k, hk, he⟩ := exists_turnBand_eq_tube h hK i Real.sin_zero
    refine ⟨j, t + c * stripHeight v, k, right_ne_zero_of_mul hk.ne',
      (hnear 0).mono fun t' ht' => ?_⟩
    rw [he (t', v) ht', sub_zero]
  · obtain ⟨j, t, c, k, hk, he⟩ := exists_turnBand_eq_tube h hK i Real.sin_pi
    exact ⟨j, t + c * stripHeight v, k, right_ne_zero_of_mul hk.ne',
      (hnear π).mono fun t' ht' => he (t', v) ht'⟩

end FurtherProofs.ContactClass
