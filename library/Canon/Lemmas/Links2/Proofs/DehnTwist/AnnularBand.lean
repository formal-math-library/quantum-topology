/-
Open annular bands in surfaces as unions of official annular bands.
-/
import Canon.Lemmas.Links2.DehnTwist.Strip
import Canon.Other.Proofs.Manifold.Surface.AnnularBand

/-!
# Annular bands

The annular bands `Canon.IsAnnularBand` of the proofs are open: they are maps `e` of the plane with
period `1` in the first variable that embed the open annulus `ℝ / ℤ × ℝ`.  An official annular band
`Published2.DehnTwist.AnnularBand` embeds the closed annulus `S¹ × [0, 1]`.  A map of the plane is a
band of the proofs exactly when all its closed parts `ℝ / ℤ × [a, b]` are official bands.

## Main definitions

* `Published2.Links.DehnTwist.closedBand`: the closed part `ℝ / ℤ × [a, b]` of an open band.

## Main results

* `Published2.Links.DehnTwist.isAnnularBand_comp`: official bands contain open bands.
* `Published2.Links.DehnTwist.isAnnularBand_iff`: open bands are the maps whose closed parts are
  official bands.
-/

open Set Function
open scoped Manifold ContDiff
open Surface.AnnulusExtension

noncomputable section

namespace Published2.Links.DehnTwist

open Published2.DehnTwist (AnnularBand)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {e : ℝ × ℝ → S}

/-- The closed part `ℝ / ℤ × [a, b]` of an open band, as an official annular band. -/
def closedBand (he : Canon.IsAnnularBand I e) {a b : ℝ} (hab : a < b) : AnnularBand I S :=
  ofStrip he.contMDiff he.periodic hab (fun p q _ _ => he.injective_mod p q)
    fun q _ => he.bijective_mfderiv q

/-- The closed part of an open band in the coordinates of the band. -/
theorem closedBand_apply (he : Canon.IsAnnularBand I e) {a b : ℝ} (hab : a < b) (x : ℝ)
    (t : Icc (0 : ℝ) 1) :
    closedBand he hab (Circle.exp (2 * Real.pi * x), t) = e (x, a + t * (b - a)) :=
  bandAnnulus_exp he.periodic a b x t

/-- The coordinates of an open annulus inside the closed annulus are smooth. -/
private theorem contMDiff_chart {σ : ℝ → Icc (0 : ℝ) 1} (hσ : ContDiff ℝ ∞ fun v => (σ v : ℝ)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡∂ 1)) ∞
      fun q : ℝ × ℝ => (Circle.exp (2 * Real.pi * q.1), σ q.2) := by
  refine (contMDiff_circleExp.comp (contDiff_const.mul contDiff_fst).contMDiff).prodMk ?_
  rw [show (fun q : ℝ × ℝ => σ q.2) = fun q => projIcc 0 1 zero_le_one (σ q.2 : ℝ) from
    funext fun q => (projIcc_val zero_le_one _).symm]
  exact (contMDiffOn_projIcc (n := ∞)).comp_contMDiff (hσ.comp contDiff_snd).contMDiff
    fun q => (σ q.2).2

/-- The coordinates of an open annulus inside the closed annulus have invertible differentials. -/
private theorem bijective_mfderiv_chart {σ : ℝ → Icc (0 : ℝ) 1}
    (hσ : ContDiff ℝ ∞ fun v => (σ v : ℝ)) (hσ' : ∀ v, 0 < deriv (fun v => (σ v : ℝ)) v)
    (q : ℝ × ℝ) : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡∂ 1))
      (fun q : ℝ × ℝ => (Circle.exp (2 * Real.pi * q.1), σ q.2)) q) := by
  obtain ⟨hs, hb⟩ := bijective_mfderiv_bandSection (2 * Real.pi * q.1) one_pos
    (p := (Circle.exp (2 * Real.pi * q.1), σ q.2)) rfl
  have hev : (bandSection (2 * Real.pi * q.1) 0 1 ∘
      fun q : ℝ × ℝ => (Circle.exp (2 * Real.pi * q.1), σ q.2)) =ᶠ[nhds q]
        fun r => (r.1, (σ r.2 : ℝ)) := by
    have hmem : ∀ᶠ r : ℝ × ℝ in nhds q, r.1 ∈ Ioo (q.1 - 1 / 2) (q.1 + 1 / 2) :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hmem] with r hr
    refine Prod.ext ?_ ?_
    · change (Complex.arg ((Circle.exp (2 * Real.pi * r.1) : ℂ) *
        (Circle.exp (2 * Real.pi * q.1) : ℂ)⁻¹) + 2 * Real.pi * q.1) / (2 * Real.pi) = r.1
      rw [← Circle.coe_inv, ← Circle.coe_mul, ← Circle.exp_neg, ← Circle.exp_add,
        Circle.arg_exp (by nlinarith [Real.pi_pos, hr.1]) (by nlinarith [Real.pi_pos, hr.2])]
      field_simp
      ring
    · change 0 + (σ r.2 : ℝ) * (1 - 0) = σ r.2
      ring
  have hd : HasFDerivAt (fun r : ℝ × ℝ => (r.1, (σ r.2 : ℝ)))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv (fun v => (σ v : ℝ)) q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    hasFDerivAt_fst.prodMk
      ((hσ.differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_snd)
  have hc := mfderiv_comp q (hs.mdifferentiableAt (by simp))
    ((contMDiff_chart hσ).mdifferentiableAt (by simp))
  rw [hev.mfderiv_eq, hd.hasMFDerivAt.mfderiv] at hc
  refine (hb.of_comp_iff' _).1 ?_
  have h0 := (hσ' q.2).ne'
  refine (congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ × ℝ => Bijective A) hc).mp ⟨fun v w h => ?_, fun w =>
    ⟨(w.1, w.2 / deriv (fun v => (σ v : ℝ)) q.2), Prod.ext rfl (mul_div_cancel₀ w.2 h0)⟩⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Prod.ext h1 (mul_left_cancel₀ h0 h2)

/-- **The open annuli inside an official band.**  For an increasing smooth function `σ` that gives
the heights, the part of an official band between these heights is an open band of the proofs. -/
theorem isAnnularBand_comp (b : AnnularBand I S) {σ : ℝ → Icc (0 : ℝ) 1}
    (hσ : ContDiff ℝ ∞ fun v => (σ v : ℝ)) (hσ' : ∀ v, 0 < deriv (fun v => (σ v : ℝ)) v) :
    Canon.IsAnnularBand I fun q => b (Circle.exp (2 * Real.pi * q.1), σ q.2) where
  contMDiff := b.contMDiff.comp (contMDiff_chart hσ)
  periodic x s := congrArg b (Prod.ext (by
    change Circle.exp (2 * Real.pi * (x + 1)) = Circle.exp (2 * Real.pi * x)
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]) rfl)
  injective_mod p q h := by
    have h' := b.isEmbedding.injective h
    refine ⟨(strictMono_of_deriv_pos hσ').injective
      (congrArg (fun r : Circle × Icc (0 : ℝ) 1 => (r.2 : ℝ)) h'), ?_⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h').symm
    refine ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
    linarith
  bijective_mfderiv q := by
    change Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b ∘ fun q : ℝ × ℝ => _) q)
    rw [mfderiv_comp q (b.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_chart hσ).mdifferentiableAt (by simp))]
    exact (b.bijective_mfderiv _).comp (bijective_mfderiv_chart hσ hσ' q)

/-- **Open bands are the maps whose closed parts are official bands.**  A map `e` of the plane to a
surface is an annular band in the sense of the proofs exactly when, for all `a < b`, the map
`(exp (2πi x), t) ↦ e (x, a + t (b - a))` is well defined and an official annular band. -/
theorem isAnnularBand_iff :
    Canon.IsAnnularBand I e ↔ ∀ a b : ℝ, a < b → ∃ B : AnnularBand I S,
      ∀ (x : ℝ) (t : Icc (0 : ℝ) 1),
        B (Circle.exp (2 * Real.pi * x), t) = e (x, a + t * (b - a)) := by
  refine ⟨fun he a b hab => ⟨closedBand he hab, closedBand_apply he hab⟩, fun h => ?_⟩
  have hper : ∀ x s, e (x + 1, s) = e (x, s) := fun x s => by
    obtain ⟨B, hB⟩ := h s (s + 1) (by linarith)
    have h0 := hB x 0
    have h1 := hB (x + 1) 0
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one, h0] at h1
    simpa using h1.symm
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ e := fun q => by
    obtain ⟨B, hB⟩ := h (q.2 - 1) (q.2 + 1) (by linarith)
    have hpr : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) ∞
        (fun r : ℝ × ℝ => Set.projIcc 0 1 zero_le_one ((r.2 - (q.2 - 1)) / 2)) q := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun r : ℝ × ℝ => (r.2 - (q.2 - 1)) / 2) q :=
        ((contDiff_snd.sub contDiff_const).div_const 2).contMDiff.contMDiffAt
      have h2 : (q.2 - (q.2 - 1)) / 2 = (1 / 2 : ℝ) := by ring
      refine ContMDiffAt.comp (g := Set.projIcc (0 : ℝ) 1 zero_le_one) q ?_ h1
      rw [h2]
      exact (contMDiffOn_projIcc (n := ∞) (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩).contMDiffAt
        (Icc_mem_nhds (by norm_num) (by norm_num))
    have hch : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡∂ 1)) ∞
        (fun r : ℝ × ℝ => (Circle.exp (2 * Real.pi * r.1),
          Set.projIcc 0 1 zero_le_one ((r.2 - (q.2 - 1)) / 2))) q :=
      (contMDiff_circleExp.comp (contDiff_const.mul contDiff_fst).contMDiff).contMDiffAt.prodMk hpr
    refine (ContMDiffAt.comp q (B.contMDiff _) hch).congr_of_eventuallyEq ?_
    have hmem : ∀ᶠ r : ℝ × ℝ in nhds q, r.2 ∈ Ioo (q.2 - 1) (q.2 + 1) :=
      continuous_snd.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hmem] with r hr
    have hr' : (r.2 - (q.2 - 1)) / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    change e r = B _
    rw [hB, Set.projIcc_of_mem _ hr']
    exact congrArg e (Prod.ext rfl (by ring))
  refine ⟨hsm, hper, fun p q hpq => ?_, fun q => ?_⟩
  · obtain ⟨B, hB⟩ := h (min p.2 q.2) (max p.2 q.2 + 1)
      (by linarith [min_le_max (a := p.2) (b := q.2)])
    set a := min p.2 q.2
    set b := max p.2 q.2 + 1
    have hab : 0 < b - a := by linarith [min_le_max (a := p.2) (b := q.2)]
    have key : ∀ r : ℝ × ℝ, a ≤ r.2 → r.2 ≤ b → ∃ t : Icc (0 : ℝ) 1,
        r.2 = a + t * (b - a) ∧ B (Circle.exp (2 * Real.pi * r.1), t) = e r := fun r h1 h2 => by
      have hr : r.2 = a + (r.2 - a) / (b - a) * (b - a) := by
        field_simp
        ring
      exact ⟨⟨(r.2 - a) / (b - a), div_nonneg (by linarith) hab.le,
        (div_le_one hab).2 (by linarith)⟩, hr, (hB _ _).trans (congrArg e (Prod.ext rfl hr.symm))⟩
    obtain ⟨t, ht, hBt⟩ := key p (min_le_left _ _) (by linarith [le_max_left p.2 q.2])
    obtain ⟨u, hu, hBu⟩ := key q (min_le_right _ _) (by linarith [le_max_right p.2 q.2])
    have hB' := B.isEmbedding.injective (hBt.trans (hpq.trans hBu.symm))
    refine ⟨by rw [ht, hu, show t = u from congrArg Prod.snd hB'], ?_⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst hB').symm
    refine ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
    linarith
  · obtain ⟨B, hB⟩ := h (q.2 - 1) (q.2 + 1) (by linarith)
    have hab : q.2 - 1 < q.2 + 1 := by linarith
    let p : Circle × Icc (0 : ℝ) 1 := (Circle.exp (2 * Real.pi * q.1), ⟨1 / 2, by norm_num⟩)
    obtain ⟨hs, hb⟩ := bijective_mfderiv_bandSection (2 * Real.pi * q.1) hab (p := p) rfl
    have hcomp : e ∘ bandSection (2 * Real.pi * q.1) (q.2 - 1) (q.2 + 1) = B := funext fun r =>
      (hB _ r.2).symm.trans (congrArg B
        (Prod.ext (circleExp_bandSection (2 * Real.pi * q.1) (q.2 - 1) (q.2 + 1) r) rfl))
    have hpq : bandSection (2 * Real.pi * q.1) (q.2 - 1) (q.2 + 1) p = q := by
      refine Prod.ext ?_ ?_
      · change (Complex.arg ((Circle.exp (2 * Real.pi * q.1) : ℂ) *
          (Circle.exp (2 * Real.pi * q.1) : ℂ)⁻¹) + 2 * Real.pi * q.1) / (2 * Real.pi) = q.1
        rw [mul_inv_cancel₀ (Circle.coe_ne_zero _), Complex.arg_one, zero_add,
          mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
      · change q.2 - 1 + 1 / 2 * (q.2 + 1 - (q.2 - 1)) = q.2
        ring
    have hB' := B.bijective_mfderiv p
    rw [← hcomp, mfderiv_comp p (hsm.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)),
      hpq] at hB'
    exact (Bijective.of_comp_iff _ hb).1 hB'

end Published2.Links.DehnTwist
