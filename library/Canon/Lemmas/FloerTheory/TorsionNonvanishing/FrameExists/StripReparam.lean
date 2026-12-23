/-
Changes of band coordinates which keep the fibres.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandScale

/-!
# Band coordinates with the angles and heights changed

A change of coordinates of a band which takes a level to a level, increasing along it and across,
gives a band of the same orientation.  The straightening change of angles is increasing.

## Main results

* `FloerTheory.TorsionNonvanishing.isBand_stripReparam`: the changed band.
* `FloerTheory.TorsionNonvanishing.deriv_angle_pos`: straightening is increasing along levels.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand bandDeriv)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {G G' : ℝ × ℝ → S} {σ : ℝ × ℝ → ℝ} {T : ℝ → ℝ}

/-- The velocity along a level of a band. -/
theorem curveVelocity_level (hG : IsBand G) (s t : ℝ) :
    curveVelocity (fun u => G (u, t)) s = bandDeriv G (s, t) (1, 0) :=
  hG.curveVelocity_eq ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)) (Eventually.of_forall
    fun _ => rfl)

/-- **A change of coordinates which keeps the fibres.** -/
theorem isBand_stripReparam (hG : IsBand G) (hσ : ContDiff ℝ ∞ σ) (hT : ContDiff ℝ ∞ T)
    (hT' : ∀ t, 0 < deriv T t) (hT1 : ∀ t, |t| < 1 → |T t| < 1)
    (hσ2 : ∀ s t, σ (s + 2 * π, t) = σ (s, t) + 2 * π)
    (hσ' : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < deriv (fun s => σ (s, p.2)) p.1) :
    IsBand (fun p : ℝ × ℝ => G (σ p, T p.2)) ∧
      ((∀ p : ℝ × ℝ, |p.2| < 1 →
        0 < signedArea (bandDeriv G p ((1 : ℝ), (0 : ℝ))) (bandDeriv G p ((0 : ℝ), (1 : ℝ)))) →
      ∀ p : ℝ × ℝ, |p.2| < 1 →
        0 < signedArea (bandDeriv (fun p : ℝ × ℝ => G (σ p, T p.2)) p ((1 : ℝ), (0 : ℝ)))
          (bandDeriv (fun p : ℝ × ℝ => G (σ p, T p.2)) p ((0 : ℝ), (1 : ℝ)))) := by
  set A : ℝ × ℝ → ℝ × ℝ := fun p => (σ p, T p.2) with hA'
  have hA : ContDiff ℝ ∞ A := hσ.prodMk (hT.comp contDiff_snd)
  have hd : ∀ p, HasFDerivAt A (fderiv ℝ A p) p := fun p =>
    (hA.differentiable (by simp) p).hasFDerivAt
  have h10 : ∀ p : ℝ × ℝ, fderiv ℝ A p (1, 0) = (deriv (fun s => σ (s, p.2)) p.1, 0) := fun p => by
    refine ((hd p).comp_hasDerivAt_of_eq p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)) rfl).unique ?_
    have h : DifferentiableAt ℝ (fun s => σ (s, p.2)) p.1 :=
      (hσ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) p.1
    exact h.hasDerivAt.prodMk (hasDerivAt_const p.1 (T p.2))
  have h01 : ∀ p : ℝ × ℝ, (fderiv ℝ A p (0, 1)).2 = deriv T p.2 := fun p => by
    refine ((hasFDerivAt_snd (𝕜 := ℝ) (p := A p)).comp_hasDerivAt_of_eq p.2
      ((hd p).comp_hasDerivAt_of_eq p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
        rfl) rfl).unique ?_
    exact ((hT.differentiable (by simp)) p.2).hasDerivAt
  have hbij : ∀ p : ℝ × ℝ, |p.2| < 1 → Bijective (fderiv ℝ A p) := fun p hp => by
    set L := fderiv ℝ A p
    have hinj : Injective L := (injective_iff_map_eq_zero _).2 fun ⟨a, b⟩ hab => by
      have e : L (a, b) = a • L (1, 0) + b • L (0, 1) := by
        rw [← map_smul, ← map_smul, ← map_add]
        simp
      rw [e, h10] at hab
      have hb : b = 0 := by simpa [h01, (hT' p.2).ne', L] using congrArg Prod.snd hab
      subst hb
      simpa [(hσ' p hp).ne'] using congrArg Prod.fst hab
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩
  have hband : IsBand (fun p : ℝ × ℝ => G (σ p, T p.2)) := by
    refine ⟨hG.contMDiff.comp hA.contMDiff, fun s t => ?_, fun p hp => ?_,
      fun p q hp hq e => ?_⟩
    · simp only [hσ2]
      exact hG.periodic _ _
    · exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S
        (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
          BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hA.contMDiff y)
          (by rw [mfderiv_eq_fderiv]; exact hbij p hp))
        (hG.isLocalDiffeomorphAt (A p) (hT1 _ hp))
    · obtain ⟨h2, k, hk⟩ := hG.injective (σ p, T p.2) (σ q, T q.2) (hT1 _ hp) (hT1 _ hq) e
      have h2' : p.2 = q.2 := (strictMono_of_deriv_pos hT').injective h2
      have hper : Periodic (fun u => σ (u, q.2) - u) (2 * π) := fun u => by simp [hσ2]
      have hm : StrictMono fun u => σ (u, q.2) :=
        strictMono_of_deriv_pos fun u => hσ' (u, q.2) hq
      refine ⟨h2', k, ?_⟩
      have hk' : σ (q.1 + k * (2 * π), q.2) = σ q + k * (2 * π) := by
        have := hper.int_mul k q.1
        simp only [Prod.mk.eta] at this
        linarith
      have e1 : p.1 = q.1 + k * (2 * π) := hm.injective (show σ (p.1, q.2) = σ (_, q.2) by
        rw [hk', ← h2', Prod.mk.eta]
        simp only at hk
        linarith)
      linarith
  refine ⟨hband, fun hpos p hp => ?_⟩
  have hderiv : bandDeriv (fun p : ℝ × ℝ => G (σ p, T p.2)) p =
      (bandDeriv G (A p)).comp (fderiv ℝ A p) := by
    rw [show (fun p : ℝ × ℝ => G (σ p, T p.2)) = G ∘ A from rfl, bandDeriv, bandDeriv,
      mfderiv_comp p (hG.contMDiff.mdifferentiableAt (by simp))
        (hd p).hasMFDerivAt.mdifferentiableAt, (hd p).hasMFDerivAt.mfderiv]
    rfl
  rw [hderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Isotopy.signedArea_map, h10, h01]
  simp only [zero_mul, sub_zero]
  exact mul_pos (mul_pos (hσ' p hp) (hT' p.2)) (hpos _ (hT1 _ hp))

/-- **A straightening change of angles is increasing.** -/
theorem deriv_angle_pos (hG : IsBand G) (hG' : IsBand G') {c : ℝ} (hσ : ContDiff ℝ ∞ σ)
    (h0 : ∀ s, σ (s, 0) = s) (h : ∀ p : ℝ × ℝ, |p.2| < 1 → G' p = G (σ p, c * p.2))
    {p : ℝ × ℝ} (hp : |p.2| < 1) : 0 < deriv (fun s => σ (s, p.2)) p.1 := by
  have hσd : ∀ q : ℝ × ℝ, HasDerivAt (fun s => σ (s, q.2)) (fderiv ℝ σ q (1, 0)) q.1 := fun q =>
    (hσ.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)) rfl
  have hne : ∀ q : ℝ × ℝ, |q.2| < 1 → fderiv ℝ σ q (1, 0) ≠ 0 := fun q hq e => by
    have h1 : curveVelocity (fun s => G' (s, q.2)) q.1 =
        bandDeriv G (σ q, c * q.2) (0, 0) := by
      refine hG.curveVelocity_eq (q := fun s => (σ (s, q.2), c * q.2))
        ((e ▸ hσd q).prodMk (hasDerivAt_const q.1 (c * q.2))) ?_
      exact Eventually.of_forall fun s => h (s, q.2) hq
    rw [curveVelocity_level hG', show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero] at h1
    simpa using congrArg Prod.fst (hG'.bandDeriv_injective hq (h1.trans (map_zero _).symm))
  rw [(hσd p).deriv]
  by_contra hle
  push Not at hle
  have hc : Continuous fun t : ℝ => fderiv ℝ σ (p.1, t) (1, 0) :=
    ((hσ.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
  have h1 : fderiv ℝ σ (p.1, 0) (1, 0) = 1 :=
    (hσd (p.1, 0)).unique ((hasDerivAt_id p.1).congr_of_eventuallyEq
      (Eventually.of_forall fun s => h0 s))
  obtain ⟨t, ht, e⟩ := intermediate_value_uIcc (a := p.2) (b := 0) hc.continuousOn
    (show (0 : ℝ) ∈ uIcc _ _ from mem_uIcc.2 (Or.inl ⟨hle, by rw [h1]; exact zero_le_one⟩))
  exact hne (p.1, t) ((abs_le_max_abs_abs ht.1 ht.2).trans_lt (max_lt
    (by rw [abs_lt]; constructor <;> rcases le_total p.2 0 with h | h <;>
      simp [h] <;> linarith [(abs_lt.1 hp).1, (abs_lt.1 hp).2])
    (by rw [abs_lt]; constructor <;> rcases le_total p.2 0 with h | h <;>
      simp [h] <;> linarith [(abs_lt.1 hp).1, (abs_lt.1 hp).2]))) e

end FloerTheory.TorsionNonvanishing

end
