import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.StripReparam
import Canon.Lemmas.FloerAnalysis.HS.TranslateSigns
import Canon.Lemmas.FloerAnalysis.SURG.RadialBands
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Translates
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.BP.BandTranslate
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Order.CompletePartialOrder

/-!
# Bands about parametrised circles

Disjoint circles with given parameters are the cores of disjoint positive bands, running along
the parameters, in which transverse circles are radii and which miss given closed sets off the
circles.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_positive_sameCore`: orientation
  without moving the core.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_coreBands`: the bands. -/

open scoped Manifold ContDiff Topology Real

open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

open _root_.FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.Surgery

open FloerAnalysis.Isotopy (IsBand bandDeriv)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {a b : Fin d → Circle → S} {z : S}

/-- **Orientation without moving the core.** -/
theorem exists_positive_sameCore {G : ℝ × ℝ → S} (hG : IsBand G) :
    ∃ G' : ℝ × ℝ → S, IsBand G' ∧ (∀ p : ℝ × ℝ, |p.2| < 1 →
      0 < signedArea (bandDeriv G' p ((1 : ℝ), (0 : ℝ))) (bandDeriv G' p ((0 : ℝ), (1 : ℝ)))) ∧
      (∀ s, G' (s, 0) = G (s, 0)) ∧ ∀ p, ∃ q : ℝ × ℝ, |q.2| = |p.2| ∧ G' p = G q := by
  rcases forall_pos_or_forall_neg hG with h | h
  · exact ⟨G, hG, h, fun _ => rfl, fun p => ⟨p, rfl, rfl⟩⟩
  have hF := BP.isBand_flip hG
  refine ⟨fun p => G (p.1, -p.2), hF, (forall_pos_or_forall_neg hF).resolve_right fun hneg => ?_,
    fun s => by simp, fun p => ⟨(p.1, -p.2), abs_neg _, rfl⟩⟩
  set L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
  have hd : HasFDerivAt L (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) ((0 : ℝ), (0 : ℝ)) := L.hasFDerivAt
  have hc : bandDeriv (fun p : ℝ × ℝ => G (p.1, -p.2)) (0, 0) =
      (bandDeriv G (0, 0)).comp (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) := by
    rw [show (fun p : ℝ × ℝ => G (p.1, -p.2)) = G ∘ L from funext fun p => by simp [L],
      bandDeriv, bandDeriv, mfderiv_comp ((0 : ℝ), (0 : ℝ))
        (hG.contMDiff.mdifferentiableAt (by simp)) hd.hasMFDerivAt.mdifferentiableAt,
      hd.hasMFDerivAt.mfderiv, show L (0, 0) = (0, 0) by simp [L]]
    rfl
  have h1 := hneg (0, 0) (by simp)
  rw [hc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Isotopy.signedArea_map] at h1
  simp [L] at h1
  linarith [h (0, 0) (by simp)]

/-- **Bands about parametrised circles.** -/
theorem exists_coreBands [CompactSpace S] (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b z) (hab : IsTransversePair a b) {γ : Fin d → ℝ → S}
    (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (γ j)) (hper : ∀ j, Periodic (γ j) (2 * π))
    (hinj : ∀ j s t, γ j s = γ j t → ∃ l : ℤ, s - t = l * (2 * π))
    (hrange : ∀ j, range (γ j) = range (b j))
    (hvel : ∀ j θ, ∃ (u : Circle) (c : ℝ), c ≠ 0 ∧ γ j θ = b j u ∧
      curveVelocity (γ j) θ = c • velocity (b j) u)
    {K : Fin d → Set S} (hK : ∀ j, IsClosed (K j))
    (hbK : ∀ j, Disjoint (range (b j)) (K j)) :
    ∃ (B : Fin d → ℝ × ℝ → S) (level : Fin d → Fin d → Set ℝ), (∀ j, IsBand (B j)) ∧
      (∀ j (p : ℝ × ℝ), |p.2| < 1 → 0 < signedArea (bandDeriv (B j) p ((1 : ℝ), (0 : ℝ)))
        (bandDeriv (B j) p ((0 : ℝ), (1 : ℝ)))) ∧
      (∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → B i p = B j q → i = j) ∧
      (∀ j s, B j (s, 0) = γ j s) ∧ (∀ j, IsRadialFamily (B j) a (level j)) ∧
      ∀ j (p : ℝ × ℝ), |p.2| < 1 → B j p ∉ K j := by
  obtain ⟨G, hG, hG0, -, hGd⟩ := Isotopy.exists_isBand hγ hper
    (fun j θ => by
      obtain ⟨u, c, hc, -, e⟩ := hvel j θ
      rw [e]
      exact smul_ne_zero hc
        ((Diag.isCurveFamily_of_isSmoothEmbedding hb.1 hb.2.1).velocity_ne_zero j u))
    hinj (fun i j hij => by simp only [hrange]; exact hb.2.1 hij)
    isClosed_empty fun _ => disjoint_empty _
  choose G₁ hG₁ hG₁pos hG₁0 hG₁G using fun j => exists_positive_sameCore (hG j)
  have hG₁γ : ∀ j s, G₁ j (s, 0) = γ j s := fun j s => (hG₁0 j s).trans (hG0 j s)
  have key : ∀ j, ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ (σ : ℝ × ℝ → ℝ) (G' : ℝ × ℝ → S), IsBand G' ∧
      (∀ p : ℝ × ℝ, |p.2| < 1 →
        0 < signedArea (bandDeriv G' p ((1 : ℝ), (0 : ℝ))) (bandDeriv G' p ((0 : ℝ), (1 : ℝ)))) ∧
      (∀ s, G' (s, 0) = G₁ j (s, 0)) ∧ ContDiff ℝ ∞ σ ∧
      (∀ s t, σ (s + 2 * π, t) = σ (s, t) + 2 * π) ∧ (∀ s, σ (s, 0) = s) ∧
      (∀ p : ℝ × ℝ, |p.2| < 1 → G' p = G₁ j (σ p, η * p.2)) ∧
      IsRadialFamily G' a fun i => {s | G₁ j (s, 0) ∈ range (a i)} := fun j =>
    exists_positive_straighten (hG₁ j) (hG₁pos j) ha.1
      (fun i l s hi hl => by
        by_contra h
        exact disjoint_left.1 (ha.2.1 h) hi hl)
      fun i u v e => by
        obtain ⟨s, rfl⟩ := Circle.exp_surjective v
        obtain ⟨w, c, hc, hw, hcv⟩ := hvel j s
        have hv : velocity (graphCircle (G₁ j) 0) (Circle.exp s) = c • velocity (b j) w := by
          rw [velocity_graphCircle_zero (hG₁ j), ← curveVelocity_level (hG₁ j), ← hcv]
          simp only [hG₁γ]
        rw [hv, mul_smul_comm, Complex.smul_im, smul_eq_mul]
        exact mul_ne_zero hc fun h0 => hab i j u w (e.trans
          ((graphCircle_zero_exp (hG₁ j) s).trans ((hG₁γ j s).trans hw)))
          (by simp [crossingSign, h0])
  choose η hη hη1 σ G₂ hG₂ hG₂pos hG₂0 hσ hσ2 hσ0 hG₂σ hrad using key
  have hcore : ∀ j s, G₂ j (s, 0) = γ j s := fun j s => (hG₂0 j s).trans (hG₁γ j s)
  have hthin : ∀ j, ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 2 ∧ ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
      G₂ j (p.1, w * p.2) ∉ K j := fun j => by
    obtain ⟨w, hw, hw1, h⟩ := exists_strips_notMem (B := fun _ : Fin 1 => G₂ j)
      (fun _ => hG₂ j) (hK j) one_pos fun _ s hs =>
        disjoint_left.1 (hbK j) (hrange j ▸ ⟨s, (hcore j s).symm⟩) hs
    exact ⟨w, hw, hw1, fun p hp => h 0 p hp⟩
  choose w hw hw1 hwK using hthin
  have hw' : ∀ j, w j ≤ 1 := fun j => (hw1 j).trans (by norm_num)
  refine ⟨fun j p => G₂ j (p.1, w j * p.2), fun j i => {s | G₁ j (s, 0) ∈ range (a i)},
    fun j => isBand_scale (hG₂ j) (hw j) (hw' j), fun j => ?_, fun i j p q hp hq e => ?_,
    fun j s => by simp [hcore], fun j => (hrad j).scale (hw j) (hw' j),
    fun j p hp => hwK j p hp.le⟩
  · exact signedArea_pos_of_change (hG₂ j) (isBand_scale (hG₂ j) (hw j) (hw' j)) (hw j)
      (σ := fun p => p.1) contDiff_fst (fun _ => rfl) (fun p _ => rfl) (hG₂pos j)
  · have hs : ∀ l (x : ℝ), |x| < 1 → |η l * (w l * x)| < 1 := fun l x hx =>
      abs_mul_lt (hη l) (hη1 l).le (abs_mul_lt (hw l) (hw' l) hx)
    dsimp only at e
    rw [hG₂σ i (p.1, w i * p.2) (abs_mul_lt (hw i) (hw' i) hp),
      hG₂σ j (q.1, w j * q.2) (abs_mul_lt (hw j) (hw' j) hq)] at e
    obtain ⟨p', hp', ep⟩ := hG₁G i (σ i (p.1, w i * p.2), η i * (w i * p.2))
    obtain ⟨q', hq', eq⟩ := hG₁G j (σ j (q.1, w j * q.2), η j * (w j * q.2))
    exact hGd i j p' q' (hp' ▸ hs i _ hp) (hq' ▸ hs j _ hq) (ep.symm.trans (e.trans eq))

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
