import Canon.Lemmas.Links3.Proofs.Manifold.KahlerHodgeStar
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.KahlerField
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.KahlerMiddle
import Canon.Published3.Manifold.Codifferential

/-!
# The codifferential of a Kähler form

The proof of the Hodge-Riemann relations has the codifferential of a Kähler form on `ℂ^d` and that
of a family of forms in charts, which it uses for even `d`.  In each degree the first is the official
codifferential of the metric `w (u, i v)` of the form `w`, and the second is this codifferential
times `(-1) ^ d`.

## Main results

* `Published3.Links.KahlerCodifferential.alternating_codiff`: on `ℂ^d`.
* `Published3.Links.KahlerCodifferential.alternating_starField_codiff`: in charts.
* `Published3.Links.KahlerCodifferential.alternating_codiffSmooth`: between spaces of smooth forms.
-/

open Module HodgeRiemann HodgeRiemann.Form
open scoped Manifold ContDiff Bundle

noncomputable section

namespace Published3.Links.KahlerCodifferential

open CoordinateForms KahlerHodgeStar

variable {d k l : ℕ}

/-- The signs of two degrees whose sum is the odd number `2 d + 1`. -/
theorem hodgeSign_mul_hodgeSign (h : k + l = 2 * d + 1) :
    hodgeSign k * hodgeSign l = (-1) ^ (d + 1) := by
  induction k generalizing l with
  | zero =>
    obtain rfl : l = 2 * d + 1 := by omega
    rw [hodgeSign_succ, hodgeSign_two_mul, pow_succ (-1 : ℝ) (2 * d), pow_mul]
    simp [hodgeSign, pow_succ]
  | succ k ih =>
    have h1 : (-1 : ℝ) ^ (k + 1) * (-1) ^ (l + 1) = 1 := by
      rw [← pow_add, show k + 1 + (l + 1) = 2 * (d + 1) by omega, pow_mul]
      simp
    have h2 := ih (l := l + 1) (by omega)
    rw [hodgeSign_succ] at h2 ⊢
    have h3 : ((-1 : ℝ) ^ (l + 1)) * (-1) ^ (l + 1) = 1 := by
      rw [← mul_pow]
      simp
    linear_combination (-1 : ℝ) ^ (k + 1) * (-1) ^ (l + 1) * h2 + (-1) ^ (d + 1) * h1 -
      (-1) ^ (k + 1) * hodgeSign k * hodgeSign l * h3

/-- The star after the exterior derivative after the star is the official codifferential of the
metric, times `(-1) ^ d`. -/
theorem alternating_star_extD_star {w : (Fin d → ℂ) → Form d}
    {st : (Fin d → ℂ) → Form d →ₗ[ℝ] Form d} (h : ∀ z, IsStarAt (w z) (st z))
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun z : Fin d → ℂ => TangentSpace 𝓘(ℝ, Fin d → ℂ) z)}
    (hg : ∀ z u v : Fin d → ℂ, g.inner z u v = alternating 2 (w z) ![u, Complex.I • v])
    (hk : k + 1 ≤ 2 * d) {f : (Fin d → ℂ) → Form d} {z : Fin d → ℂ}
    (hf : DifferentiableAt ℝ (fun y => st y (f y)) z) :
    alternating k (st z (extD (fun y => st y (f y)) z)) = (-1 : ℝ) ^ d •
      codifferential g (complexOrientation d) (fun y => alternating (k + 1) (f y)) z := by
  have hn : finrank ℝ (Fin d → ℂ) = 2 * d := by
    rw [finrank_eq_card_basis (coordBasis d)]
    simp [mul_comm]
  obtain ⟨l, hl⟩ : ∃ l, l = finrank ℝ (Fin d → ℂ) - (k + 1) := ⟨_, rfl⟩
  have h1 : (fun y => alternating l (st y (f y))) = hodgeSign (k + 1) •
      Manifold.hodgeStar g (complexOrientation d) l (fun y => alternating (k + 1) (f y)) :=
    funext fun y => alternating_of_isStarAt (h y) (hg y) (by omega) f
  have h2 : alternating (l + 1) (extD (fun y => st y (f y)) z) = hodgeSign (k + 1) •
      Manifold.extDeriv 𝓘(ℝ, Fin d → ℂ) (Manifold.hodgeStar g (complexOrientation d) l
        fun y => alternating (k + 1) (f y)) z := by
    refine (alternating_extD (fun _ : Unit => fun y => st y (f y)) () z hf l).trans ?_
    exact congrFun ((congrArg _ h1).trans (Manifold.extDeriv_smul _ _)) z
  have h3 : ∀ {η ζ : (y : Fin d → ℂ) → TangentSpace 𝓘(ℝ, Fin d → ℂ) y [⋀^Fin (l + 1)]→L[ℝ] ℝ},
      η z = ζ z → Manifold.hodgeStar g (complexOrientation d) k η z =
        Manifold.hodgeStar g (complexOrientation d) k ζ z := fun h => by
    simp only [Manifold.hodgeStar, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      h]
  have h4 : codifferential g (complexOrientation d) (fun y => alternating (k + 1) (f y)) z =
      (-1 : ℝ) ^ (finrank ℝ (Fin d → ℂ) * k + 1) • Manifold.hodgeStar g (complexOrientation d) k
        (Manifold.extDeriv 𝓘(ℝ, Fin d → ℂ) (Manifold.hodgeStar g (complexOrientation d) l
          fun y => alternating (k + 1) (f y))) z := by
    rw [hl]
    rfl
  have h5 : ∀ x : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ, hodgeSign (l + 1) • hodgeSign (k + 1) • x =
      (-1 : ℝ) ^ d • (-1 : ℝ) ^ (finrank ℝ (Fin d → ℂ) * k + 1) • x := fun x => by
    rw [smul_smul, smul_smul, hodgeSign_mul_hodgeSign (d := d) (by omega), hn, pow_succ, pow_succ,
      mul_assoc, pow_mul, pow_mul]
    simp
  refine (alternating_of_isStarAt (h z) (hg z) (k := l + 1) (by omega)
    fun _ => extD (fun y => st y (f y)) z).trans ?_
  refine (congrArg (hodgeSign (l + 1) • ·) (h3 (ζ := hodgeSign (k + 1) •
    Manifold.extDeriv 𝓘(ℝ, Fin d → ℂ) (Manifold.hodgeStar g (complexOrientation d) l
      fun y => alternating (k + 1) (f y))) h2)).trans ?_
  rw [map_smul]
  exact (h5 _).trans (congrArg ((-1 : ℝ) ^ d • ·) h4).symm

/-- **The codifferentials on `ℂ^d` agree**: in every degree, the codifferential of a Kähler form is
the official codifferential of its metric. -/
theorem alternating_codiff {w : (Fin d → ℂ) → Form d} (hw : IsKahlerField w) :
    ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun z : Fin d → ℂ => TangentSpace 𝓘(ℝ, Fin d → ℂ) z),
      (∀ z u v : Fin d → ℂ, g.inner z u v = alternating 2 (w z) ![u, Complex.I • v]) ∧
      ∀ {k : ℕ} (_ : k + 1 ≤ 2 * d) {f : (Fin d → ℂ) → Form d} {z : Fin d → ℂ}
        (_ : DifferentiableAt ℝ f z), alternating k (codiff w f z) =
          codifferential g (complexOrientation d) (fun y => alternating (k + 1) (f y)) z := by
  have hst : ∀ z, IsStarAt (w z) (star (w z)) := fun z =>
    isStarAt_star (hw.mem_gr z) (hw.invariant z) (hw.positive z)
  obtain ⟨g, hg⟩ := exists_metric hw.contDiff fun z => (hst z).imp fun _ h => h.1
  refine ⟨g, hg, fun hk f z hf => ?_⟩
  have hs := contDiff_star hw.contDiff hw.mem_gr fun z => isUnit_twoMatrix (hw.positive z)
  have h := alternating_star_extD_star hst hg hk ((hs.differentiable (by simp) z).clm_apply hf)
  have hd : (-1 : ℝ) ^ d * (-1) ^ d = 1 := by
    rw [← mul_pow]
    simp
  have hinv : ∀ x : Form d, starInv (w z) x = (-1 : ℝ) ^ d • star (w z) x := fun x => by
    have hx : x = (-1 : ℝ) ^ d • star (w z) (star (w z) x) := by
      rw [(hst z).apply_apply, smul_smul, hd, one_smul]
    conv_lhs => rw [hx, map_smul, starInv_star]
  rw [codiff, hinv, map_smul]
  refine (congrArg ((-1 : ℝ) ^ d • ·) h).trans ?_
  exact (smul_smul _ _ _).trans ((congrArg (· • _) hd).trans (one_smul _ _))

/-- **The codifferentials in charts agree**: in every degree and chart, the codifferential of the
star operators of a form `w` is `(-1) ^ d` times the official codifferential of the metric of `w`. -/
theorem alternating_starField_codiff {ι : Type} [Fintype ι] {X : ChartAtlas ι d} (P : StarField X)
    {w : ι → (Fin d → ℂ) → Form d} {σ : ι} (hw : ContDiff ℝ ∞ (w σ))
    (hP : ∀ z, IsStarAt (w σ z) (P.star σ z).toLinearMap) :
    ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun z : Fin d → ℂ => TangentSpace 𝓘(ℝ, Fin d → ℂ) z),
      (∀ z u v : Fin d → ℂ, g.inner z u v = alternating 2 (w σ z) ![u, Complex.I • v]) ∧
      ∀ {k : ℕ} (_ : k + 1 ≤ 2 * d) {f : ι → (Fin d → ℂ) → Form d} {z : Fin d → ℂ}
        (_ : DifferentiableAt ℝ (f σ) z), alternating k (P.codiff f σ z) = (-1 : ℝ) ^ d •
          codifferential g (complexOrientation d) (fun y => alternating (k + 1) (f σ y)) z := by
  obtain ⟨g, hg⟩ := exists_metric hw fun z => (hP z).imp fun _ h => h.1
  exact ⟨g, hg, fun hk _ z hf => alternating_star_extD_star hP hg hk
    (((P.contDiff σ).differentiable (by simp) z).clm_apply hf)⟩

/-- **The codifferentials of smooth forms agree**: the codifferential from the smooth forms of
degree `k + 1` to those of degree `k` is in every chart `(-1) ^ d` times the official codifferential
of the metric of `w`. -/
theorem alternating_codiffSmooth {ι : Type} [Fintype ι] {X : ChartAtlas ι d} (P : StarField X)
    {w : ι → (Fin d → ℂ) → Form d} {σ : ι} (hw : ContDiff ℝ ∞ (w σ))
    (hP : ∀ z, IsStarAt (w σ z) (P.star σ z).toLinearMap) :
    ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun z : Fin d → ℂ => TangentSpace 𝓘(ℝ, Fin d → ℂ) z),
      (∀ z u v : Fin d → ℂ, g.inner z u v = alternating 2 (w σ z) ![u, Complex.I • v]) ∧
      ∀ {k l : ℕ} (h : k + 1 = l) (hl : l ≤ 2 * d) (a : P.toHodgeStar.Smooth l) (z : Fin d → ℂ),
        alternating k (P.toHodgeStar.toForm k (P.codiffSmooth h hl a) σ z) = (-1 : ℝ) ^ d •
          codifferential g (complexOrientation d)
            (fun y => alternating (k + 1) (P.toHodgeStar.toForm l a σ y)) z := by
  obtain ⟨g, hg, h⟩ := alternating_starField_codiff P hw hP
  exact ⟨g, hg, fun hkl hl a z => h (hkl.trans_le hl)
    (((P.toHodgeStar.toForm_mem a).1.1 σ).differentiable (by simp) z)⟩

end Published3.Links.KahlerCodifferential
