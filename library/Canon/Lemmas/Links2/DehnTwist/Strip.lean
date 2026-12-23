/-
Official annular bands from strips of the plane.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.Surface.BandAnnulus
import Canon.Published2.DehnTwist.Band

/-!
# Annular bands from strips

A map of the plane that is periodic in the first variable and embeds a closed annulus gives an
official annular band `Published2.DehnTwist.AnnularBand`.

## Main definitions

* `Published2.Links.DehnTwist.ofStrip`: the official band of a map of the plane that embeds the
  closed annulus `ℝ / ℤ × [a, b]`.
* `Published2.Links.DehnTwist.partOfBand`: the closed part `|t| ≤ r` of a band with coordinates
  `(s, t)`, as an official band.
-/

open Set Function
open scoped Manifold ContDiff
open FloerAnalysis.Isotopy (IsBand)
open Surface.AnnulusExtension

noncomputable section

namespace Published2.Links.DehnTwist

open Published2.DehnTwist (AnnularBand)

/-- The local sections of the covering of the annulus have invertible differentials. -/
theorem bijective_mfderiv_bandSection (t₀ : ℝ) {a b : ℝ} (hab : a < b)
    {p : Circle × Icc (0 : ℝ) 1} (hp : p.1 = Circle.exp t₀) :
    ContMDiffAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) ∞ (bandSection t₀ a b) p ∧
      Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) (bandSection t₀ a b) p) := by
  have hs : (p.1 : ℂ) * (Circle.exp t₀ : ℂ)⁻¹ ∈ Complex.slitPlane := by
    rw [hp, mul_inv_cancel₀ (Circle.coe_ne_zero _)]
    exact Complex.one_mem_slitPlane
  have hinj := injective_mfderiv_bandSection t₀ hab.ne hs
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ × ℝ :=
    mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) (bandSection t₀ a b) p
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) =
      Module.finrank ℝ (ℝ × ℝ) := by
    rw [Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  exact ⟨contMDiffAt_bandSection t₀ a b hs, hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (D : _ →ₗ[ℝ] _)) hdim).1 hinj⟩

/-- The heights of the points of a closed strip. -/
private theorem mem_strip {a b : ℝ} (hab : a < b) (t : Icc (0 : ℝ) 1) :
    a + t * (b - a) ∈ Icc a b := by
  have h := t.2
  exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {e : ℝ × ℝ → S}

/-- A smooth map `e` of the plane with period `1` in the first variable that embeds the closed
annulus `ℝ / ℤ × [a, b]`, as an official annular band. -/
def ofStrip (hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ e) (hper : ∀ x s, e (x + 1, s) = e (x, s)) {a b : ℝ}
    (hab : a < b)
    (hinj : ∀ p q : ℝ × ℝ, p.2 ∈ Icc a b → q.2 ∈ Icc a b → e p = e q →
      p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m)
    (hbij : ∀ q : ℝ × ℝ, q.2 ∈ Icc a b → Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) I e q)) :
    AnnularBand I S where
  toFun := bandAnnulus e a b
  isEmbedding := by
    refine ((contMDiff_bandAnnulus hsm hper a b).continuous.isClosedEmbedding
      fun p q h => ?_).isEmbedding
    obtain ⟨h2, m, hm⟩ := hinj _ _ (mem_strip hab p.2) (mem_strip hab q.2) h
    refine Prod.ext ?_ (Subtype.ext ?_)
    · rw [← Circle.exp_arg p.1, ← Circle.exp_arg q.1]
      refine Circle.exp_eq_exp.2 ⟨-m, ?_⟩
      have hpi := Real.two_pi_pos.ne'
      field_simp at hm
      push_cast
      linarith
    · exact mul_right_cancel₀ (sub_pos.2 hab).ne' (add_left_cancel h2)
  contMDiff := contMDiff_bandAnnulus hsm hper a b
  bijective_mfderiv p := by
    obtain ⟨hs, hb⟩ := bijective_mfderiv_bandSection _ hab (Circle.exp_arg p.1).symm
    rw [bandAnnulus_eq_comp_bandSection hper (Complex.arg (p.1 : ℂ)) a b,
      mfderiv_comp p (hsm.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))]
    exact (hbij _ (mem_strip hab p.2)).comp hb

end

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S]
  {G : ℝ × ℝ → S} (hG : IsBand G) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)

/-- The closed part `|t| ≤ r` of a band with coordinates `(s, t)`, as an official annular band. -/
def partOfBand : AnnularBand 𝓘(ℝ, ℂ) S :=
  have hd : ContDiff ℝ ∞ fun q : ℝ × ℝ => (2 * Real.pi * q.1, q.2) :=
    (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
  have habs : ∀ t ∈ Icc (-r) r, |t| < 1 := fun _ ht => (abs_le.2 ht).trans_lt hr1
  ofStrip (e := fun q => G (2 * Real.pi * q.1, q.2)) (hG.contMDiff.comp hd.contMDiff)
    (fun x s => by rw [mul_add, mul_one, hG.periodic]) (neg_lt_self hr)
    (fun p q hp hq h => by
      obtain ⟨h2, k, hk⟩ := hG.injective (2 * Real.pi * p.1, p.2) (2 * Real.pi * q.1, q.2)
        (habs _ hp) (habs _ hq) h
      refine ⟨h2, -k, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
      push_cast
      linarith [show 2 * Real.pi * p.1 - 2 * Real.pi * q.1 = k * (2 * Real.pi) from hk])
    (fun q hq => by
      have hL : HasFDerivAt (fun q : ℝ × ℝ => (2 * Real.pi * q.1, q.2))
          (((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
        (hasFDerivAt_fst.const_mul _).prodMk hasFDerivAt_snd
      change Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
        (G ∘ fun q : ℝ × ℝ => (2 * Real.pi * q.1, q.2)) q)
      rw [mfderiv_comp q (hG.contMDiff.mdifferentiableAt (by simp))
        (hd.contMDiff.mdifferentiableAt (by simp)), hL.hasMFDerivAt.mfderiv]
      have hl := hG.isLocalDiffeomorphAt (2 * Real.pi * q.1, q.2) (habs _ hq)
      refine (hl.mfderivToContinuousLinearEquiv (by simp)).bijective.comp
        ⟨fun v w hvw => ?_, fun v => ⟨(v.1 / (2 * Real.pi), v.2), ?_⟩⟩
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hvw
        exact Prod.ext (mul_left_cancel₀ Real.two_pi_pos.ne' h1) h2
      · exact Prod.ext (mul_div_cancel₀ _ Real.two_pi_pos.ne') rfl)

/-- The closed part of a band in the coordinates of the band. -/
theorem partOfBand_exp (θ : ℝ) (t : Icc (0 : ℝ) 1) :
    partOfBand hG hr hr1 (Circle.exp θ, t) = G (θ, r * (2 * t - 1)) := by
  have h := bandAnnulus_exp (τ := fun q : ℝ × ℝ => G (2 * Real.pi * q.1, q.2))
    (fun x s => by rw [mul_add, mul_one, hG.periodic]) (-r) r (θ / (2 * Real.pi)) t
  simp only [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h
  exact h.trans (congrArg G (Prod.ext rfl (by ring)))

end Published2.Links.DehnTwist
