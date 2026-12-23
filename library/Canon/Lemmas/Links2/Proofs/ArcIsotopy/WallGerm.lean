/-
Simple arcs that start at a marked boundary point along a ray.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Join.Germ
import Canon.Lemmas.Links2.Proofs.ArcIsotopy.Coordinates
import Canon.Lemmas.Surface.HalfSpaceIsotopy

/-!
# Straight starts at marked boundary points

A motion of a marked surface near a marked boundary point makes two curves that leave the boundary
there in different directions segments of two fixed rays of an end chart.

## Main results

* `Published2.Links.ArcIsotopy.IsEndChart.exists_isMotion_wall`: motions near the boundary.
* `Published2.Links.ArcIsotopy.IsEndChart.exists_start_rays`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.ArcIsotopy

open Skein.RelFibred (halfPoint)
open Lasagna.GlTwo (KeepsSides)

variable {S : Canon.MarkedSurface} {q : EuclideanHalfSpace 2 → S.carrier} {U : Set S.carrier}

/-- **Motions near the boundary** from isotopies of the plane that keep the two sides of a line.
The motion runs through the inverses of the stages of the isotopy. -/
theorem IsEndChart.exists_isMotion_wall (hq : IsEndChart S (𝓡∂ 2) q (halfPoint 0 0) U)
    {φ : ℝ → ℝ × ℝ → ℝ × ℝ} {C : Set (ℝ × ℝ)} (hφ : CompactFamily.IsIsotopy C φ)
    (hk : ∀ s, KeepsSides (φ s)) :
    ∃ Ξ : ℝ → S.carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier, IsMotion Ξ ∧ (∀ s, ∀ x ∉ U, Ξ s x = x) ∧
      ∀ s (p : ℝ × ℝ), 0 ≤ p.2 →
        Ξ s (q (halfPoint (φ s p).2 (φ s p).1)) = q (halfPoint p.2 p.1) := by
  let P : EuclideanHalfSpace 2 → ℝ × ℝ := fun z => (z.1 1, z.1 0)
  let R : ℝ × ℝ → EuclideanHalfSpace 2 := fun p => halfPoint p.2 p.1
  have hRP : ∀ z, R (P z) = z := Skein.RelFibred.halfPoint_eta
  have hPR : ∀ p : ℝ × ℝ, 0 ≤ p.2 → P (R p) = p := fun p hp => Prod.ext rfl (max_eq_left hp)
  have hP : ∀ z, 0 ≤ (P z).2 := fun z => z.2
  have hinv : ∀ s p, φ s (invFun (φ s) p) = p := fun s => rightInverse_invFun (hφ.bijective s).2
  have hinv' : ∀ s p, invFun (φ s) (φ s p) = p := fun s => leftInverse_invFun (hφ.bijective s).1
  have hside : ∀ s (p : ℝ × ℝ), 0 ≤ (φ s p).2 ↔ 0 ≤ p.2 := fun s p => by
    rw [← not_lt, ← not_lt, ((hk s).2 p).2]
  have hside' : ∀ s (p : ℝ × ℝ), 0 ≤ (invFun (φ s) p).2 ↔ 0 ≤ p.2 := fun s p => by
    rw [← hside s, hinv]
  have hsm : ∀ {F : ℝ → ℝ × ℝ → ℝ × ℝ}, ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => F p.1 p.2) →
      (∀ s (p : ℝ × ℝ), 0 ≤ (F s p).2 ↔ 0 ≤ p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
        fun p : ℝ × EuclideanHalfSpace 2 => R (F p.1 (P p.2)) := fun {F} hF hs => by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => F p.1 (p.2 1, p.2 0) :=
      hF.comp (contDiff_fst.prodMk (((EuclideanSpace.proj (1 : Fin 2)).contDiff.comp
        contDiff_snd).prodMk ((EuclideanSpace.proj (0 : Fin 2)).contDiff.comp contDiff_snd)))
    refine Surface.HalfSpace.contMDiff_prod_of_contDiffOn (F := fun s z => R (F s (P z)))
      (Ψ := fun p => !₂[(F p.1 (p.2 1, p.2 0)).2, (F p.1 (p.2 1, p.2 0)).1]) ?_ fun s z => ?_
    · refine ContDiff.contDiffOn (contDiff_euclidean.2 fun i => ?_)
      fin_cases i
      exacts [h1.snd, h1.fst]
    · exact PiLp.ext fun i => by fin_cases i; exacts [max_eq_left ((hs s _).2 (hP z)), rfl]
  obtain ⟨Ξ, h1, h2, h3⟩ := hq.exists_isMotion (k := fun s z => R (invFun (φ s) (P z)))
    (l := fun s z => R (φ s (P z))) (hφ.isCompact.image (f := R)
      (Skein.RelFibred.continuous_halfPoint.comp continuous_swap))
    (hsm hφ.inverse.contDiff hside') (hsm hφ.contDiff hside)
    (fun s z => by rw [hPR _ ((hside s _).2 (hP z)), hinv', hRP])
    (fun s z => by rw [hPR _ ((hside' s _).2 (hP z)), hinv, hRP])
    (fun z => by rw [hφ.inverse.zero, hRP])
    (fun s z hz => by rw [hφ.inverse.eq_self s _ fun h => hz ⟨_, h, hRP z⟩, hRP])
    (fun s => by
      have h := hinv' s 0
      rw [(hk s).1] at h
      rw [show P (halfPoint 0 0) = 0 from hPR 0 le_rfl, h]
      rfl)
  refine ⟨Ξ, h1, h3, fun s p hp => ?_⟩
  have h := h2 s (R (φ s p))
  rwa [hPR _ ((hside s p).2 hp), hinv'] at h

/-- **Straight starts**: some motion near a marked boundary point makes two curves that leave the
boundary there in different directions segments of two rays. -/
theorem IsEndChart.exists_start_rays (hq : IsEndChart S (𝓡∂ 2) q (halfPoint 0 0) U)
    {b c : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hb0 : b 0 = 0) (hc0 : c 0 = 0)
    (hd : deriv c 0 < deriv b 0) :
    ∃ Ξ : ℝ → S.carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier, IsMotion Ξ ∧ (∀ s, ∀ x ∉ U, Ξ s x = x) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, Ξ 1 (q (halfPoint t (b t))) = q (halfPoint t t) ∧
        Ξ 1 (q (halfPoint t (c t))) = q (halfPoint t (-t)) := by
  -- the germ that bends the two rays to the curves
  let f : ℝ × ℝ → ℝ × ℝ := fun p => (b ((p.2 + p.1) / 2) + c ((p.2 - p.1) / 2), p.2)
  have hf : ContDiff ℝ ∞ f :=
    ((hb.comp ((contDiff_snd.add contDiff_fst).div_const 2)).add
      (hc.comp ((contDiff_snd.sub contDiff_fst).div_const 2))).prodMk contDiff_snd
  have hfd : ∀ y x : ℝ, fderiv ℝ f 0 (y, x) =
      (deriv b 0 * ((x + y) / 2) + deriv c 0 * ((x - y) / 2), x) := fun y x => by
    have h1 : HasDerivAt (fun t : ℝ => f (t • (y, x))) (fderiv ℝ f 0 (y, x)) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => t • (y, x)) (y, x) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (y, x)
      exact (hf.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 h2
        (zero_smul ℝ (y, x)).symm
    have h3 : ∀ {g : ℝ → ℝ} (r : ℝ), ContDiff ℝ ∞ g →
        HasDerivAt (fun t : ℝ => g (t * r)) (deriv g 0 * r) 0 := fun {g} r hg => by
      have h4 : HasDerivAt (fun t : ℝ => t * r) r 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const r
      exact (hg.differentiable (by simp) 0).hasDerivAt.comp_of_eq 0 h4 (zero_mul r).symm
    have h5 : HasDerivAt (fun t : ℝ => t * x) x 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const x
    refine h1.unique (((h3 ((x + y) / 2) hb).add (h3 ((x - y) / 2) hc)).prodMk h5
      |>.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    simp only [f, Prod.smul_mk, smul_eq_mul]
    congr 3 <;> ring
  have hdet : 0 < (fderiv ℝ f 0).det := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hfd]
    linarith
  obtain ⟨φ, hφ, hk, hφf⟩ := Lasagna.GlTwo.exists_isIsotopy_wall_germ isOpen_univ (mem_univ 0)
    hf.contDiffOn (by simp [f, hb0, hc0]) hdet (fun x _ hx => hx) (by rw [hfd]; exact one_pos)
    one_pos
  obtain ⟨Ξ, h1, h2, h3⟩ := hq.exists_isMotion_wall hφ hk
  refine ⟨Ξ, h1, h2, ?_⟩
  have ht : ∀ r : ℝ, Tendsto (fun t : ℝ => (r * t, t)) (𝓝[>] 0) (𝓝 0) := fun r =>
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [(ht 1).eventually hφf, (ht (-1)).eventually hφf, self_mem_nhdsWithin] with t h4 h5
    h6
  have h7 := h3 1 (1 * t, t) h6.le
  have h8 := h3 1 (-1 * t, t) h6.le
  rw [h4] at h7
  rw [h5] at h8
  simp only [f, one_mul, neg_one_mul, add_self_div_two, sub_self, zero_div, hc0, add_zero,
    add_neg_cancel, hb0, zero_add, sub_neg_eq_add] at h7 h8
  exact ⟨h7, h8⟩

end Published2.Links.ArcIsotopy

end
