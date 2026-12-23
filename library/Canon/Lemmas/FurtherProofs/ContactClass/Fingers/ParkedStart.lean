/-
The direction of the strip at the beginning of the isotopy that parks the fingers.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.LegSystem
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.ParkedCurve
import Canon.Lemmas.FurtherProofs.ContactClass.NullPush

/-!
# The strip of a parked curve at the beginning

At the beginning of the isotopy that parks the fingers of a leg system, the strip is not the one of
the page turn.  Near the nodes it goes to the other side of the page, and along the curve.  But the
two strips lie on the same side of the curve.

## Main results

* `FurtherProofs.ContactClass.hasNullPush_parkedCurve_zero`: a null push for the page turn is one
  for the strip.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}
  {V : (x : M) → TangentSpace (𝓡 3) x} {Φ : ℝ → M → M} {S : Set M} {q : ℝ → M} {t Θ W : ℝ → ℝ}
  {N m : ℕ} {l : ℕ → ℝ} {b ρ : ℤ → ℝ} {δ r c s₀ K Ξ : ℝ}

/-- The direction of the strip at the beginning is on the side of the page turn. -/
theorem hasNullPush_parkedCurve_zero [T2Space M] [CompactSpace M] (h : IsBookPage o π T H j B lam φ)
    (hΦ : IsLegFlow π T j B lam φ V Φ S r c) (hL : IsLegSystem π T V Φ q t N l δ r s₀ ∅)
    (hinj : ∀ u v, H (t u) (q u) = H (t v) (q v) → ∃ k : ℤ, u - v = k * (2 * Real.pi))
    (hN : IsNodes t {u | ∃ i ≤ N, |t u - l i| ≤ δ} m b ρ Θ W)
    (hΞ : ∀ i ≤ N, ∀ u, |t u - l i| ≤ δ → 1 < Ξ * deriv t u ^ 2)
    (h0 : HasNullPush fun p : ℝ × ℝ => H (t p.1 + p.2) (q p.1)) :
    HasNullPush (parkedCurve H Φ q t Θ W b ρ K Ξ 0) := by
  have hF := hΦ.contMDiff_legMap h hL.contMDiff
  have htd : ∀ u, HasDerivAt t (deriv t u) u := fun u =>
    (hL.contDiff_height.differentiable (by simp) u).hasDerivAt
  -- the differential of the leg map at the curve
  let G : ℝ → ℝ × ℝ × ℝ →L[ℝ] Space3 := fun u =>
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (legMap H Φ q) (t u, 0, u)
  have hG0 : ∀ u a x, G u (a, 0, x) = 0 → a = 0 ∧ x = 0 := fun u a x h1 => by
    obtain ⟨h2, h3⟩ := hΦ.eq_zero_of_mfderiv_eq_zero h hL.contMDiff hL.page h1
    rw [zero_smul, add_zero, smul_eq_zero] at h3
    exact ⟨h2, h3.resolve_right fun h4 =>
      hL.mfderiv_ne_zero u (notMem_empty u) (ContinuousLinearMap.ext_ring h4)⟩
  -- the directions of the strips
  have hGc : ∀ {α : ℝ × ℝ → ℝ × ℝ × ℝ} {α' : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} {u : ℝ},
      HasFDerivAt α α' (u, 0) → α (u, 0) = (t u, 0, u) → ∀ v,
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (legMap H Φ q ∘ α) (u, 0) v = G u (α' v) := by
    intro α α' u h1 h2 v
    have h3 : ∀ p, p = (t u, 0, u) → HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (legMap H Φ q) p (G u) := by
      rintro _ rfl
      exact (hF.mdifferentiableAt (by simp)).hasMFDerivAt
    exact DFunLike.congr_fun ((h3 _ h2).comp (u, (0 : ℝ)) h1.hasMFDerivAt).mfderiv v
  have hA : (fun p : ℝ × ℝ => H (t p.1 + p.2) (q p.1)) =
      legMap H Φ q ∘ fun p => (t p.1 + p.2, 0, p.1) := funext fun p => by
    rw [comp_apply, legMap, hΦ.zero]
  have hAd : ∀ u, HasFDerivAt (fun p : ℝ × ℝ => (t p.1 + p.2, (0 : ℝ), p.1))
      (((deriv t u • ContinuousLinearMap.fst ℝ ℝ ℝ) + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))) (u, 0) := fun u =>
    (((htd u).comp_hasFDerivAt (u, (0 : ℝ)) hasFDerivAt_fst).add hasFDerivAt_snd).prodMk
      ((hasFDerivAt_const 0 _).prodMk hasFDerivAt_fst)
  have hB : ContDiff ℝ ∞ (parkedPlace t Θ W b ρ K Ξ 0) :=
    (contDiff_parkedPlace hL.contDiff_height hN).comp (contDiff_const.prodMk contDiff_id)
  have hB0 : ∀ u, parkedPlace t Θ W b ρ K Ξ 0 (u, 0) = (t u, 0, u) := fun u => by
    simp [parkedPlace]
  have hBd : ∀ u, fderiv ℝ (parkedPlace t Θ W b ρ K Ξ 0) (u, 0) (0, 1) =
      (1 - 2 * fingerBump b ρ u, 0, -(Ξ * fingerBump b ρ u * deriv t u)) := fun u => by
    have h1 := (hB.differentiable (by simp) (u, 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) u).prodMk (hasDerivAt_id (0 : ℝ)))
    refine h1.unique ?_
    have h2 : ∀ x y : ℝ, HasDerivAt (fun s : ℝ => x + y * s) y 0 := fun x y => by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul y).const_add x
    refine (((h2 (t u) _).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      (h2 u (-(Ξ * fingerBump b ρ u * deriv t u)))))).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)
    simp [parkedPlace, sub_eq_add_neg]
  rw [hA] at h0
  refine HasNullPush.of_sameSide (t := fun u => G u (deriv t u, 0, 1)) (v := fun u => G u (1, 0, 0))
    (w := fun u => G u (1 - 2 * fingerBump b ρ u, 0, -(Ξ * fingerBump b ρ u * deriv t u)))
    (hF.comp (f := fun p : ℝ × ℝ => (t p.1 + p.2, (0 : ℝ), p.1)) ?_) (hF.comp hB.contMDiff)
    (fun u s => ?_) (fun u s => parkedCurve_add hL.periodic hL.height_add hN 0 u s) (fun u => ?_)
    (fun u v huv => hinj u v ?_) (fun u => ?_) (fun u h1 => ?_) (fun u => ?_) (fun u => ?_)
    (fun u a ha x hx => ?_) h0
  · exact (((hL.contDiff_height.comp contDiff_fst).add contDiff_snd).prodMk
      (contDiff_const.prodMk contDiff_fst)).contMDiff
  · simp [legMap, hL.height_add, hL.periodic]
  · simp [parkedCurve, hB0]
  · simpa [legMap, hΦ.zero] using huv
  · exact (hGc (hAd u) (by simp) (1, 0)).trans (congrArg (G u) (by simp))
  · exact one_ne_zero (hG0 u _ _ h1).2
  · exact (hGc (hAd u) (by simp) (0, 1)).trans (congrArg (G u) (by simp))
  · exact (hGc (hB.differentiable (by simp) (u, 0)).hasFDerivAt (hB0 u) (0, 1)).trans
      (congrArg (G u) (hBd u))
  -- the two directions are on the same side
  have h1 : G u (1 - a + a * (1 - 2 * fingerBump b ρ u) - x * deriv t u, 0,
      -(a * (Ξ * fingerBump b ρ u * deriv t u)) - x) = 0 := by
    rw [← sub_eq_zero.2 hx, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_sub]
    simp
  obtain ⟨h2, h3⟩ := hG0 u _ _ h1
  obtain rfl : x = -(a * (Ξ * fingerBump b ρ u * deriv t u)) := le_antisymm (sub_nonneg.1 h3.ge)
      (sub_nonpos.1 h3.le)
  have h4 : fingerBump b ρ u ∈ Icc (0 : ℝ) 1 := bumpProfile_mem _
  have h5 : 1 + a * fingerBump b ρ u * (Ξ * deriv t u ^ 2 - 2) = 0 := by linarith
  rcases (mul_nonneg ha.1 h4.1).eq_or_lt with h6 | h6
  · simp [← h6] at h5
  have h7 : a * fingerBump b ρ u ≤ 1 := mul_le_one₀ ha.2 h4.1 h4.2
  have h8 : |u - b (nodeIndex b ρ u)| ≤ 5 * ρ (nodeIndex b ρ u) := by
    by_contra! h9
    have h10 : fingerBump b ρ u = 0 := bumpProfile_eq_zero
      ((by norm_num : (2 : ℝ) ≤ 5).trans (hN.le_abs_div h9.le))
    simp [h10] at h6
  obtain ⟨i, hi, h9⟩ := hN.mem _ u h8
  nlinarith [hΞ i hi u h9]

end FurtherProofs.ContactClass
