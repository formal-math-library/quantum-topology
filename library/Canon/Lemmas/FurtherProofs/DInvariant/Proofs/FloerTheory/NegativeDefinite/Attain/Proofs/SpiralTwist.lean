import Canon.Lemmas.FloerAnalysis.SURG.TriangleTopThird
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralBand
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.SpiralCurve

/-!
# Spirals of twisted coordinates

Suppose that in an annulus about the meridian, which may be wider than the cross but misses the
tunnels, the coordinates `(u, v)` of the torus are those of a band moved by a falling function
`T`, `u = - w r`, `s = 2 π (v + T u)`, and that one strand of the lower circles is a radius of
the band, away from the others.  Then the middle circle is the rising spiral of the band, and each
of its crossings with a radius, however many turns away from the meridian, gives a spiral
triangle with one turn of multiplicity for each turn between.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_twistSpiral`: the class, its
  multiplicities and the count. -/

open scoped Manifold ContDiff Topology Real

open Set Function Filter Metric HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily
  Manifold3 FloerAnalysis FloerAnalysis.Surgery FurtherProofs.DInvariant.FloerAnalysis.Surgery

open FloerAnalysis.Isotopy (IsBand IsPositiveAt cutTriangle bandDeriv)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : TriangleFrame S t}
  {G : ℝ × ℝ → S} {w : ℝ} {T : ℝ → ℝ}

/-- The coordinates of the torus of a point of the band. -/
theorem band_eq_torus (htw : ∀ r v : ℝ, |r| < 1 →
      F.torus (-(w * r), v) = G (2 * π * (v + T (-(w * r))), r)) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    G p = F.torus (-(w * p.2), p.1 / (2 * π) - T (-(w * p.2))) := by
  rw [htw _ _ hp, sub_add_cancel]
  exact congrArg G (Prod.ext (by field_simp) rfl)

/-- The band is positive. -/
theorem isPositiveAt_twist (hG : IsBand G) (hT : ContDiff ℝ ∞ T) (hw : 0 < w)
    (htw : ∀ r v : ℝ, |r| < 1 → F.torus (-(w * r), v) = G (2 * π * (v + T (-(w * r))), r)) :
    IsPositiveAt G 0 := by
  set A : ℝ × ℝ → ℝ × ℝ := fun p => (-(w * p.2), p.1 / (2 * π) - T (-(w * p.2))) with hA
  set D : ℝ × ℝ →L[ℝ] ℝ × ℝ := (-(w • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    ((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ -
      deriv T 0 • (-(w • ContinuousLinearMap.snd ℝ ℝ ℝ))) with hD
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ => -(w * p.2)) (-(w • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (0, 0) := (hasFDerivAt_snd.const_mul w).neg
  have hAd : HasFDerivAt A D (0, 0) := hsnd.prodMk
    (((hasFDerivAt_fst (p := ((0 : ℝ), (0 : ℝ)))).mul_const (2 * π)⁻¹).sub
      ((hT.differentiable (by simp) 0).hasDerivAt.comp_hasFDerivAt_of_eq _ hsnd (by simp)))
  have hev : G =ᶠ[𝓝 (0, 0)] F.torus ∘ A := by
    filter_upwards [(continuous_snd.abs.tendsto ((0 : ℝ), (0 : ℝ))).eventually
      (eventually_lt_nhds (show |((0 : ℝ), (0 : ℝ)).2| < 1 by simp))] with p hp
    exact band_eq_torus htw hp
  have hmem : A (0, 0) ∈ cross F.radius := by
    simpa [hA] using F.meridian_mem_cross (0 / (2 * π) - T 0)
  have hdt := (F.torus_isLocalDiffeomorphAt _ hmem).mdifferentiableAt (by simp)
  refine FloerAnalysis.Isotopy.isPositiveAt_of_pos (hG.contMDiff.mdifferentiableAt (by simp)) ?_
  have key : ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (0, 0) v : ℂ) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (A (0, 0)) (D v) := fun v => by
    rw [hev.mfderiv_eq]
    refine (mfderiv_comp_apply _ hdt hAd.differentiableAt.mdifferentiableAt v).trans ?_
    rw [hAd.hasMFDerivAt.mfderiv]
    rfl
  show 0 < signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (0, 0) ((1 : ℝ), (0 : ℝ)) : ℂ)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (0, 0) ((0 : ℝ), (1 : ℝ)) : ℂ)
  rw [key, key]
  refine lt_of_lt_of_eq ?_
    (Isotopy.signedArea_map (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (A (0, 0))) _ _).symm
  refine mul_pos ?_ (F.torus_pos _ hmem)
  show 0 < (D (1, 0)).1 * (D (0, 1)).2 - (D (1, 0)).2 * (D (0, 1)).1
  simp only [hD, ContinuousLinearMap.prod_apply, neg_apply, sub_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, mul_one,
    neg_zero, zero_mul, zero_sub, sub_zero]
  simp only [mul_neg, neg_neg]
  positivity

variable [RiemannSurface S] [Nonempty S] [CompactSpace S] {Q K : Set S}
  {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ}
  {hε : 0 < ε} {hε' : ε ≤ 1} (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)

/-- **The spiral triangle of a crossing of the middle circle with a radius.** -/
theorem exists_twistSpiral (h : F.IsSmall Q K circ lo hi ch q hε hε') (hε3 : 3 * ε < 1)
    (hεr : 2 * ε ≤ F.radius) (hK : Disjoint (F.thinSet (3 * ε) (2 * ε)) K)
    (hadm : (F.quadruple h hS hc).IsAdmissible)
    (hG : IsBand G) (hw : 0 < w) (hT : ContDiff ℝ ∞ T) (hanti : Antitone T)
    (hband : ∀ i (p x : ℝ × ℝ), |p.2| < 1 → |x.1| < w → F.band i p ≠ F.torus x)
    (hinj : ∀ x y : ℝ × ℝ, |x.1| < w → |y.1| < w ∨ y ∈ cross F.radius → F.torus x = F.torus y →
      (∃ m : ℤ, x.1 - y.1 = m) ∧ ∃ n : ℤ, x.2 - y.2 = n)
    (hw1 : w ≤ 1)
    (htw : ∀ r v : ℝ, |r| < 1 → F.torus (-(w * r), v) = G (2 * π * (v + T (-(w * r))), r))
    {L θ : ℝ} (hθ : spiralCurve hε hε' w T θ = L) (hθ0 : θ ≠ 0) (hθ1 : |θ| < 1)
    (hrest : IsClosed ((circleSet F.lower ∩ G '' cutTriangle (spiralCurve hε hε' w T) L θ) \
      G '' {p | |p.2| ≤ |θ| ∧ ∃ k : ℤ, p.1 = L + k * (2 * π)}))
    (hbase : ∀ u v : ℝ, u ∈ uIcc 0 (-(w * θ)) → F.torus (u, v) ≠ F.base)
    {x : (F.quadruple h hS hc).Generator 0 1} {v : (F.quadruple h hS hc).Generator 0 2}
    {τ : Equiv.Perm (Fin (t + 1))} {P V : Fin (t + 1) → S}
    (hx : x.1 = SymmetricProductSpace.mk P) (hv : v.1 = SymmetricProductSpace.mk V)
    (hrun : ∀ r ∈ uIcc 0 θ, ∃ (u : Circle) (a : ℝ), a ≠ 0 ∧
      F.lower (τ.symm (Fin.last t)) u = G (L, r) ∧
      velocity (F.lower (τ.symm (Fin.last t))) u = a * bandDeriv G (L, r) (0, 1))
    (hxL : G (L, 0) = P (τ.symm (Fin.last t))) (hvL : G (L, θ) = V (τ.symm (Fin.last t)))
    (hloc : ∀ k (i : Fin t), τ k = i.castSucc →
      F.HasLocalTriangle F.meridianSystem (F.middleSystem hε hε') ε k i.castSucc (P k)
        (F.band i (0, 0)) (V k)) :
    ∃ ψ : (F.quadruple h hS hc).TriClass x (h.topFirst hS hc) v,
      IsTriangleIndex (range ∘ (F.quadruple h hS hc).curve 0)
        (range ∘ (F.quadruple h hS hc).curve 1) (range ∘ (F.quadruple h hS hc).curve 2) ψ 0 ∧
      IsTriangleMultiplicity (show (F.quadruple h hS hc).Surface from F.base) ψ 0 ∧
      (∀ p, p ∉ G '' cutTriangle (spiralCurve hε hε' w T) L θ →
        (∀ i : Fin t, p ∉ F.band i '' {p | |p.2| ≤ 3 * ε}) →
        IsTriangleMultiplicity (show (F.quadruple h hS hc).Surface from p) ψ 0) ∧
      (∀ i : Fin t, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y : ℝ, |y| < 1 → ∀ s : ℝ, s = π - δ ∨ s = π + δ →
        IsTriangleMultiplicity (show (F.quadruple h hS hc).Surface from F.band i (s, y)) ψ 0) ∧
      (∀ p : ℝ × ℝ, |p.2| < 1 → G p ∉ circleSet F.lower → G p ∉ circleSet F.meridianSystem →
        G p ∉ circleSet (F.middleSystem hε hε') →
        IsTriangleMultiplicity (show (F.quadruple h hS hc).Surface from G p) ψ
          ({k : ℤ | (p.1 + k * (2 * π), p.2) ∈ cutTriangle (spiralCurve hε hε' w T) L θ}.ncard :
            ℤ)) ∧
      (∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (F.quadruple h hS hc).Surface
          (F.quadruple h hS hc).d)) (Ψ : Fin (t + 1) → ℂ → S) (Φ : ℂ → ℝ × ℝ),
        u ∈ triangleModuli 𝓘(ℝ, Fin (F.quadruple h hS hc).d → ℂ)
          (fun _ => StandardDisk.smulI 0) ψ ∧
        (∀ z, u z = SymmetricProductSpace.mk fun k => Ψ k z) ∧
        Ψ (τ.symm (Fin.last t)) = G ∘ Φ ∧
        (∀ k, τ k ≠ Fin.last t → Ψ k '' closedBall 0 1 ⊆ F.piece (τ k)) ∧
        ContinuousOn Φ (closedBall 0 1) ∧
        BijOn Φ (closedBall 0 1) (cutTriangle (spiralCurve hε hε' w T) L θ) ∧
        HasCutSides (spiralCurve hε hε' w T) L θ Φ ∧ IsSpiralFactors F hε hε' τ Ψ) ∧
      ∀ Δ : MultiAnalyticData (F.quadruple h hS hc),
        Surgery.HasOddCountAt Δ 0 1 2 x.1 (h.topFirst hS hc).1 v.1
          {p | (∀ m, p ∉ circleSet ((F.quadruple h hS hc).curve m)) ∧
            IsTriangleMultiplicity p ψ 0} := by
  have hmono := strictMono_spiralCurve hε hε' hT hanti hw
  have hθ' : ∀ r, spiralCurve hε hε' w T r = L ↔ r = θ := fun r =>
    ⟨fun e => hmono.injective (e.trans hθ.symm), fun e => e ▸ hθ⟩
  have hu : ∀ {r : ℝ}, |r| < 1 → |-(w * r)| < w := fun {r} hr => by
    rw [abs_neg, abs_mul, abs_of_pos hw]
    exact mul_lt_of_lt_one_right hw hr
  -- the band misses the tunnels
  have hoff : ∀ p : ℝ × ℝ, |p.2| < 1 → ∀ i, G p ∉ F.band i '' {p | |p.2| < 1} := by
    rintro p hp i ⟨z, hz, e⟩
    exact hband i z _ hz (hu hp) (e.trans (band_eq_torus htw hp))
  have hheight : ∀ p ∈ cutTriangle (spiralCurve hε hε' w T) L θ, |p.2| < 1 := fun p hp =>
    (show |p.2| ≤ |θ| by simpa using abs_sub_left_of_mem_uIcc hp.1).trans_lt hθ1
  -- membership in a system is membership in its last circle
  have hlast : ∀ {a : Fin 4} {p : ℝ × ℝ}, a ≠ 0 → |p.2| < 1 →
      G p ∈ circleSet (F.families hε hε' a) → G p ∈ range (F.families hε hε' a (Fin.last t)) := by
    intro a p ha hp hm
    obtain ⟨c, hc'⟩ := mem_iUnion.1 hm
    have hpc := TriangleFrame.range_families_subset_piece h.lt_half h.le_radius ha c hc'
    induction c using Fin.lastCases with
    | last => exact hc'
    | cast i =>
      rw [TriangleFrame.piece, Fin.snoc_castSucc] at hpc
      exact absurd hpc (hoff p hp i)
  obtain ⟨ψ, h1, h2, h3, hphase, h4, hrep, h5⟩ := exists_bandSpiral hS hc h hε3 hεr hK hadm hG
    (fun s => (hG.isPositiveAt_iff s 0).2 (isPositiveAt_twist hG hT hw htw))
    (b := -(2 * π * w)) (a := 2 * π * T 0) (contDiff_spiralCurve hε hε' hT) hmono.monotone hθ'
    (deriv_spiralCurve_pos hε hε' hT hanti hw θ) hθ0 hθ1
    (fun p hp => hoff p (hheight p hp))
    (fun p hp e => hbase _ _ (by
      have h1 := hp.1
      rcases le_total 0 θ with hs | hs
      · rw [uIcc_of_le hs] at h1
        rw [uIcc_of_ge (by nlinarith)]
        exact ⟨by nlinarith [h1.2], by nlinarith [h1.1]⟩
      · rw [uIcc_of_ge hs] at h1
        rw [uIcc_of_le (by nlinarith)]
        exact ⟨by nlinarith [h1.2], by nlinarith [h1.1]⟩)
      ((band_eq_torus htw (hheight p hp)).symm.trans e))
    hrest
    (fun s => by
      show Fin.snoc (α := fun _ => Circle → S) (fun i => graphCircle (F.band i) 0)
        (graphCircle F.meridianChart 0) (Fin.last t) (Circle.exp (s - 2 * π * T 0)) = G (s, 0)
      rw [Fin.snoc_last, graphCircle, Manifold.circleDescent_exp
        (γ := fun u => F.meridianChart (u, (0 : ℝ → ℝ) u)) F.periodic_meridianChart, band_eq_torus
          htw (p := (s, 0)) (by simp)]
      simp [TriangleFrame.meridianChart, sub_div, Real.pi_ne_zero])
    (fun p hp hm => by
      have hm' : G p ∈ range (F.meridianSystem (Fin.last t)) :=
        hlast (a := 1) (by decide) (hp.trans_lt hθ1) hm
      simp only [TriangleFrame.meridianSystem, Fin.snoc_last, TriangleFrame.range_meridian] at hm'
      obtain ⟨v', hv'⟩ := hm'
      rw [band_eq_torus htw (hp.trans_lt hθ1)] at hv'
      obtain ⟨⟨m, hm⟩, -⟩ := hinj _ _ (hu (hp.trans_lt hθ1))
        (Or.inr (F.meridian_mem_cross v')) hv'.symm
      simp only [sub_zero] at hm
      have hlt : |((m : ℤ) : ℝ)| < 1 := by
        rw [← hm]
        linarith [hu (hp.trans_lt hθ1)]
      have h0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
      rw [h0, Int.cast_zero] at hm
      exact (mul_eq_zero.1 (neg_eq_zero.1 hm)).resolve_left hw.ne')
    (neg_ne_zero.2 (by positivity))
    (fun r hr => by
      simp only [TriangleFrame.middleSystem, Fin.snoc_last, graphCircle]
      rw [Manifold.circleDescent_exp (F.periodic_longitudeChart
        (h := middleHeight hε hε') (exists_middleHeight_add_one hε hε')),
        TriangleFrame.longitudeChart,
        show -(2 * π * w) * r / (2 * π) = -(w * r) by field_simp]
      exact htw r _ hr)
    (fun p hp hm => by
      have hm' : G p ∈ range (F.middleSystem hε hε' (Fin.last t)) :=
        hlast (a := 2) (by decide) (hp.trans_lt hθ1) hm
      simp only [TriangleFrame.middleSystem, Fin.snoc_last] at hm'
      rw [F.range_longitude_graph (exists_middleHeight_add_one hε hε')] at hm'
      obtain ⟨u', hu'⟩ := hm'
      rw [band_eq_torus htw (hp.trans_lt hθ1)] at hu'
      obtain ⟨⟨m, hm⟩, n, hn⟩ := hinj _ _ (hu (hp.trans_lt hθ1))
        (Or.inr (diagonalHeight_mem_cross _ _ hε hε' (by norm_num) (by norm_num) h.le_radius u'))
        hu'.symm
      simp only at hm hn
      rw [show u' = -(w * p.2) + ((-m : ℤ) : ℝ) by push_cast; linarith,
        diagonalHeight_add_intCast] at hn
      refine ⟨n + m, ?_⟩
      simp only [spiralCurve, middleHeight]
      push_cast at hn ⊢
      field_simp at hn ⊢
      linarith)
    hx hv
    hrun
    hxL
    (by
      rw [band_eq_torus htw (p := (spiralCurve hε hε' w T 0, 0)) (by simp),
        spiralCurve_zero hε hε' w T]
      simp [Real.pi_ne_zero])
    hvL hloc
  exact ⟨ψ, h1, h2, h3, hphase, fun p hp => h4 p hp (hoff p hp), hrep, h5⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
