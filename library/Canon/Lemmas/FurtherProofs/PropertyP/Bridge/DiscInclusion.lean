/-
The cut cylinder over a fibration is contained in the product of the fibre and a disc with holes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CutSqueeze
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckPlaces

/-!
# The cut cylinder in the product with a disc

A map of a closed three-manifold to the circle without critical points is a fibration.  So the cut
cylinder is contained in the product of the fibre and the unit disc with three holes.

## Main results

* `FurtherProofs.PropertyP.IsStack.exists_cutDiscMap`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {a b E : N → ℂ}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S] {J : S × ℝ → N} {ρ : ℝ}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]}

/-- **The cut cylinder over a fibration** is contained in the product of the fibre and a disc with
three holes. -/
theorem IsStack.exists_cutDiscMap (H : IsStack a b [(0, E)])
    (hE : ∀ y, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E y ≠ 0) (hJ : IsCollar E J ρ) (hρ : ρ ≤ Real.pi)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (hv : IsNormalField f E v)
    (hb : ∃ (o : Manifold.Orientation (𝓡 2) S) (u : S → ℂ) (m : ℤ), ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ u ∧
      (∀ s, ‖u s‖ = 1) ∧ Odd m ∧ circlePairing o u (fun s => b (J (s, 0))) = m) {δ : ℝ}
    (hδ : δ ∈ Ioo 0 1) :
    ∃ m : (H.cutCylinder hf δ).piece → (hJ.neck hf H.left H.right hb).disc ![-1 / 4, 0, 1 / 4],
      (∀ x, (hJ.neck hf H.left H.right hb).discPlane _ (m x) = cutDisc δ (H.cutPlane hf δ x)) ∧
      (∀ z ∈ H.cutDomain hf δ, z.re ∈ Ioo (-(3 * δ)) (2 * Real.pi - δ) → ∀ y,
        (hJ.neck hf H.left H.right hb).discPlane _ y = cutDisc δ z →
          ∃ x, m x = y ∧ H.cutPlane hf δ x = z) ∧ Piece.IsPart m ∧
      Piece.CarriesField m (fun x => v (CyclicCover.proj ((H.cutCylinder hf δ).base x).2))
        fun x => normalField (hJ.neck hf H.left H.right hb).normal
          ((hJ.neck hf H.left H.right hb).discBase _ x).2 := by
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_four
  obtain ⟨c, d, Q, f', hc, hd, hQ, hQ1, hQ0, hf', hseg, hv', hab, r, hr, hp⟩ :=
    hJ.exists_isProductCollar H.isCircleMap H.left H.right hf hv
  obtain ⟨φ, hφ⟩ := CyclicCover.exists_dilation (E := H.isCircleMap.toCircle)
    H.isCircleMap.contMDiff hE
  have hrπ : r ≤ Real.pi := hr.2.trans hρ
  have hJr := hJ.mono hr.1 hr.2
  obtain ⟨ε, hε, hεr⟩ : ∃ ε ∈ Ioo (0 : ℝ) (1 / 2), 2 * Real.pi * ε < r :=
    ⟨r / 8, ⟨by linarith [hr.1], by linarith⟩, by nlinarith [hr.1]⟩
  let D : Opens ℂ := ⟨{w | w.re ∈ Ioo (-ε) ε ∧ w.im ∈ Ioo (-(3 * δ * ε)) ((2 * Real.pi - δ) * ε)},
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)⟩
  have hDr : ∀ w ∈ D, |w.im| < r := fun w hw => by
    obtain ⟨-, h1, h2⟩ := hw
    rw [abs_lt]
    constructor <;> nlinarith [hε.1, hδ.1, hδ.2]
  -- the map of the plane
  have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.1.ne'
  let ζ : ℂ → ℂ := fun w => -(Complex.I * (w / ε))
  have hζ : ∀ w ∈ D, -(3 * δ) < (ζ w).re := fun w hw => by
    have h1 : (ζ w).re = w.im / ε := by simp [ζ]
    rw [h1, lt_div_iff₀ hε.1, neg_mul]
    exact hw.2.1
  have hζd : ∀ w, HasDerivAt ζ (-(Complex.I * (1 / ε))) w := fun w =>
    (((hasDerivAt_id w).div_const (ε : ℂ)).const_mul Complex.I).neg
  have hζs : ContDiff ℝ ∞ ζ := (contDiff_const.mul (contDiff_id.div_const _)).neg
  have hden : ContDiff ℝ ∞ fun w => cutDenominator δ (ζ w) :=
    contDiff_const.add (contDiff_const.mul hζs)
  have hden0 : ∀ w ∈ D, cutDenominator δ (ζ w) ≠ 0 := fun w hw =>
    cutDenominator_ne_zero hδ (hζ w hw)
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_eq_mul_self
    (Real.pi * δ * (Real.pi - δ) * -(Complex.I * (1 / ε)) : ℂ)
  have hκ0 : κ ≠ 0 := fun h0 => by
    have h1 : (Real.pi - δ : ℂ) ≠ 0 := by
      exact_mod_cast (show (Real.pi - δ : ℝ) ≠ 0 by linarith [hδ.2])
    simp [h0, h1, hε0, hδ.1.ne', Real.pi_ne_zero] at hκ
  let γ : ℂ → ℂ := fun w => cutDisc δ (ζ w)
  have hγ : ∀ w ∈ D, ContDiffAt ℝ ∞ γ w ∧
      HasDerivAt γ (κ / cutDenominator δ (ζ w) * (κ / cutDenominator δ (ζ w))) w ∧
      ContDiffAt ℝ ∞ (fun w => κ / cutDenominator δ (ζ w)) w ∧ κ / cutDenominator δ (ζ w) ≠ 0 ∧
      ‖γ w‖ < 1 := fun w hw => by
    have h1 := (hden.contDiffAt (x := w)).inv (hden0 w hw)
    refine ⟨?_, ?_, ?_, div_ne_zero hκ0 (hden0 w hw), norm_cutDisc_lt hδ (hζ w hw)⟩
    · simp only [γ, cutDisc, div_eq_mul_inv _ (cutDenominator _ _)]
      exact (contDiffAt_const.mul hζs.contDiffAt).mul h1
    · refine ((hasDerivAt_cutDisc (hden0 w hw)).comp w (hζd w)).congr_deriv ?_
      rw [div_mul_div_comm, ← hκ, ← sq, div_mul_eq_mul_div]
    · simp only [div_eq_mul_inv]
      exact contDiffAt_const.mul h1
  have hγi : InjOn γ D := fun w hw w' hw' h => by
    have h1 : ζ w = ζ w' := (cutDiscInverse_cutDisc hδ (hden0 w hw)).symm.trans
      ((congrArg (cutDiscInverse δ) h).trans (cutDiscInverse_cutDisc hδ (hden0 w' hw')))
    exact (div_left_inj' hε0).1 (mul_left_cancel₀ Complex.I_ne_zero (neg_injective h1))
  let h : ℂ → ℂ := fun w => ∏ i, (γ w - (![-1 / 4, 0, 1 / 4] i : ℝ))
  have hh : ContDiffOn ℝ ∞ h D := fun w hw => (contDiffAt_prod fun i _ =>
    (hγ w hw).1.sub contDiffAt_const).contDiffWithinAt
  have hD : ∀ w ∈ D, |w.im| < Real.pi := fun w hw => (hDr w hw).trans_le hrπ
  have hζε : ∀ z : ℂ, ζ (ε * z) = -(Complex.I * z) := fun z => by
    simp only [ζ, mul_div_cancel_left₀ _ hε0]
  have hhε : ∀ z : ℂ, h (ε * z) =
      ∏ i, (cutDisc δ (-(Complex.I * z)) - (![-1 / 4, 0, 1 / 4] i : ℝ)) := fun z => by
    simp only [h, γ, hζε]
  have hDε : ∀ z : ℂ, z.re ∈ Ioo (-1) 1 → z.im ∈ Ioo (-(3 * δ)) (2 * Real.pi - δ) →
      (ε * z : ℂ) ∈ D := fun z h1 h2 => by
    refine ⟨?_, ?_⟩
    · rw [Complex.re_ofReal_mul]
      constructor <;> nlinarith [h1.1, h1.2, hε.1]
    · rw [Complex.im_ofReal_mul]
      constructor <;> nlinarith [h2.1, h2.2, hε.1]
  -- the maps
  obtain ⟨k, hk, hkp, hkv⟩ := hp.exists_discMap (K := hJ.neck hf H.left H.right hb) hf'
    ((hc.pow 2).mul H.left) ((hd.pow 2).mul H.right) H.isCircleMap hD hh hv'.contMDiff hJr hrπ
    (fun s => (hab s).1) (fun s => (hab s).2) hDr hγ hγi fun w => rfl
  have hroot : ∀ {a c : N → ℂ}, IsCircleMap c → IsSquareTimes univ a fun x => c x ^ 2 * a x :=
    fun {a c} hc => ⟨c, hc.contMDiff.continuous.continuousOn, fun x _ => ⟨hc.ne_zero x, rfl⟩⟩
  obtain ⟨l, hl, hlp, hlv⟩ := H.exists_squeeze hφ hf hf' (carriesFrame_cylinderFrame hf hf' hseg)
    (q := fun p => star (Q p) * v p.2 * Q p) (fun p => contMDiffAt_mul (contMDiffAt_mul
      (conjugation.contDiff.comp_contMDiffAt (hQ p)) ((hv.contMDiff.comp contMDiff_snd) p)) (hQ p))
    (fun p => conjugate_mul_self (hQ1 p) (hv.mul_self p.2)) ((hc.pow 2).mul H.left)
    ((hd.pow 2).mul H.right) (hroot hc) (hroot hd) hδ hε hD hh hDε hhε
  have hm : ∀ x, (hJ.neck hf H.left H.right hb).discPlane _ (k (l x)) =
      cutDisc δ (H.cutPlane hf δ x) := fun x => by
    rw [SurfaceNeck.discPlane, (hk (l x)).1, (hl x).2]
    simp only [γ, hζε]
    rw [conj_cutDisc, IsStack.cutPlane]
    congr 1
    simp only [map_neg, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal]
    linear_combination -CyclicCover.height ((H.cutCylinder hf δ).base x).2 * Complex.I_sq
  refine ⟨k ∘ l, hm, fun z hz h1 y hy => ?_, hkp.comp hlp, ?_⟩
  · have hu : ε * z.re ∈ Ioo (-r) r := by
      constructor <;> nlinarith [h1.1, h1.2, hε.1, hδ.1, hδ.2]
    let K := hJ.neck hf H.left H.right hb
    obtain ⟨s, hs⟩ : ∃ s : S, s = (K.discBase _ y).2 := ⟨_, rfl⟩
    let p : H.Cut := φ (ε⁻¹, .mk (J (s, ε * z.re)) (ε * z.re) (hJr.apply_eq s _ hu))
    have hp : p.height = z.re := (hφ.height_apply _ _).trans (inv_mul_cancel_left₀ hε.1.ne' z.re)
    obtain ⟨x, hx⟩ : (z.im, p) ∈ range (H.cutCylinder hf δ).base := by
      rw [HoledCylinder.range_base]
      exact hz p hp
    have h2 : H.cutPlane hf δ x = z := by
      apply Complex.ext
      · rw [IsStack.cutPlane_re, hx]
        exact hp
      · rw [IsStack.cutPlane_im, hx]
    have h3 : K.discPlane _ (k (l x)) = K.discPlane _ y := by rw [hm, h2, hy]
    have h4 : ((angleCylinder hf' ((hc.pow 2).mul H.left) ((hd.pow 2).mul H.right) H.isCircleMap hD
        hh).base (l x)).2 = J (s, ε * z.re) := by
      rw [(hl x).1, hx]
      exact congrArg CyclicCover.proj (hφ.apply_inv_apply hε.1.ne' _)
    have h5 := (hk (l x)).2
    rw [h4, hJr.arg_apply hrπ s hu] at h5
    have h6 := congrArg Prod.fst (hJr.injOn ⟨trivial, hu⟩ ⟨trivial, hu⟩ h5)
    obtain ⟨g, rfl⟩ := IsLabelling.base_eq_iff.1 (Prod.ext ((starRingEnd ℂ).injective h3)
      (h6.trans hs))
    exact ⟨g • x, (hkp.comp hlp).map_smul g x,
      ((H.isPlaneMap_cutPlane hf).apply_smul g trivial).trans h2⟩
  · simpa only [hQ0, star_one, one_mul, mul_one] using hkv.comp hlv hkp hlp

end FurtherProofs.PropertyP
