/-
Lemmas only: waves of bands and their regions under diffeomorphisms.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.RegionImage
import Canon.Lemmas.FloerAnalysis.HAT.Differential
import Canon.Lemmas.FloerAnalysis.SURG.CircleLabel
import Canon.Lemmas.FloerAnalysis.SURG.FarTransport
import Canon.Lemmas.FloerAnalysis.SURG.PositiveJacobian
import Canon.Lemmas.HeegaardFloer.PathCoefficients
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.SURG.FrameTransport
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerApplications.Signs.Finger.FingerRegions
import Canon.Lemmas.Topology.Bruschlinsky

/-!
# Waves of bands under diffeomorphisms

An orientation preserving diffeomorphism carries bands to bands, their waves and tops to waves and
tops, and the triangular regions at the tops to such regions.

## Main results

* `FurtherTheory.FloerNaturality.isBandFamily_diffeomorph_comp`: the bands.
* `FurtherTheory.FloerNaturality.topPoint_diffeomorph_comp`: the tops.
* `FurtherTheory.FloerNaturality.hasWaveRegion_diffeomorph_comp`: the regions.
-/

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Isotopy
open FarFloer.Signs (HasWaveRegion')
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] {d : ℕ} (h : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')

/-- The waves of the carried bands are the carried waves. -/
theorem bandCurve_diffeomorph_comp (G : Fin d → ℝ × ℝ → S) (v : ℝ × ℝ) (i : Fin d) :
    bandCurve (fun i => h ∘ G i) v i = h ∘ bandCurve G v i :=
  rfl

/-- The bands carried along are bands off the image. -/
theorem isBandFamily_diffeomorph_comp {K : Set S} {G : Fin d → ℝ × ℝ → S} (hG : IsBandFamily K G) :
    IsBandFamily (h '' K) fun i => h ∘ G i where
  isBand i := Surgery.isBand_diffeomorph_comp' h (hG.isBand i)
  eq_of_apply_eq i j p q hp hq e := hG.eq_of_apply_eq i j p q hp hq (h.injective e)
  notMem i p hp := fun ⟨_, hx, e⟩ => hG.notMem i p hp (h.injective e ▸ hx)

variable [RiemannSurface S] [RiemannSurface S'] (hh : IsOrientationPreservingOn h univ)

include hh in
/-- Carried bands keep their orientation. -/
theorem isPositiveAt_diffeomorph_comp {G : ℝ × ℝ → S} (hG : IsBand G) (s : ℝ) :
    IsPositiveAt (h ∘ G) s ↔ IsPositiveAt G s := by
  have key : ∀ {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
      {B : ℝ × ℝ → T}, IsBand B → (IsPositiveAt B s ↔
        0 < signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) B (s, 0) (1, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) B (s, 0) (0, 1))) := by
    intro T _ _ _ B hB
    have hd := ((hB.contMDiff (s, 0)).mdifferentiableAt (by simp)).mfderiv
    simp only [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe, range_id,
      fderivWithin_univ, chartAt_self_eq, mfld_simps] at hd
    rw [hd]
    rfl
  rw [key hG, key (Surgery.isBand_diffeomorph_comp' h hG),
    mfderiv_comp (s, 0) (h.mdifferentiable (by simp) _) (hG.contMDiff.mdifferentiableAt (by simp))]
  set A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (G (s, 0))
  set B : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (s, 0)
  have hpos : 0 < A.det := hh _ (mem_univ _)
  show 0 < signedArea (A (B (1, 0))) (A (B (0, 1))) ↔ 0 < signedArea (B (1, 0)) (B (0, 1))
  have e : ∀ u v : ℂ, signedArea u v = ((starRingEnd ℂ) u * v).im := fun u v => by
    simp [signedArea, Complex.mul_im]
    exact rfl
  rw [e, e, MOV.im_conj_mul_apply, mul_pos_iff_of_pos_left hpos]

section Tops

variable {G : Fin d → ℝ × ℝ → S} (hG : ∀ i, IsBand (G i)) (v v' : ℝ × ℝ) (i : Fin d)

include hh hG in
/-- The angles of the tops are kept. -/
theorem topAngle_diffeomorph_comp : topAngle (fun i => h ∘ G i) v v' i = topAngle G v v' i := by
  have e := isPositiveAt_diffeomorph_comp h hh (hG i) 0
  by_cases hp : IsPositiveAt (G i) 0
  · simp only [topAngle, if_pos hp, if_pos (e.2 hp)]
  · simp only [topAngle, if_neg hp, if_neg fun h' => hp (e.1 h')]

include hh hG in
/-- The tops are carried to the tops. -/
theorem topPoint_diffeomorph_comp : topPoint (fun i => h ∘ G i) v v' i = h (topPoint G v v' i) := by
  simp only [topPoint, topAngle_diffeomorph_comp h hh hG, comp_apply]

end Tops

omit [RiemannSurface S] in
/-- A compact part of a band off one radius lies in a compact rectangle. -/
theorem exists_rectangle {G : ℝ × ℝ → S} (hG : IsBand G) {K : Set S} (hK : IsCompact K) {θ ε : ℝ}
    (hε : 0 < ε) (hsub : K ⊆ G '' {q | |q.2| < 1 ∧ ε - 1 < Real.cos (q.1 - θ)}) :
    ∃ r ∈ Ioo (0 : ℝ) 1, K ⊆ G '' (Ioo (θ - r * π) (θ + r * π) ×ˢ Ioo (-r) r) := by
  have hπ := Real.pi_pos
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have hcover : K ⊆ ⋃ r : Ioo (0 : ℝ) 1,
      G '' (Ioo (θ - r * π) (θ + r * π) ×ˢ Ioo (-(r : ℝ)) r) := fun x hx => by
    obtain ⟨q, ⟨hq, hcos⟩, rfl⟩ := hsub hx
    obtain ⟨m, hm⟩ : ∃ m : ℤ, |q.1 + m * (2 * π) - θ| < π := by
      refine ⟨-toIocDiv Real.two_pi_pos (-π) (q.1 - θ), ?_⟩
      set m := toIocDiv Real.two_pi_pos (-π) (q.1 - θ)
      have h1 := sub_toIocDiv_zsmul_mem_Ioc Real.two_pi_pos (-π) (q.1 - θ)
      rw [zsmul_eq_mul] at h1
      push_cast
      refine abs_lt.2 ⟨by linarith [h1.1], lt_of_le_of_ne (by linarith [h1.2]) fun h2 => ?_⟩
      have h3 : Real.cos (q.1 - θ) = -1 := by
        rw [← Real.cos_pi, ← h2, show q.1 + -m * (2 * π) - θ = q.1 - θ - m * (2 * π) by ring,
          Real.cos_sub_int_mul_two_pi]
      linarith
    obtain ⟨r, hr, hr1⟩ := exists_between (max_lt ((div_lt_one hπ).2 hm) hq)
    obtain ⟨h1, h2⟩ := max_lt_iff.1 hr
    refine mem_iUnion.2 ⟨⟨r, (abs_nonneg _).trans_lt h2, hr1⟩, (q.1 + m * (2 * π), q.2),
      ⟨?_, abs_lt.1 h2⟩, hG.periodic_int m q.1 q.2⟩
    rw [div_lt_iff₀ hπ, abs_lt] at h1
    constructor <;> linarith [h1.1, h1.2]
  obtain ⟨r, hr⟩ := hK.elim_directed_cover _
    (fun r : Ioo (0 : ℝ) 1 => hG.isOpen_image (isOpen_Ioo.prod isOpen_Ioo) fun q hq =>
      (abs_lt.2 hq.2).trans r.2.2) hcover
    (Monotone.directed_le fun r r' (hrr : (r : ℝ) ≤ r') => image_mono (prod_mono
      (Ioo_subset_Ioo (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hrr hπ.le))
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hrr hπ.le)))
          (Ioo_subset_Ioo (neg_le_neg hrr) hrr)))
  exact ⟨r, r.2, hr⟩

variable [PreconnectedSpace S'] {G : Fin d → ℝ × ℝ → S} (hG : ∀ i, IsBand (G i))
  {a : Fin d → Circle → S} (ha : ∀ k, Continuous (a k)) {ε : ℝ} (hε : 0 < ε) {v v' : ℝ × ℝ}
  {k i : Fin d} (hv : Continuous (bandCurve G v i)) (hv' : Continuous (bandCurve G v' i)) {x y : S}

include hh hG ha hε hv hv' in
/-- **The regions at the tops are carried along.** -/
theorem hasWaveRegion_diffeomorph_comp (H : HasWaveRegion' G a ε v v' k i x y) :
    HasWaveRegion' (fun i => h ∘ G i) (fun k => h ∘ a k) ε v v' k i (h x) (h y) := by
  obtain ⟨K, E, Φ, Ψ, φ, hR, hK, rfl, rfl, htop⟩ := H
  have hπ := Real.pi_pos
  have hKc : IsCompact K := hR.region.image_eq ▸
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hR.region.inv_continuousOn
  obtain ⟨r, ⟨hr, hr1⟩, hKr⟩ := exists_rectangle (hG i) hKc hε hK
  set θ := topAngle G v v' i
  obtain ⟨φ', hφ', hsrc⟩ := exists_chart_of_injOn (G := h ∘ G i)
    (K := Icc (θ - r * π) (θ + r * π) ×ˢ Icc (-r) r) (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc _ _).prod (convex_Icc _ _))
    ⟨(θ, 0), by
      rw [interior_prod_eq, interior_Icc, interior_Icc]
      exact ⟨⟨sub_lt_self _ (mul_pos hr hπ), lt_add_of_pos_right _ (mul_pos hr hπ)⟩, neg_lt_zero.2
          hr, hr⟩⟩
    (h.continuous.comp (hG i).contMDiff.continuous).continuousOn
    (h.injective.comp_injOn ((hG i).injOn (fun p hp => (abs_le.2 hp.2).trans_lt hr1)
      fun p hp q hq => abs_lt.2 ⟨by nlinarith [hp.1.1, hq.1.2], by nlinarith [hp.1.2, hq.1.1]⟩))
  rw [interior_prod_eq, interior_Icc, interior_Icc] at hsrc
  obtain ⟨Φ', Ψ', hR', e0, e1, e2⟩ := exists_isTranslateRegion_image hR (ha k) hv hv' h hh hφ' (by
    rw [image_comp] at hsrc
    exact (image_mono hKr).trans hsrc)
  refine ⟨h '' K, h '' E, Φ', Ψ', φ', ?_, ?_, e0, e1, ?_⟩
  · rwa [show Manifold3.circleSet (fun k => h ∘ a k) = h '' Manifold3.circleSet a from
      HS.circleSet_diffeomorph_comp h a]
  · rw [topAngle_diffeomorph_comp h hh hG, image_comp]
    exact image_mono hK
  · rw [topPoint_diffeomorph_comp h hh hG, e2, htop]

end FurtherTheory.FloerNaturality

end
