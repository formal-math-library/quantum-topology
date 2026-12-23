/-
Normal charts from half planes about the shadow of an arc.
-/
import Canon.Lemmas.FloerAnalysis.MOV.NormalChart
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlaneThickening
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Kirby.BandFrame

/-!
# Thickening a half plane to a normal chart

A rectangle of a side, standing on a segment of the surface and equal to the collar near it, has
a thickening which near the surface is the collar over the parametrisation.  Squeezing space into
a small box about the rectangle gives a normal chart of the image of the profile.

## Main results

* `FloerAnalysis.MOV.exists_normalChart_of_halfPlane`.
-/

noncomputable section

open Set Filter Function Metric Topology Canon
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV

open _root_.FloerAnalysis.MOV

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The coordinates of space read in the plane of the rectangle and across it. -/
private def boxMap (f h g : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ :=
  (Complex.equivRealProdCLM.symm (f (q 0), -g (q 2)), h (q 1))

/-- Space is carried diffeomorphically by increasing coordinate changes. -/
private theorem isLocalDiffeomorph_boxMap {f h g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g) (hf' : ∀ x, 0 < deriv f x)
    (hh' : ∀ x, 0 < deriv h x) (hg' : ∀ x, 0 < deriv g x) :
    IsLocalDiffeomorph (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ (boxMap f h g) := fun q => by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    contDiff_piLp_apply 2
  have hs : ContDiff ℝ ∞ (boxMap f h g) :=
    (Complex.equivRealProdCLM.symm.contDiff.comp
      ((hf.comp (hp 0)).prodMk ((hg.comp (hp 2)).neg))).prodMk (hh.comp (hp 1))
  refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hs.contMDiff.contMDiffOn
    (mem_univ q) ?_
  rw [mfderiv_eq_fderiv]
  have hd : ∀ {φ : ℝ → ℝ} (_ : ContDiff ℝ ∞ φ) (i : Fin 3),
      HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => φ (p i))
        (deriv φ (q i) • EuclideanSpace.proj (𝕜 := ℝ) i) q := fun {φ} hφ i =>
    ((hφ.differentiable (by simp) (q i)).hasDerivAt).comp_hasFDerivAt q
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hD : HasFDerivAt (boxMap f h g) _ q :=
    ((Complex.equivRealProdCLM.symm.hasFDerivAt).comp q
      ((hd hf 0).prodMk (hd hg 2).neg)).prodMk (hd hh 1)
  rw [hD.fderiv]
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ :=
    ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
      ((deriv f (q 0) • EuclideanSpace.proj (𝕜 := ℝ) 0).prod
        (-(deriv g (q 2) • EuclideanSpace.proj (𝕜 := ℝ) 2)))).prod
      (deriv h (q 1) • EuclideanSpace.proj (𝕜 := ℝ) 1)
  show Bijective D
  have hi : Injective D := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 : deriv h (q 1) * v 1 = 0 := by simpa [D] using congrArg Prod.snd hv
    have h0 := congrArg (fun p : ℂ × ℝ => p.1.re) hv
    have h2 := congrArg (fun p : ℂ × ℝ => p.1.im) hv
    simp [D, (hf' (q 0)).ne', (hg' (q 2)).ne'] at h0 h2
    ext i
    fin_cases i
    · simpa using h0
    · simpa [(hh' (q 1)).ne'] using h1
    · simpa using h2
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) (by simp)).1 hi⟩

/-- The collar over a parametrisation of the surface, as a thickening of the plane of heights. -/
private theorem isLocalDiffeomorphAt_collar {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {u : S × ℝ → M}
    (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u) {σ : EuclideanSpace ℝ (Fin 2) → S}
    (hσ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ) (q : ℂ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞
      (fun p : ℂ × ℝ => u (σ !₂[p.1.re, p.2], -p.1.im)) q := by
  let Λ : (ℂ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p => (!₂[p.1.re, p.2], -p.1.im)
        map_add' := fun a b => by
          refine Prod.ext (PiLp.ext fun i => ?_) ?_
          · fin_cases i <;> simp
          · simp; ring
        map_smul' := fun c a => by
          refine Prod.ext (PiLp.ext fun i => ?_) ?_
          · fin_cases i <;> simp
          · simp }
  have hi : Injective Λ := fun a b hab => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
    simp [Λ] at e0 e1 h2
    exact Prod.ext (Complex.ext e0 h2) e1
  have hb : Bijective Λ := ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := Λ.toLinearMap) (by simp)).1 hi⟩
  have hΛ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ Λ q :=
    isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ Λ.contDiff.contMDiff.contMDiffOn
      (mem_univ q) (by rw [mfderiv_eq_fderiv, Λ.fderiv]; exact hb)
  have hid : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ (id : ℝ → ℝ) (Λ q).2 :=
    (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph _
  have hG := ((hσ (Λ q).1).prodMap hid).comp (𝓡 3) M (hu _)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hG
  exact hΛ.comp (𝓡 3) M hG

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **Normal charts from half planes.**  An embedded rectangle of the side which stands on the
shadow, is the collar near it and is otherwise inside gives a normal chart of the image of the
profile, within any given neighbourhood of the rectangle. -/
theorem exists_normalChart_of_halfPlane {A : Set M} {u : S × ℝ → M}
    (hu : Bridge.IsSideBicollar A u) {σ : EuclideanSpace ℝ (Fin 2) → S}
    (hσ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ) {η : ℝ} (hη : 0 < η) {a : Set M}
    {P : ℝ × ℝ → M} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hWR : Icc (-1 : ℝ) 1 ×ˢ Icc (-5 : ℝ) 0 ⊆ W)
    (hP : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ P W)
    (hPd : ∀ p ∈ W, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) P p)) (hPi : InjOn P W)
    (hbox : ∀ p ∈ W, -η < p.2 → P p = u (σ !₂[p.1, 0], p.2))
    (hlow : ∀ p ∈ W, p.2 ≤ -η → P p ∈ interior A)
    (ha : (fun q : EuclideanSpace ℝ (Fin 3) => P (q 0, q 2)) '' arcProfile = a)
    {U : Set M} (hU : IsOpen U) (hPU : P '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-5 : ℝ) 0) ⊆ U) :
    ∃ η' ψ, IsNormalChart u A σ η' a ψ ∧ range ψ ⊆ U := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- the piece in complex coordinates
  let j : ℂ →L[ℝ] ℝ × ℝ := Complex.reCLM.prod (-Complex.imCLM)
  have hj : ∀ z : ℂ, j z = (z.re, -z.im) := fun z => rfl
  have hji : Injective j := fun z w h => by
    simp only [hj, Prod.mk.injEq, neg_inj] at h
    exact Complex.ext h.1 h.2
  set V : Set ℂ := j ⁻¹' W
  set Pc : ℂ → M := P ∘ j
  have hV : IsOpen V := hW.preimage j.continuous
  have hPc : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ Pc V :=
    hP.comp j.contDiff.contMDiff.contMDiffOn fun z hz => hz
  have hPcd : ∀ z ∈ V, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Pc z) := fun z hz => by
    rw [mfderiv_comp z ((hP.contMDiffAt (hW.mem_nhds hz)).mdifferentiableAt hn)
      j.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, j.fderiv]
    exact (hPd _ hz).comp hji
  set R : Set ℂ := Icc (-1 : ℝ) 1 ×ℂ Icc (0 : ℝ) 5
  have hjR : ∀ z ∈ R, j z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-5 : ℝ) 0 := fun z hz =>
    ⟨hz.1, by show -5 ≤ -z.im; linarith [hz.2.2], by show -z.im ≤ 0; linarith [hz.2.1]⟩
  have hRV : R ⊆ V := fun z hz => hWR (hjR z hz)
  have hRi : InjOn Pc R := fun z hz w hw h => hji (hPi (hRV hz) (hRV hw) h)
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  -- the collar
  set C : ℂ × ℝ → M := fun p => u (σ !₂[p.1.re, p.2], -p.1.im)
  have hC : IsThickening Pc C {q | q.1 ∈ V ∧ q.1.im < η} := by
    refine ⟨(hV.inter (isOpen_lt Complex.continuous_im continuous_const)).preimage continuous_fst,
      fun q _ => isLocalDiffeomorphAt_collar hu.isLocalDiffeomorph hσ q, fun z hz => ?_⟩
    have h : P (z.re, -z.im) = u (σ !₂[z.re, 0], -z.im) :=
      hbox (z.re, -z.im) hz.1 (neg_lt_neg hz.2)
    exact h.symm
  obtain ⟨B, WB, hB, hBR⟩ := isThickenedOn_box hV hPc hPcd hRV hRi
  obtain ⟨Ψ, WΨ, hΨ, hΨR, hΨC⟩ := hC.exists_blend hB hRc
    (((convex_Icc (-1 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Icc (0 : ℝ) 5).linear_preimage Complex.imLm)) hRi Complex.imCLM
    (show η / 4 < η / 2 by linarith)
    (fun z hz hz' => ⟨hRV hz, lt_of_le_of_lt (show z.im ≤ η / 2 from hz') (by linarith)⟩)
    fun z hz _ => hBR z hz
  obtain ⟨W', hW'W, hW', hRW', hΨi⟩ := hΨ.exists_isOpen_injOn hRc hΨR hRi
  have hΨc : ContinuousOn Ψ W' := fun q hq =>
    (hΨ.isLocalDiffeomorphAt q (hW'W hq)).contMDiffAt.continuousAt.continuousWithinAt
  set Z : Set (ℂ × ℝ) := interior {q | Ψ q = C q}
  set Ω : Set (ℂ × ℝ) := (W' ∩ Ψ ⁻¹' U ∩ Z) ∪ (W' ∩ Ψ ⁻¹' (U ∩ interior A) ∩ {q | 0 < q.1.im})
  have hΩ : IsOpen Ω := ((hΨc.isOpen_inter_preimage hW' hU).inter isOpen_interior).union
    ((hΨc.isOpen_inter_preimage hW' (hU.inter isOpen_interior)).inter
      (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)))
  have hRZ : ∀ z ∈ R, z.im ≤ η / 4 → (z, (0 : ℝ)) ∈ Z := fun z hz hz' =>
    mem_interior_iff_mem_nhds.2 (hΨC z hz hz')
  have hRΩ : ∀ z ∈ R, (z, (0 : ℝ)) ∈ Ω := fun z hz => by
    have hU' : Ψ (z, 0) ∈ U := by
      rw [hΨ.eq z (hΨR z hz)]
      exact hPU ⟨_, hjR z hz, rfl⟩
    rcases le_or_gt z.im (η / 4) with h | h
    · exact .inl ⟨⟨hRW' z hz, hU'⟩, hRZ z hz h⟩
    refine .inr ⟨⟨hRW' z hz, hU', ?_⟩, (lt_trans (by linarith) h : 0 < z.im)⟩
    rw [hΨ.eq z (hΨR z hz)]
    show P (j z) ∈ interior A
    by_cases hh : (j z).2 ≤ -η
    · exact hlow _ (hRV hz) hh
    · rw [hbox _ (hRV hz) (not_le.1 hh)]
      refine interior_maximal ?_
        (hu.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod (isOpen_Iio (a := (0 : ℝ)))))
        ⟨(σ !₂[(j z).1, 0], (j z).2),
          ⟨trivial, show (j z).2 < (0 : ℝ) by rw [hj]; linarith⟩, rfl⟩
      rintro _ ⟨⟨p, t⟩, ⟨-, ht : t < 0⟩, rfl⟩
      exact (hu.mem_iff p t).2 ht.le
  -- a small box about the rectangle
  obtain ⟨δ, hδ, hδΩ⟩ :=
    (hRc.prod (isCompact_singleton (x := (0 : ℝ)))).exists_cthickening_subset_open hΩ
      (fun q (hq : q ∈ R ×ˢ ({0} : Set ℝ)) => by
      obtain ⟨z, s⟩ := q
      obtain ⟨hq, rfl : s = 0⟩ := hq
      exact hRΩ z hq)
  set R₀ : Set ℂ := Icc (-1 : ℝ) 1 ×ℂ {0}
  obtain ⟨δ', hδ', hδZ⟩ := ((isCompact_Icc.reProdIm (isCompact_singleton (x := (0 : ℝ)))).prod
    (isCompact_singleton (x := (0 : ℝ)))).exists_cthickening_subset_open (isOpen_interior :
      IsOpen Z) (fun q (hq : q ∈ R₀ ×ˢ ({0} : Set ℝ)) => by
      obtain ⟨z, s⟩ := q
      obtain ⟨⟨hr, hi⟩, rfl : s = 0⟩ := hq
      have hi' : z.im = 0 := hi
      exact hRZ z ⟨hr, show z.im ∈ Icc (0 : ℝ) 5 by rw [hi']; norm_num⟩ (by rw [hi']; linarith))
  set e := min δ δ' / 2
  have he : 0 < e := half_pos (lt_min hδ hδ')
  have hed : 2 * e ≤ δ ∧ 2 * e ≤ δ' :=
    ⟨by simp only [e]; linarith [min_le_left δ δ'], by simp only [e]; linarith [min_le_right δ δ']⟩
  have hnear : ∀ (c : ℝ), 0 ≤ c → ∀ z : ℂ, ∀ s : ℝ, |z.re| ≤ 1 + e → z.im ∈ Icc (-e) (c + e) →
      |s| ≤ e → ∃ z₀ ∈ Icc (-1 : ℝ) 1 ×ℂ Icc 0 c, dist (z, s) (z₀, (0 : ℝ)) ≤ 2 * e := by
    intro c hc z s hre him hs
    obtain ⟨hr1, hr2⟩ := abs_le.1 hre
    refine ⟨⟨max (-1) (min z.re 1), max 0 (min z.im c)⟩,
      ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩,
        le_max_left _ _, max_le hc (min_le_right _ _)⟩, ?_⟩
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, sub_zero]
    refine ⟨?_, hs.trans (by linarith)⟩
    rw [Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : |z.re - max (-1) (min z.re 1)| ≤ e := by
      rcases max_cases (-1 : ℝ) (min z.re 1) with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;>
        rcases min_cases z.re (1 : ℝ) with ⟨e2, h2⟩ | ⟨e2, h2⟩ <;>
        rw [e1, abs_le] <;> constructor <;> linarith
    have h2 : |z.im - max 0 (min z.im c)| ≤ e := by
      rcases max_cases (0 : ℝ) (min z.im c) with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;>
        rcases min_cases z.im c with ⟨e2, h2⟩ | ⟨e2, h2⟩ <;>
        rw [e1, abs_le] <;> constructor <;> linarith [him.1, him.2]
    simp only [Complex.sub_re, Complex.sub_im]
    linarith
  have hboxΩ : ∀ p : ℂ × ℝ, |p.1.re| ≤ 1 + e → p.1.im ∈ Icc (-e) (5 + e) → |p.2| ≤ e →
      p ∈ Ω := fun ⟨z, s⟩ h1 h2 h3 =>
    let ⟨z₀, hz₀, hd⟩ := hnear 5 (by norm_num) z s h1 h2 h3
    hδΩ (mem_cthickening_of_dist_le _ (z₀, 0) _ _ ⟨hz₀, rfl⟩ (hd.trans hed.1))
  have hboxZ : ∀ p : ℂ × ℝ, |p.1.re| ≤ 1 + e → |p.1.im| ≤ e → |p.2| ≤ e → p ∈ Z :=
    fun ⟨z, s⟩ h1 h2 h3 =>
      let ⟨z₀, hz₀, hd⟩ := hnear 0 le_rfl z s h1 (by rw [zero_add]; exact abs_le.1 h2) h3
      hδZ (mem_cthickening_of_dist_le _ (z₀, 0) _ _
        ⟨⟨hz₀.1, le_antisymm hz₀.2.2 hz₀.2.1⟩, rfl⟩ (hd.trans hed.2))
  -- the squeeze
  obtain ⟨f, hf, hf', hfid, hfb, -⟩ :=
    Kirby.exists_clampMap (show 0 ≤ 1 + e / 2 by linarith) (half_pos he)
  obtain ⟨h, hh, hh', hhid, hhb, -⟩ :=
    Kirby.exists_clampMap (show 0 ≤ e / 2 by linarith) (half_pos he)
  obtain ⟨g₀, hg₀, hg₀', hg₀id, hg₀b, -⟩ :=
    Kirby.exists_clampMap (show 0 ≤ 5 / 2 + e / 2 by linarith) (half_pos he)
  set g : ℝ → ℝ := fun z => g₀ (z + 5 / 2) - 5 / 2 with hgd
  have hg : ContDiff ℝ ∞ g := (hg₀.comp (contDiff_id.add contDiff_const)).sub contDiff_const
  have hg' : ∀ z, 0 < deriv g z := fun z => by
    rw [hgd, deriv_sub_const_fun, deriv_comp_add_const]
    exact hg₀' _
  have hgid : ∀ z, -5 - e / 2 ≤ z → z ≤ e / 2 → g z = z := fun z h1 h2 => by
    rw [hgd]
    simp only [hg₀id (z + 5 / 2) (abs_le.2 ⟨by linarith, by linarith⟩), add_sub_cancel_right]
  have hgb : ∀ z, g z ∈ Icc (-5 - e) e := fun z => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hg₀b (z + 5 / 2))
    constructor <;> simp only [hgd] <;> linarith
  have hgm : StrictMono g := strictMono_of_deriv_pos hg'
  have hgle : ∀ z, g z ≤ 0 ↔ z ≤ 0 := fun z => by
    conv_lhs => rw [← hgid 0 (by linarith) (by linarith), hgm.le_iff_le]
  set G : EuclideanSpace ℝ (Fin 3) → ℂ × ℝ := boxMap f h g with hGd
  have hGre : ∀ q, (G q).1.re = f (q 0) := fun q => by simp [G, boxMap]
  have hGim : ∀ q, (G q).1.im = -g (q 2) := fun q => by simp [G, boxMap]
  have hG2 : ∀ q, (G q).2 = h (q 1) := fun q => rfl
  have hGΩ : ∀ q, G q ∈ Ω := fun q => hboxΩ (G q)
    (by rw [hGre]; linarith [hfb (q 0)])
    (by rw [hGim]; obtain ⟨h1, h2⟩ := hgb (q 2); constructor <;> linarith)
    (by rw [hG2]; linarith [hhb (q 1)])
  have hΩW : ∀ q ∈ Ω, q ∈ W' := fun q hq => hq.elim (fun h => h.1.1) fun h => h.1.1
  set ψ : EuclideanSpace ℝ (Fin 3) → M := Ψ ∘ G
  have hψd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ := fun q =>
    (isLocalDiffeomorph_boxMap hf hh hg hf' hh' hg' q).comp _ _
      (hΨ.isLocalDiffeomorphAt _ (hW'W (hΩW _ (hGΩ q))))
  have hψi : Injective ψ := fun q q' hqq => by
    have e' := hΨi (hΩW _ (hGΩ q)) (hΩW _ (hGΩ q')) hqq
    have e0 := congrArg (fun p : ℂ × ℝ => p.1.re) e'
    have e2 := congrArg (fun p : ℂ × ℝ => p.1.im) e'
    have e1 := congrArg Prod.snd e'
    simp only [hGre, hGim, hG2, neg_inj] at e0 e1 e2
    ext i
    fin_cases i
    exacts [(strictMono_of_deriv_pos hf').injective e0, (strictMono_of_deriv_pos hh').injective e1,
      hgm.injective e2]
  refine ⟨e / 2, ψ, ⟨half_pos he, hψd.contMDiff, hψd.isOpen_range, ?_, fun q => ?_,
    fun q h0 h1 h2 => ?_, ?_⟩, ?_⟩
  · refine ⟨invFunOn ψ univ, fun q => hψi (invFunOn_eq ⟨q, trivial, rfl⟩), ?_⟩
    rintro _ ⟨q, rfl⟩
    exact (map_nhds_and_contMDiffAt_invFunOn isOpen_univ hψd.contMDiff.contMDiffOn hψi.injOn
      (mem_univ q) ((hψd q).mfderivToContinuousLinearEquiv hn).bijective).2
  · rcases hGΩ q with hq | hq
    · have hCq : Ψ (G q) = C (G q) := (interior_subset hq.2 : G q ∈ {p | Ψ p = C p})
      show Ψ (G q) ∈ A ↔ _
      rw [hCq, hu.mem_iff, hGim, neg_neg, hgle]
    · have him : 0 < (G q).1.im := hq.2
      rw [hGim, neg_pos] at him
      exact iff_of_true (interior_subset hq.1.2.2) ((hgle _).1 him.le)
  · have e0 : f (q 0) = q 0 := hfid _ h0.le
    have e1 : h (q 1) = q 1 := hhid _ h1.le
    obtain ⟨h2l, h2r⟩ := abs_lt.1 h2
    have e2 : g (q 2) = q 2 := hgid _ (by linarith) h2r.le
    have hZ : G q ∈ Z := hboxZ (G q) (by rw [hGre, e0]; linarith)
      (by rw [hGim, e2, abs_neg]; linarith) (by rw [hG2, e1]; linarith)
    show Ψ (G q) = _
    rw [show Ψ (G q) = C (G q) from (interior_subset hZ : G q ∈ {p | Ψ p = C p})]
    simp only [C, hGre, hGim, hG2, e0, e1, e2, neg_neg, horizontal]
  · refine Eq.trans (image_congr fun q hq => ?_) ha
    obtain ⟨hx, hy, hz, hz'⟩ := bounds_of_mem_arcProfile hq
    have hGq : G q = (⟨q 0, -q 2⟩, 0) := Prod.ext
      (Complex.ext (by rw [hGre, hfid _ (by linarith)])
        (by rw [hGim, hgid _ (by linarith) (by linarith)]))
      (by rw [hG2, hy, hhid _ (by rw [abs_zero]; linarith)])
    have hqR : (⟨q 0, -q 2⟩ : ℂ) ∈ R :=
      ⟨abs_le.1 hx, show (0 : ℝ) ≤ -q 2 by linarith, show -q 2 ≤ 5 by linarith⟩
    show Ψ (G q) = P (q 0, q 2)
    rw [hGq, hΨ.eq _ (hΨR _ hqR)]
    simp [Pc, hj]
  · rintro _ ⟨q, rfl⟩
    rcases hGΩ q with hq | hq
    exacts [hq.1.2, hq.1.2.1]

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV

end
