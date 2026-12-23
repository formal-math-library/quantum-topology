/-
Lemmas only: the genus bound for the surface a map to the plane cuts out at a knot.
-/
import Canon.Bridge.Proofs.Knot.Genus
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.Proofs.Exterior
import Canon.Other.Proofs.Lemmas.Knot.Genus.LevelSurface

/-!
# The genus bound for a map to the plane

For a smooth map of space to the plane that is minus one far away, vanishes regularly exactly on
a knot and is regular on the positive real half-axis, the fibre over a small positive number `r`
is a parallel of the knot and the preimage of the real numbers from `r` on is a surface bounded
by it. If this surface is connected its Euler characteristic is at most `1 - 2g` for the genus
`g` of the knot.

## Main results

* `FloerLinks.Detection.exists_eulerChar_le_of_planeMap`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FloerLinks.Detection

open GrigsbyNi

/-- The curves of a tube of a knot at the real points of the disc are knots isotopic to it. -/
theorem exists_parallel_isotopicB {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (T : Knot.Tube L) (u : ℝ) :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB L ∧ K.carrier = range fun t => T 0 (t, (u : ℂ)) := by
  let G : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 := fun v =>
    { isManifold := L.isManifold
      t2Space := L.t2Space
      toFun := fun i t => T i (t, (v : ℂ))
      contMDiff' := fun i =>
        Knot.Tube.contMDiff_comp_curve (T.contMDiff i) contDiff_id contDiff_const
      periodic' := fun i t => T.periodic i t _
      mfderiv_ne_zero' := fun i t =>
        Knot.Tube.mfderiv_comp_ne_zero (T.contMDiff i) (hasDerivAt_id t)
          (hasDerivAt_const t (v : ℂ)) (Or.inl one_ne_zero) (T.mfderiv_injective _ _)
      injective' := fun i j s t h => ⟨(T.injective h).1, (T.injective h).2.2⟩ }
  have hG : Knot.Link.IsSmoothFamily G := fun i =>
    (T.contMDiff i).comp ((Knot.Link.contMDiff_prod_iff_contDiff.2 contDiff_snd).prodMk
      (Knot.Link.contMDiff_prod_iff_contDiff.2 (Complex.ofRealCLM.contDiff.comp contDiff_fst)))
  have h0 : G 0 = L := Knot.Link.ext fun i t => by
    show T i (t, ((0 : ℝ) : ℂ)) = L i t
    rw [Complex.ofReal_zero, T.core]
  refine ⟨G u, h0 ▸ Knot.Link.isotopic_of_isSmoothFamily hG u 0, ?_⟩
  show (⋃ i : Fin 1, range fun t => T i (t, (u : ℂ))) = _
  exact iSup_unique _

/-- **The genus bound for a map to the plane**: for a small `r` the fibre over `r` is connected,
and if the preimage of the real numbers from `r` on is connected, its Euler characteristic is at
most `1 - 2g` for the genus `g` of the knot the map cuts out. -/
theorem exists_eulerChar_le_of_planeMap (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    {Z : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hZ : ContDiff ℝ ∞ Z) (hout : ∃ K, IsCompact K ∧ ∀ x ∉ K, Z x = -1)
    (hzero : ∀ x, Z x = 0 ↔ ∃ i, x ∈ range (L i))
    (hreg : ∀ x, Z x = 0 → Surjective (fderiv ℝ Z x))
    (hpos : ∀ x, (Z x).im = 0 → 0 < (Z x).re → fderiv ℝ (fun y => (Z y).im) x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 32 ∧ IsConnected {x | Z x = (r : ℂ)} ∧
      ∀ χ, IsConnected {x | (Z x).im = 0 ∧ r ≤ (Z x).re} →
        Canon.HasEulerChar ↥{x | (Z x).im = 0 ∧ r ≤ (Z x).re} χ →
          χ ≤ 1 - 2 * (Knot.genus L.toSphere : ℤ) := by
  obtain ⟨r, hr, hr', T, hZT, hcover⟩ := exists_tube_planeMap L hZ hout hzero hreg
  refine ⟨r, hr, hr', ?_⟩
  -- the fibre over `r` is the curve of the tube at the point one of the disc
  have hone : discShrink 1 = 1 := by simp [discShrink]
  have hfib : ∀ x, Z x = (r : ℂ) ↔ ∃ t, T 0 (t, 1) = x := fun x => by
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨i, t, w, rfl⟩ := hcover x
        (by rw [hx, Complex.norm_real, Real.norm_of_nonneg hr.le])
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [hZT, Complex.real_smul, mul_eq_left₀ (by exact_mod_cast hr.ne')] at hx
      obtain rfl : w = 1 := (discSpread_discShrink w).symm.trans
        ((congrArg discSpread (hx.trans hone.symm)).trans (discSpread_discShrink 1))
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      simp [hZT, hone]
  have hconn : IsConnected {x | Z x = (r : ℂ)} := by
    rw [show {x | Z x = (r : ℂ)} = range fun t => T 0 (t, 1) from Set.ext hfib]
    exact isConnected_range
      ((T.contMDiff 0).continuous.comp (continuous_id.prodMk continuous_const))
  refine ⟨hconn, fun χ hX hχ => ?_⟩
  -- the parallel as a knot of period one, of the genus of the knot
  obtain ⟨K, hKiso, hK⟩ := exists_parallel_isotopicB T 1
  have hK' : K.toPeriodOneKnot.1.HasSeifertGenus (Knot.genus L.toSphere) :=
    (Knot.Link.hasSeifertGenus_toPeriodOne_iff K).2 (by
      rw [Knot.genus_toSphere, Knot.genus_eq_of_isotopic hKiso])
  -- the map on the sphere
  classical
  set Φ : Canon.SphereThree → ℂ := fun y =>
    if y = Knot.spherePole then -1 else Z (Knot.stereoProj y)
  have hpole : ∀ x, Knot.stereoInv x ≠ Knot.spherePole := fun x e =>
    (Knot.range_stereoInv_eq_compl_pole.subset ⟨x, rfl⟩) e
  have hout' : ∀ y, y ≠ Knot.spherePole → ∃ x, Knot.stereoInv x = y := fun y hy =>
    ⟨_, Knot.stereoInv_stereoProj_of_ne_spherePole hy⟩
  have hΦs : ∀ x, Φ (Knot.stereoInv x) = Z x := fun x => by
    simp only [Φ, if_neg (hpole x), Knot.stereoProj_stereoInv]
  have hΦp : Φ Knot.spherePole = -1 := if_pos rfl
  have hΦ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ := fun y => by
    obtain ⟨C, hC, hCZ⟩ := hout
    rcases eq_or_ne y Knot.spherePole with rfl | hy
    · refine (contMDiffAt_const (c := (-1 : ℂ))).congr_of_eventuallyEq ?_
      have hmem : Knot.spherePole ∉ Knot.stereoInv '' C := fun ⟨x, _, hx⟩ => hpole x hx
      filter_upwards [(hC.image Knot.continuous_stereoInv).isClosed.isOpen_compl.mem_nhds hmem]
        with z hz
      by_cases hzp : z = Knot.spherePole
      · exact hzp ▸ hΦp
      · obtain ⟨x, rfl⟩ := hout' z hzp
        exact (hΦs x).trans (hCZ x fun h => hz ⟨x, h, rfl⟩)
    · refine ((hZ.contMDiff.contMDiffAt).comp y (Knot.contMDiffOn_stereoProj_coe.contMDiffAt
        (isOpen_compl_singleton.mem_nhds hy))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
      exact if_neg hz
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (Φ y).re - r :=
    (Complex.reCLM.contDiff.contMDiff.comp hΦ).sub contMDiff_const
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (Φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hΦ
  -- a point of the sphere where the first function is not negative is a point of space
  have hspace : ∀ y, 0 ≤ (Φ y).re - r → ∃ x, Knot.stereoInv x = y := fun y hy =>
    hout' y fun e => by
      rw [e, hΦp, Complex.neg_re, Complex.one_re] at hy
      linarith
  have hinv : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) Knot.stereoInv x := fun x =>
    Knot.contMDiff_stereoInv.mdifferentiableAt (by simp)
  have hregS : ∀ y, 0 ≤ (Φ y).re - r → (Φ y).im = 0 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (Φ z).im) y ≠ 0 := fun y h1 h2 h0 => by
    obtain ⟨x, rfl⟩ := hspace y h1
    rw [hΦs] at h1 h2
    refine hpos x h2 (by linarith) ?_
    have h3 := mfderiv_comp x (hg.mdifferentiableAt (x := Knot.stereoInv x) (by simp)) (hinv x)
    rw [mfderiv_eq_fderiv, show (fun z => (Φ z).im) ∘ Knot.stereoInv = fun v => (Z v).im from
      funext fun v => congrArg Complex.im (hΦs v), h0, ContinuousLinearMap.zero_comp] at h3
    exact h3
  have htr : ∀ y, (Φ y).re - r = 0 → (Φ y).im = 0 → Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => ((Φ z).re - r, (Φ z).im)) y) := by
    intro y h1 h2
    obtain ⟨x, rfl⟩ := hspace y h1.ge
    rw [hΦs] at h1 h2
    obtain ⟨t, rfl⟩ := (hfib x).1
      (Complex.ext (by simpa using sub_eq_zero.1 h1) (by simpa using h2))
    -- the map is regular along the disc of the tube
    have hs : Surjective (fderiv ℝ Z (T 0 (t, 1))) := fun z => by
      have hT : DifferentiableAt ℝ (fun w : ℂ => T 0 (t, w)) 1 :=
        ((T.contMDiff_self 0).contDiff.differentiable (by simp) (t, 1)).comp 1
          ((differentiableAt_const t).prodMk differentiableAt_id)
      have e := fderiv_comp (1 : ℂ) (hZ.differentiable (by simp) _) hT
      rw [show Z ∘ (fun w : ℂ => T 0 (t, w)) = fun w => r • discShrink w from
          funext (hZT 0 t),
        ((contDiff_discShrink.differentiable (by simp) 1).hasFDerivAt.fun_const_smul r).fderiv]
        at e
      obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ discShrink (1 : ℂ)).toLinearMap)).1 (injective_fderiv_discShrink 1)
        (r⁻¹ • z)
      refine ⟨fderiv ℝ (fun w : ℂ => T 0 (t, w)) 1 v,
        (DFunLike.congr_fun e v).symm.trans ?_⟩
      show r • fderiv ℝ discShrink 1 v = z
      rw [show fderiv ℝ discShrink 1 v = r⁻¹ • z from hv, smul_inv_smul₀ hr.ne']
    intro q
    obtain ⟨v, hv⟩ := hs ⟨q.1, q.2⟩
    have h3 := mfderiv_comp (T 0 (t, 1))
      ((hh.prodMk_space hg).mdifferentiableAt (x := Knot.stereoInv (T 0 (t, 1))) (by simp))
      (hinv _)
    have hd := (hZ.differentiable (by simp) (T 0 (t, 1))).hasFDerivAt
    rw [mfderiv_eq_fderiv,
      show (fun z => ((Φ z).re - r, (Φ z).im)) ∘ Knot.stereoInv =
        fun w => ((⇑Complex.reCLM ∘ Z) w - r, (⇑Complex.imCLM ∘ Z) w) from
        funext fun w => by simp [hΦs],
      (((Complex.reCLM.hasFDerivAt.comp _ hd).sub_const r).prodMk
        (Complex.imCLM.hasFDerivAt.comp _ hd)).fderiv] at h3
    refine ⟨mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (T 0 (t, 1)) v,
      (DFunLike.congr_fun h3 v).symm.trans ?_⟩
    exact Prod.ext (congrArg Complex.re hv) (congrArg Complex.im hv)
  have hJ : K.toPeriodOneKnot.1.sphereImage = {y | (Φ y).re - r = 0 ∧ (Φ y).im = 0} := by
    have hc : K.toSphere.carrier = Knot.stereoInv '' K.carrier :=
      Knot.Link.carrier_map _ _ _ _ _
    rw [show K.toPeriodOneKnot.1 = K.toPeriodOne from rfl, Knot.Link.sphereImage_toPeriodOne, hc,
      hK, Complex.ofReal_one]
    ext y
    refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      simp [hΦs, (hfib _).2 ⟨t, rfl⟩]
    · obtain ⟨x, rfl⟩ := hspace y h1.ge
      rw [hΦs] at h1 h2
      exact ⟨x, (hfib x).1 (Complex.ext (by simpa using sub_eq_zero.1 h1) (by simpa using h2)),
        rfl⟩
  have hneg : (Φ Knot.spherePole).re - r < 0 := by
    rw [hΦp, Complex.neg_re, Complex.one_re]
    linarith
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  rw [mem_ofPred_eq] at hx₀
  obtain ⟨χ', hχ', hle⟩ := Canon.Knot.hasEulerChar_le_of_level hK' hh hg hregS htr hJ hneg
    (x := Knot.stereoInv x₀) (hJ.ge (by simp [hΦs, hx₀]))
  -- the surface in the sphere is connected, so it is the component at the parallel
  have hS : {y | 0 ≤ (Φ y).re - r ∧ (Φ y).im = 0} =
      Knot.stereoInv '' {x | (Z x).im = 0 ∧ r ≤ (Z x).re} := by
    ext y
    refine ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := hspace y h1
      rw [hΦs] at h1 h2
      exact ⟨x, ⟨h2, sub_nonneg.1 h1⟩, rfl⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      simp [hΦs, h1, h2]
  rw [hS, IsPreconnected.connectedComponentIn
    (hX.isPreconnected.image _ Knot.continuous_stereoInv.continuousOn)
    ⟨x₀, by simp [hx₀], rfl⟩] at hχ'
  exact (hχ.of_homeomorph (Knot.isOpenEmbedding_stereoInv.isEmbedding.homeomorphImage _)).unique
    hχ' ▸ hle

end FloerLinks.Detection

end
