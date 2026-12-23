/-
Half tubes over tubes in the boundary of a 4-manifold.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Attachment
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.BodyFace
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.CompactCollar
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Tubes
import Canon.Lemmas.FieldTheoryResults.RTDefect.LineSqueeze

/-!
# Half tubes

Disjoint tubes in the boundary of a 4-manifold extend to disjoint half tubes, along which 2-handles
can be attached.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_halfTubes`: the half tubes.
* `FurtherNotions.RelativeHandlebody.Region.exists_halfTubes`: half tubes in the 4-manifold of the
  1-handles.
-/

open Set Function Metric TopologicalSpace Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The half tube is the product of the half-line and a tube. -/
def splitHalfTube : (Circle × EuclideanHalfSpace 3) ≃ₘ^∞⟮(𝓡 1).prod (𝓡∂ 3),
    (𝓡∂ 1).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))⟯ (EuclideanHalfSpace 1 × (Circle × ℂ)) where
  toFun p := (halfLineMk (p.2.1 0), (p.1, ⟨p.2.1 1, p.2.1 2⟩))
  invFun q := (q.2.1, ⟨!₂[halfLineCoord q.1, q.2.2.re, q.2.2.im], halfLineCoord_nonneg q.1⟩)
  left_inv p := Prod.ext rfl (Subtype.ext (by
    ext i
    fin_cases i
    · exact halfLineCoord_mk_of_nonneg p.2.2
    · rfl
    · rfl))
  right_inv q := Prod.ext (halfLineMk_coord q.1) rfl
  contMDiff_toFun := by
    have h (i : Fin 3) : ContMDiff ((𝓡 1).prod (𝓡∂ 3)) 𝓘(ℝ) ∞
        fun p : Circle × EuclideanHalfSpace 3 => p.2.1 i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp
        (contMDiff_val_halfSpace.comp contMDiff_snd)
    refine (contMDiff_iff_halfLineCoord_comp.2 ((h 0).congr fun p =>
      halfLineCoord_mk_of_nonneg p.2.2)).prodMk (contMDiff_fst.prodMk ?_)
    exact Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp ((h 1).prodMk_space (h 2))
  contMDiff_invFun := by
    refine (contMDiff_fst.comp contMDiff_snd).prodMk (isSmoothDomain_halfSpace.contMDiff_of_comp ?_)
    have h1 : ContMDiff ((𝓡∂ 1).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ) ∞
        fun q : EuclideanHalfSpace 1 × (Circle × ℂ) => q.2.2 := contMDiff_snd.comp contMDiff_snd
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℂ => !₂[q.1, q.2.re, q.2.im] := contDiff_piLp' 2 fun i => by
      fin_cases i
      · exact contDiff_fst
      · exact Complex.reCLM.contDiff.comp contDiff_snd
      · exact Complex.imCLM.contDiff.comp contDiff_snd
    exact h2.contMDiff.comp ((contMDiff_halfLineCoord.comp contMDiff_fst).prodMk_space h1)

/-- The plane is squeezed into a bounded part, and the unit disc stays fixed. -/
theorem exists_planeSqueeze : ∃ ρ : ℂ → ℂ, IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ρ ∧
    Injective ρ ∧ (∀ z, ‖ρ z‖ ≤ 4) ∧ ∀ z, ‖z‖ ≤ 1 → ρ z = z := by
  obtain ⟨f, hf, hfd, hfm, hfe⟩ := FieldTheoryResults.RTDefect.exists_squeeze (l := -1) (r := 1)
    (by norm_num) one_half_pos
  let σ : ℝ → ℝ := fun y => 2 * f y - 1
  have hσ (y) : HasDerivAt σ (2 * deriv f y) y :=
    ((hf.differentiable (by simp) y).hasDerivAt.const_mul 2).sub_const 1
  have hσi : Injective σ := fun x y h => (strictMono_of_deriv_pos hfd).injective (by
    simp only [σ] at h
    linarith)
  have hσ2 (y) : |σ y| ≤ 2 := abs_le.2 ⟨by simp only [σ]; linarith [(hfm y).1], by
    simp only [σ]
    linarith [(hfm y).2]⟩
  have hσ1 (y : ℝ) (hy : |y| ≤ 1) : σ y = y := by
    simp only [σ]
    rw [hfe y (abs_le.1 hy)]
    ring
  let ρ : ℂ → ℂ := fun z => Complex.equivRealProdCLM.symm (σ z.re, σ z.im)
  have hρ (z) : HasFDerivAt ρ _ z := Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
    (((hσ z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt).prodMk
      ((hσ z.im).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt))
  have hρs : ContDiff ℝ ∞ ρ := Complex.equivRealProdCLM.symm.contDiff.comp
    ((((contDiff_const.mul hf).sub contDiff_const).comp Complex.reCLM.contDiff).prodMk
      (((contDiff_const.mul hf).sub contDiff_const).comp Complex.imCLM.contDiff))
  refine ⟨ρ, fun z => isLocalDiffeomorphAt_of_injective rfl isOpen_univ hρs.contMDiff.contMDiffOn
    (mem_univ z) ?_, fun z w h => ?_, fun z => ?_, fun z hz => ?_⟩
  · rw [mfderiv_eq_fderiv, (hρ z).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => Complex.ext ?_ ?_
    · have h : 2 * deriv f z.re * v.re = 0 := congrArg Complex.re hv
      exact (mul_eq_zero.1 h).resolve_left (mul_pos two_pos (hfd _)).ne'
    · have h : 2 * deriv f z.im * v.im = 0 := congrArg Complex.im hv
      exact (mul_eq_zero.1 h).resolve_left (mul_pos two_pos (hfd _)).ne'
  · exact Complex.ext (hσi (congrArg Complex.re h)) (hσi (congrArg Complex.im h))
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    linarith [show |(ρ z).re| ≤ 2 from hσ2 z.re, show |(ρ z).im| ≤ 2 from hσ2 z.im]
  · exact Complex.ext (hσ1 _ ((Complex.abs_re_le_norm z).trans hz))
      (hσ1 _ ((Complex.abs_im_le_norm z).trans hz))

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {j : M → B}

/-- **Half tubes.**  Disjoint tubes in the boundary of a 4-manifold extend to disjoint half tubes;
the first coordinate of the half-space is the depth. -/
theorem exists_halfTubes [T2Space B] [IsManifold (𝓡∂ 4) ∞ B] [IsManifold (𝓡 3) ∞ M]
    (hj : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) (hi : Injective j)
    (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) j x)) (hb : ∀ x, (𝓡∂ 4).IsBoundaryPoint (j x))
    {n : ℕ} {τ : Fin n → Circle × ℂ → M}
    (h1 : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (τ i))
    (h2 : ∀ i j p q, τ i p = τ j q → i = j ∧ p = q) :
    ∃ T : Fin n → Circle × EuclideanHalfSpace 3 → B, IsHalfTubeFamily T ∧
      ∀ i u (z : ℂ), ‖z‖ ≤ 1 → T i (u, ⟨!₂[0, z.re, z.im], le_rfl⟩) = j (τ i (u, z)) := by
  let K : Set M := ⋃ i, τ i '' (univ ×ˢ closedBall 0 4)
  have hK : IsCompact K := isCompact_iUnion fun i =>
    (isCompact_univ.prod (isCompact_closedBall 0 4)).image (h1 i).contMDiff.continuous
  obtain ⟨N, c, hKN, hc, hci, -, hc0⟩ :=
    exists_collar_of_isCompact hj hi hd hb hK isOpen_univ (subset_univ _)
  obtain ⟨ρ, hρ, hρi, hρ4, hρ1⟩ := exists_planeSqueeze
  have hN (i : Fin n) (p : Circle × ℂ) : τ i (Prod.map id ρ p) ∈ N :=
    hKN (mem_iUnion.2 ⟨i, _, ⟨mem_univ _, mem_closedBall_zero_iff.2 (hρ4 p.2)⟩, rfl⟩)
  let g (i : Fin n) (p : Circle × ℂ) : N := ⟨τ i (Prod.map id ρ p), hN i p⟩
  have hg (i : Fin n) : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (g i) := by
    refine isLocalDiffeomorph_codRestrict_opens (fun p => ?_) N (hN i)
    exact IsLocalDiffeomorphAt.comp _ _
      (((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap hρ) p) (h1 i _)
  refine ⟨fun i => c ∘ Prod.map id (g i) ∘ splitHalfTube, ⟨fun i p => ?_, fun i k p q h => ?_⟩,
    fun i u z hz => ?_⟩
  · have h3 := (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph.prodMap (hg i)
    exact IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.comp _ _ (splitHalfTube.isLocalDiffeomorph p) (h3 _)) (hc _)
  · have h3 := hci h
    obtain ⟨rfl, h4⟩ := h2 _ _ _ _ (congrArg (fun x => (x.2 : M)) h3)
    have h5 := congrArg Prod.fst h3
    have h6 := congrArg Prod.fst h4
    have h7 := hρi (congrArg Prod.snd h4)
    exact ⟨rfl, splitHalfTube.injective (Prod.ext h5 (Prod.ext h6 h7))⟩
  · exact (hc0 (g i (u, z))).trans (congrArg (fun w => j (τ i (u, w))) (hρ1 z hz))

/-- Disjoint tubes in the front boundary extend to half tubes in the 4-manifold of the 1-handles. -/
theorem Region.exists_halfTubes (R : Region) {n : ℕ} {τ : Fin n → Circle × ℂ → R.Front}
    (h1 : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (τ i))
    (h2 : ∀ i j p q, τ i p = τ j q → i = j ∧ p = q) :
    ∃ T : Fin n → Circle × EuclideanHalfSpace 3 → R.Body, IsHalfTubeFamily T ∧
      ∀ i u (r : ℝ), |r| ≤ 1 → T i (u, ⟨!₂[0, r, 0], le_rfl⟩) = R.frontFace (τ i (u, r)) := by
  obtain ⟨T, hT, h⟩ := RelativeHandlebody.exists_halfTubes R.contMDiff_frontFace
    R.injective_frontFace R.injective_mfderiv_frontFace
    (fun x => R.boundary_body.ge (mem_range_self x)) h1 h2
  exact ⟨T, hT, fun i u r hr => h i u r (by simpa using hr)⟩

end FurtherNotions.RelativeHandlebody

end
