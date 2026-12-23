/-
Tubes of knots on a Heegaard surface adapted to the two sides.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.TwoHandle
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold3.GenusBound.SurfaceBicollar
import Canon.Lemmas.Skein.ChebyshevFrobenius.LoopAnnulus
import Canon.Manifold3.OrientedSurgery
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Surface tubes

A knot on the common surface of a smooth Heegaard splitting of a closed oriented three-manifold
has, inside every neighbourhood, a positively oriented tube whose disc coordinate reads the two
pieces as the two half planes: the bicollar of the surface over an annulus about the knot.

## Main results

* `FloerLinks.Greene.exists_isSurfaceTube`: the tube.
-/

open Set Metric Module Function
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerLinks.Greene

/-- The coordinates `(t, w) ↦ (im v, (t / 2π, re v))` of a tube in a bicollar over an annulus,
where `v` is the squeeze of `w` into the open disc of radius `ε`. -/
def collarCoord (ε : ℝ) (p : ℝ × ℂ) : ℝ × ℝ × ℝ :=
  ((ε • OpenPartialHomeomorph.univUnitBall p.2).im,
    p.1 / (2 * π), (ε • OpenPartialHomeomorph.univUnitBall p.2).re)

/-- The coordinates are smooth. -/
theorem contDiff_collarCoord (ε : ℝ) : ContDiff ℝ ∞ (collarCoord ε) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℂ => ε • OpenPartialHomeomorph.univUnitBall p.2 :=
    (OpenPartialHomeomorph.contDiff_univUnitBall.comp contDiff_snd).const_smul ε
  exact (Complex.imCLM.contDiff.comp h).prodMk
    ((contDiff_fst.div_const _).prodMk (Complex.reCLM.contDiff.comp h))

/-- The collar coordinates lie in the cube of half side `ε`. -/
theorem abs_collarCoord {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℂ) :
    |(collarCoord ε p).1| < ε ∧ |(collarCoord ε p).2.2| < ε := by
  have h : ‖ε • (OpenPartialHomeomorph.univUnitBall p.2 : ℂ)‖ < ε := by
    have hb : (OpenPartialHomeomorph.univUnitBall p.2 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [← OpenPartialHomeomorph.univUnitBall_target]
      exact OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _)
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_lt_of_lt_one_right hε (mem_ball_zero_iff.1 hb)
  exact ⟨(Complex.abs_im_le_norm _).trans_lt h, (Complex.abs_re_le_norm _).trans_lt h⟩

/-- The sign of the height is that of the imaginary part. -/
theorem collarCoord_sign {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℂ) :
    ((collarCoord ε p).1 ≤ 0 ↔ p.2.im ≤ 0) ∧ (0 ≤ (collarCoord ε p).1 ↔ 0 ≤ p.2.im) := by
  have h : ∃ c : ℝ, 0 < c ∧ (collarCoord ε p).1 = c * p.2.im := by
    refine ⟨ε * (√(1 + ‖p.2‖ ^ 2))⁻¹, by positivity, ?_⟩
    simp only [collarCoord, OpenPartialHomeomorph.univUnitBall_apply, Complex.smul_im, smul_eq_mul]
    ring
  obtain ⟨c, hc, hp⟩ := h
  rw [hp]
  exact ⟨⟨fun h => by nlinarith, fun h => by nlinarith⟩, mul_nonneg_iff_of_pos_left hc⟩

/-- The differential of the coordinates is injective. -/
theorem injective_fderiv_collarCoord {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℂ) :
    Injective (fderiv ℝ (collarCoord ε) p) := by
  -- a differentiable left inverse near the image
  let E : ℝ × ℝ × ℝ → ℝ × ℂ := fun y =>
    (2 * π * y.2.1, OpenPartialHomeomorph.univUnitBall.symm (ε⁻¹ • (⟨y.2.2, y.1⟩ : ℂ)))
  have hleft : E ∘ collarCoord ε = id := by
    funext x
    have hv : (⟨(collarCoord ε x).2.2, (collarCoord ε x).1⟩ : ℂ) =
        ε • OpenPartialHomeomorph.univUnitBall x.2 := Complex.ext rfl rfl
    refine Prod.ext ?_ ?_
    · change 2 * π * (x.1 / (2 * π)) = x.1
      field_simp
    · change OpenPartialHomeomorph.univUnitBall.symm (ε⁻¹ • _) = x.2
      rw [hv, inv_smul_smul₀ hε.ne', OpenPartialHomeomorph.left_inv _ (mem_univ _)]
  have hE : DifferentiableAt ℝ E (collarCoord ε p) := by
    have hmk : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ => ε⁻¹ • (⟨y.2.2, y.1⟩ : ℂ) := by
      have h : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ => (⟨y.2.2, y.1⟩ : ℂ) := by
        have he : (fun y : ℝ × ℝ × ℝ => (⟨y.2.2, y.1⟩ : ℂ)) =
            fun y => Complex.equivRealProdCLM.symm (y.2.2, y.1) :=
          funext fun y => Complex.ext (by simp) (by simp)
        rw [he]
        exact Complex.equivRealProdCLM.symm.contDiff.comp
          ((contDiff_snd.comp contDiff_snd).prodMk contDiff_fst)
      exact h.const_smul _
    have hin : ε⁻¹ • (⟨(collarCoord ε p).2.2, (collarCoord ε p).1⟩ : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [show (⟨(collarCoord ε p).2.2, (collarCoord ε p).1⟩ : ℂ) =
        ε • OpenPartialHomeomorph.univUnitBall p.2 from Complex.ext rfl rfl,
        inv_smul_smul₀ hε.ne', ← OpenPartialHomeomorph.univUnitBall_target]
      exact OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _)
    have h1 : DifferentiableAt ℝ (OpenPartialHomeomorph.univUnitBall.symm : ℂ → ℂ)
        (ε⁻¹ • (⟨(collarCoord ε p).2.2, (collarCoord ε p).1⟩ : ℂ)) :=
      ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := 1)).differentiableOn
        one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hin)
    exact (differentiableAt_fst.comp _ differentiableAt_snd |>.const_mul _).prodMk
      (h1.comp (f := fun y : ℝ × ℝ × ℝ => ε⁻¹ • (⟨y.2.2, y.1⟩ : ℂ)) _
        (hmk.differentiable (by simp) _))
  have h2 := fderiv_comp p hE ((contDiff_collarCoord ε).differentiable (by simp) p)
  rw [hleft, fderiv_id] at h2
  intro v w hvw
  have := congrArg (fderiv ℝ E (collarCoord ε p)) hvw
  have hv := DFunLike.congr_fun h2 v
  have hw := DFunLike.congr_fun h2 w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
  rw [hv, hw]
  exact this

variable {M : BordismB.ClosedOrientedManifold 3} {g : ℕ} {H₁ H₂ : Set M.carrier}

/-- **Surface tubes exist.** A knot on the common surface of a smooth Heegaard splitting has,
inside every open set that contains it, a positively oriented tube that reads the pieces as the
two half planes. -/
theorem exists_isSurfaceTube (h : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂)
    (K : Knot.Link (𝓡 3) M.carrier 1) (hK₁ : ∀ t, K 0 t ∈ H₁) (hK₂ : ∀ t, K 0 t ∈ H₂)
    {V : Set M.carrier} (hV : IsOpen V) (hKV : ∀ t, K 0 t ∈ V) :
    ∃ U : Knot.Tube K, IsSurfaceTube H₁ H₂ U ∧ U.PreservesOrientation M.orientation ∧
      ∀ p, U 0 p ∈ V := by
  obtain ⟨L, β, hβd, hβinj, -, hβ₁, hβ₂, hmeet⟩ :=
    Manifold3.GenusBound.exists_bicollar_of_splitting h
  -- the curve on the surface
  have hex : ∀ s : ℝ, ∃ y : L.carrier, β (0, y) = K 0 (2 * π * s) := fun s => by
    obtain ⟨⟨r, y⟩, (hr : r = 0), hy⟩ := hmeet ⟨hK₁ (2 * π * s), hK₂ (2 * π * s)⟩
    exact ⟨y, hr ▸ hy⟩
  choose γ hγ using hex
  have hKs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => K 0 (2 * π * s) :=
    (K.contMDiff 0).comp (contDiff_const.mul contDiff_id).contMDiff
  have hγs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ := fun s => by
    have hl := hβd (0, γ s)
    have hmem : K 0 (2 * π * s) ∈ hl.localInverse.source :=
      (hγ s) ▸ hl.localInverse_mem_source
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (hl.localInverse ∘ fun s : ℝ => K 0 (2 * π * s)) s :=
      (hl.localInverse.contMDiffOn_toFun.contMDiffAt
        (hl.localInverse.open_source.mem_nhds hmem)).comp s (hKs s)
    refine (contMDiffAt_snd.comp s h1).congr_of_eventuallyEq ?_
    filter_upwards [hKs.continuous.continuousAt.preimage_mem_nhds
      (hl.localInverse.open_source.mem_nhds hmem)] with u hu
    have := hl.localInverse_right_inv hu
    simp only at this
    show γ u = (hl.localInverse (K 0 (2 * π * u))).2
    rw [← hγ u] at this ⊢
    exact (congrArg Prod.snd (hβinj this)).symm
  have hβs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ β := fun p => (hβd p).contMDiffAt
  have hloop : Skein.KCF.IsLoop (𝓡 2) γ := by
    refine ⟨hγs, fun s => ?_, fun s h0 => ?_, fun s t hst => ?_,
      fun _ => BoundarylessManifold.isInteriorPoint⟩
    · have := hβinj (a₁ := (0, γ (s + 1))) (a₂ := (0, γ s)) (by
        rw [hγ, hγ, show 2 * π * (s + 1) = 2 * π * s + 2 * π by ring, K.periodic])
      exact congrArg Prod.snd this
    · have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => K 0 (2 * π * s)) s = 0 := by
        have he : (fun s : ℝ => K 0 (2 * π * s)) = β ∘ fun s => ((0 : ℝ), γ s) :=
          funext fun s => (hγ s).symm
        rw [he, mfderiv_comp s (hβs.mdifferentiableAt (by simp))
          (mdifferentiableAt_const.prodMk (hγs.mdifferentiableAt (by simp))),
          mdifferentiableAt_const.mfderiv_prod (hγs.mdifferentiableAt (by simp)), mfderiv_const,
          h0]
        refine ContinuousLinearMap.ext fun v => ?_
        change mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) β _ (0, 0) = 0
        exact map_zero _
      have hd2 := mfderiv_comp s (K.contMDiff 0 |>.mdifferentiableAt (by simp)
          : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (K 0) (2 * π * s))
        ((contDiff_const.mul contDiff_id).contMDiff.mdifferentiableAt (n := ∞) (by simp) :
          MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 2 * π * s) s)
      rw [Function.comp_def, hd, mfderiv_eq_fderiv] at hd2
      refine K.mfderiv_ne_zero 0 (2 * π * s) (ContinuousLinearMap.ext fun v => ?_)
      let x : ℝ := v
      have hlin : fderiv ℝ (fun s : ℝ => 2 * π * s) s (x / (2 * π)) = x := by
        rw [((hasDerivAt_id' s).const_mul (2 * π)).hasFDerivAt.fderiv]
        simp [Real.pi_ne_zero]
      have hv := DFunLike.congr_fun hd2 (x / (2 * π))
      change (0 : EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K 0) (2 * π * s)
        (fderiv ℝ (fun s : ℝ => 2 * π * s) s (x / (2 * π))) at hv
      rw [hlin] at hv
      exact hv.symm
    · obtain ⟨-, k, hk⟩ := K.injective (((hγ s).symm.trans (by rw [hst])).trans (hγ t))
      refine ⟨-k, ?_⟩
      have : (2 * π) * (t - (s + (-k : ℤ))) = 0 := by push_cast; linear_combination -hk
      linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  obtain ⟨τ, hτ, hτ0⟩ := Skein.KCF.exists_isBandFamily_of_isLoop
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) L.orientation hloop
  -- a small cube over the curve lies in `V`
  obtain ⟨ε, hε, hε1, hεV⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ a s b : ℝ, |a| < ε → |b| < ε → β (a, τ (s, b)) ∈ V := by
    set O : Set (ℝ × ℝ × ℝ) := {y | β (y.1, τ (y.2.1, y.2.2)) ∈ V}
    have hO : IsOpen O := hV.preimage (hβs.continuous.comp
      (continuous_fst.prodMk ((hτ.1 0).continuous.comp (by fun_prop))))
    set C : Set (ℝ × ℝ × ℝ) := ({0} : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ))
    have hC : IsCompact C := isCompact_singleton.prod (isCompact_Icc.prod isCompact_singleton)
    have hsub : C ⊆ O := by
      rintro ⟨a, s, b⟩ ⟨rfl, -, rfl⟩
      change β (0, τ (s, 0)) ∈ V
      rw [hτ0, hγ]
      exact hKV _
    obtain ⟨δ, hδ, hδO⟩ := hC.exists_thickening_subset_open hO hsub
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun a s b ha hb => ?_⟩
    have hper : Periodic (fun s => τ (s, b)) 1 := fun s => hτ.2.1 0 s b
    rw [show τ (s, b) = τ (Int.fract s, b) from by
      have h2 := hper.int_mul ⌊s⌋ (Int.fract s)
      rw [mul_one, Int.fract_add_floor] at h2
      exact h2]
    show ((a, Int.fract s, b) : ℝ × ℝ × ℝ) ∈ O
    refine hδO (mem_thickening_iff.2 ⟨(0, Int.fract s, 0),
      ⟨rfl, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, rfl⟩, ?_⟩)
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero, max_lt_iff]
    exact ⟨ha.trans_le (min_le_left _ _), hδ, hb.trans_le (min_le_left _ _)⟩
  -- the tube
  set B : ℝ × ℝ × ℝ → M.carrier := fun y => β (y.1, τ (y.2.1, y.2.2)) with hB
  set u : ℝ × ℂ → M.carrier := B ∘ collarCoord ε with hu
  have hBs : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ B :=
    hβs.comp ((contDiff_fst.contMDiff).prodMk ((hτ.1 0).comp contDiff_snd.contMDiff))
  have hus : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ u := hBs.comp (contDiff_collarCoord ε).contMDiff
  have hud : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) u p) := fun p => by
    have hb := (abs_collarCoord hε p).2.le.trans hε1
    have hBd : ∀ y : ℝ × ℝ × ℝ, |y.2.2| ≤ 1 →
        Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) B y) := fun y hy => by
      have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) τ y.2 :=
        (hτ.1 0).mdifferentiableAt (by simp)
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      change Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 3) (β ∘ Prod.map id τ) y)
      rw [mfderiv_comp y (hβs.mdifferentiableAt (by simp))
        (mdifferentiableAt_id.prodMap h1), mfderiv_prodMap mdifferentiableAt_id h1, mfderiv_id]
      exact ((hβd _).mfderivToContinuousLinearEquiv (by simp)).injective.comp
        (Injective.prodMap injective_id (hτ.2.2.1 0 _ _ hy))
    rw [hu, mfderiv_comp p (hBs.mdifferentiableAt (by simp))
      ((contDiff_collarCoord ε).contMDiff.mdifferentiableAt (n := ∞) (by simp))]
    refine (hBd _ hb).comp ?_
    rw [mfderiv_eq_fderiv]
    exact injective_fderiv_collarCoord hε p
  have huinj : ∀ {s t : ℝ} {w w' : ℂ}, u (s, w) = u (t, w') →
      w = w' ∧ ∃ k : ℤ, s - t = k * (2 * π) := fun {s t w w'} he => by
    have he' := hβinj he
    simp only [Prod.mk.injEq] at he'
    obtain ⟨-, hre, k, hk⟩ := hτ.2.2.2.1 0 0 _ _ _ _
      ((abs_collarCoord hε (s, w)).2.le.trans hε1) ((abs_collarCoord hε (t, w')).2.le.trans hε1)
      he'.2
    have hw : w = w' := by
      refine OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _)
        (smul_right_injective ℂ hε.ne' (Complex.ext hre he'.1))
    refine ⟨hw, -k, ?_⟩
    simp only [collarCoord] at hk
    field_simp at hk
    push_cast
    linarith
  have hucore : ∀ t, u (t, 0) = K 0 t := fun t => by
    simp only [hu, hB, Function.comp_apply, collarCoord]
    rw [OpenPartialHomeomorph.univUnitBall_apply_zero, smul_zero, Complex.zero_im, Complex.zero_re,
      hτ0, hγ]
    congr 1
    field_simp
  let U : Knot.Tube K :=
    { toFun := fun _ => u
      contMDiff' := fun _ => by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hus
      periodic' := fun _ t w => by
        simp only [hu, hB, Function.comp_apply, collarCoord]
        rw [add_div, div_self (by positivity : (2 * π) ≠ 0)]
        exact congrArg (fun y => β (_, y)) (hτ.2.1 0 (t / (2 * π)) _)
      mfderiv_injective' := fun _ p => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hud p
      injective' := fun i j _ _ _ _ he => ⟨Subsingleton.elim i j, huinj he⟩
      core' := fun i t => by rw [Subsingleton.elim i 0]; exact hucore t }
  have hUside : IsSurfaceTube H₁ H₂ U := fun t w =>
    ⟨(hβ₁ _).trans (collarCoord_sign hε (t, w)).1, (hβ₂ _).trans (collarCoord_sign hε (t, w)).2⟩
  have hUV : ∀ p, u p ∈ V := fun p =>
    hεV _ _ _ (abs_collarCoord hε p).1 (abs_collarCoord hε p).2
  have hul : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ u p := fun p => by
    let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) u p
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun _ => hus.contMDiffAt)
      ⟨hud p, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
        (by rw [Manifold3.finrank_real_prod_complex, finrank_euclideanSpace_fin])).1 (hud p)⟩
  have hsign0 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt M.orientation u (0 : ℝ × ℂ) ∨
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt (-M.orientation) u (0 : ℝ × ℂ) :=
    Manifold.Orientation.preservesAt_or_neg _ _
      ((hul 0).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hsign : (∀ p ∈ (univ : Set (ℝ × ℂ)), (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt M.orientation u p) ∨
      ∀ p ∈ (univ : Set (ℝ × ℂ)), (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt (-M.orientation) u p := by
    rcases hsign0 with h0 | h0
    · exact Or.inl fun p hp => h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        isPreconnected_univ (fun p _ => hul p) (mem_univ _) hp
    · exact Or.inr fun p hp => h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        isPreconnected_univ (fun p _ => hul p) (mem_univ _) hp
  rcases hsign with hs | hs
  · exact ⟨U, hUside, fun _ p => hs p trivial, hUV⟩
  -- turn the disc over along the surface
  let R : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (Complex.conjCLE.trans (ContinuousLinearEquiv.neg ℝ))
  have hR : ∀ p : ℝ × ℂ, R p = (p.1, -(starRingEnd ℂ) p.2) := fun p => rfl
  have hdet : LinearMap.det (R.toLinearEquiv : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) < 0 := by
    rw [Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
    simp [hR, Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
      Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
      Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two]
  have hRo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves
      (-(Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)) R := by
    rw [Manifold.Orientation.neg_ofModel, ← (_root_.Orientation.map_eq_neg_iff_det_neg
      Manifold3.stdOrientationRealComplex R.toLinearEquiv (by simp)).mpr hdet]
    exact Manifold.Orientation.preserves_ofModel_continuousLinearEquiv R _
  have huRd : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (u ∘ R) p) := fun p => by
    rw [mfderiv_comp p (hus.mdifferentiableAt (by simp)) R.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv (f := R), R.fderiv]
    exact (hud _).comp R.injective
  have huR : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (u ∘ R) := hus.comp R.contDiff.contMDiff
  let U' : Knot.Tube K :=
    { toFun := fun _ => u ∘ R
      contMDiff' := fun _ => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact huR
      periodic' := fun i t w => by
        simp only [Function.comp_apply, hR]
        exact U.periodic i t _
      mfderiv_injective' := fun _ p => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact huRd p
      injective' := fun i j s t w w' he => by
        simp only [Function.comp_apply, hR] at he
        obtain ⟨hw, hk⟩ := huinj he
        exact ⟨Subsingleton.elim i j, (starRingEnd ℂ).injective (neg_injective hw), hk⟩
      core' := fun i t => by
        rw [Function.comp_apply, hR, map_zero, neg_zero, Subsingleton.elim i 0]
        exact hucore t }
  refine ⟨U', fun t w => ?_, fun i p => ?_, fun p => hUV _⟩
  · have := hUside t (-(starRingEnd ℂ) w)
    rwa [Complex.neg_im, Complex.conj_im, neg_neg] at this
  · have h1 := Manifold.Orientation.preservesAt_neg_left_iff.2 (hs (R p) trivial)
    exact h1.comp (hRo p) (hus.mdifferentiableAt (by simp)) R.differentiableAt.mdifferentiableAt

end FloerLinks.Greene

end
