/-
Product coordinates on the region between nested balls.
-/
import Canon.FoamCategories.Ball.Coordinates
import Canon.Lemmas.FloerLinks.BallCoordinates.CollarGerm
import Canon.Lemmas.FloerLinks.BallCoordinates.NestedBalls

/-!
# Adapted product coordinates exist

Every morphism of linked balls has product coordinates on the region between its balls in which
the surface is a product near both ends: the radial ones of nested round balls, straightened at
the two spheres along the collars of the surface.

## Main results

* `FloerLinks.Ball.exists_straightening_of_isCollaredAlong`: a straightening in the space of a
  collar that a surface respects.
* `FloerLinks.Ball.exists_isAnnulusChart`: adapted coordinates.
-/

open Set Function Metric Module Manifold FoamCat
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- Where a surface is collared along a sphere that a map `R` reads as the unit sphere, a
straightening in the space makes it, near the sphere, the cone over its curves. -/
theorem exists_straightening_of_isCollaredAlong {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] {A bd : Set W} {n : ℕ}
    {γ : Fin n → ℝ → W} {s : ℝ} {S : OrientedSurface (𝓡∂ 4) W}
    (h : IsCollaredAlong A bd γ s S) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {R : W → E₄}
    (hR : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ R) (hRi : Injective R)
    (hRd : ∀ y, Surjective (mfderiv (𝓡∂ 4) (𝓡 4) R y)) (hbd : ∀ z ∈ bd, ‖R z‖ = 1)
    (hA : ∀ y ∈ A, 0 ≤ σ * (‖R y‖ - 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : E₄ ≃ₘ⟮𝓡 4, 𝓡 4⟯ E₄) (η : ℝ), 0 < η ∧ (∀ x, ‖L x‖ = ‖x‖) ∧
      (∀ x, δ ≤ |‖x‖ - 1| → L x = x) ∧ (∀ x, ‖x‖ = 1 → L x = x) ∧
      ∀ y ∈ A, |‖R y‖ - 1| < η →
        ∃ z ∈ bd, L (R y) = ‖R y‖ • R z ∧ (y ∈ S.carrier ↔ ∃ i t, z = γ i t) := by
  obtain ⟨ε, c, hε, hc, hci, hcb, hc0, hcA, -, hcS, -⟩ := h
  have h0 : ∀ p, ((p, (0 : ℝ)) : sphere (0 : E₄) 1 × ℝ) ∈
      (univ ×ˢ Ico 0 ε : Set (sphere (0 : E₄) 1 × ℝ)) := fun p => ⟨mem_univ _, le_rfl, hε⟩
  have hbd' : ∀ p, c (p, 0) ∈ bd := fun p => hc0 ▸ mem_image_of_mem c ⟨mem_univ _, rfl⟩
  obtain ⟨L, η, hη, hLn, hL0, hL1, hL⟩ := exists_straightening_of_collar hσ hε
    (F := R ∘ c) (hR.comp_contMDiffOn hc) (fun p => by
      rw [mfderiv_comp_mfderivWithin _ ((hR _).mdifferentiableAt (by simp))
        ((hc _ (h0 p)).mdifferentiableWithinAt (by simp))
        ((uniqueMDiffOn_univ.prod (uniqueDiffOn_Ico (0 : ℝ) ε).uniqueMDiffOn) _ (h0 p))]
      exact (hRd _).comp (hcb _ (h0 p)).2)
    (fun p q e => congrArg Prod.fst (hci (h0 p) (h0 q) (hRi e))) (fun p => hbd _ (hbd' p))
    (fun q hq => hA _ (hcA (mem_image_of_mem c hq))) hδ
  refine ⟨L, η, hη, hLn, hL0, hL1, fun y hy hyη => ?_⟩
  obtain ⟨p, t, ht, hF, hLy⟩ := hL (R y) (hA y hy) hyη
  have hyc : c (p, t) = y := hRi hF
  have hD : (p, t) ∈ (univ ×ˢ Ico 0 ε : Set (sphere (0 : E₄) 1 × ℝ)) := ⟨mem_univ _, ht⟩
  refine ⟨c (p, 0), hbd' p, hLy, fun hS => ?_, fun hγ => ?_⟩
  · obtain ⟨q, ⟨hq, hγ⟩, e⟩ := (Set.ext_iff.1 hcS y).1 ⟨hS, (p, t), hD, hyc⟩
    rw [show q = (p, t) from hci hq hD (e.trans hyc.symm)] at hγ
    exact hγ
  · exact ((Set.ext_iff.1 hcS y).2 ⟨(p, t), ⟨hD, hγ⟩, hyc⟩).1

/-- **Adapted product coordinates exist.** -/
theorem exists_isAnnulusChart {X Y : BallLink} (f : BallCobordism X Y) :
    Exists f.IsAnnulusChart := by
  obtain ⟨P, Q₀, hP, -, hPQ⟩ := exists_nested_diffeomorph f
  have hP1 := isBoundary_comp_retract hP
  obtain ⟨hPi, hPb⟩ := nested_images hPQ
  set R : Y.space → E₄ := fun y => UnitBall.val (P.symm y) with hRdef
  have hR : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ R := UnitBall.contMDiff_val.comp P.symm.contMDiff
  have hRd : ∀ y, Bijective (mfderiv (𝓡∂ 4) (𝓡 4) R y) := fun y => by
    rw [hRdef, show (fun y => UnitBall.val (P.symm y)) = UnitBall.val ∘ P.symm from rfl,
      mfderiv_comp y ((UnitBall.contMDiff_val _).mdifferentiableAt (by simp))
        ((P.symm.contMDiff y).mdifferentiableAt (by simp))]
    exact (UnitBall.bijective_mfderiv_val _).comp
      (P.symm.mfderivToContinuousLinearEquiv (by simp) y).bijective
  have hRi : Injective R := UnitBall.val_injective.comp P.symm.injective
  have hRP : ∀ q, R (P q) = UnitBall.val q := fun q =>
    congrArg UnitBall.val (P.symm_apply_apply q)
  set A := (f.embedding '' (𝓡∂ 4).interior X.space)ᶜ
  have hint : ∀ y, y ∈ A ↔ 1 / 2 ≤ ‖R y‖ := fun y => (nested_norms hPQ y).1
  have hbi : ∀ y, y ∈ f.embedding '' (𝓡∂ 4).boundary X.space ↔ ‖R y‖ = 1 / 2 := fun y =>
    (nested_norms hPQ y).2.1
  have hbo : ∀ y ∈ (𝓡∂ 4).boundary Y.space, ‖R y‖ = 1 := fun y => (nested_norms hPQ y).2.2.1
  obtain ⟨L₁, η₁, hη₁, hn₁, hfar₁, hid₁, hL₁⟩ := exists_straightening_of_isCollaredAlong
    f.collar_outer' (Or.inr rfl) hR hRi (fun y => (hRd y).2) hbo
    (fun y _ => by linarith [UnitBall.norm_val_le (P.symm y)]) (δ := 1 / 4) (by norm_num)
  -- the inner sphere, doubled
  let two : E₄ ≃L[ℝ] E₄ := ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 (2 : ℝ) two_ne_zero)
  have htwo : ∀ x : E₄, two x = (2 : ℝ) • x := fun x => rfl
  have htwo' : ∀ x : E₄, two.symm x = (1 / 2 : ℝ) • x := fun x => by
    rw [two.symm_apply_eq, htwo, smul_smul]
    norm_num
  have hn2 : ∀ x : E₄, ‖two x‖ = 2 * ‖x‖ := fun x => by rw [htwo, norm_smul, Real.norm_two]
  obtain ⟨L', η₂, hη₂, hn₂, hfar₂, hid₂, hL'⟩ := exists_straightening_of_isCollaredAlong
    f.collar_inner' (Or.inl rfl) (R := two ∘ R) (two.contDiff.contMDiff.comp hR)
    (two.injective.comp hRi) (fun y => by
      rw [mfderiv_comp y two.differentiableAt.mdifferentiableAt
        ((hR y).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
      exact two.surjective.comp (hRd y).2)
    (fun z hz => by rw [comp_apply, hn2, (hbi z).1 hz]; norm_num)
    (fun y hy => by rw [comp_apply, hn2]; linarith [(hint y).1 hy]) (δ := 1 / 4) (by norm_num)
  let L₂ : E₄ ≃ₘ⟮𝓡 4, 𝓡 4⟯ E₄ :=
    two.toDiffeomorph.trans (L'.trans two.toDiffeomorph.symm)
  have hL₂ : ∀ x, L₂ x = (1 / 2 : ℝ) • L' (two x) := fun x => htwo' _
  have hn₂' : ∀ x, ‖L₂ x‖ = ‖x‖ := fun x => by
    rw [hL₂, norm_smul, hn₂, hn2, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  let L : E₄ ≃ₘ⟮𝓡 4, 𝓡 4⟯ E₄ := L₂.trans L₁
  have hLn : ∀ x, ‖L x‖ = ‖x‖ := fun x => (hn₁ _).trans (hn₂' x)
  have hLout : ∀ x, 3 / 4 ≤ ‖x‖ → L x = L₁ x := fun x hx => by
    show L₁ (L₂ x) = L₁ x
    rw [hL₂, hfar₂ _ (by rw [hn2, le_abs]; left; linarith), htwo, smul_smul]
    norm_num
  have hLin : ∀ x, ‖x‖ ≤ 3 / 4 → L x = L₂ x := fun x hx => by
    show L₁ (L₂ x) = L₂ x
    exact hfar₁ _ (by rw [hn₂', le_abs]; right; linarith)
  have hL1 : ∀ x, ‖x‖ = 1 → L x = x := fun x hx => by
    rw [hLout x (by linarith), hid₁ x hx]
  have hLhalf : ∀ x, ‖x‖ = 1 / 2 → L x = x := fun x hx => by
    rw [hLin x (by linarith), hL₂, hid₂ _ (by rw [hn2, hx]; norm_num), htwo, smul_smul]
    norm_num
  have hLsn : ∀ x, ‖L.symm x‖ = ‖x‖ := fun x => by
    rw [← hLn (L.symm x), L.apply_symm_apply]
  obtain ⟨g, hg⟩ := exists_diffeomorph_pt L.symm fun x => by rw [hLsn]
  have hgn : ∀ q, ‖UnitBall.val (g q)‖ = ‖UnitBall.val q‖ := fun q => by rw [hg, hLsn]
  have hgimage : ∀ (T : Set UnitBall.Pt) (J : Set ℝ), T = {q | ‖UnitBall.val q‖ ∈ J} →
      g '' T = T := fun T J hT => Subset.antisymm (image_subset_iff.2 fun q hq => by
        rw [hT] at *; show ‖UnitBall.val (g q)‖ ∈ J; rw [hgn]; exact hq) fun q hq =>
      ⟨g.symm q, by
        rw [hT] at *
        show ‖UnitBall.val (g.symm q)‖ ∈ J
        rw [← hgn, g.apply_symm_apply]
        exact hq, g.apply_symm_apply q⟩
  set Q := g.trans P
  obtain ⟨hs, hsi, hsb, hsimage, -, hsbot⟩ := UnitBall.shell_props
  have hr : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ p : sphere (0 : E₄) 1,
      R (Q (UnitBall.shell (p, t))) = L.symm ((1 / 2 + 1 / 2 * t) • (p : E₄)) := fun ht p =>
    (hRP _).trans <| (hg _).trans <| congrArg L.symm
      (UnitBall.coe_radialCollar (UnitBall.shell_radius ht).1.le (UnitBall.shell_radius ht).2)
  refine ⟨Q ∘ UnitBall.shell, Q.contMDiff.comp_contMDiffOn hs, Q.injective.comp_injOn hsi,
    fun q hq => ?_, ?_, ?_, ?_, min (min η₁ η₂) (1 / 4),
    lt_min (lt_min hη₁ hη₂) (by norm_num), fun p t ht => ⟨fun htε => ?_, fun htε => ?_⟩⟩
  · rw [mfderiv_comp_mfderivWithin q ((Q.contMDiff _).mdifferentiableAt (by simp))
      ((hs q hq).mdifferentiableWithinAt (by simp))
      ((uniqueMDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn) q hq)]
    exact (Q.mfderivToContinuousLinearEquiv (by simp) _).bijective.comp (hsb q hq)
  · rw [image_comp, hsimage, image_compl_eq (show Bijective (⇑Q) from Q.bijective),
      show ⇑Q = P ∘ g from rfl, image_comp,
      hgimage _ (Iio (1 / 2)) UnitBall.image_half_interior, hPi]
  · convert hP1 using 2 with p
    refine congrArg P (UnitBall.val_injective ((hg _).trans ?_))
    have hp : ‖(p : E₄)‖ = 1 := norm_eq_of_mem_sphere p
    rw [UnitBall.shell, UnitBall.coe_radialCollar (by norm_num) (by norm_num),
      UnitBall.coe_retract hp.le, show (1 / 2 + 1 / 2 * (1 : ℝ)) = 1 by norm_num, one_smul]
    exact L.injective ((L.apply_symm_apply _).trans (hL1 _ hp).symm)
  · rw [image_comp, hsbot, show ⇑Q = P ∘ g from rfl, image_comp,
      hgimage _ {1 / 2} UnitBall.image_half_boundary, hPb]
  all_goals
    have hrn : ‖R (Q (UnitBall.shell (p, t)))‖ = 1 / 2 + 1 / 2 * t := by
      rw [hr ht, hLsn, UnitBall.norm_radial p (UnitBall.shell_radius ht).1.le]
    have hLR : L (R (Q (UnitBall.shell (p, t)))) = (1 / 2 + 1 / 2 * t) • (p : E₄) := by
      rw [hr ht, L.apply_symm_apply]
    have hy : Q (UnitBall.shell (p, t)) ∈ A := (hint _).2 (hrn ▸ by linarith [ht.1])
  · obtain ⟨z, hz, hLz, hiff⟩ := hL' _ hy (by
      rw [comp_apply, hn2, hrn, abs_lt]
      constructor <;> linarith [ht.1, min_le_left (min η₁ η₂) (1 / 4), min_le_right η₁ η₂])
    rw [hLin _ (hrn ▸ by linarith [min_le_right (min η₁ η₂) (1 / 4)]), hL₂] at hLR
    rw [comp_apply] at hLz
    rw [hLz, comp_apply, hn2, hrn, htwo, smul_smul, smul_smul] at hLR
    have hz' : z = Q (UnitBall.shell (p, 0)) := hRi <| by
      rw [hr (left_mem_Icc.2 zero_le_one)]
      have hp : ‖(1 / 2 + 1 / 2 * (0 : ℝ)) • (p : E₄)‖ = 1 / 2 := by
        rw [UnitBall.norm_radial p (by norm_num)]; norm_num
      rw [L.injective ((L.apply_symm_apply _).trans (hLhalf _ hp).symm)]
      refine smul_right_injective E₄ (by linarith [ht.1] : (1 + t : ℝ) ≠ 0) ?_
      dsimp only
      rw [smul_smul]
      convert hLR using 2 <;> ring
    rw [comp_apply, comp_apply, hiff, ← hz']
    simp only [Knot.Link.carrier, mem_image, mem_iUnion, mem_range]
    exact ⟨fun ⟨i, s, e⟩ => ⟨_, ⟨i, s, rfl⟩, e.symm⟩,
      fun ⟨_, ⟨i, s, rfl⟩, e⟩ => ⟨i, s, e.symm⟩⟩
  · obtain ⟨z, hz, hLz, hiff⟩ := hL₁ _ hy (by
      rw [hrn, abs_lt]
      constructor <;> linarith [ht.2, min_le_left (min η₁ η₂) (1 / 4), min_le_left η₁ η₂])
    rw [hLout _ (hrn ▸ by linarith [min_le_right (min η₁ η₂) (1 / 4)]), hLz, hrn] at hLR
    have hz' : z = Q (UnitBall.shell (p, 1)) := hRi <| by
      rw [hr (right_mem_Icc.2 zero_le_one), show (1 / 2 + 1 / 2 * (1 : ℝ)) = 1 by norm_num,
        one_smul, L.injective ((L.apply_symm_apply _).trans (hL1 _ (norm_eq_of_mem_sphere p)).symm)]
      exact smul_right_injective E₄ (by linarith [ht.1] : (1 / 2 + 1 / 2 * t : ℝ) ≠ 0) hLR
    rw [comp_apply, comp_apply, hiff, ← hz']
    simp only [Knot.Link.carrier, mem_iUnion, mem_range, eq_comm]

end FloerLinks.Ball

end
