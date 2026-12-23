/-
Disjoint discs in the ball over touching curves of the sphere.
-/
import Canon.Lemmas.FurtherTheory.TameDisc.BallCaps
import Canon.Lemmas.FurtherTheory.TameDisc.SphereCurves
import Canon.Lemmas.FurtherTheory.TameDisc.SphereShift
import Canon.Lemmas.FurtherTheory.TameDisc.TouchingCurves
import Canon.Lemmas.Topology.ConvexCuts
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Discs over touching curves

Finitely many Jordan curves on the sphere, any two of them with at most one common point, are the
rims of tame discs of the ball that meet in these points only.  The curves are moved into the lower
hemisphere; over the cells of their projections to the plane stand low caps.

## Main results

* `FurtherTheory.TameDisc.exists_isTame_family`: the discs.
-/

open Set Metric Topology Jordan BallCut SkeinStructure.Guts

noncomputable section

namespace FurtherTheory.TameDisc

/-- The ball is a ball, with the unit sphere for its sphere. -/
theorem isBallPair_ball : IsBallPair (EuclideanSpace ℝ (Fin 3)) (univ : Set Ball) {x | ‖x.1‖ = 1} :=
  ⟨Homeomorph.Set.univ _, fun _ => Iff.rfl⟩

/-- The flat disc cuts the ball. -/
theorem exists_isCut_flat : ∃ A B, IsCut (EuclideanSpace ℝ (Fin 3)) ℂ {x : Ball | ‖x.1‖ = 1}
    {x | x.1 2 = 0} A B := by
  let g : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.toAffineMap
  obtain ⟨A, B, h, -, -⟩ := isGoodCut_hyperplane (E := EuclideanSpace ℝ (Fin 3)) (F := ℂ) (f := g)
    rfl (by simp [Complex.finrank_real_complex])
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (isCompact_closedBall _ _)
    (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos)
    ⟨EuclideanSpace.single 2 (-1), by simp, by simp [g]⟩
    ⟨EuclideanSpace.single 2 1, by simp, by simp [g]⟩
  refine ⟨A, B, ?_⟩
  convert h using 1
  · ext x
    simp [frontier_closedBall (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero]
  · rfl

/-- A disc that cuts the ball into balls along a Jordan curve is tame. -/
theorem isTame_of_isCut {D A B : Set Ball}
    (h : BallCut.IsCut (EuclideanSpace ℝ (Fin 3)) ℂ {x : Ball | ‖x.1‖ = 1} D A B)
    (hD : IsJordanCurve (rim D)) : IsTame D := by
  obtain ⟨g, hg⟩ := exists_homeomorph_image_equator_eq hD
  let G : Ball ≃ₜ Ball := Homeomorph.radialExtensionClosedBall g
  have hGn : ∀ x, ‖(G x).1‖ = ‖x.1‖ := fun x => Homeomorph.norm_radialExtension g x.1
  have hG : ∀ y : Sphere, G (ofSphere y) = ofSphere (g y) := fun y =>
    Subtype.ext (Homeomorph.radialExtension_of_mem_sphere g y)
  obtain ⟨f, -, hf⟩ := BallCut.exists_homeomorph_image_eq isBallPair_ball (n := 1)
    (D := fun _ => {x : Ball | x.1 2 = 0}) (D' := fun _ => D)
    Subsingleton.pairwise Subsingleton.pairwise (fun _ => exists_isCut_flat) (fun _ => ⟨A, B, h⟩)
    Subsingleton.pairwise (g := G) G.continuous.continuousOn
    ⟨fun x hx => (hGn x).trans hx, G.injective.injOn, fun x hx => ⟨G.symm x, by
      rw [mem_ofPred_eq, ← hGn, G.apply_symm_apply]; exact hx, G.apply_symm_apply x⟩⟩ fun _ => by
      show G '' ({x : Ball | x.1 2 = 0} ∩ {x | ‖x.1‖ = 1}) = D ∩ {x | ‖x.1‖ = 1}
      rw [← range_ofSphere, ← image_preimage_eq_inter_range, ← image_preimage_eq_inter_range,
        show ofSphere ⁻¹' D = g '' {x | x.1 2 = 0} from hg.symm, image_image, image_image]
      exact image_congr fun y _ => hG y
  exact ⟨f, hf 0⟩

variable {ι : Type*} [Finite ι]

/-- The factor by which caps are lowered to fit below the upper hemisphere. -/
theorem exists_factor {J : ι → Set ℂ} (hJ : ∀ i, IsJordanCurve (J i)) (hb : ∀ i, J i ⊆ ball 0 1) :
    ∃ ε > 0, ∀ i, ∀ z ∈ inside (J i), ε * capHeight J i z < 2 * rad z := by
  have hr : ∀ i, ∀ z ∈ cell (J i), 0 < rad z := fun i z hz =>
    rad_pos (mem_ball_zero_iff.1 (cell_subset_ball (hJ i) (hb i) hz))
  choose M hM using fun i => (hJ i).isCompact_cell.exists_bound_of_continuousOn
    ((continuous_capHeight (J := J) i).continuousOn.div continuous_rad.continuousOn
      fun z hz => (hr i z hz).ne')
  obtain ⟨B, hB⟩ := (finite_range M).bddAbove
  have hB0 : 0 < max B 0 + 1 := by positivity
  refine ⟨(max B 0 + 1)⁻¹, inv_pos.2 hB0, fun i z hz => ?_⟩
  have h0 := hr i z (Or.inl hz)
  have h1 : capHeight J i z / rad z ≤ max B 0 := ((le_abs_self _).trans (hM i z (Or.inl hz))).trans
    ((hB (mem_range_self i)).trans (le_max_left _ _))
  rw [div_le_iff₀ h0] at h1
  rw [inv_mul_lt_iff₀ hB0]
  nlinarith [le_max_right B 0]

/-- The discs, for curves in the lower hemisphere. -/
theorem exists_isTame_family_of_lower (c : ι → Set Sphere) (hc : ∀ i, IsJordanCurve (c i))
    (hcc : ∀ i j, i ≠ j → (c i ∩ c j).Subsingleton) (hlow : ∀ i, ∀ x ∈ c i, x.1 2 < 0) :
    ∃ D : ι → Set Ball, (∀ i, IsTame (D i)) ∧ (∀ i, rim (D i) = c i) ∧
      ∀ i j, i ≠ j → D i ∩ D j ⊆ ofSphere '' (c i ∩ c j) := by
  let p : Sphere → ℂ := fun x => (planeHeight (ofSphere x)).1
  have hpc : Continuous p := continuous_fst.comp
    (continuous_planeHeight.comp isEmbedding_ofSphere.continuous)
  have hh : ∀ x : Sphere, x.1 2 < 0 → (planeHeight (ofSphere x)).2 = -rad (p x) := fun x hx =>
    ((norm_eq_one_iff _).1 (norm_ofSphere x)).resolve_left fun h =>
      (h.symm.trans_lt (show (planeHeight (ofSphere x)).2 < 0 from hx)).not_ge (rad_nonneg _)
  have hpi : InjOn p {x | x.1 2 < 0} := fun x hx y hy h => ofSphere_injective
    (injective_planeHeight (Prod.ext h (by rw [hh x hx, hh y hy, h])))
  let J : ι → Set ℂ := fun i => p '' c i
  have hJ : ∀ i, IsJordanCurve (J i) := fun i => by
    obtain ⟨γ, hγ, hinj, hr⟩ := hc i
    exact ⟨p ∘ γ, hpc.comp hγ, fun u v h => hinj (hpi (hlow i _ (hr ▸ mem_range_self u))
      (hlow i _ (hr ▸ mem_range_self v)) h), by rw [range_comp, hr]⟩
  have hb : ∀ i, J i ⊆ ball 0 1 := by
    rintro i _ ⟨x, hx, rfl⟩
    have h1 := sq_norm_eq (ofSphere x)
    rw [norm_ofSphere] at h1
    have h2 : (planeHeight (ofSphere x)).2 < 0 := hlow i x hx
    exact mem_ball_zero_iff.2 (by nlinarith [norm_nonneg (p x)])
  have hJJ : ∀ i j, i ≠ j → (J i ∩ J j).Subsingleton := fun i j hij => by
    rw [← hpi.image_inter (hlow i) (hlow j)]
    exact (hcc i j hij).image p
  obtain ⟨ε, hε, hlt⟩ := exists_factor hJ hb
  let φ : ι → ℂ → ℝ := fun i z => ε * capHeight J i z
  have hφ : ∀ i, Continuous (φ i) := fun i => continuous_const.mul (continuous_capHeight i)
  have h₀ : ∀ i, ∀ z ∉ inside (J i), φ i z = 0 := fun i z hz => by
    simp only [φ, capHeight_eq_zero hz, mul_zero]
  have h₁ : ∀ i, ∀ z ∈ inside (J i), 0 < φ i z ∧ φ i z < 2 * rad z := fun i z hz =>
    ⟨mul_pos hε (capHeight_pos (hJ i) hz), hlt i z hz⟩
  have hrim : ∀ i, rim (ballCap (J i) (φ i)) = c i := fun i => by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, hxy⟩ : p y ∈ J i := hy.1.resolve_left fun h => by
        rcases (norm_eq_one_iff _).1 (norm_ofSphere y) with h3 | h3 <;> linarith [h₁ i _ h, hy.2]
      have : x = y := ofSphere_injective (injective_planeHeight (Prod.ext hxy (by
        rw [hh x (hlow i x hx), hy.2, h₀ i _ fun h => disjoint_left.1 (disjoint_inside (J i)) h
          ⟨x, hx, hxy⟩, zero_sub, hxy])))
      exact this ▸ hx
    · intro hy
      refine ⟨Or.inr (mem_image_of_mem p hy), ?_⟩
      rw [hh y (hlow i y hy), h₀ i _ fun h => disjoint_left.1 (disjoint_inside (J i)) h
        (mem_image_of_mem p hy), zero_sub]
  refine ⟨fun i => ballCap (J i) (φ i), fun i =>
    isTame_of_isCut (isCut_cap (hJ i) (hb i) (hφ i) (h₀ i) (h₁ i)) (hrim i ▸ hc i), hrim, ?_⟩
  rintro i j hij x ⟨hi, hj⟩
  have he : φ i (planeHeight x).1 = φ j (planeHeight x).1 := by linarith [hi.2, hj.2]
  have hm := mem_of_capHeight_eq hJ (hJJ i j hij) hi.1 hj.1 (mul_left_cancel₀ hε.ne' he)
  have hx : x ∈ range ofSphere := range_ofSphere.symm ▸ (norm_eq_one_iff x).2 (Or.inr (by
    rw [hi.2, h₀ i _ fun h => disjoint_left.1 (disjoint_inside (J i)) h hm.1, zero_sub]))
  obtain ⟨y, rfl⟩ := hx
  exact ⟨y, ⟨hrim i ▸ hi, hrim j ▸ hj⟩, rfl⟩

omit [Finite ι] in
/-- Near every point of a Jordan curve there are points of the sphere off it. -/
theorem dense_compl_of_isJordanCurve {c : Set Sphere} (hc : IsJordanCurve c) : Dense cᶜ := by
  obtain ⟨g, rfl⟩ := exists_homeomorph_image_equator_eq hc
  rw [← image_compl_eq g.bijective]
  refine g.surjective.denseRange.dense_image g.continuous fun x => ?_
  by_cases hx : x.1 2 = 0
  · let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    have hq : ∀ t : ℝ, ‖Real.cos t • x.1 + Real.sin t • e‖ = 1 := fun t => by
      have h1 := mem_sphere_zero_iff_norm.1 x.2
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real, inner_smul_left,
        inner_smul_right, EuclideanSpace.inner_single_right, hx]
      simp [norm_smul, h1, e]
    let q : ℝ → Sphere := fun t => ⟨_, mem_sphere_zero_iff_norm.2 (hq t)⟩
    have hqc : Continuous q := by
      refine Continuous.subtype_mk ?_ _
      fun_prop
    have h0 : q 0 = x := Subtype.ext (by simp [q])
    refine closure_mono ?_ (image_closure_subset_closure_image hqc
      ⟨0, (closure_Ioo (zero_ne_one' ℝ)).symm ▸ left_mem_Icc.2 zero_le_one, h0⟩)
    rintro _ ⟨t, ht, rfl⟩
    have : (q t).1 2 = Real.sin t := by simp [q, e, hx]
    exact fun h => (Real.sin_pos_of_pos_of_lt_pi ht.1
      (ht.2.trans (by linarith [Real.pi_gt_three]))).ne' (this ▸ h)
  · exact subset_closure hx

/-- **Discs over touching curves.**  Finitely many Jordan curves on the sphere, any two of them with
at most one common point, are the rims of tame discs that meet there only. -/
theorem exists_isTame_family (c : ι → Set Sphere) (hc : ∀ i, IsJordanCurve (c i))
    (hcc : ∀ i j, i ≠ j → (c i ∩ c j).Subsingleton) :
    ∃ D : ι → Set Ball, (∀ i, IsTame (D i)) ∧ (∀ i, rim (D i) = c i) ∧
      ∀ i j, i ≠ j → D i ∩ D j ⊆ ofSphere '' (c i ∩ c j) := by
  have hcl : ∀ i, IsClosed (c i) := fun i => by
    obtain ⟨γ, hγ, -, hr⟩ := hc i
    exact hr ▸ (isCompact_range hγ).isClosed
  have : Nonempty Sphere := ⟨⟨EuclideanSpace.single 2 1, by simp⟩⟩
  obtain ⟨n, hn⟩ := (dense_iInter_of_isOpen (fun i => (hcl i).isOpen_compl)
    fun i => dense_compl_of_isJordanCurve (hc i)).nonempty
  obtain ⟨F, hF⟩ := exists_homeomorph_lower (isClosed_iUnion_of_finite hcl) (n := n)
    fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact mem_iInter.1 hn i hi
  obtain ⟨D, hD, hDc, hDD⟩ := exists_isTame_family_of_lower (fun i => F '' c i) (fun i => by
      obtain ⟨γ, hγ, hinj, hr⟩ := hc i
      exact ⟨F ∘ γ, F.continuous.comp hγ, F.injective.comp hinj, by rw [range_comp, hr]⟩)
    (fun i j hij => by
      rw [← image_inter F.injective]
      exact (hcc i j hij).image F)
    (by
      rintro i _ ⟨x, hx, rfl⟩
      exact hF x (mem_iUnion.2 ⟨i, hx⟩))
  let R : Ball ≃ₜ Ball := Homeomorph.radialExtensionClosedBall F
  have hR : ∀ y : Sphere, R (ofSphere y) = ofSphere (F y) := fun y =>
    Subtype.ext (Homeomorph.radialExtension_of_mem_sphere F y)
  refine ⟨fun i => R ⁻¹' D i, fun i => ?_, fun i => ?_, fun i j hij x hx => ?_⟩
  · obtain ⟨h, hh⟩ := hD i
    exact ⟨h.trans R.symm, by
      show _ = R ⁻¹' D i
      rw [← R.image_symm, ← hh, image_image]
      rfl⟩
  · ext y
    have := Set.ext_iff.1 (hDc i) (F y)
    rw [F.injective.mem_set_image] at this
    rw [← this]
    show R (ofSphere y) ∈ D i ↔ ofSphere (F y) ∈ D i
    rw [hR]
  · obtain ⟨_, ⟨⟨y, hy, rfl⟩, hj⟩, h⟩ := hDD i j hij hx
    rw [F.injective.mem_set_image] at hj
    exact ⟨y, ⟨hy, hj⟩, R.injective ((hR y).trans h)⟩

end FurtherTheory.TameDisc
