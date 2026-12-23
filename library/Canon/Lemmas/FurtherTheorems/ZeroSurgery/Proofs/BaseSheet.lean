/-
The sheet of a piece that a sheet of its filling gives.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CoreBand
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.EdgeParts

/-!
# The sheet of a piece that a sheet of its filling gives

A sheet of a filling of one suture gives a map on the edge of the piece, which is minus one on the
annulus about the suture.  If the sheet is minus one near the two discs and makes no turn across the
annulus, then the map on the edge is the sheet turned by a smooth function that is zero on the core.
So it extends to a sheet of the piece, transversal as that of the filling.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_annulusTurn`
* `FurtherTheorems.ZeroSurgery.exists_isSheet_edgeMap`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- A map of the annulus to the circle that is one on both ends has an angle that is zero there if
it has one on a fibre with the same value at both ends. -/
private theorem exists_angle_annulus {g : Circle × ℝ → ℂ}
    (hg : ContinuousOn g (univ ×ˢ Icc (-1) 1)) (hn : ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, ‖g (z, t)‖ = 1)
    (hend : ∀ z b, g (z, Piece.sideSign b) = 1) {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc (-1) 1))
    (hθg : ∀ t ∈ Icc (-1 : ℝ) 1, (Circle.exp (θ t) : ℂ) = g (1, t)) (he : θ (-1) = θ 1) :
    ∃ Θ : Circle × ℝ → ℝ, Continuous Θ ∧ (∀ z b, Θ (z, Piece.sideSign b) = 0) ∧
      ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, (Circle.exp (Θ (z, t)) : ℂ) = g (z, t) := by
  have hI (u : unitInterval) : 2 * (u : ℝ) - 1 ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
  let H : C(unitInterval × Circle, Circle) :=
    ⟨fun p => ⟨g (p.2, 2 * (p.1 : ℝ) - 1), mem_sphere_zero_iff_norm.2 (hn _ _ (hI p.1))⟩,
      Continuous.subtype_mk (hg.comp_continuous (by fun_prop) fun p => ⟨trivial, hI p.1⟩) _⟩
  have hH (u z) : (H (u, z) : ℂ) = g (z, 2 * u - 1) := rfl
  have hH0 (z : Circle) : H (0, z) = 1 := Subtype.ext <| by
    simpa [hH, Piece.sideSign] using hend z false
  have hH1 (z : Circle) : H (1, z) = 1 := Subtype.ext <| (hH 1 z).trans <| by
    rw [Circle.coe_one, ← hend z true]
    norm_num [Piece.sideSign]
  have h0 (z : Circle) : H (0, z) = Circle.exp ((ContinuousMap.const Circle (0 : ℝ)) z) := by
    simp [hH0]
  let G := Circle.isCoveringMap_exp.liftHomotopy H (.const _ 0) h0
  have hG (p) : Circle.exp (G p) = H p :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H (.const _ 0) h0) p
  have hG0 (z) : G (0, z) = 0 := Circle.isCoveringMap_exp.liftHomotopy_zero H (.const _ 0) h0 z
  have hG1 (z) : G (1, z) = 0 := by
    have h1 := Circle.isCoveringMap_exp.const_of_comp
      (g := fun u : unitInterval => G (u, 1) - θ (2 * (u : ℝ) - 1))
      ((G.continuous.comp (by fun_prop)).sub (hθ.comp_continuous (by fun_prop) hI))
      (fun u v => by
        have h (u : unitInterval) : Circle.exp (G (u, 1) - θ (2 * (u : ℝ) - 1)) = 1 := by
          rw [Circle.exp_sub, hG, div_eq_one]
          exact Subtype.ext ((hH u 1).trans (hθg _ (hI u)).symm)
        rw [h, h]) 1 0
    rw [Circle.isCoveringMap_exp.const_of_comp (g := fun z => G (1, z)) (by fun_prop)
      (fun z w => by rw [hG, hG, hH1, hH1]) z 1]
    norm_num [hG0, he] at h1
    exact h1
  refine ⟨fun p => G (projIcc 0 1 zero_le_one ((p.2 + 1) / 2), p.1), by fun_prop, fun z b => ?_,
    fun z t ht => ?_⟩
  · cases b
    · simpa [Piece.sideSign] using hG0 z
    · simpa [Piece.sideSign] using hG1 z
  · rw [hG, hH, projIcc_of_mem _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    ring_nf

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {c : Circle × ℝ → N} {f : Bool → ℂ → M}
  {α : M → ℂ} {C : ℝ} [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- A smooth map on the filling agrees near the piece with a smooth one. -/
private theorem exists_contMDiff_eventually_eq (hQ : IsFilling ι γ P Q)
    (hα : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ α) :
    ∃ A : N → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ A ∧ ∀ x ∈ P.side, ∀ᶠ y in 𝓝 x, A y = α (ι y) := by
  obtain ⟨U, hU, hPU, -, hι, -⟩ := hQ.exists_nhds
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    hU.isClosed_compl P.isCompact_side.isClosed (disjoint_compl_left_iff_subset.2 hPU)
  refine ⟨fun y => χ y • α (ι y), fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ U
    · exact (χ.contMDiff x).smul ((hα _).comp x ((hι x hx).contMDiffAt (hU.mem_nhds hx)))
    · refine contMDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hχ0.filter_mono (nhds_le_nhdsSet hx)] with y hy
      rw [hy, zero_smul]
  · filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hx)] with y hy
    rw [hy, one_smul]

/-- On the edge the map of the piece is that of the filling turned by a smooth function that is
zero on the core. -/
theorem exists_annulusTurn (hQ : IsFilling ι γ P Q) (hc : IsOneCap ι P Q c f)
    (hα : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ α) (hn : ∀ x, 0 ≤ Q.height x → ‖α x‖ = 1)
    (hcap : ∀ b, ∀ w ∈ closedBall (0 : ℂ) 1, ∀ᶠ x in 𝓝 (f b w), α x = -1) {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc (-1) 1))
    (hθα : ∀ t ∈ Icc (-1 : ℝ) 1, (Circle.exp (θ t) : ℂ) = α (ι (c (1, t)))) (h1 : θ (-1) = θ 1) :
    ∃ W : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ W ∧ (∀ y ∈ coreEdge P c, W y = 0) ∧
      ∀ y ∈ P.edge, edgeMap ι c α y = α (ι y) * (Circle.exp (2 * π * W y) : ℂ) := by
  obtain ⟨hιc, hιi⟩ := continuousOn_injOn_side hQ
  have hI : Icc (-1 : ℝ) 1 ⊆ Icc (-2) 2 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hcc : ContinuousOn c (univ ×ˢ Icc (-1) 1) := hc.continuousOn.mono (prod_mono_right hI)
  have hci : InjOn c (univ ×ˢ Icc (-1) 1) := hc.injOn.mono (prod_mono_right hI)
  have hcE (z) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : c (z, t) ∈ P.edge :=
    hc.mapsTo ⟨trivial, hI ht⟩
  have hιn {y} (hy : y ∈ P.side) : ‖α (ι y)‖ = 1 := hn _ (hQ.subset (mem_image_of_mem ι hy))
  have hιa {y} (hy : y ∈ P.side) : ContinuousAt ι y := by
    obtain ⟨U, hU, hPU, -, hι, -⟩ := hQ.exists_nhds
    exact hι.continuousOn.continuousAt (hU.mem_nhds (hPU hy))
  -- at the ends of the annulus the map is minus one nearby
  have hend (z b) : ∀ᶠ y in 𝓝 (c (z, Piece.sideSign b)), α (ι y) = -1 := by
    obtain ⟨w, hw, hwz⟩ := (hc.rim_cap b).ge ⟨_, ⟨(z, Piece.sideSign b), ⟨trivial, rfl⟩, rfl⟩, rfl⟩
    exact (hιa (Piece.edge_subset_side (hc.mem_coreEdge z b).1)).eventually
      (hwz ▸ hcap b w (sphere_subset_closedBall hw))
  have hb {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (ht' : t ∉ Ioo (-1) 1) : ∃ b, Piece.sideSign b = t := by
    rcases ht.1.eq_or_lt with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, (not_lt.1 fun h' => ht' ⟨h, h'⟩).antisymm ht.2⟩
  -- the angle of the quotient on the annulus
  obtain ⟨Θ, hΘ, hΘ0, hΘα⟩ := exists_angle_annulus
    (g := fun p => -starRingEnd ℂ (α (ι (c p)))) (θ := fun t => π - θ t)
    ((Complex.continuous_conj.comp_continuousOn (hα.continuous.comp_continuousOn (hιc.comp hcc
      fun p hp => Piece.edge_subset_side (hcE p.1 hp.2)))).neg)
    (fun z t ht => by
      rw [norm_neg, RCLike.norm_conj, hιn (Piece.edge_subset_side (hcE z ht))])
    (fun z b => by rw [(hend z b).self_of_nhds]; simp) (continuousOn_const.sub hθ)
    (fun t ht => by
      rw [← hθα t ht, ← Circle.coe_inv_eq_conj, Circle.exp_sub, Circle.coe_div, Circle.coe_inv,
        Circle.coe_exp π, Complex.exp_pi_mul_I, neg_div, one_div]) (by rw [h1])
  -- it is smooth near the annulus
  set S : Set (Circle × ℝ) := univ ×ˢ Icc (-1) 1
  have hS : IsCompact S := isCompact_univ.prod isCompact_Icc
  have hK : IsCompact (c '' S) := hS.image_of_continuousOn hcc
  obtain ⟨A, hA, hAα⟩ := exists_contMDiff_eventually_eq hQ hα
  set β : N → ℂ := fun y => -starRingEnd ℂ (A y)
  have hβ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ β := (Complex.conjCLE.contDiff.contMDiff.comp hA).neg
  have hn1 (y) (hy : y ∈ c '' S) : ∀ᶠ x in 𝓝 y, ‖β x‖ = 1 := by
    obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hy
    have hs := Piece.edge_subset_side (hcE z ht)
    suffices ∀ᶠ x in 𝓝 (c (z, t)), ‖α (ι x)‖ = 1 by
      filter_upwards [this, hAα _ hs] with x hx hx'
      rw [norm_neg, RCLike.norm_conj, hx', hx]
    rcases lt_or_eq_of_le (show 0 ≤ Q.height _ from hQ.subset (mem_image_of_mem ι hs)) with h | h
    · filter_upwards [(hιa hs).eventually
        (Q.continuous_height.continuousAt.eventually (lt_mem_nhds h))] with x hx
      exact hn _ hx.le
    · rcases hc.cover _ h.symm with ⟨y, hy, hyz⟩ | ⟨b, w, hw, hwz⟩
      · obtain rfl := hιi (Piece.edge_subset_side hy.1) hs hyz
        obtain ⟨b, rfl⟩ := hb ht fun h => hy.2 ⟨_, ⟨trivial, h⟩, rfl⟩
        exact (hend z b).mono fun x hx => by rw [hx]; simp
      · exact ((hιa hs).eventually (hwz ▸ hcap b w (ball_subset_closedBall hw))).mono
          fun x hx => by rw [hx]; simp
  have hinv : LeftInvOn (invFunOn c S) c S := hci.leftInvOn_invFunOn
  have hβα {y} (hy : y ∈ P.side) : β y = -starRingEnd ℂ (α (ι y)) := by
    rw [← (hAα y hy).self_of_nhds]
  obtain ⟨τ, U, hU, -, hKU, hτ, hτΘ, hτβ⟩ := exists_contMDiff_angle_near hβ
    (isOpen_interior (s := {y | ‖β y‖ = 1})) hK (fun y hy => mem_interior_iff_mem_nhds.2 (hn1 y hy))
    (interior_subset (s := {y | ‖β y‖ = 1}))
    (hΘ.comp_continuousOn (continuousOn_invFunOn hS hcc hci)) (by
      rintro _ ⟨⟨z, t⟩, hp, rfl⟩
      rw [comp_apply, hinv hp, hΘα z t hp.2, hβα (Piece.edge_subset_side (hcE z hp.2))])
  -- and zero near the ends of the annulus
  set V := {y | ∀ᶠ x in 𝓝 y, τ x = 0}
  have hV : IsOpen V := isOpen_setOfPred_eventually_nhds
  have hVc (z b) : c (z, Piece.sideSign b) ∈ V := by
    have hp : (z, Piece.sideSign b) ∈ S := ⟨trivial, by cases b <;> norm_num [Piece.sideSign]⟩
    have hy := mem_image_of_mem c hp
    have h0 : τ (c (z, Piece.sideSign b)) = 0 := by
      rw [hτΘ hy, comp_apply, hinv hp, hΘ0]
    filter_upwards [hU.mem_nhds (hKU hy), hend z b, hAα _ (Piece.edge_subset_side (hcE z hp.2)),
      hτ.continuous.continuousAt.eventually (Ioo_mem_nhds (h0 ▸ neg_lt_zero.2 Real.pi_pos)
        (h0 ▸ Real.pi_pos))] with x hxU hxα hxA hxτ
    have h1 : Circle.exp (τ x) = 1 := Subtype.ext <| by
      rw [hτβ x hxU]
      simp only [β]
      rw [hxA, hxα]
      simp
    rw [← Circle.arg_exp hxτ.1 hxτ.2.le, h1]
    simp
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    (hc.isCompact_coreEdge.diff hV).isClosed (hK.diff hV).isClosed (by
      rw [disjoint_left]
      rintro _ ⟨hy, hyV⟩ ⟨⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩, -⟩
      obtain ⟨b, rfl⟩ := hb ht fun h => hy.2 ⟨_, ⟨trivial, h⟩, rfl⟩
      exact hyV (hVc z b))
  have h0 (y) (hy : y ∈ coreEdge P c) : χ y * τ y = 0 := by
    by_cases hyV : y ∈ V
    · rw [hyV.self_of_nhds, mul_zero]
    · rw [hχ0.self_of_nhdsSet y ⟨hy, hyV⟩, zero_mul]
  refine ⟨fun y => χ y * τ y / (2 * π), (χ.contMDiff.mul hτ).div_const _, fun y hy => ?_,
    fun y hy => ?_⟩
  · simp only [h0 y hy, zero_div]
  simp only [mul_div_cancel₀ _ Real.two_pi_pos.ne']
  rcases mem_coreEdge_or (c := c) hy with hy' | ⟨z, t, ht, rfl⟩
  · rw [edgeMap_of_mem hy', h0 y hy']
    simp
  · have hp : (z, t) ∈ S := ⟨trivial, Ioo_subset_Icc_self ht⟩
    have hy' := mem_image_of_mem c hp
    have hχτ : χ (c (z, t)) * τ (c (z, t)) = τ (c (z, t)) := by
      by_cases hyV : c (z, t) ∈ V
      · rw [hyV.self_of_nhds, mul_zero]
      · rw [hχ1.self_of_nhdsSet _ ⟨hy', hyV⟩, one_mul]
    have hs := Piece.edge_subset_side hy
    rw [edgeMap_annulus ht, hχτ, hτβ _ (hKU hy'), hβα hs, mul_neg, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hιn hs]
    simp

omit [T2Space N] [SigmaCompactSpace N] in
/-- The differentials of functions that agree on the zeros of `h` near a point differ there by a
multiple of that of `h`. -/
private theorem exists_mfderiv_eq_add {h f g : N → ℝ} {x : N}
    (hh : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ h x) (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f x)
    (hg : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ g x) (hx : h x = 0)
    (hne : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (he : ∀ᶠ y in 𝓝 x, h y = 0 → f y = g y) :
    ∃ a : ℝ, ∀ v, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v) =
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x v) +
        a * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x v) := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hd {f : N → ℝ} (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f x) :
      HasStrictFDerivAt (f ∘ e.symm) (fderiv ℝ (f ∘ e.symm) (e x)) (e x) := by
    refine ContDiffAt.hasStrictFDerivAt (n := ∞) (contMDiffAt_iff_contDiffAt.1 ?_) (by simp)
    exact ContMDiffAt.comp (e x) (by rwa [e.left_inv hxe]) ((contMDiffOn_chart_symm (I := 𝓡 3)
      (x := x)).contMDiffAt (e.open_target.mem_nhds (e.map_source hxe)))
  have hex : IsLocalExtrOn (fun z => f (e.symm z) - g (e.symm z))
      {z | (h ∘ e.symm) z = (h ∘ e.symm) (e x)} (e x) := by
    refine .inl ?_
    have h1 := (e.continuousAt_symm (e.map_source hxe)).eventually (by rwa [e.left_inv hxe])
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with z hz hz'
    simp only [comp_apply, e.left_inv hxe, hx] at hz
    simp only [e.left_inv hxe, he.self_of_nhds hx, hz' hz, sub_self, le_refl]
  obtain ⟨a, b, hab, h0⟩ :=
    hex.exists_multipliers_of_hasStrictFDerivAt_1d (hd hh) ((hd hf).fun_sub (hd hg))
  have h1 (v) : a * fderiv ℝ (h ∘ e.symm) (e x) v +
      b * (fderiv ℝ (f ∘ e.symm) (e x) v - fderiv ℝ (g ∘ e.symm) (e x) v) = 0 :=
    DFunLike.congr_fun h0 v
  have hD {f : N → ℝ} (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f x) :=
    Chartwise.mfderiv_eq_fderiv_chartAt (hf.mdifferentiableAt (by simp))
  have hb : b ≠ 0 := by
    rintro rfl
    have ha : a ≠ 0 := fun ha => hab (by rw [ha]; rfl)
    refine hne (ContinuousLinearMap.ext fun v => (hD hh v).trans ?_)
    have h2 := h1 v
    rw [zero_mul, add_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left ha
  have h2 (v) : fderiv ℝ (f ∘ e.symm) (e x) v = fderiv ℝ (g ∘ e.symm) (e x) v +
      -a / b * fderiv ℝ (h ∘ e.symm) (e x) v := by
    field_simp
    linear_combination h1 v
  refine ⟨-a / b, fun v => (hD hf v).trans ((h2 v).trans ?_)⟩
  exact (congrArg₂ (· + -a / b * ·) (hD hg v) (hD hh v)).symm

/-- A sheet of the filling that is minus one on the two discs gives one of the piece. -/
theorem exists_isSheet_edgeMap (hQ : IsFilling ι γ P Q) (hc : IsOneCap ι P Q c f)
    (hm : IsMatched ι P Q c f C) (hα : Q.IsSheet α)
    (hcap : ∀ b, ∀ w ∈ closedBall (0 : ℂ) 1, α (f b w) = -1) {W : N → ℝ}
    (hW : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ W)
    (hWα : ∀ y ∈ P.edge, edgeMap ι c α y = α (ι y) * (Circle.exp (2 * π * W y) : ℂ)) :
    ∃ (φ : N → ℂ) (u : N → ℝ), P.IsSheet φ ∧ Continuous u ∧ EqOn u W P.edge ∧
      (∀ x ∈ P.side, φ x = α (ι x) * (Circle.exp (2 * π * u x) : ℂ)) ∧
      EqOn φ (edgeMap ι c α) P.edge := by
  obtain ⟨U, hU, hPU, -, hι, hιd⟩ := hQ.exists_nhds
  obtain ⟨A, hA, hAα⟩ := exists_contMDiff_eventually_eq hQ hα.contMDiff
  set φ₀ : N → ℂ := fun y => A y * (Circle.exp (2 * π * W y) : ℂ)
  have hφ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ₀ := contMDiff_turn hA hW
  have hφ₀α {y} (hy : y ∈ P.side) : φ₀ y = α (ι y) * (Circle.exp (2 * π * W y) : ℂ) := by
    rw [← (hAα y hy).self_of_nhds]
  have hφ₀e {y} (hy : y ∈ P.edge) : φ₀ y = edgeMap ι c α y :=
    (hφ₀α (Piece.edge_subset_side hy)).trans (hWα y hy).symm
  have hend (z b) : edgeMap ι c α (c (z, Piece.sideSign b)) = -1 := by
    obtain ⟨w, hw, hwz⟩ := (hc.rim_cap b).ge ⟨_, ⟨(z, Piece.sideSign b), ⟨trivial, rfl⟩, rfl⟩, rfl⟩
    rw [edgeMap_of_mem (hc.mem_coreEdge z b), ← hwz, hcap b w (sphere_subset_closedBall hw)]
  have hcl : IsClosed (c '' (univ ×ˢ Icc (-1) 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn (hc.continuousOn.mono
      (prod_mono_right (Icc_subset_Icc (by norm_num) (by norm_num))))).isClosed
  -- near the rim the edge is in the core
  have hcore {x} (hx : P.height x = 0) (h1 : φ₀ x = 1) :
      ∀ᶠ y in 𝓝 x, P.height y = 0 → y ∈ coreEdge P c := by
    have hxc : x ∉ c '' (univ ×ˢ Icc (-1) 1) := by
      rintro ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
      have h2 : edgeMap ι c α (c (z, t)) = -1 := by
        rcases ht.1.eq_or_lt with rfl | h
        · exact hend z false
        · rcases ht.2.eq_or_lt with rfl | h'
          · exact hend z true
          · exact edgeMap_annulus ⟨h, h'⟩
      rw [hφ₀e hx, h2] at h1
      norm_num at h1
    filter_upwards [hcl.isOpen_compl.mem_nhds hxc] with y hy hy0
    exact ⟨hy0, fun h => hy (image_mono (prod_mono_right Ioo_subset_Icc_self) h)⟩
  have hP := P.isCompactSide.contMDiff
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ₀ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ₀
  have htr {x} (hx : P.height x = 0) (h1 : φ₀ x = 1) :
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (φ₀ y).im)) x) ∧
      (P.sign x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, (φ₀ y).im)) x)) := by
    have hxU := hPU (Piece.edge_subset_side hx)
    have hιx : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ι x := (hι x hxU).contMDiffAt (hU.mem_nhds hxU)
    have hco := hcore hx h1
    have hxc := hco.self_of_nhds hx
    have hα1 : α (ι x) = 1 := (edgeMap_of_mem hxc).symm.trans ((hφ₀e hx).symm.trans h1)
    have hQ0 : Q.height (ι x) = 0 := (hc.core x hxc).1
    have hk : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => Q.height (ι y)) x :=
      (Q.isCompactSide.contMDiff _).comp x hιx
    have hαi : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (α y).im :=
      Complex.imCLM.contDiff.contMDiff.comp hα.contMDiff
    have hi : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => (α (ι y)).im) x := (hαi _).comp x hιx
    obtain ⟨a, ha⟩ := exists_mfderiv_eq_add (hP x) hk (contMDiffAt_const (c := 0)) hx
      (P.isCompactSide.regular x hx) (hco.mono fun y hy hy0 => (hc.core y (hy hy0)).1)
    obtain ⟨b, hb⟩ := exists_mfderiv_eq_add (hP x) hi (hg x) hx (P.isCompactSide.regular x hx)
      (hco.mono fun y hy hy0 => by rw [hφ₀e hy0, edgeMap_of_mem (hy hy0)])
    have hcomp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : M → V}
        (hF : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ F) (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) F (ι x))) :
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) (F ∘ ι) x) := by
      rw [mfderiv_comp x ((hF _).mdifferentiableAt (by simp)) (hιx.mdifferentiableAt (by simp))]
      exact hs.comp (hιd x hxU).2
    have hs2 := hcomp (Q.isCompactSide.contMDiff.prodMk_space hαi) (hα.transverse _ hQ0 hα1)
    let D (f : N → ℝ) (v : TangentSpace (𝓡 3) x) : ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v
    have hpair {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : N → ℝ} {g : N → V}
        (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f x) (hg : ContMDiffAt (𝓡 3) 𝓘(ℝ, V) ∞ g x) (v) :=
      mfderiv_pair_apply (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)) v
    have ha' (v) : D (fun y => Q.height (ι y)) v = a * D P.height v :=
      (ha v).trans (by rw [mfderiv_const]; exact zero_add _)
    have ha0 : a ≠ 0 := by
      rintro rfl
      obtain ⟨v, hv⟩ := hs2 ((1 : ℝ), (0 : ℝ))
      have h2 := congrArg Prod.fst ((hpair hk hi v).symm.trans hv)
      exact zero_ne_one ((zero_mul _).symm.trans ((ha' v).symm.trans h2))
    refine ⟨?_, fun hs => ?_⟩
    · rintro ⟨r, t⟩
      obtain ⟨v, hv⟩ := hs2 ((a * r, t + b * r) : ℝ × ℝ)
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 ((hpair hk hi v).symm.trans hv)
      have h4 : D P.height v = r := mul_left_cancel₀ ha0 ((ha' v).symm.trans h2)
      refine ⟨v, (hpair (hP x) (hg x) v).trans (Prod.ext h4 ?_)⟩
      exact add_right_cancel ((hb v).symm.trans (h3.trans (congrArg (t + b * ·) h4.symm)))
    · have hσ0 : Q.sign (ι x) = 0 := (hQ.sign x hx hQ0).2.1 hs
      have hσ : (fun y => Q.sign (ι y)) =ᶠ[𝓝 x] C • P.sign :=
        hm.eventually_eq x hxc (.inl (by rw [hσ0, abs_zero]; exact zero_le_one))
      have hσD (v) : D (fun y => Q.sign (ι y)) v = C * D P.sign v :=
        DFunLike.congr_fun (hσ.mfderiv_eq.trans
          (const_smul_mfderiv (P.contMDiff_sign.mdifferentiable (by simp) x) C)) v
      have hsi : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => Q.sign (ι y)) x :=
        (Q.contMDiff_sign _).comp x hιx
      have hs3 := hcomp (Q.isCompactSide.contMDiff.prodMk_space (Q.contMDiff_sign.prodMk_space hαi))
        (hα.transverse_sutures _ hQ0 hσ0 hα1)
      rintro ⟨r, s, t⟩
      obtain ⟨v, hv⟩ := hs3 ((a * r, C * s, t + b * r) : ℝ × ℝ × ℝ)
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 ((hpair hk (hsi.prodMk_space hi) v).symm.trans hv)
      obtain ⟨h5, h6⟩ := Prod.ext_iff.1 ((hpair hsi hi v).symm.trans h3)
      have h4 : D P.height v = r := mul_left_cancel₀ ha0 ((ha' v).symm.trans h2)
      refine ⟨v, (hpair (hP x) ((P.contMDiff_sign x).prodMk_space (hg x)) v).trans
        (Prod.ext h4 ((hpair (P.contMDiff_sign x) (hg x) v).trans (Prod.ext ?_ ?_)))⟩
      · exact mul_left_cancel₀ (one_pos.trans_le hm.one_le).ne' ((hσD v).symm.trans h5)
      · exact add_right_cancel ((hb v).symm.trans (h6.trans (congrArg (t + b * ·) h4.symm)))
  obtain ⟨d, hd, hd0, hsheet⟩ := Piece.exists_isSheet_turn (P := P) hφ₀ (fun x hx => by
      rw [hφ₀α hx, norm_mul, hα.norm_eq_one _ (hQ.subset (mem_image_of_mem ι hx)),
        Circle.norm_coe, one_mul]) (fun x hx h1 => (htr hx h1).1)
    (fun x hx hs h1 => (htr hx h1).2 hs) (fun x hx => by
      have h1 := hφ₀e (P.filled_subset hx).1
      rw [← hc.zero] at hx
      obtain ⟨⟨z, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩ := hx
      rw [h1, edgeMap_annulus (by norm_num)]
      norm_num)
  refine ⟨_, fun y => W y + d y, hsheet, hW.continuous.add hd.continuous, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · simp only [(hd0 x hx).self_of_nhds, Pi.zero_apply, add_zero]
  · rw [hφ₀α hx, mul_add, Circle.exp_add, Circle.coe_mul, mul_assoc]
  · simp only [(hd0 x hx).self_of_nhds, Pi.zero_apply, mul_zero, Circle.exp_zero, Circle.coe_one,
      mul_one, hφ₀e hx]

end FurtherTheorems.ZeroSurgery
