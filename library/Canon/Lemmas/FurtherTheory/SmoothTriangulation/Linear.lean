/-
A patch is changed so that it is linear over a coordinate ball.
-/
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Interpolation
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Polyhedron
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Patches that are linear over a coordinate ball

Let a part of `M` be the graph of a map `g` of class `C¹`.  A patch of `M` that covers a
neighbourhood of a compact set `A` can be changed so that it still does and is, over a smaller part
of the graph, a linear map followed by `g`: replace the coordinates of the patch there by a
piecewise affine map near them.

## Main results

* `FurtherTheory.SmoothTriangulation.IsPatch.exists_linear`
-/

open Set Geometry Geometry.SimplicialComplex Metric Filter Topology PiecewiseLinear

namespace FurtherTheory.SmoothTriangulation

/-- A map of class `C¹` that vanishes for `w = 0` has a small Lipschitz constant along every small
perturbation `w` with a small Lipschitz constant. -/
theorem exists_forall_norm_sub_le {X W F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ψ : X × W → F} (hΨ : ContDiff ℝ 1 Ψ)
    (h0 : ∀ x, Ψ (x, 0) = 0) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ x ∈ closedBall (0 : X) R, ∀ y ∈ closedBall (0 : X) R, ∀ w w' : W, ‖w‖ ≤ ε →
      ‖w'‖ ≤ ε → ‖w - w'‖ ≤ ε * ‖x - y‖ → ‖Ψ (x, w) - Ψ (y, w')‖ ≤ η * ‖x - y‖ := by
  have hd : ∀ p, HasFDerivAt Ψ (fderiv ℝ Ψ p) p := fun p =>
    (hΨ.differentiable one_ne_zero p).hasFDerivAt
  have hcont : Continuous (fderiv ℝ Ψ) := hΨ.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : X) R).prod
    (isCompact_closedBall (0 : W) 1)).exists_bound_of_continuousOn hcont.continuousOn
  have hx : ∀ x w, HasFDerivAt (fun z => Ψ (z, w))
      ((fderiv ℝ Ψ (x, w)).comp (ContinuousLinearMap.inl ℝ X W)) x := fun x w =>
    (hd (x, w)).comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const w x))
  have hw : ∀ x w, HasFDerivAt (fun z => Ψ (x, z))
      ((fderiv ℝ Ψ (x, w)).comp (ContinuousLinearMap.inr ℝ X W)) w := fun x w =>
    (hd (x, w)).comp w ((hasFDerivAt_const x w).prodMk (hasFDerivAt_id w))
  have h1 : ∀ x, (fderiv ℝ Ψ (x, 0)).comp (ContinuousLinearMap.inl ℝ X W) = 0 := fun x =>
    (hx x 0).unique (by simpa only [h0] using hasFDerivAt_const (0 : F) x)
  have h2 : ∀ᶠ w : W in 𝓝 0, ∀ x ∈ closedBall (0 : X) R,
      ‖(fderiv ℝ Ψ (x, w)).comp (ContinuousLinearMap.inl ℝ X W)‖ < η / 2 :=
    (isCompact_closedBall 0 R).eventually_forall_of_forall_eventually fun x _ => by
      have h : Continuous fun z : W × X =>
          ‖(fderiv ℝ Ψ (z.2, z.1)).comp (ContinuousLinearMap.inl ℝ X W)‖ :=
        ((hcont.comp continuous_swap).clm_comp continuous_const).norm
      exact (h.tendsto (0, x)).eventually (gt_mem_nhds (by rw [h1, norm_zero]; exact half_pos hη))
  obtain ⟨δ, hδ, hδη⟩ := Metric.eventually_nhds_iff.1 h2
  have hC0 : 0 < |C| + 1 := by positivity
  refine ⟨min (min (δ / 2) 1) (η / (2 * (|C| + 1))), by positivity,
    fun x hxR y hyR w w' hwε hwε' hww' => ?_⟩
  have hwδ : ∀ z ∈ closedBall (0 : X) R,
      ‖(fderiv ℝ Ψ (z, w)).comp (ContinuousLinearMap.inl ℝ X W)‖ ≤ η / 2 := fun z hz =>
    (hδη (by
      rw [dist_zero_right]
      exact (hwε.trans ((min_le_left _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hδ))
      z hz).le
  have h3 : ‖Ψ (x, w) - Ψ (y, w)‖ ≤ η / 2 * ‖x - y‖ :=
    (convex_closedBall (0 : X) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hx z w).hasFDerivWithinAt) hwδ hyR hxR
  have hW : ∀ u : W, ‖u‖ ≤ min (min (δ / 2) 1) (η / (2 * (|C| + 1))) → u ∈ closedBall (0 : W) 1 :=
    fun u hu => mem_closedBall_zero_iff.2 (hu.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have h4 : ‖Ψ (y, w) - Ψ (y, w')‖ ≤ (|C| + 1) * ‖w - w'‖ :=
    (convex_closedBall (0 : W) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hw y z).hasFDerivWithinAt) (fun z hz => by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        refine (mul_le_of_le_one_right (norm_nonneg _)
          (ContinuousLinearMap.norm_inr_le_one ℝ X W)).trans ?_
        exact (hC (y, z) ⟨hyR, hz⟩).trans ((le_abs_self C).trans (by linarith)))
      (hW w' hwε') (hW w hwε)
  have h5 : (|C| + 1) * ‖w - w'‖ ≤ η / 2 * ‖x - y‖ := by
    refine (mul_le_mul_of_nonneg_left (hww'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (norm_nonneg _))) hC0.le).trans (le_of_eq ?_)
    field_simp
  calc ‖Ψ (x, w) - Ψ (y, w')‖ ≤ ‖Ψ (x, w) - Ψ (y, w)‖ + ‖Ψ (y, w) - Ψ (y, w')‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ η / 2 * ‖x - y‖ + η / 2 * ‖x - y‖ := add_le_add h3 (h4.trans h5)
    _ = η * ‖x - y‖ := by ring

/-- The identity plus a small contraction covers the centre of the ball. -/
theorem exists_add_eq {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {φ : E → E} {y : E}
    {δ : ℝ} (hδ : 0 ≤ δ) (h1 : ∀ u ∈ closedBall y δ, ‖φ u‖ ≤ δ)
    (h2 : ∀ u ∈ closedBall y δ, ∀ v ∈ closedBall y δ, ‖φ u - φ v‖ ≤ 1 / 2 * ‖u - v‖) :
    ∃ u ∈ closedBall y δ, u + φ u = y := by
  have hm : MapsTo (fun u => y - φ u) (closedBall y δ) (closedBall y δ) := fun u hu => by
    rw [mem_closedBall_iff_norm]
    simpa using h1 u hu
  obtain ⟨u, hu, hfix, -⟩ := ContractingWith.exists_fixedPoint' (K := 1 / 2)
    (f := fun u => y - φ u) isClosed_closedBall.isComplete hm
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => by
      simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm]
      rw [sub_sub_sub_cancel_left, norm_sub_rev]
      simpa using h2 u u.2 v v.2⟩ (mem_closedBall_self hδ) (edist_ne_top _ _)
  exact ⟨u, hu, by rw [← eq_sub_iff_add_eq]; exact hfix.symm⟩

/-- A neighbourhood of a compact set within `M` contains the balls of one radius within `M`. -/
theorem exists_pos_forall_inter_ball_subset {F : Type*} [PseudoMetricSpace F] {M A S : Set F}
    (hA : IsCompact A) (hS : ∀ m ∈ A, S ∈ 𝓝[M] m) : ∃ ρ > 0, ∀ m ∈ A, M ∩ ball m ρ ⊆ S := by
  choose! r hr hrS using fun m hm => Metric.mem_nhdsWithin_iff.1 (hS m hm)
  obtain ⟨ρ, hρ, h⟩ := lebesgue_number_lemma_of_metric hA (c := fun i : A => ball (i : F) (r i))
    (fun _ => isOpen_ball) fun m hm => mem_iUnion.2 ⟨⟨m, hm⟩, mem_ball_self (hr m hm)⟩
  refine ⟨ρ, hρ, fun m hm x hx => ?_⟩
  obtain ⟨i, hi⟩ := h m hm
  exact hrS i i.2 ⟨hi hx.2, hx.1⟩

/-- A map of class `C¹` of finite-dimensional spaces is Lipschitz on a compact set. -/
theorem exists_norm_sub_le_of_isCompact {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} (hf : ContDiff ℝ 1 f) {S : Set X}
    (hS : IsCompact S) : ∃ C ≥ 0, ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := hf.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
  exact ⟨C, C.2, fun x hx y hy => hC.norm_sub_le hx hy⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **A patch made linear over a coordinate ball.** -/
theorem IsPatch.exists_linear {M : Set F} {q n : ℕ} {K : SimplicialComplex ℝ (Fin q → ℝ)}
    {h : (Fin q → ℝ) → F} (H : IsPatch M K h) {A : Set F} (hA : IsCompact A)
    (hAh : ∀ m ∈ A, h '' K.space ∈ 𝓝[M] m) {g : (Fin n → ℝ) → F} (hg : ContDiff ℝ 1 g)
    {π : F →L[ℝ] Fin n → ℝ} (hπ : ∀ y, π (g y) = y) {y₀ : Fin n → ℝ} {r : ℝ} {V : Set F}
    (hV : IsOpen V) (hMV : M ∩ V = g '' ball y₀ r) {r' : ℝ} (hr : r' < r) :
    ∃ (q' : ℕ) (K' : SimplicialComplex ℝ (Fin q' → ℝ)) (h' : (Fin q' → ℝ) → F)
      (ℓ : (Fin q' → ℝ) →ₗ[ℝ] Fin n → ℝ), IsPatch M K' h' ∧ (∀ m ∈ A, h' '' K'.space ∈ 𝓝[M] m) ∧
      ∀ x ∈ K'.space, h' x ∈ g '' ball y₀ r' → h' x = g (ℓ x) := by
  obtain ⟨c, hc, hexp⟩ := H.expanding
  have hP : IsCompact K.space := isCompact_space_of_finite_faces H.finite
  obtain ⟨R, hPR⟩ := hP.isBounded.subset_closedBall 0
  -- the coordinates of the patch, and a cut-off function for the graph
  let f : (Fin q → ℝ) → Fin n → ℝ := fun x => π (h x)
  have hf : ContDiff ℝ 1 f := π.contDiff.comp H.contDiff
  obtain ⟨r₁, hr₁, hr₁r⟩ := exists_between hr
  have hgV : ∀ y ∈ ball y₀ r, g y ∈ M ∩ V := fun y hy => hMV ▸ mem_image_of_mem g hy
  obtain ⟨χ, hχ, hχ01, hχ1, C₀, hC₀, hC₀V, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
    ((isCompact_closedBall y₀ r₁).image hg.continuous) hV
    (image_subset_iff.2 fun y hy => (hgV y (closedBall_subset_ball hr₁r hy)).2)
  have hχ1' : ∀ y ∈ closedBall y₀ r₁, χ (g y) = 1 := fun y hy =>
    hχ1.self_of_nhdsSet _ (mem_image_of_mem g hy)
  have hgf : ∀ x ∈ K.space, h x ∈ V → g (f x) = h x ∧ f x ∈ ball y₀ r := fun x hx hxV => by
    have h1 : h x ∈ M ∩ V := ⟨H.mapsTo hx, hxV⟩
    rw [hMV] at h1
    obtain ⟨y, hy, hyx⟩ := h1
    have h2 : f x = y := by simp only [f, ← hyx, hπ]
    exact ⟨by rw [h2, hyx], by rwa [h2]⟩
  have hxC : ∀ x, χ (h x) ≠ 0 → h x ∈ C₀ := fun x hx => by_contra fun h => hx (hχ0 _ h)
  obtain ⟨r₂, hr₂r, hr₂⟩ := exists_lt_subset_ball
    ((hP.inter_right (hC₀.isClosed.preimage H.contDiff.continuous)).image hf.continuous).isClosed
    (image_subset_iff.2 fun x hx => (hgf x hx.1 (hC₀V hx.2)).2)
  obtain ⟨r₃, hr₂₃, hr₃⟩ := exists_between hr₂r
  -- the constants
  obtain ⟨G, hG, hgG⟩ := exists_norm_sub_le_of_isCompact hg (isCompact_closedBall y₀ r₃)
  have hχ' : ContDiff ℝ 1 χ := hχ.of_le (by exact_mod_cast le_top)
  obtain ⟨D, hD, hχD⟩ := exists_norm_sub_le_of_isCompact (hχ'.comp hg) (isCompact_closedBall y₀ r₃)
  obtain ⟨Λ, hΛ, hfΛ⟩ := exists_norm_sub_le_of_isCompact hf (isCompact_closedBall 0 R)
  obtain ⟨ρ, hρ, hAρ⟩ := exists_pos_forall_inter_ball_subset hA hAh
  let Ψ : (Fin q → ℝ) × (Fin n → ℝ) → F := fun p => g (f p.1 + χ (h p.1) • p.2) - g (f p.1)
  have hΨ : ContDiff ℝ 1 Ψ := (hg.comp ((hf.comp contDiff_fst).add
    (((hχ'.comp H.contDiff).comp contDiff_fst).smul contDiff_snd))).sub
      (hg.comp (hf.comp contDiff_fst))
  obtain ⟨ε₁, hε₁, hΨε⟩ := exists_forall_norm_sub_le hΨ (fun x => by simp [Ψ]) R (half_pos hc)
  have hlin : ∀ a b : ℝ, 0 < b → ∀ᶠ ε in 𝓝[>] (0 : ℝ), a * ε < b := fun a b hb =>
    nhdsWithin_le_nhds (((continuous_const.mul continuous_id).tendsto (0 : ℝ)).eventually
      (gt_mem_nhds (by simpa using hb)))
  obtain ⟨ε, ⟨⟨⟨⟨hεε₁, hεr₃⟩, hεr₁⟩, hεG⟩, hεD⟩, hε⟩ := ((((((hlin 1 ε₁ hε₁).and
    (hlin 1 (r₃ - r₂) (sub_pos.2 hr₂₃))).and (hlin 1 (r₁ - r') (sub_pos.2 hr₁))).and
    (hlin G (ρ / 2) (half_pos hρ))).and (hlin (D + G / c) (1 / 2) (by norm_num))).and
    self_mem_nhdsWithin).exists
  rw [one_mul] at hεε₁ hεr₃ hεr₁
  -- the piecewise affine coordinates and the new patch
  obtain ⟨L, hLsel, hLε, hLlip⟩ := exists_isAffineSelectionOn_near hf R hε
  let h₁ : (Fin q → ℝ) × (Fin n → ℝ) → F := fun p => h p.1 + Ψ (p.1, p.2 - f p.1)
  have hh₁ : ContDiff ℝ 1 h₁ := (H.contDiff.comp contDiff_fst).add
    (hΨ.comp (contDiff_fst.prodMk (contDiff_snd.sub (hf.comp contDiff_fst))))
  let j : (Fin q → ℝ) → (Fin q → ℝ) × (Fin n → ℝ) := fun x => (x, L x)
  have hχle : ∀ (z : F) (w : Fin n → ℝ), ‖χ z • w‖ ≤ ‖w‖ := fun z w => by
    rw [norm_smul, Real.norm_of_nonneg (hχ01 z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 z).2
  have hk0 : ∀ x, χ (h x) = 0 → h₁ (j x) = h x := fun x hx => by simp [h₁, j, Ψ, hx]
  have hk1 : ∀ x ∈ K.space, χ (h x) ≠ 0 → h₁ (j x) = g (f x + χ (h x) • (L x - f x)) ∧
      f x + χ (h x) • (L x - f x) ∈ ball y₀ r := fun x hx hx0 => by
    have h1 := hr₂ (mem_image_of_mem f ⟨hx, hxC x hx0⟩)
    refine ⟨by simp [h₁, j, Ψ, (hgf x hx (hC₀V (hxC x hx0))).1], ?_⟩
    rw [mem_ball_iff_norm] at h1 ⊢
    calc ‖f x + χ (h x) • (L x - f x) - y₀‖ = ‖f x - y₀ + χ (h x) • (L x - f x)‖ := by
          congr 1; abel
      _ ≤ ‖f x - y₀‖ + ‖L x - f x‖ := (norm_add_le _ _).trans (by gcongr; exact hχle _ _)
      _ < r := by linarith [hLε x (hPR hx)]
  have hLΛ : ∀ x ∈ K.space, ∀ y ∈ K.space, ‖L x - L y‖ ≤ (Λ + ε) * ‖x - y‖ := fun x hx y hy => by
    have h := norm_add_le (L x - f x - (L y - f y)) (f x - f y)
    rw [show L x - f x - (L y - f y) + (f x - f y) = L x - L y by abel] at h
    linarith [hLlip x (hPR hx) y (hPR hy), hfΛ x (hPR hx) y (hPR hy)]
  have hjP : IsCompactPolyhedron (j '' K.space) :=
    isCompactPolyhedron_image ⟨K, H.finite, rfl⟩ (continuousOn_id.prodMk
      (LipschitzOnWith.of_dist_le' (by simpa only [dist_eq_norm] using hLΛ)).continuousOn)
      ((isAffineSelectionOn_affine (AffineMap.id ℝ _) _).prodMk (hLsel.mono hPR))
      fun x _ y _ hxy => congrArg Prod.fst hxy
  have hjM : MapsTo h₁ (j '' K.space) M := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hx0 : χ (h x) = 0
    · rw [hk0 x hx0]
      exact H.mapsTo hx
    · rw [(hk1 x hx hx0).1]
      exact (hgV _ (hk1 x hx hx0).2).1
  have hjexp : ∀ x ∈ j '' K.space, ∀ y ∈ j '' K.space,
      c / 2 / (1 + Λ + ε) * ‖x - y‖ ≤ ‖h₁ x - h₁ y‖ := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h1 : ‖j x - j y‖ ≤ (1 + Λ + ε) * ‖x - y‖ := by
      refine max_le ?_ ((hLΛ x hx y hy).trans ?_)
      · exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
      · exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h2 := hΨε x (hPR hx) y (hPR hy) (L x - f x) (L y - f y) ((hLε x (hPR hx)).trans hεε₁.le)
      ((hLε y (hPR hy)).trans hεε₁.le) ((hLlip x (hPR hx) y (hPR hy)).trans
        (mul_le_mul_of_nonneg_right hεε₁.le (norm_nonneg _)))
    have h3 := norm_sub_le (h₁ (j x) - h₁ (j y)) (Ψ (x, L x - f x) - Ψ (y, L y - f y))
    rw [show h₁ (j x) - h₁ (j y) - (Ψ (x, L x - f x) - Ψ (y, L y - f y)) = h x - h y by
      simp only [h₁, j]; abel] at h3
    have h4 := hexp x hx y hy
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (x - y), norm_nonneg (h₁ (j x) - h₁ (j y))]
  -- the new patch covers what the old one does, by the fixed point theorem
  have hcover : ∀ m ∈ A, M ∩ ball m (ρ / 2) ⊆ (h₁ ∘ j) '' K.space := by
    rintro m hm m' ⟨hm'M, hm'⟩
    obtain ⟨x', hx', rfl⟩ := hAρ m hm ⟨hm'M, ball_subset_ball (half_le_self hρ.le) hm'⟩
    by_cases hx0 : χ (h x') = 0
    · exact ⟨x', hx', hk0 x' hx0⟩
    have hgx := (hgf x' hx' (hC₀V (hxC x' hx0))).1
    have hfx := hr₂ (mem_image_of_mem f ⟨hx', hxC x' hx0⟩)
    have hB : closedBall (f x') ε ⊆ closedBall y₀ r₃ := closedBall_subset_closedBall' (by
      linarith [mem_ball.1 hfx])
    choose! k hkP hk using fun u (hu : u ∈ closedBall (f x') ε) => hAρ m hm (a := g u)
      ⟨(hgV u (closedBall_subset_ball hr₃ (hB hu))).1, by
        have h1 := hgG u (hB hu) (f x') (hB (mem_closedBall_self hε.le))
        rw [hgx] at h1
        rw [mem_closedBall_iff_norm] at hu
        rw [mem_ball_iff_norm] at hm' ⊢
        linarith [norm_sub_le_norm_sub_add_norm_sub (g u) (h x') m, mul_le_mul_of_nonneg_left hu hG]⟩
    have hfk : ∀ u ∈ closedBall (f x') ε, f (k u) = u := fun u hu => by
      simp only [f, hk u hu, hπ]
    obtain ⟨u, hu, huy⟩ := exists_add_eq (φ := fun u => χ (g u) • (L (k u) - f (k u))) (y := f x')
      hε.le (fun u hu => (hχle _ _).trans (hLε _ (hPR (hkP u hu)))) fun u hu v hv => by
        have h1 : ‖k u - k v‖ ≤ G / c * ‖u - v‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
          refine (hexp _ (hkP u hu) _ (hkP v hv)).trans ?_
          rw [hk u hu, hk v hv]
          exact hgG u (hB hu) v (hB hv)
        have h2 := hLlip _ (hPR (hkP u hu)) _ (hPR (hkP v hv))
        have h3 : ‖χ (g u) - χ (g v)‖ ≤ D * ‖u - v‖ := hχD u (hB hu) v (hB hv)
        calc _ = ‖(χ (g u) - χ (g v)) • (L (k u) - f (k u)) +
              χ (g v) • (L (k u) - f (k u) - (L (k v) - f (k v)))‖ := by congr 1; module
          _ ≤ D * ‖u - v‖ * ε + ε * (G / c * ‖u - v‖) := by
              refine (norm_add_le _ _).trans (add_le_add ?_ ((hχle _ _).trans (h2.trans
                (mul_le_mul_of_nonneg_left h1 hε.le))))
              rw [norm_smul]
              exact mul_le_mul h3 (hLε _ (hPR (hkP u hu))) (norm_nonneg _) (by positivity)
          _ = (D + G / c) * ε * ‖u - v‖ := by ring
          _ ≤ 1 / 2 * ‖u - v‖ := mul_le_mul_of_nonneg_right hεD.le (norm_nonneg _)
    refine ⟨k u, hkP u hu, ?_⟩
    simp only [hfk u hu] at huy
    by_cases hu0 : χ (h (k u)) = 0
    · rw [hk u hu] at hu0
      rw [hu0, zero_smul, add_zero] at huy
      rw [Function.comp_apply, hk0 _ (by rwa [hk u hu]), hk u hu, huy, hgx]
    · rw [Function.comp_apply, (hk1 _ (hkP u hu) hu0).1, hfk u hu, hk u hu, huy, hgx]
  obtain ⟨q', K', e, H', hK'⟩ := exists_isPatch hjP hh₁ hjM (by positivity) hjexp
  refine ⟨q', K', h₁ ∘ e, (LinearMap.snd ℝ _ _).comp e.toLinearMap, H', fun m hm => ?_,
    fun x hx hxg => ?_⟩
  · rw [image_comp, hK', ← image_comp]
    exact Metric.mem_nhdsWithin_iff.2 ⟨ρ / 2, half_pos hρ, inter_comm M _ ▸ hcover m hm⟩
  · obtain ⟨x₀, hx₀, hx₀e⟩ := hK' ▸ mem_image_of_mem e hx
    obtain ⟨y, hy, hyg⟩ := hxg
    have hℓ : (LinearMap.snd ℝ (Fin q → ℝ) (Fin n → ℝ)).comp e.toLinearMap x = L x₀ :=
      congrArg Prod.snd hx₀e.symm
    rw [hℓ]
    rw [Function.comp_apply, ← hx₀e] at hyg ⊢
    have hy₁ : χ (g y) = 1 := hχ1' y (ball_subset_closedBall (ball_subset_ball hr₁.le hy))
    by_cases hx0 : χ (h x₀) = 0
    · rw [hk0 x₀ hx0] at hyg
      rw [hyg, hx0] at hy₁
      exact absurd hy₁ zero_ne_one
    · rw [(hk1 x₀ hx₀ hx0).1] at hyg ⊢
      have hyu : y = f x₀ + χ (h x₀) • (L x₀ - f x₀) := by rw [← hπ y, hyg, hπ]
      have hf₁ : f x₀ ∈ closedBall y₀ r₁ := by
        rw [mem_closedBall_iff_norm]
        rw [mem_ball_iff_norm, hyu] at hy
        have h1 := norm_sub_le (f x₀ + χ (h x₀) • (L x₀ - f x₀) - y₀) (χ (h x₀) • (L x₀ - f x₀))
        rw [show f x₀ + χ (h x₀) • (L x₀ - f x₀) - y₀ - χ (h x₀) • (L x₀ - f x₀) = f x₀ - y₀ by
          abel] at h1
        linarith [hχle (h x₀) (L x₀ - f x₀), hLε x₀ (hPR hx₀)]
      have h1 := hχ1' _ hf₁
      rw [(hgf x₀ hx₀ (hC₀V (hxC x₀ hx0))).1] at h1
      rw [h1, one_smul, add_sub_cancel]

end FurtherTheory.SmoothTriangulation
