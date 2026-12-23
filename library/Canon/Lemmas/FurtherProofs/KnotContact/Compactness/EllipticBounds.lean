/-
A bounded gradient bounds all derivatives of holomorphic curves with edges on a conical Lagrangian.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Ambient
import Canon.Lemmas.FloerAnalysis.REG.InteriorBootstrap
import Canon.Lemmas.KnotContact.StripMap
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.FamilyBounds

/-!
# Elliptic bounds

Holomorphic curves for the members of a family of targets, with values in a compact set of non-zero
covectors and with a bounded gradient, have bounded derivatives of every order, up to the edge.

## Main results

* `KnotContact.Compactness.IsFamily.exists_norm_iteratedFDerivWithin_le`: the bounds.
-/

open Set Filter Topology Metric
open scoped ContDiff
open FloerAnalysis

noncomputable section

namespace KnotContact.Compactness

variable {𝒯 : Set Target} {L : Set Phase} {S : Set ℂ} {K : Set Phase}

/-! ### Coordinates of the plane -/

/-- The coordinates `(s, t)` of the point `t + s i`. -/
def planeEquiv : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans Complex.equivRealProdCLM.symm

theorem planeEquiv_apply (ζ : ℝ × ℝ) : planeEquiv ζ = ζ.2 + ζ.1 * Complex.I :=
  Complex.equivRealProd_symm_apply _

theorem planeEquiv_symm_apply (w : ℂ) : planeEquiv.symm w = (w.im, w.re) :=
  rfl

theorem norm_planeEquiv_le (ζ : ℝ × ℝ) : ‖planeEquiv ζ‖ ≤ 2 * ‖ζ‖ := by
  rw [planeEquiv_apply]
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_fst_le ζ
  have h2 := norm_snd_le ζ
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
  linarith

theorem ofReal_mem_frontier_upperHalf (t : ℝ) : (t : ℂ) ∈ frontier upperHalf := by
  rw [upperHalf, Complex.frontier_setOfPred_le_im]
  exact Complex.ofReal_im t

/-- Bounds for the derivatives of a map in the coordinates give bounds for the map. -/
theorem norm_iteratedFDerivWithin_le_of_plane {R : Set (ℝ × ℝ)} {U : Set ℂ} {u : ℂ → Phase}
    {c z : ℂ} (hS : UniqueDiffOn ℝ S) (hR : UniqueDiffOn ℝ R) (hU : IsOpen U)
    (hUR : ∀ w ∈ S ∩ U, planeEquiv.symm (w - c) ∈ R)
    (hg : ContDiffOn ℝ ∞ (fun ζ => u (c + planeEquiv ζ)) R) (hz : z ∈ S ∩ U) {k : ℕ} {C : ℝ}
    (hC : ∀ j ≤ k, ‖iteratedFDerivWithin ℝ j (fun ζ => u (c + planeEquiv ζ)) R
      (planeEquiv.symm (z - c))‖ ≤ C) :
    ‖iteratedFDerivWithin ℝ k u S z‖ ≤
      k.factorial * C * ‖(planeEquiv.symm : ℂ →L[ℝ] ℝ × ℝ)‖ ^ k := by
  have h (w : ℂ) : -planeEquiv.symm c + (planeEquiv.symm : ℂ →L[ℝ] ℝ × ℝ) w =
      planeEquiv.symm (w - c) := by
    rw [map_sub, neg_add_eq_sub]
    rfl
  have heq : u = fun w => (fun ζ => u (c + planeEquiv ζ))
      (-planeEquiv.symm c + (planeEquiv.symm : ℂ →L[ℝ] ℝ × ℝ) w) := by
    funext w
    simp
  rw [← iteratedFDerivWithin_inter_open hU hz.2, heq]
  refine norm_iteratedFDerivWithin_comp_affine_le hg hR (hS.inter hU) _ _ (fun w hw => ?_) le_rfl hz
    fun j hj => ?_
  · simpa only [h] using hUR w hw
  · simpa only [h] using hC j hj

/-- A curve in the coordinates, at a point off the edges. -/
theorem IsCurve.hasFDerivAt_plane {J : Phase → Phase →L[ℝ] Phase} {D : Set ℂ} {u : ℂ → Phase}
    (hu : IsCurve J L S D u) {c : ℂ} {ζ : ℝ × ℝ} (hζ : c + planeEquiv ζ ∈ D)
    (hS : S ∈ 𝓝 (c + planeEquiv ζ)) :
    HasFDerivAt (fun ζ => u (c + planeEquiv ζ))
      ((fderivWithin ℝ u S (c + planeEquiv ζ)).comp (planeEquiv : ℝ × ℝ →L[ℝ] ℂ)) ζ := by
  rw [fderivWithin_of_mem_nhds hS]
  have h1 := ((hu.contDiffOn.contDiffAt (inter_mem (hu.isOpen.mem_nhds hζ) hS)).differentiableAt
    (by simp)).hasFDerivAt
  exact h1.comp ζ ((planeEquiv : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.const_add c)

/-- The equation of a curve in the coordinates. -/
theorem IsCurve.equation_plane {J : Phase → Phase →L[ℝ] Phase} {D : Set ℂ} {u : ℂ → Phase}
    (hu : IsCurve J L S D u) (hJ : ∀ x ∈ punctured, ∀ v, J x (J x v) = -v) {w : ℂ}
    (hw : w ∈ D ∩ S) :
    fderivWithin ℝ u S w (planeEquiv (1, 0)) - J (u w) (fderivWithin ℝ u S w (planeEquiv (0, 1))) =
      0 := by
  have h1 : planeEquiv (1, 0) = Complex.I := by simp [planeEquiv_apply]
  have h2 : planeEquiv (0, 1) = 1 := by simp [planeEquiv_apply]
  rw [h1, h2, eq_neg_of_add_eq_zero_left (hu.holomorphic w hw), map_neg, hJ _ (hu.mapsTo hw)]
  simp

/-- The differential of a curve is bounded by its gradient in the cylindrical metric. -/
theorem norm_fderivWithin_le_gradientSize {u : ℂ → Phase} {z : ℂ} (h : u z ∈ punctured) :
    ‖fderivWithin ℝ u S z‖ ≤ (1 + ‖(u z).2‖) * gradientSize S u z := by
  set A := fderivWithin ℝ u S z with hA
  have hp : 0 < ‖(u z).2‖ := norm_pos_iff.2 h
  set a := ‖(ContinuousLinearMap.fst ℝ Space Space).comp A‖ with ha
  set b := ‖(ContinuousLinearMap.snd ℝ Space Space).comp A‖ with hb
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have h1 : (1 + ‖(u z).2‖) * gradientSize S u z =
      a + b + (‖(u z).2‖ * a + ‖(u z).2‖⁻¹ * b) := by
    rw [gradientSize]
    field_simp
    ring
  rw [h1]
  refine A.opNorm_le_bound (by positivity) fun v => ?_
  have h2 : ‖(A v).1‖ ≤ a * ‖v‖ := ((ContinuousLinearMap.fst ℝ Space Space).comp A).le_opNorm v
  have h3 : ‖(A v).2‖ ≤ b * ‖v‖ := ((ContinuousLinearMap.snd ℝ Space Space).comp A).le_opNorm v
  have h4 : 0 ≤ (‖(u z).2‖ * a + ‖(u z).2‖⁻¹ * b) * ‖v‖ := by positivity
  have h5 : 0 ≤ a * ‖v‖ := by positivity
  have h6 : 0 ≤ b * ‖v‖ := by positivity
  rw [Prod.norm_def]
  exact max_le (by linarith) (by linarith)

/-- The structures of a family have bounded derivatives on bounded open sets. -/
theorem IsFamily.hasUniformDerivBounds_acs (h : IsFamily 𝒯) {ι : Type*} {T : ι → Target}
    (hT : ∀ i, T i ∈ 𝒯) {U : Set Phase} (hU : IsOpen U) (hUK : U ⊆ K) (hK : IsCompact K)
    (hK' : K ⊆ punctured) : HasUniformDerivBounds ⊤ (fun i => (T i).acs) U := by
  refine ⟨fun i => (h.contDiffOn_acs _ (hT i)).mono (hUK.trans hK'), fun k _ => ?_⟩
  obtain ⟨C, hC⟩ := h.exists_norm_iteratedFDeriv_le hK hK' k
  refine ⟨C, fun i x hx => ?_⟩
  rw [iteratedFDerivWithin_of_isOpen k hU hx]
  exact (hC _ (hT i) x (hUK hx)).1

theorem IsCurve.differentiableWithinAt {J : Phase → Phase →L[ℝ] Phase} {D : Set ℂ} {u : ℂ → Phase}
    (hu : IsCurve J L S D u) {w : ℂ} (hw : w ∈ D ∩ S) : DifferentiableWithinAt ℝ u S w := by
  have h := hu.contDiffOn.differentiableOn (by simp) w hw
  rwa [inter_comm, differentiableWithinAt_inter (hu.isOpen.mem_nhds hw.1)] at h

/-- A curve with bounded differential on a ball of a convex domain is Lipschitz there. -/
theorem IsCurve.norm_sub_le {J : Phase → Phase →L[ℝ] Phase} {u : ℂ → Phase} {c : ℂ} {δ M : ℝ}
    (hu : IsCurve J L S (ball c δ) u) (hS : Convex ℝ S)
    (hM : ∀ y ∈ ball c δ ∩ S, ‖fderivWithin ℝ u S y‖ ≤ M) {w w' : ℂ} (hw : w ∈ ball c δ ∩ S)
    (hw' : w' ∈ ball c δ ∩ S) : ‖u w' - u w‖ ≤ M * ‖w' - w‖ :=
  ((convex_ball c δ).inter hS).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun _ hy => (hu.differentiableWithinAt hy).hasFDerivWithinAt.mono inter_subset_right) hM hw hw'

/-! ### Charts that straighten the edges -/

/-- A function that is positive on a compact part of one fibre is bounded below on the fibres
nearby. -/
theorem exists_pos_eventually_le {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {Z : Set Y} (hZ : IsCompact Z) {p : Y → X} (hp : Continuous p)
    {F : Y → ℝ} (hF : ContinuousOn F Z) {x : X} (h : ∀ y ∈ Z, p y = x → 0 < F y) :
    ∃ η > 0, ∀ᶠ x' in 𝓝 x, ∀ y ∈ Z, p y = x' → η ≤ F y := by
  obtain ⟨η, hη, h1⟩ := (hZ.inter_right (isClosed_singleton.preimage hp)).exists_forall_le'
    (hF.mono inter_subset_left) (a := 0) fun y hy => h y hy.1 hy.2
  have h2 : IsCompact (Z ∩ F ⁻¹' Iic (η / 2)) := hZ.of_isClosed_subset
    (hF.preimage_isClosed_of_isClosed hZ.isClosed isClosed_Iic) inter_subset_left
  have h3 : x ∉ p '' (Z ∩ F ⁻¹' Iic (η / 2)) := by
    rintro ⟨y, ⟨hy, hy'⟩, hyx⟩
    have := (h1 y ⟨hy, hyx⟩).trans hy'
    linarith
  refine ⟨η / 2, half_pos hη, mem_of_superset ((h2.image hp).isClosed.isOpen_compl.mem_nhds h3)
    fun x' hx' y hy hyx => (not_le.1 fun hle => hx' ⟨y, ⟨hy, hle⟩, hyx⟩).le⟩

/-- The structure `J` in the chart `φ`. -/
def chartStructure (φ : OpenPartialHomeomorph Phase Phase) (J : Phase → Phase →L[ℝ] Phase)
    (y : Phase) : Phase →L[ℝ] Phase :=
  (fderiv ℝ φ (φ.symm y)).comp ((J (φ.symm y)).comp (fderiv ℝ φ.symm y))

variable {φ : OpenPartialHomeomorph Phase Phase} {V : Submodule ℝ Phase} {x : Phase}

theorem chartStructure_apply_apply (hφ : ContDiffOn ℝ ∞ φ φ.source)
    (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target) {J : Phase → Phase →L[ℝ] Phase} {y : Phase}
    (hy : y ∈ φ.target) (hJ : ∀ v, J (φ.symm y) (J (φ.symm y) v) = -v) (v : Phase) :
    chartStructure φ J y (chartStructure φ J y v) = -v := by
  have h1 (w : Phase) : fderiv ℝ φ.symm y (fderiv ℝ φ (φ.symm y) w) = w := by
    have := fderiv_symm_fderiv hφ hφ' (φ.map_target hy) w
    rwa [φ.right_inv hy] at this
  have h2 (w : Phase) : fderiv ℝ φ (φ.symm y) (fderiv ℝ φ.symm y w) = w :=
    fderiv_symm_fderiv (φ := φ.symm) hφ' hφ hy w
  simp only [chartStructure, ContinuousLinearMap.comp_apply, h1, hJ, map_neg, h2]

theorem chartStructure_fderiv (hφ : ContDiffOn ℝ ∞ φ φ.source)
    (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target) (J : Phase → Phase →L[ℝ] Phase) (hx : x ∈ φ.source)
    (v : Phase) : chartStructure φ J (φ x) (fderiv ℝ φ x v) = fderiv ℝ φ x (J x v) := by
  simp only [chartStructure, φ.left_inv hx, ContinuousLinearMap.comp_apply,
    fderiv_symm_fderiv hφ hφ' hx]

/-- In a chart that straightens the cone to a subspace, the tangent spaces of the cone are totally
real, uniformly near a point. -/
theorem IsFamily.exists_injective_bound (h : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hs : φ.source ⊆ punctured) (hφ : ContDiffOn ℝ ∞ φ φ.source)
    (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target) (hV : ∀ y ∈ φ.source, (y ∈ L ↔ φ y ∈ V))
    {P : Phase →L[ℝ] Phase} (hP : ∀ v, P v = 0 → v ∈ V) (hx : x ∈ φ.source) (hxL : x ∈ L) :
    ∃ c : ℝ, ∃ r > 0, closedBall (φ x) r ⊆ φ.target ∧ ∀ T ∈ 𝒯, ∀ y ∈ closedBall (φ x) r, ∀ v,
      ‖v‖ ≤ c * (‖P v‖ + ‖P (chartStructure φ T.acs y v)‖) := by
  obtain ⟨r₀, hr₀, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (φ.open_target.mem_nhds (φ.map_source hx))
  have hK : IsCompact (φ.symm '' closedBall (φ x) r₀) :=
    (isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hball)
  have hKs : φ.symm '' closedBall (φ x) r₀ ⊆ φ.source :=
    image_subset_iff.2 fun y hy => φ.map_target (hball hy)
  set Z := ((fun q : Target × Phase => (q.2, q.1.acs q.2)) ''
    𝒯 ×ˢ (φ.symm '' closedBall (φ x) r₀)) ×ˢ sphere (0 : Phase) 1 with hZ
  have hmem : ∀ p ∈ Z, p.1.1 ∈ φ.source := by
    rintro ⟨_, v⟩ ⟨⟨⟨T, y⟩, ⟨hT, hy⟩, rfl⟩, hv⟩
    exact hKs hy
  obtain ⟨η, hη, h1⟩ := exists_pos_eventually_le (x := x) (Z := Z)
    ((h.isCompact_acs hK (hKs.trans hs)).prod (isCompact_sphere (0 : Phase) 1))
    (p := fun p => p.1.1) (by fun_prop)
    (F := fun p => ‖P p.2‖ + ‖P (fderiv ℝ φ p.1.1 (p.1.2 (fderiv ℝ φ.symm (φ p.1.1) p.2)))‖)
    (by
      have h2 := (hφ.continuousOn_fderiv_of_isOpen φ.open_source (by simp)).comp
        (f := fun p : (Phase × (Phase →L[ℝ] Phase)) × Phase => p.1.1) (by fun_prop) hmem
      have h3 := (hφ'.continuousOn_fderiv_of_isOpen φ.open_target (by simp)).comp
        (φ.continuousOn.comp (f := fun p : (Phase × (Phase →L[ℝ] Phase)) × Phase => p.1.1)
          (by fun_prop) hmem) fun p hp => φ.map_source (hmem p hp)
      have h4 := h2.clm_apply ((continuous_fst.snd.continuousOn).clm_apply
        (h3.clm_apply continuous_snd.continuousOn))
      exact (P.continuous.comp continuous_snd).norm.continuousOn.add
        (P.continuous.comp_continuousOn h4).norm) (by
      rintro ⟨_, v⟩ ⟨⟨⟨T, y⟩, ⟨hT, hy⟩, rfl⟩, hv⟩ hyx
      obtain rfl : y = x := hyx
      refine (by positivity : (0 : ℝ) ≤ _).lt_of_ne' fun h0 => ?_
      obtain ⟨h2, h3⟩ := (add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)).1 h0
      have h4 : fderiv ℝ φ y (fderiv ℝ φ.symm (φ y) v) = v := by
        have := fderiv_symm_fderiv (φ := φ.symm) hφ' hφ (φ.map_source hx) v
        rwa [φ.left_inv hx] at this
      have h5 := hL.liouvillePairing_eq_zero hφ hφ' hV hx hxL
        (h4.symm ▸ hP _ (norm_eq_zero.1 h2)) (hP _ (norm_eq_zero.1 h3))
      refine (h.liouvillePairing_pos T hT y (hs hx) _ fun h6 => ?_).ne' h5
      rw [h6, map_zero] at h4
      simp [← h4] at hv)
  obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
    ((φ.continuousAt_symm (φ.map_source hx)).eventually (by rwa [φ.left_inv hx]))
    (closedBall_mem_nhds (φ x) hr₀))
  refine ⟨η⁻¹, r, hr, fun y hy => hball (hr' hy).2, fun T hT y hy v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have h2 := (hr' hy).1 ((φ.symm y, T.acs (φ.symm y)), ‖v‖⁻¹ • v)
    ⟨mem_image_of_mem (fun q : Target × Phase => (q.2, q.1.acs q.2))
      (mk_mem_prod hT (mem_image_of_mem _ (hr' hy).2)), by simp [norm_smul, hv]⟩ rfl
  simp only [φ.right_inv (hball (hr' hy).2), map_smul, norm_smul, norm_inv, norm_norm,
    ← mul_add] at h2
  rw [le_inv_mul_iff₀ (norm_pos_iff.2 hv)] at h2
  rw [le_inv_mul_iff₀ hη, mul_comm]
  exact h2

/-- The structures of a family, read in a chart, have bounded derivatives. -/
theorem IsFamily.hasUniformDerivBounds_chart (h : IsFamily 𝒯) {ι : Type*} {T : ι → Target}
    (hT : ∀ i, T i ∈ 𝒯) (hs : φ.source ⊆ punctured) (hφ : ContDiffOn ℝ ∞ φ φ.source)
    (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target) {y : Phase} {r : ℝ} (hr : closedBall y r ⊆ φ.target) :
    HasUniformDerivBounds ⊤ (fun i => chartStructure φ (T i).acs) (ball y r) := by
  have hK : IsCompact (closedBall y r) := isCompact_closedBall y r
  have ht := φ.open_target.uniqueDiffOn (𝕜 := ℝ)
  have hb : UniqueDiffOn ℝ (ball y r) := isOpen_ball.uniqueDiffOn
  have h1 : HasUniformDerivBounds ⊤ (fun _ : ι => φ.symm) (ball y r) :=
    .of_contDiffOn_isCompact hφ' ht hK hr ball_subset_closedBall hb
  have h2 : HasUniformDerivBounds ⊤ (fun _ : ι => fderiv ℝ φ.symm) (ball y r) :=
    .of_contDiffOn_isCompact (hφ'.fderiv_of_isOpen φ.open_target (by simp)) ht hK hr
      ball_subset_closedBall hb
  have h3 : HasUniformDerivBounds ⊤ (fun (_ : ι) y => fderiv ℝ φ (φ.symm y)) (ball y r) :=
    .of_contDiffOn_isCompact ((hφ.fderiv_of_isOpen φ.open_source (by simp)).comp hφ'
      φ.mapsTo_symm) ht hK hr ball_subset_closedBall hb
  have hU : IsOpen (φ.source ∩ φ ⁻¹' ball y r) := φ.isOpen_inter_preimage isOpen_ball
  have hKs : φ.symm '' closedBall y r ⊆ φ.source :=
    image_subset_iff.2 fun y hy => φ.map_target (hr hy)
  have h4 := (h.hasUniformDerivBounds_acs (K := φ.symm '' closedBall y r) hT hU
    (fun x hx => ⟨φ x, ball_subset_closedBall hx.2, φ.left_inv hx.1⟩)
    (hK.image_of_continuousOn (φ.continuousOn_symm.mono hr)) (hKs.trans hs)).comp h1
    hU.uniqueDiffOn hb fun i y hy =>
      ⟨φ.map_target (hr (ball_subset_closedBall hy)), by
        simpa [φ.right_inv (hr (ball_subset_closedBall hy))] using hy⟩
  exact h3.bilinear (h4.bilinear h2 (ContinuousLinearMap.compL ℝ Phase Phase Phase) hb)
    (ContinuousLinearMap.compL ℝ Phase Phase Phase) hb

section Family

variable {ι : Type*} {T : ι → Target} {u : ι → ℂ → Phase} {z : ι → ℂ} {M δ : ℝ}

/-- Bounds for the derivatives at points that are not near the edges. -/
theorem IsFamily.exists_interior_bound (h : IsFamily 𝒯) (hK : IsCompact K) (hK' : K ⊆ punctured)
    (hT : ∀ i, T i ∈ 𝒯) (hS : UniqueDiffOn ℝ S) (hSc : Convex ℝ S)
    (hu : ∀ i, IsCurve (T i).acs L S (ball (z i) 1) (u i))
    (hb : ∀ i, ∀ y ∈ ball (z i) 1 ∩ S, u i y ∈ K ∧ ‖fderivWithin ℝ (u i) S y‖ ≤ M)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hzS : ∀ i, ball (z i) δ ⊆ S) (k : ℕ) :
    ∃ C : ℝ, ∀ i, ‖iteratedFDerivWithin ℝ k (u i) S (z i)‖ ≤ C := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => isEmptyElim i⟩
  have hzi (i : ι) : z i ∈ ball (z i) 1 ∩ S :=
    ⟨mem_ball_self one_pos, hzS i (mem_ball_self hδ)⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb i₀ _ (hzi i₀)).2
  obtain ⟨ε, hε, hεK⟩ := hK.exists_cthickening_subset_open isOpen_punctured hK'
  set r := min (δ / 2) (ε / (2 * M + 1)) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hmem (i : ι) {ζ : ℝ × ℝ} (hζ : ζ ∈ ball (0 : ℝ × ℝ) r) :
      z i + planeEquiv ζ ∈ ball (z i) δ := by
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    have h1 := norm_planeEquiv_le ζ
    have h2 := mem_ball_zero_iff.1 hζ
    have h3 : r ≤ δ / 2 := min_le_left _ _
    linarith
  have hmem' (i : ι) {ζ : ℝ × ℝ} (hζ : ζ ∈ ball (0 : ℝ × ℝ) r) :
      z i + planeEquiv ζ ∈ ball (z i) 1 ∩ S :=
    ⟨ball_subset_ball hδ1 (hmem i hζ), hzS i (hmem i hζ)⟩
  have hd (i : ι) {ζ : ℝ × ℝ} (hζ : ζ ∈ ball (0 : ℝ × ℝ) r) :=
    ((hu i).hasFDerivAt_plane (hmem' i hζ).1 (mem_of_superset (isOpen_ball.mem_nhds (hmem i hζ))
      (hzS i))).sub_const (u i (z i))
  set f : ι → ℝ × ℝ → Phase := fun i ζ => u i (z i + planeEquiv ζ) - u i (z i) with hf
  have hmaps (i : ι) : MapsTo (f i) (ball 0 r) (ball 0 ε) := fun ζ hζ => by
    have h1 := (hu i).norm_sub_le hSc (fun y hy => (hb i y hy).2) (hzi i) (hmem' i hζ)
    rw [add_sub_cancel_left] at h1
    have h2 := norm_planeEquiv_le ζ
    have h3 := mem_ball_zero_iff.1 hζ
    have h4 : r ≤ ε / (2 * M + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h4
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg ζ]
  have hacs := h.hasUniformDerivBounds_acs hT isOpen_thickening (thickening_subset_cthickening ε K)
    hK.cthickening hεK
  have hthick (i : ι) {y : Phase} (hy : y ∈ ball (0 : Phase) ε) : u i (z i) + y ∈ thickening ε K :=
    mem_thickening_iff.2 ⟨_, (hb i _ (hzi i)).1, by simpa using hy⟩
  have hs : UniqueDiffOn ℝ (ball (0 : ℝ × ℝ) r ×ˢ ball (0 : Phase) ε) :=
    (isOpen_ball.prod isOpen_ball).uniqueDiffOn
  have hbd : HasUniformDerivBounds ⊤ f (closedBall 0 (r / 2)) := by
    refine hasUniformDerivBounds_interior (r := r) (L := M * 2)
      (A := fun i (q : (ℝ × ℝ) × Phase) => -(T i).acs (u i (z i) + q.2)) (B := fun _ _ => 0)
      isOpen_ball (convex_ball 0 ε) isBounded_ball (half_pos hr0) (half_lt_self hr0) ?_
      (HasUniformDerivBounds.of_const (C := 0) fun _ => by simp) ?_ ?_ hmaps ?_ ?_
    · exact (hacs.comp_affine isOpen_thickening.uniqueDiffOn hs
        (fun _ => ContinuousLinearMap.snd ℝ (ℝ × ℝ) Phase) (fun i => u i (z i))
        (fun _ => ContinuousLinearMap.norm_snd_le ℝ _ _) fun i q hq => hthick i hq.2).neg hs
    · intro i q hq v
      simpa using h.apply_apply _ (hT i) _
        (hεK (thickening_subset_cthickening ε K (hthick i hq.2))) v
    · exact fun i => ((hu i).contDiffOn.comp (contDiff_const.add planeEquiv.contDiff).contDiffOn
        fun ζ hζ => hmem' i hζ).sub contDiffOn_const
    · intro i ζ hζ
      rw [(hd i hζ).fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hb i _ (hmem' i hζ)).2
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_two norm_planeEquiv_le) (norm_nonneg _) hM)
    · intro i ζ hζ
      have h1 := (hu i).equation_plane (h.apply_apply _ (hT i)) (hmem' i hζ)
      simp only [dirDeriv, f, (hd i hζ).fderiv]
      simpa [sub_eq_add_neg] using h1
  have hR : UniqueDiffOn ℝ (closedBall (0 : ℝ × ℝ) (r / 2)) :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self (half_pos hr0))⟩
  obtain ⟨N, hN⟩ := hK.isBounded.exists_norm_le
  have hbd' : HasUniformDerivBounds ⊤ (fun i ζ => u i (z i + planeEquiv ζ))
      (closedBall 0 (r / 2)) :=
    (hbd.add (HasUniformDerivBounds.of_const fun i => hN _ (hb i _ (hzi i)).1) hR).congr
      fun i ζ _ => by simp [f]
  obtain ⟨C, -, hC⟩ := hbd'.exists_forall_le k le_top
  refine ⟨_, fun i => norm_iteratedFDerivWithin_le_of_plane
    (U := (fun w => planeEquiv.symm (w - z i)) ⁻¹' ball 0 (r / 2)) (c := z i) hS hR
    (isOpen_ball.preimage (by fun_prop)) (fun w hw => ball_subset_closedBall hw.2) (hbd'.1 i)
    ⟨(hzi i).2, by simpa using hr0⟩ fun j hj => hC j hj i _ (by simpa using (half_pos hr0).le)⟩

/-- Bounds for the derivatives near the points of the edge that are sent near one point. -/
theorem IsFamily.exists_edge_bound (h : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hT : ∀ i, T i ∈ 𝒯) (hz : ∀ i, z i ∈ upperHalf)
    (hu : ∀ i, IsCurve (T i).acs L upperHalf (ball (z i) 1) (u i))
    (hb : ∀ i, ∀ y ∈ ball (z i) 1 ∩ upperHalf, ‖fderivWithin ℝ (u i) upperHalf y‖ ≤ M)
    (hx : x ∈ L) (k : ℕ) :
    ∃ N ∈ 𝓝 x, ∃ δ > 0, ∃ C : ℝ, ∀ i, u i (z i).re ∈ N → (z i).im ≤ δ →
      ‖iteratedFDerivWithin ℝ k (u i) upperHalf (z i)‖ ≤ C := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨univ, univ_mem, 1, one_pos, 0, fun i => isEmptyElim i⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb i₀ _ ⟨mem_ball_self one_pos, hz i₀⟩)
  have hSc : Convex ℝ upperHalf := convex_halfSpace_im_ge 0
  have hSu : UniqueDiffOn ℝ upperHalf := fun w hw => uniqueDiffWithinAt_upper hw
  obtain ⟨φ, V, hxs, hs, hφ, hφ', -, hV⟩ := hL.straight x hx
  obtain ⟨f, hf⟩ := Submodule.ClosedComplemented.of_finiteDimensional V
  set P : Phase →L[ℝ] Phase := ContinuousLinearMap.id ℝ Phase - V.subtypeL.comp f with hPdef
  have hP (v : Phase) (hv : P v = 0) : v ∈ V := by
    rw [show v = f v from sub_eq_zero.1 hv]
    exact (f v).2
  have hP' (v : Phase) (hv : v ∈ V) : P v = 0 :=
    sub_eq_zero.2 (congrArg Subtype.val (hf ⟨v, hv⟩)).symm
  obtain ⟨c, r, hr, hrt, hinj⟩ := h.exists_injective_bound hL hs hφ hφ' hV hP hxs hx
  have hrc : closedBall (φ x) r ⊆ φ.symm ⁻¹' φ.source := fun y hy => φ.map_target (hrt hy)
  obtain ⟨Cφ, hCφ⟩ := ((isCompact_closedBall (φ x) r).exists_bound_of_continuousOn
    ((hφ.continuousOn_fderiv_of_isOpen φ.open_source (by simp)).comp
      (φ.continuousOn_symm.mono hrt) hrc))
  obtain ⟨ρ, hρ, hρN⟩ := nhds_basis_ball.mem_iff.1 (inter_mem (φ.open_source.mem_nhds hxs)
    ((φ.continuousAt hxs).preimage_mem_nhds (ball_mem_nhds _ hr)))
  set δ := min (1 / 4) (ρ / (4 * M + 4)) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ2 : δ * (4 * M + 4) ≤ ρ := by
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  refine ⟨ball x (ρ / 2), ball_mem_nhds _ (half_pos hρ), δ / 4, by positivity, ?_⟩
  let κ := {i // u i (z i).re ∈ ball x (ρ / 2) ∧ (z i).im ≤ δ / 4}
  have hnorm {ζ : ℝ × ℝ} (hζ : ζ ∈ closedRect δ δ) : ‖planeEquiv ζ‖ ≤ 2 * δ := by
    refine (norm_planeEquiv_le ζ).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hζ.1.1]
    exact max_le hζ.1.2 (abs_le.2 hζ.2)
  have hmem (i : κ) {ζ : ℝ × ℝ} (hζ : ζ ∈ closedRect δ δ) :
      ((z i).re : ℂ) + planeEquiv ζ ∈ ball (z i) 1 ∩ upperHalf := by
    constructor
    · have h1 : ((z i).re : ℂ) + planeEquiv ζ - z i = planeEquiv ζ - (z i).im * Complex.I := by
        linear_combination Complex.re_add_im (z i)
      have h2 : ‖((z i).im : ℂ) * Complex.I‖ ≤ δ / 4 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (hz i)]
        exact i.2.2
      rw [mem_ball_iff_norm, h1]
      linarith [norm_sub_le (planeEquiv ζ) ((z i).im * Complex.I), hnorm hζ]
    · simpa [upperHalf, planeEquiv_apply] using hζ.1.1
  have hval (i : κ) {ζ : ℝ × ℝ} (hζ : ζ ∈ closedRect δ δ) :
      u i ((z i).re + planeEquiv ζ) ∈ φ.source ∩ φ ⁻¹' ball (φ x) r := by
    have h0 : (0 : ℝ × ℝ) ∈ closedRect δ δ := ⟨⟨le_rfl, hδ0.le⟩, by simpa using hδ0.le⟩
    have h1 := (hu i).norm_sub_le hSc (hb i) (hmem i h0) (hmem i hζ)
    simp only [map_zero, add_zero, add_sub_cancel_left] at h1
    have h2 := mem_ball_iff_norm.1 i.2.1
    refine hρN (mem_ball_iff_norm.2 ?_)
    have h3 := norm_sub_le_norm_sub_add_norm_sub (u i ((z i).re + planeEquiv ζ)) (u i (z i).re) x
    have h4 := mul_le_mul_of_nonneg_left (hnorm hζ) hM
    linarith
  set g : κ → ℝ × ℝ → Phase := fun i ζ => φ (u i ((z i).re + planeEquiv ζ)) with hg
  have hgs (i : κ) : ContDiffOn ℝ ∞ (g i) (closedRect δ δ) :=
    hφ.comp ((hu i).contDiffOn.comp (contDiff_const.add planeEquiv.contDiff).contDiffOn
      fun ζ hζ => hmem i hζ) fun ζ hζ => (hval i hζ).1
  have hgd (i : κ) {ζ : ℝ × ℝ} (hζ : ζ ∈ openRect δ δ) : HasFDerivAt (g i)
      ((fderiv ℝ φ (u i ((z i).re + planeEquiv ζ))).comp ((fderivWithin ℝ (u i) upperHalf
        ((z i).re + planeEquiv ζ)).comp (planeEquiv : ℝ × ℝ →L[ℝ] ℂ))) ζ := by
    have hζ' := openRect_subset_closedRect hζ
    refine ((hφ.contDiffAt (φ.open_source.mem_nhds (hval i hζ').1)).differentiableAt
      (by simp)).hasFDerivAt.comp ζ ((hu i).hasFDerivAt_plane (hmem i hζ').1 ?_)
    refine mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds ?_)
      fun _ h => le_of_lt (α := ℝ) h
    simpa [planeEquiv_apply] using hζ.1.1
  have hfam : IsEdgeFamily P (ball (φ x) r) δ δ
      (fun (i : κ) q => -chartStructure φ (T i).acs q.2) (fun _ _ => 0) g := by
    have hu' : UniqueDiffOn ℝ (closedRect δ δ ×ˢ ball (φ x) r) :=
      uniqueDiffOn_closedRect_prod hδ0 hδ0 isOpen_ball
    refine
      { pos_left := hδ0
        pos_right := hδ0
        isOpen_range := isOpen_ball
        convex_range := convex_ball _ _
        isBounded_range := isBounded_ball
        coeff := ?_
        inhom := HasUniformDerivBounds.of_const (C := 0) fun _ => by simp
        sq_apply := fun i q hq v => ?_
        injective_bound := ⟨c, fun i q hq v => by
          simpa using hinj _ (hT i) q.2 (ball_subset_closedBall hq.2) v⟩
        continuousOn := fun i => (hgs i).continuousOn
        mapsTo := fun i ζ hζ => (hval i hζ).2
        contDiffOn := fun i => (hgs i).mono openRect_subset_closedRect
        equation := fun i ζ hζ => ?_
        boundary := fun i t ht => ?_ }
    · exact (((h.hasUniformDerivBounds_chart (fun i : κ => hT i) hs hφ hφ' hrt).comp_affine
        isOpen_ball.uniqueDiffOn hu' (fun _ => ContinuousLinearMap.snd ℝ (ℝ × ℝ) Phase)
        (fun _ => 0) (fun _ => ContinuousLinearMap.norm_snd_le ℝ _ _)
        fun i q hq => by simpa using hq.2).neg hu').congr fun i q _ => by simp
    · have hq' := hrt (ball_subset_closedBall hq.2)
      simpa using chartStructure_apply_apply hφ hφ' hq'
        (h.apply_apply _ (hT i) _ (hs (φ.map_target hq'))) v
    · have hζ' := openRect_subset_closedRect hζ
      have h1 := (hu i).equation_plane (h.apply_apply _ (hT i)) (hmem i hζ')
      simp only [dirDeriv, (hgd i hζ).fderiv, ContinuousLinearMap.comp_apply, neg_apply, g,
        chartStructure_fderiv hφ hφ' _ (hval i hζ').1]
      rw [← sub_eq_add_neg, ← map_sub]
      exact (congrArg _ h1).trans (map_zero _)
    · have h0 : ((0 : ℝ), t) ∈ closedRect δ δ := ⟨⟨le_rfl, hδ0.le⟩, ht⟩
      refine hP' _ ((hV _ (hval i h0).1).1 ((hu i).boundary ⟨(hmem i h0).1, ?_⟩))
      simpa [planeEquiv_apply] using ofReal_mem_frontier_upperHalf ((z i).re + t)
  have hgrad (i : κ) : ∀ ζ ∈ openRect δ δ, ‖fderiv ℝ (g i) ζ‖ ≤ Cφ * (M * 2) := fun ζ hζ => by
    have hζ' := openRect_subset_closedRect hζ
    have h1 := hCφ _ (ball_subset_closedBall (hval i hζ').2)
    rw [Function.comp_apply, φ.left_inv (hval i hζ').1] at h1
    rw [(hgd i hζ).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h1
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hb i _ (hmem i hζ'))
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_two norm_planeEquiv_le) (norm_nonneg _) hM))
      (norm_nonneg _) ((norm_nonneg _).trans h1))
  have hR : UniqueDiffOn ℝ (closedRect (δ / 2) (δ / 2)) :=
    uniqueDiffOn_closedRect (half_pos hδ0) (half_pos hδ0)
  have hsmall : closedRect (δ / 2) (δ / 2) ⊆ closedRect δ δ :=
    closedRect_mono (half_le_self hδ0.le) (half_le_self hδ0.le)
  have hbd : HasUniformDerivBounds ⊤ (fun (i : κ) ζ => u i ((z i).re + planeEquiv ζ))
      (closedRect (δ / 2) (δ / 2)) :=
    ((HasUniformDerivBounds.of_contDiffOn_isCompact (ι := κ) hφ' φ.open_target.uniqueDiffOn
      (isCompact_closedBall (φ x) r) hrt ball_subset_closedBall isOpen_ball.uniqueDiffOn).comp
      (hfam.hasUniformDerivBounds hgrad (half_pos hδ0) (half_lt_self hδ0) (half_pos hδ0)
        (half_lt_self hδ0)) isOpen_ball.uniqueDiffOn hR
      fun i ζ hζ => (hval i (hsmall hζ)).2).congr fun i ζ hζ =>
        (φ.left_inv (hval i (hsmall hζ)).1).symm
  obtain ⟨C, -, hC⟩ := hbd.exists_forall_le k le_top
  have hsub (i : ι) {w : ℂ} (hw : w ∈ upperHalf ∩ (fun w => planeEquiv.symm (w - (z i).re)) ⁻¹'
      (Iio (δ / 2) ×ˢ Ioo (-(δ / 2)) (δ / 2))) :
      planeEquiv.symm (w - (z i).re) ∈ closedRect (δ / 2) (δ / 2) :=
    ⟨⟨by simpa [planeEquiv_symm_apply, upperHalf] using hw.1, hw.2.1.le⟩, hw.2.2.1.le, hw.2.2.2.le⟩
  have hzi (i : κ) : z i ∈ upperHalf ∩ (fun w => planeEquiv.symm (w - (z i).re)) ⁻¹'
      (Iio (δ / 2) ×ˢ Ioo (-(δ / 2)) (δ / 2)) := by
    refine ⟨hz i, ?_⟩
    have := i.2.2
    simp only [mem_preimage, planeEquiv_symm_apply, mem_prod, mem_Iio, mem_Ioo, Complex.sub_im,
      Complex.ofReal_im, Complex.sub_re, Complex.ofReal_re, sub_self]
    exact ⟨by linarith, by linarith, by linarith⟩
  exact ⟨_, fun i hi hi' => norm_iteratedFDerivWithin_le_of_plane hSu hR
    ((isOpen_Iio.prod isOpen_Ioo).preimage (by fun_prop)) (fun w => hsub i) (hbd.1 ⟨i, hi, hi'⟩)
    (hzi ⟨i, hi, hi'⟩) fun j hj => hC j hj ⟨i, hi, hi'⟩ _ (hsub i (hzi ⟨i, hi, hi'⟩))⟩

end Family

/-- **Elliptic bounds.**  A bound on the gradient of the curves for the members of a family, whose
values stay in a compact set of non-zero covectors, bounds all derivatives. -/
theorem IsFamily.exists_norm_iteratedFDerivWithin_le (h : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hS : S = univ ∨ S = upperHalf) {K : Set Phase} (hK : IsCompact K) (hK' : K ⊆ punctured)
    (G : ℝ) (k : ℕ) :
    ∃ C : ℝ, ∀ T ∈ 𝒯, ∀ u : ℂ → Phase, ∀ z ∈ S, IsCurve T.acs L S (ball z 1) u →
      (∀ y ∈ ball z 1 ∩ S, u y ∈ K ∧ gradientSize S u y ≤ G) →
        ‖iteratedFDerivWithin ℝ k u S z‖ ≤ C := by
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.exists_pos_norm_le
  let ι := {p : Target × (ℂ → Phase) × ℂ // p.1 ∈ 𝒯 ∧ p.2.2 ∈ S ∧
    IsCurve p.1.acs L S (ball p.2.2 1) p.2.1 ∧
      ∀ y ∈ ball p.2.2 1 ∩ S, p.2.1 y ∈ K ∧ gradientSize S p.2.1 y ≤ G}
  suffices ∃ C : ℝ, ∀ i : ι, ‖iteratedFDerivWithin ℝ k i.1.2.1 S i.1.2.2‖ ≤ C from
    this.imp fun C hC T hT u z hz hu hb => hC ⟨(T, u, z), hT, hz, hu, hb⟩
  have hb (i : ι) : ∀ y ∈ ball i.1.2.2 1 ∩ S,
      i.1.2.1 y ∈ K ∧ ‖fderivWithin ℝ i.1.2.1 S y‖ ≤ (1 + R) * G := fun y hy => by
    obtain ⟨h1, h2⟩ := i.2.2.2.2 y hy
    refine ⟨h1, (norm_fderivWithin_le_gradientSize (hK' h1)).trans (mul_le_mul ?_ h2 ?_ ?_)⟩
    · linarith [hR _ h1, norm_snd_le (i.1.2.1 y)]
    · unfold gradientSize
      positivity
    · positivity
  rcases hS with rfl | rfl
  · exact h.exists_interior_bound hK hK' (fun i : ι => i.2.1) uniqueDiffOn_univ convex_univ
      (fun i => i.2.2.2.1) hb one_pos le_rfl (fun i => subset_univ _) k
  have hKL : IsCompact (K ∩ L) := by
    have : K ∩ L = K ∩ closure L := Subset.antisymm (inter_subset_inter_right _ subset_closure)
      fun x hx => ⟨hx.1, hL.mem_of_mem_closure x hx.2 (hK' hx.1)⟩
    exact this ▸ hK.inter_right isClosed_closure
  obtain ⟨δ, hδ, C, hC⟩ : ∃ δ > 0, ∃ C : ℝ, ∀ i : ι, i.1.2.1 i.1.2.2.re ∈ K ∩ L →
      i.1.2.2.im ≤ δ → ‖iteratedFDerivWithin ℝ k i.1.2.1 upperHalf i.1.2.2‖ ≤ C := by
    refine hKL.induction_on (p := fun N => ∃ δ > 0, ∃ C : ℝ, ∀ i : ι, i.1.2.1 i.1.2.2.re ∈ N →
      i.1.2.2.im ≤ δ → ‖iteratedFDerivWithin ℝ k i.1.2.1 upperHalf i.1.2.2‖ ≤ C)
      ⟨1, one_pos, 0, fun i hi => hi.elim⟩ ?_ ?_ fun x hx => ?_
    · rintro N N' hN ⟨δ, hδ, C, hC⟩
      exact ⟨δ, hδ, C, fun i hi => hC i (hN hi)⟩
    · rintro N N' ⟨δ, hδ, C, hC⟩ ⟨δ', hδ', C', hC'⟩
      refine ⟨min δ δ', lt_min hδ hδ', max C C', fun i hi hi' => ?_⟩
      rcases hi with hi | hi
      · exact (hC i hi (hi'.trans (min_le_left _ _))).trans (le_max_left _ _)
      · exact (hC' i hi (hi'.trans (min_le_right _ _))).trans (le_max_right _ _)
    · obtain ⟨N, hN, hN'⟩ := h.exists_edge_bound hL (fun i : ι => i.2.1) (fun i => i.2.2.1)
        (fun i => i.2.2.2.1) (fun i y hy => (hb i y hy).2) hx.2 k
      exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, hN'⟩
  set δ' := min δ (1 / 2) with hδ'
  have hδ0 : 0 < δ' := lt_min hδ one_half_pos
  have hball (i : {i : ι // δ' ≤ i.1.2.2.im}) : ball i.1.1.2.2 δ' ⊆ upperHalf := fun w hw => by
    have h1 := (Complex.abs_im_le_norm (w - i.1.1.2.2)).trans_lt (mem_ball_iff_norm.1 hw)
    rw [Complex.sub_im, abs_lt] at h1
    have h2 := i.2
    exact (by linarith : 0 ≤ w.im)
  obtain ⟨C', hC'⟩ := h.exists_interior_bound hK hK'
    (fun i : {i : ι // δ' ≤ i.1.2.2.im} => i.1.2.1) (fun w hw => uniqueDiffWithinAt_upper hw)
    (convex_halfSpace_im_ge 0) (fun i => i.1.2.2.2.1) (fun i => hb i) hδ0
    ((min_le_right _ _).trans (by norm_num)) hball k
  refine ⟨max C C', fun i => ?_⟩
  rcases le_total δ' i.1.2.2.im with hi | hi
  · exact (hC' ⟨i, hi⟩).trans (le_max_right _ _)
  refine (hC i ?_ (hi.trans (min_le_left _ _))).trans (le_max_left _ _)
  have hz : 0 ≤ i.1.2.2.im := i.2.2.1
  have hre : (i.1.2.2.re : ℂ) ∈ ball i.1.2.2 1 := by
    have h1 : (i.1.2.2.re : ℂ) - i.1.2.2 = -(i.1.2.2.im * Complex.I) := by
      linear_combination Complex.re_add_im i.1.2.2
    rw [mem_ball_iff_norm, h1, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hz]
    have : δ' ≤ 1 / 2 := min_le_right _ _
    linarith
  refine ⟨(hb i _ ⟨hre, ?_⟩).1, i.2.2.2.1.boundary ⟨hre, ?_⟩⟩
  · simp [upperHalf]
  · exact ofReal_mem_frontier_upperHalf _

end KnotContact.Compactness
