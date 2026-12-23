/-
Slices of a surface in general position and rays of space that avoid them.
-/
import Canon.Lemmas.Lasagna.Pole.Rotation
import Canon.Lemmas.Knot.Stereographic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Rays that avoid a slice

A level of a smooth function with countably many critical points on an open set of the plane is
covered by countably many curves, counting points as constant curves.  The cone over the space
images of countably many curves from a point outside them is too small to fill space, so some
ray from the point avoids them all.  A ray is continued to a smooth path of the 3-sphere that
ends at the pole.

* `Lasagna.Pole.IsCurvy s`: `s` is covered by countably many curves.
* `Lasagna.Pole.isCurvy_level`: levels with countably many critical points are covered by curves.
* `Lasagna.Pole.exists_ray_avoiding`: a ray that avoids a set covered by curves.
* `Lasagna.Pole.rayPath x d`: the ray as a path of the sphere to the pole.
-/

open Set Metric
open scoped ContDiff Manifold Topology InnerProductSpace

noncomputable section

namespace Lasagna.Pole

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The set is covered by the images of countably many continuously differentiable maps of convex
subsets of the line. -/
def IsCurvy (s : Set E) : Prop :=
  ∃ C : Set ((ℝ → E) × Set ℝ), C.Countable ∧
    (∀ c ∈ C, Convex ℝ c.2 ∧ ContDiffOn ℝ 1 c.1 c.2) ∧ s ⊆ ⋃ c ∈ C, c.1 '' c.2

/-- A countable set is covered by constant curves. -/
theorem isCurvy_of_countable {s : Set E} (hs : s.Countable) : IsCurvy s := by
  refine ⟨(fun x => (fun _ => x, ({0} : Set ℝ))) '' s, hs.image _, ?_, fun x hx => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact ⟨convex_singleton 0, contDiffOn_const⟩
  · exact mem_biUnion (mem_image_of_mem _ hx) ⟨0, rfl, rfl⟩

/-- A set inside one covered by curves is covered by curves. -/
theorem IsCurvy.mono {s t : Set E} (h : IsCurvy t) (hst : s ⊆ t) : IsCurvy s := by
  obtain ⟨C, h1, h2, h3⟩ := h
  exact ⟨C, h1, h2, hst.trans h3⟩

/-- A countable union of sets covered by curves is covered by curves. -/
theorem IsCurvy.biUnion {ι : Type*} {I : Set ι} (hI : I.Countable) {s : ι → Set E}
    (h : ∀ i ∈ I, IsCurvy (s i)) : IsCurvy (⋃ i ∈ I, s i) := by
  choose! C hC1 hC2 hC3 using h
  refine ⟨⋃ i ∈ I, C i, hI.biUnion hC1, fun c hc => ?_, iUnion₂_subset fun i hi => ?_⟩
  · obtain ⟨i, hi, hc⟩ := mem_iUnion₂.1 hc
    exact hC2 i hi c hc
  · exact (hC3 i hi).trans (biUnion_subset_biUnion_left (subset_biUnion_of_mem (u := C) hi))

/-- A union of two sets covered by curves is covered by curves. -/
theorem IsCurvy.union {s t : Set E} (hs : IsCurvy s) (ht : IsCurvy t) : IsCurvy (s ∪ t) := by
  obtain ⟨C, h1, h2, h3⟩ := hs
  obtain ⟨D, k1, k2, k3⟩ := ht
  refine ⟨C ∪ D, h1.union k1, fun c hc => hc.elim (h2 c) (k2 c), union_subset
    (h3.trans ?_) (k3.trans ?_)⟩
  · exact biUnion_subset_biUnion_left subset_union_left
  · exact biUnion_subset_biUnion_left subset_union_right

/-- A smooth image of a set covered by curves inside the domain is covered by curves. -/
theorem IsCurvy.image {s : Set E} {V : Set E} {f : E → F} (h : IsCurvy s) (hV : IsOpen V)
    (hf : ContDiffOn ℝ 1 f V) (hsV : s ⊆ V) : IsCurvy (f '' s) := by
  obtain ⟨C, hC1, hC2, hC3⟩ := h
  have key : ∀ c ∈ C, IsCurvy (f '' (c.1 '' c.2 ∩ V)) := fun c hc => by
    obtain ⟨hconv, hd⟩ := hC2 c hc
    obtain ⟨u, hu, hcu⟩ := continuousOn_iff'.1 hd.continuousOn V hV
    have hex : ∀ x ∈ c.1 ⁻¹' V ∩ c.2, ∃ r > (0 : ℝ), ball x r ⊆ u := fun x hx =>
      isOpen_iff.1 hu x (hcu ▸ hx : x ∈ u ∩ c.2).1
    choose! r hr hball using hex
    obtain ⟨T, hTs, hTc, hT⟩ := TopologicalSpace.countable_cover_nhdsWithin
      (f := fun x => ball x (r x)) (s := c.1 ⁻¹' V ∩ c.2) fun x hx =>
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (hr x hx))
    refine ⟨(fun x => (f ∘ c.1, c.2 ∩ ball x (r x))) '' T, hTc.image _, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨hconv.inter (convex_ball _ _), hf.comp (hd.mono inter_subset_left) ?_⟩
      intro y hy
      have h' : y ∈ u ∩ c.2 := ⟨hball x (hTs hx) hy.2, hy.1⟩
      exact (hcu ▸ h' : y ∈ c.1 ⁻¹' V ∩ c.2).1
    · rintro _ ⟨_, ⟨⟨y, hy, rfl⟩, hyV⟩, rfl⟩
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hT (show y ∈ c.1 ⁻¹' V ∩ c.2 from ⟨hyV, hy⟩))
      exact mem_biUnion (mem_image_of_mem _ hx) ⟨y, ⟨hy, hyx⟩, rfl⟩
  refine (IsCurvy.biUnion hC1 key).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hC3 hx)
  exact mem_biUnion hc ⟨x, ⟨hxc, hsV hx⟩, rfl⟩

/-- Near a regular point a level of a function of the plane lies on one curve. -/
theorem exists_curve_nhds {h : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hh : ContDiffOn ℝ 1 h V) {q : ℝ × ℝ} (hq : q ∈ V) (hd : fderiv ℝ h q ≠ 0) :
    ∃ (U : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) (J : Set ℝ), U ∈ 𝓝 q ∧ Convex ℝ J ∧
      ContDiffOn ℝ 1 γ J ∧ U ∩ {x | h x = h q} ⊆ γ '' J := by
  obtain ⟨π, hπ⟩ : ∃ π : ℝ × ℝ →L[ℝ] ℝ,
      Function.Injective ((fderiv ℝ h q).prod π) := by
    set D := fderiv ℝ h q with hD
    have hlin : ∀ e : ℝ × ℝ, D e = e.1 * D (1, 0) + e.2 * D (0, 1) := fun e => by
      conv_lhs => rw [show e = e.1 • ((1 : ℝ), (0 : ℝ)) + e.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    by_cases h1 : D (1, 0) = 0
    · refine ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, ?_⟩
      refine (injective_iff_map_eq_zero ((D).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))).2 fun e he => ?_
      obtain ⟨he1, he2⟩ := Prod.mk_eq_zero.1 he
      have h2 : D (0, 1) ≠ 0 := fun h2 => hd (ContinuousLinearMap.ext fun e => by
        simp [hlin e, h1, h2])
      replace he1 : D e = 0 := he1
      rw [hlin, h1, mul_zero, zero_add, mul_eq_zero] at he1
      exact Prod.ext he2 (he1.resolve_right h2)
    · refine ⟨ContinuousLinearMap.snd ℝ ℝ ℝ, ?_⟩
      refine (injective_iff_map_eq_zero ((D).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))).2 fun e he => ?_
      obtain ⟨he1, he2⟩ := Prod.mk_eq_zero.1 he
      replace he1 : D e = 0 := he1
      rw [hlin, show e.2 = 0 from he2, zero_mul, add_zero, mul_eq_zero] at he1
      exact Prod.ext (he1.resolve_right h1) he2
  let L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (LinearEquiv.ofInjectiveEndo
    ((fderiv ℝ h q).prod π : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) hπ).toContinuousLinearEquiv
  let T : ℝ × ℝ → ℝ × ℝ := fun x => (h x, π x)
  have hT : ContDiffAt ℝ 1 T q :=
    (hh.contDiffAt (hV.mem_nhds hq)).prodMk π.contDiff.contDiffAt
  have hT' : HasFDerivAt T (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) q :=
    ((hh.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds hq)).hasFDerivAt.prodMk
      π.hasFDerivAt
  set P := hT.toOpenPartialHomeomorph T hT' one_ne_zero
  have hqs : q ∈ P.source := hT.mem_toOpenPartialHomeomorph_source hT' one_ne_zero
  have hcoe : (P : ℝ × ℝ → ℝ × ℝ) = T := hT.toOpenPartialHomeomorph_coe hT' one_ne_zero
  have hsymm : ContDiffAt ℝ 1 P.symm (T q) :=
    P.contDiffAt_symm (f₀' := L) (by rw [← hcoe]; exact P.map_source hqs)
      (by rw [show P.symm (T q) = q by rw [← hcoe]; exact P.left_inv hqs, hcoe]; exact hT')
      (by rw [show P.symm (T q) = q by rw [← hcoe]; exact P.left_inv hqs, hcoe]; exact hT)
  obtain ⟨u, hu, hsu⟩ := hsymm.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hu
  refine ⟨P.source ∩ T ⁻¹' ball (T q) r, fun w => P.symm (h q, w), ball (π q) r,
    Filter.inter_mem (P.open_source.mem_nhds hqs)
      (hT.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)),
    convex_ball _ _, (hsu.comp (contDiffOn_const.prodMk contDiffOn_id) fun w hw =>
      hball (by simpa [T, Prod.dist_eq, hr] using hw)), ?_⟩
  rintro x ⟨⟨hxs, hxb⟩, hx⟩
  refine ⟨π x, ?_, ?_⟩
  · exact (max_lt_iff.1 (show max _ _ < r from hxb)).2
  · show P.symm (h q, π x) = x
    rw [← show h x = h q from hx, show (h x, π x) = P x by rw [hcoe]]
    exact P.left_inv hxs

/-- **Levels are covered by curves**, when the function has countably many critical points. -/
theorem isCurvy_level {h : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hh : ContDiffOn ℝ 1 h V) (hc : {q | q ∈ V ∧ fderiv ℝ h q = 0}.Countable) (c : ℝ) :
    IsCurvy {q | q ∈ V ∧ h q = c} := by
  set R := {q | q ∈ V ∧ h q = c ∧ fderiv ℝ h q ≠ 0}
  have hex : ∀ q ∈ R, ∃ (U : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) (J : Set ℝ), U ∈ 𝓝 q ∧ Convex ℝ J ∧
      ContDiffOn ℝ 1 γ J ∧ U ∩ {x | h x = h q} ⊆ γ '' J :=
    fun q hq => exists_curve_nhds hV hh hq.1 hq.2.2
  choose! U γ J hU hJ hγ hsub using hex
  obtain ⟨T, hTR, hTc, hT⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := U) (s := R)
    fun q hq => mem_nhdsWithin_of_mem_nhds (hU q hq)
  refine ((isCurvy_of_countable hc).union (⟨(fun q => (γ q, J q)) '' T, hTc.image _, ?_, ?_⟩ :
    IsCurvy R)).mono fun q hq => ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨hJ q (hTR hq), hγ q (hTR hq)⟩
  · intro q hq
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 (hT hq)
    exact mem_biUnion (mem_image_of_mem _ hx)
      (hsub x (hTR hx) ⟨hqx, hq.2.1.trans (hTR hx).2.1.symm⟩)
  · by_cases h0 : fderiv ℝ h q = 0
    · exact Or.inl ⟨hq.1, h0⟩
    · exact Or.inr ⟨hq.1, hq.2, h0⟩

/-- **A ray that avoids a set covered by curves.** -/
theorem exists_ray_avoiding {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : IsCurvy s)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ s) :
    ∃ d : EuclideanSpace ℝ (Fin 3), d ≠ 0 ∧ ∀ r : ℝ, 0 ≤ r → x + r • d ∉ s := by
  obtain ⟨C, hC1, hC2, hC3⟩ := hs
  let K : Set (EuclideanSpace ℝ (Fin 3)) :=
    insert x (⋃ c ∈ C, (fun p : ℝ × ℝ => x + p.1 • (c.1 p.2 - x)) '' (univ ×ˢ c.2))
  have hdim : dimH K < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    have h2 : dimH K ≤ 2 := by
      simp only [K, insert_eq, dimH_union, dimH_singleton, dimH_bUnion hC1, max_le_iff, zero_le,
        true_and, iSup₂_le_iff]
      intro c hc
      obtain ⟨hconv, hd⟩ := hC2 c hc
      have hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => x + p.1 • (c.1 p.2 - x)) (univ ×ˢ c.2) :=
        contDiffOn_const.add (contDiffOn_fst.smul
          ((hd.comp contDiffOn_snd fun p hp => hp.2).sub contDiffOn_const))
      refine (hf.dimH_image_le (convex_univ.prod hconv) subset_rfl).trans
        ((dimH_mono (subset_univ _)).trans (le_of_eq ?_))
      rw [Real.dimH_univ_eq_finrank]
      simp
    refine h2.trans_lt ?_
    simp
    norm_num
  obtain ⟨m, hm⟩ := (dense_compl_of_dimH_lt_finrank hdim).nonempty
  refine ⟨m - x, sub_ne_zero.2 fun h => hm (h ▸ mem_insert _ _), fun r hr hmem => ?_⟩
  rcases hr.eq_or_lt with rfl | hr
  · exact hx (by simpa using hmem)
  obtain ⟨c, hc, w, hw, hwe⟩ := mem_iUnion₂.1 (hC3 hmem)
  refine hm (mem_insert_of_mem _ (mem_biUnion hc ⟨(r⁻¹, w), ⟨trivial, hw⟩, ?_⟩))
  show x + r⁻¹ • (c.1 w - x) = m
  rw [hwe, add_sub_cancel_left, inv_smul_smul₀ hr.ne', add_sub_cancel]

/-- The homogeneous vector of the point of the ray at the parameter `u / (1 - u)`. -/
def rayVec (x d : EuclideanSpace ℝ (Fin 3)) (u : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[2 * ((1 - u) * ((1 - u) * x 0 + u * d 0)), 2 * ((1 - u) * ((1 - u) * x 1 + u * d 1)),
    2 * ((1 - u) * ((1 - u) * x 2 + u * d 2)), ‖(1 - u) • x + u • d‖ ^ 2 - (1 - u) ^ 2]

/-- The homogeneous vector of a ray does not vanish. -/
theorem rayVec_ne_zero (x : EuclideanSpace ℝ (Fin 3)) {d : EuclideanSpace ℝ (Fin 3)} (hd : d ≠ 0)
    (u : ℝ) : rayVec x d u ≠ 0 := by
  intro h
  have h3 : rayVec x d u 3 = 0 := by rw [h]; rfl
  by_cases hu : u = 1
  · subst hu
    simp [rayVec] at h3
    exact hd h3
  have hz : (1 - u) • x + u • d = 0 := by
    have hu' : (1 : ℝ) - u ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
    have h0 : rayVec x d u 0 = 0 := by rw [h]; rfl
    have h1 : rayVec x d u 1 = 0 := by rw [h]; rfl
    have h2 : rayVec x d u 2 = 0 := by rw [h]; rfl
    simp [rayVec, hu'] at h0 h1 h2
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  simp [rayVec, hz] at h3
  exact hu (le_antisymm (sub_nonneg.1 h3.ge) (sub_nonpos.1 h3.le))

/-- The ray from `x` in the direction `d`, as a path of the sphere that reaches the pole at time
one. -/
def rayPath (x : EuclideanSpace ℝ (Fin 3)) {d : EuclideanSpace ℝ (Fin 3)} (hd : d ≠ 0) (u : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨‖rayVec x d u‖⁻¹ • rayVec x d u, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (rayVec_ne_zero x hd u))]⟩

/-- The path of a ray ends at the pole. -/
theorem rayPath_one (x : EuclideanSpace ℝ (Fin 3)) {d : EuclideanSpace ℝ (Fin 3)} (hd : d ≠ 0) :
    rayPath x hd 1 = pole := by
  have he : rayVec x d 1 = ‖d‖ ^ 2 • (pole : EuclideanSpace ℝ (Fin 4)) := by
    ext i
    fin_cases i <;> simp [rayVec, pole]
  refine Subtype.ext ?_
  show ‖rayVec x d 1‖⁻¹ • rayVec x d 1 = (pole : EuclideanSpace ℝ (Fin 4))
  rw [he, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by positivity), smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hd)), one_smul]

/-- Before time one the path runs along the ray. -/
theorem rayPath_of_lt (x : EuclideanSpace ℝ (Fin 3)) {d : EuclideanSpace ℝ (Fin 3)} (hd : d ≠ 0)
    {u : ℝ} (hu : u < 1) : rayPath x hd u = Knot.stereoInv (x + (u / (1 - u)) • d) := by
  have hu' : (0 : ℝ) < 1 - u := sub_pos.2 hu
  have hz : x + (u / (1 - u)) • d = (1 - u)⁻¹ • ((1 - u) • x + u • d) := by
    rw [smul_add, inv_smul_smul₀ hu'.ne', smul_smul, div_eq_inv_mul]
  have he : rayVec x d u = (1 - u) ^ 2 • Knot.stereoVec (x + (u / (1 - u)) • d) := by
    have hn : ‖(1 - u) • x + u • d‖ ^ 2 = (1 - u) ^ 2 * ‖x + (u / (1 - u)) • d‖ ^ 2 := by
      rw [hz, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
        mul_inv_cancel_left₀ (pow_ne_zero 2 hu'.ne')]
    ext i
    fin_cases i <;> simp [rayVec, Knot.stereoVec, hn] <;> field_simp
  refine Subtype.ext ?_
  show ‖rayVec x d u‖⁻¹ • rayVec x d u = ‖Knot.stereoVec _‖⁻¹ • Knot.stereoVec _
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity), smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ (pow_ne_zero 2 hu'.ne'), one_mul]

/-- The path of a ray starts at its first point. -/
theorem rayPath_zero (x : EuclideanSpace ℝ (Fin 3)) {d : EuclideanSpace ℝ (Fin 3)} (hd : d ≠ 0) :
    rayPath x hd 0 = Knot.stereoInv x := by
  simpa using rayPath_of_lt x hd zero_lt_one

/-- The path of a ray is smooth. -/
theorem contMDiff_rayPath (x : EuclideanSpace ℝ (Fin 3)) {d : EuclideanSpace ℝ (Fin 3)}
    (hd : d ≠ 0) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (rayPath x hd) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hv : ContDiff ℝ ∞ (rayVec x d) := by
    have hn : ContDiff ℝ ∞ fun u : ℝ => ‖(1 - u) • x + u • d‖ ^ 2 :=
      (((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const)).norm_sq ℝ
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [rayVec] <;> fun_prop
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun u => ‖rayVec x d u‖⁻¹ • rayVec x d u :=
    (((hv.norm ℝ fun u => rayVec_ne_zero x hd u).inv fun u =>
      norm_ne_zero_iff.2 (rayVec_ne_zero x hd u)).smul hv).contMDiff
  exact h.codRestrict_sphere fun u => (rayPath x hd u).2

end Lasagna.Pole
