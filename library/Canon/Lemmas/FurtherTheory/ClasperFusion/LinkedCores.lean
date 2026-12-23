/-
Two linked circles in a ball lie in one component of the complement of embedded discs.
-/
import Canon.Clasper.GraphRealisation
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Tietze

/-!
# Discs do not separate linked circles

Let `φ` embed `ℝ³` as an open set in a Hausdorff space `X`, and let `β` be a closed set in `X`, for
instance a disjoint union of embedded discs, on which every continuous function without zeros has a
logarithm.  If `β` misses the two circles of the standard Hopf link, then these lie in one component
of `ℝ³` without `β`: otherwise a function with zeros along one circle could be changed on the other
side of `β` to one without zeros, which would still wind once around `0` along the other circle.

## Main results

* `FurtherTheory.ClasperFusion.exists_log_image`: logarithms on an embedded convex compact set.
* `FurtherTheory.ClasperFusion.exists_linked_component`: the common component.
-/

open Set Filter Topology Metric

noncomputable section

namespace FurtherTheory.ClasperFusion

/-- A continuous function without zeros on a simply connected, locally path connected space has a
logarithm. -/
theorem exists_log {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] {w : Y → ℂ} (hw : Continuous w) (h0 : ∀ y, w y ≠ 0) :
    ∃ ℓ : Y → ℂ, Continuous ℓ ∧ ∀ y, Complex.exp (ℓ y) = w y := by
  obtain ⟨f, hf, hfe⟩ := Complex.exists_continuousOn_eqOn_exp_comp (U := (univ : Set Y))
    ((Homeomorph.Set.univ Y).toHomotopyEquiv.simplyConnectedSpace) isOpen_univ hw.continuousOn (by
      rintro ⟨y, -, hy⟩
      exact h0 y hy)
  exact ⟨f, continuousOn_univ.1 hf, fun y => hfe (mem_univ y)⟩

/-- A continuous function without zeros on an embedded convex compact set has a logarithm. -/
theorem exists_log_image {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {X : Type*}
    [TopologicalSpace X] [T2Space X] {R : Set Y} (hR : Convex ℝ R) (hRc : IsCompact R) {G : Y → X}
    (hG : ContinuousOn G R) (hi : InjOn G R) {w : X → ℂ} (hw : Continuous w)
    (h0 : ∀ x ∈ G '' R, w x ≠ 0) :
    ∃ ℓ : X → ℂ, ContinuousOn ℓ (G '' R) ∧ ∀ x ∈ G '' R, Complex.exp (ℓ x) = w x := by
  rcases R.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp, by simp⟩
  have : ContractibleSpace R := hR.contractibleSpace hne
  have : LocallyPathConnectedSpace R := hR.locallyPathConnectedSpace
  have : CompactSpace R := isCompact_iff_compactSpace.1 hRc
  let e : R → X := fun y => G y
  have hec : Continuous e := continuousOn_iff_continuous_domRestrict.1 hG
  have hei : Function.Injective e := hi.injective
  obtain ⟨f, hf, hfe⟩ := exists_log (hw.comp hec) fun y => h0 _ ⟨y, y.2, rfl⟩
  refine ⟨Function.extend e f 0, ?_, ?_⟩
  · have hq : IsQuotientMap (rangeFactorization e) :=
      (Continuous.isClosedMap (hec.subtype_mk _)).isQuotientMap (hec.subtype_mk _)
        rangeFactorization_surjective
    rw [image_eq_range, continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
    exact hf.congr fun y => (hei.extend_apply f 0 y).symm
  · rintro _ ⟨y, hy, rfl⟩
    have h1 : Function.extend e f 0 (e ⟨y, hy⟩) = f ⟨y, hy⟩ := hei.extend_apply _ _ _
    exact (congrArg Complex.exp h1).trans (hfe _)

/-- A continuous function on an open piece of a Hausdorff space that tends to a constant at
infinity extends continuously by that constant. -/
theorem continuous_extend_const {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] [T2Space X]
    {φ : Y → X} (hφ : IsOpenEmbedding φ) {F : Y → ℂ} (hF : Continuous F) {c : ℂ}
    (hc : Tendsto F (cocompact Y) (𝓝 c)) : Continuous (Function.extend φ F fun _ => c) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ range φ
  · obtain ⟨y, rfl⟩ := hx
    rw [← hφ.continuousAt_iff, Function.extend_comp hφ.injective]
    exact hF.continuousAt
  · rw [ContinuousAt, Function.extend_apply' _ _ _ fun h => hx h]
    intro V hV
    obtain ⟨K, hK, hKV⟩ := mem_cocompact.1 (hc hV)
    rw [mem_map]
    filter_upwards [(hK.image hφ.continuous).isClosed.isOpen_compl.mem_nhds fun h =>
      hx (image_subset_range _ _ h)] with z hz
    by_cases hz' : z ∈ range φ
    · obtain ⟨y, rfl⟩ := hz'
      rw [mem_preimage, hφ.injective.extend_apply]
      exact hKV fun h => hz ⟨y, h, rfl⟩
    · rw [mem_preimage, Function.extend_apply' _ _ _ fun h => hz' h]
      exact mem_of_mem_nhds hV

/-- The closed curve `1 - 2 cos t + i sin t` winds once around `0`, so it has no periodic
logarithm. -/
theorem false_of_log_ellipse {ℓ : ℝ → ℂ} (hℓ : Continuous ℓ) (hp : ℓ (2 * Real.pi) = ℓ 0)
    {a : ℝ → ℝ} (ha : ∀ t, 0 < a t)
    (h : ∀ t, Complex.exp (ℓ t) =
      a t * ((1 - 2 * Real.cos t : ℝ) + (Real.sin t : ℝ) * Complex.I)) : False := by
  set u : ℝ → ℂ := fun t => -(Complex.exp (t * Complex.I) *
    ((1 - 2 * Real.cos t : ℝ) + (Real.sin t : ℝ) * Complex.I)) with hu
  have hre : ∀ t, 0 < (u t).re := fun t => by
    have h1 : (u t).re = Real.cos t ^ 2 - Real.cos t + 1 := by
      simp only [hu, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.neg_re,
        Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith [Real.sin_sq_add_cos_sq t]
    rw [h1]
    nlinarith [sq_nonneg (Real.cos t - 1 / 2)]
  have huc : Continuous u := by fun_prop
  have hu0 : ∀ t, u t ≠ 0 := fun t h0 => by simpa [h0] using hre t
  have hG : Continuous fun t => Complex.arg (u t) - t + Real.pi :=
    ((continuous_iff_continuousAt.2 fun t => (Complex.continuousAt_arg
      (Complex.mem_slitPlane_iff.2 (.inl (hre t)))).comp huc.continuousAt).sub
        continuous_id).add continuous_const
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (Complex.continuous_im.comp hℓ) hG fun t => by
    set z : ℂ := (1 - 2 * Real.cos t : ℝ) + (Real.sin t : ℝ) * Complex.I with hz
    have hut : u t = -(Complex.exp (t * Complex.I) * z) := rfl
    have hn : ‖u t‖ = ‖z‖ := by
      rw [hut, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hz0 : (‖z‖ : ℂ) ≠ 0 := by
      rw [← hn]
      exact_mod_cast norm_ne_zero_iff.2 (hu0 t)
    have h1 : Complex.exp ((ℓ t).im * Complex.I) * ‖z‖ = z := by
      have e := h t
      have e' := congrArg norm e
      rw [Complex.norm_exp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha t).le] at e'
      have ha' : (a t : ℂ) ≠ 0 := by exact_mod_cast (ha t).ne'
      apply mul_left_cancel₀ ha'
      rw [← e, ← Complex.re_add_im (ℓ t), Complex.exp_add, ← Complex.ofReal_exp]
      simp only [Complex.re_add_im, e', Complex.ofReal_mul]
      ring
    have h2 : Complex.exp ((Complex.arg (u t) - t + Real.pi : ℝ) * Complex.I) * ‖z‖ = z := by
      have e := Complex.norm_mul_exp_arg_mul_I (u t)
      rw [hn] at e
      have : ((Complex.arg (u t) - t + Real.pi : ℝ) : ℂ) * Complex.I =
          Complex.arg (u t) * Complex.I + (-(t * Complex.I) + Real.pi * Complex.I) := by
        push_cast
        ring
      rw [this, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, mul_right_comm,
        mul_comm (Complex.exp _) (‖z‖ : ℂ), e, hut, Complex.exp_neg]
      field_simp [Complex.exp_ne_zero]
    refine Circle.ext ?_
    rw [Circle.coe_exp, Circle.coe_exp]
    exact mul_right_cancel₀ hz0 (h1.trans h2.symm)
  have e0 := hm 0
  have e1 := hm (2 * Real.pi)
  have u0 : u 0 = 1 := by simp [hu]; norm_num
  have u1 : u (2 * Real.pi) = 1 := by
    rw [← u0]
    simp [hu]
  simp only [Function.comp_apply, hp, u0, u1, Complex.arg_one] at e0 e1
  linarith [Real.pi_pos]

/-- The centre `(1, 0, 0)` of the second circle of the standard Hopf link. -/
def linkCentre : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]

/-- A function on `ℝ³` that tends to `1` at infinity and vanishes exactly on the second circle of
the standard Hopf link. -/
def linkField (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((dist p linkCentre ^ 2 - 1 : ℝ) + (p 1 : ℝ) * Complex.I) / (1 + dist p linkCentre ^ 2 : ℝ)

theorem one_add_dist_sq_ne_zero (p : EuclideanSpace ℝ (Fin 3)) :
    ((1 + dist p linkCentre ^ 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (by positivity : (0 : ℝ) < 1 + dist p linkCentre ^ 2).ne'

theorem continuous_linkField : Continuous linkField :=
  Continuous.div (by fun_prop) (by fun_prop) one_add_dist_sq_ne_zero

theorem dist_linkCentre_sq (p : EuclideanSpace ℝ (Fin 3)) :
    dist p linkCentre ^ 2 = (p 0 - 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [linkCentre, Real.dist_eq, sq_abs]

theorem tendsto_linkField : Tendsto linkField (cocompact _) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun p => 3 / dist p linkCentre) (cocompact (EuclideanSpace ℝ (Fin 3)))
      (𝓝 0) := (tendsto_dist_right_cocompact_atTop linkCentre).const_div_atTop 3
  refine squeeze_zero' (.of_forall fun p => norm_nonneg _) ?_ h1
  filter_upwards [(tendsto_dist_right_cocompact_atTop linkCentre).eventually_gt_atTop 0] with p hp
  have e : linkField p - 1 =
      (((-2 : ℝ) : ℂ) + (p 1 : ℝ) * Complex.I) / (1 + dist p linkCentre ^ 2 : ℝ) := by
    rw [linkField, div_sub_one (one_add_dist_sq_ne_zero p)]
    congr 1
    push_cast
    ring
  have h2 : |p 1| ≤ dist p linkCentre := by
    rw [← abs_of_nonneg (dist_nonneg (x := p) (y := linkCentre)), ← sq_le_sq, dist_linkCentre_sq]
    nlinarith [sq_nonneg (p 0 - 1), sq_nonneg (p 2)]
  have h3 : ‖((-2 : ℝ) : ℂ) + (p 1 : ℝ) * Complex.I‖ ≤ 2 + dist p linkCentre := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real]
      norm_num
    · rwa [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_le_div_iff₀ (by positivity) hp]
  nlinarith [mul_le_mul_of_nonneg_right h3 hp.le, sq_nonneg (dist p linkCentre - 1)]

/-- The zeros of the function are the points of the second circle. -/
theorem exists_of_linkField_eq_zero {p : EuclideanSpace ℝ (Fin 3)} (h : linkField p = 0) :
    ∃ t, p = Clasper.hopfCircle true 1 t := by
  rw [linkField, div_eq_zero_iff, or_iff_left (one_add_dist_sq_ne_zero p)] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add] at h1 h2
  rw [dist_linkCentre_sq, h2] at h1
  obtain ⟨t, ht⟩ : ∃ t : ℝ, Real.cos t = p 0 - 1 ∧ Real.sin t = -p 2 := by
    have hn : ‖(⟨p 0 - 1, -p 2⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
      linarith
    have e := Complex.norm_mul_exp_arg_mul_I (⟨p 0 - 1, -p 2⟩ : ℂ)
    rw [hn, Complex.ofReal_one, one_mul] at e
    exact ⟨_, by simpa only [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re e,
      by simpa only [Complex.exp_ofReal_mul_I_im] using congrArg Complex.im e⟩
  refine ⟨t, ?_⟩
  ext i
  fin_cases i <;> simp [Clasper.hopfCircle, ht, h2]

theorem linkField_hopfCircle (t : ℝ) : linkField (Clasper.hopfCircle false 1 t) =
    (3 - 2 * Real.cos t : ℝ)⁻¹ * ((1 - 2 * Real.cos t : ℝ) + (Real.sin t : ℝ) * Complex.I) := by
  have h1 : dist (Clasper.hopfCircle false 1 t) linkCentre ^ 2 = 2 - 2 * Real.cos t := by
    rw [dist_linkCentre_sq]
    simp only [Clasper.hopfCircle, Bool.false_eq_true, if_false, one_mul]
    simp
    nlinarith [Real.sin_sq_add_cos_sq t]
  have h2 : Clasper.hopfCircle false 1 t 1 = Real.sin t := by simp [Clasper.hopfCircle]
  rw [linkField, h1, h2, div_eq_inv_mul]
  congr 2
  · push_cast; ring
  · push_cast; ring

/-- **Discs do not separate linked circles.**  If a closed set on which every continuous function
without zeros has a logarithm misses the two circles of a Hopf link in a ball, then the two circles
lie in one open connected part of the ball off the set. -/
theorem exists_linked_component {X : Type*} [TopologicalSpace X] [T2Space X]
    {φ : EuclideanSpace ℝ (Fin 3) → X} (hφ : IsOpenEmbedding φ) {β : Set X} (hβ : IsClosed β)
    (hlog : ∀ w : X → ℂ, Continuous w → (∀ x ∈ β, w x ≠ 0) →
      ∃ ℓ : X → ℂ, ContinuousOn ℓ β ∧ ∀ x ∈ β, Complex.exp (ℓ x) = w x)
    (hA : ∀ t, φ (Clasper.hopfCircle false 1 t) ∉ β)
    (hB : ∀ t, φ (Clasper.hopfCircle true 1 t) ∉ β) :
    ∃ W : Set X, IsOpen W ∧ IsPreconnected W ∧ W ⊆ range φ \ β ∧
      (∀ t, φ (Clasper.hopfCircle false 1 t) ∈ W) ∧ ∀ t, φ (Clasper.hopfCircle true 1 t) ∈ W := by
  set A := Clasper.hopfCircle false 1 with hAdef
  set B := Clasper.hopfCircle true 1 with hBdef
  have hAc : Continuous A := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hBc : Continuous B := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  set O : Set (EuclideanSpace ℝ (Fin 3)) := (φ ⁻¹' β)ᶜ with hO
  have hOo : IsOpen O := (hβ.preimage hφ.continuous).isOpen_compl
  set W := connectedComponentIn O (A 0) with hW
  have hWo : IsOpen W := hOo.connectedComponentIn
  have hAW : ∀ t, A t ∈ W := fun t =>
    (isPreconnected_range hAc).subset_connectedComponentIn (mem_range_self 0)
      (range_subset_iff.2 hA) (mem_range_self t)
  have hWO : W ⊆ O := connectedComponentIn_subset _ _
  suffices h0 : B 0 ∈ W by
    refine ⟨φ '' W, hφ.isOpenMap _ hWo, isPreconnected_connectedComponentIn.image _
      hφ.continuous.continuousOn, ?_, fun t => mem_image_of_mem _ (hAW t),
      fun t => mem_image_of_mem _ ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨mem_range_self p, hWO hp⟩
    · rw [hW, connectedComponentIn_eq h0]
      exact (isPreconnected_range hBc).subset_connectedComponentIn (mem_range_self 0)
        (range_subset_iff.2 hB) (mem_range_self t)
  by_contra h0
  have hV : IsOpen (O \ W) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hy, hyW⟩
    refine mem_of_superset (hOo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hy))
      fun z hz => ⟨connectedComponentIn_subset _ _ hz, fun hzW => hyW ?_⟩
    rw [hW, connectedComponentIn_eq hzW, ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn hy
  have hBV : ∀ t, B t ∈ O \ W := fun t => ⟨hB t, fun h => h0 <| by
    rw [hW, connectedComponentIn_eq h]
    exact (isPreconnected_range hBc).subset_connectedComponentIn (mem_range_self t)
        (range_subset_iff.2 hB) (mem_range_self 0)⟩
  have hw0 : ∀ x ∈ β, Function.extend φ linkField (fun _ => 1) x ≠ 0 := fun x hx hx0 => by
    by_cases hxφ : x ∈ range φ
    · obtain ⟨y, rfl⟩ := hxφ
      rw [hφ.injective.extend_apply] at hx0
      obtain ⟨t, rfl⟩ := exists_of_linkField_eq_zero hx0
      exact hB t hx
    · rw [Function.extend_apply' _ _ _ fun h => hxφ h] at hx0
      exact one_ne_zero hx0
  obtain ⟨ℓ, hℓ, hℓe⟩ := hlog _ (continuous_extend_const hφ continuous_linkField tendsto_linkField)
    hw0
  obtain ⟨L, hL⟩ := ContinuousMap.exists_restrict_eq (hβ.preimage hφ.continuous)
    (⟨(φ ⁻¹' β).domRestrict (ℓ ∘ φ), continuousOn_iff_continuous_domRestrict.1
      (hℓ.comp hφ.continuous.continuousOn fun _ h => h)⟩ : C(φ ⁻¹' β, ℂ))
  have hLe : ∀ p ∈ φ ⁻¹' β, Complex.exp (L p) = linkField p := fun p hp => by
    have e1 : L p = ℓ (φ p) := congrArg (fun f : C(φ ⁻¹' β, ℂ) => f ⟨p, hp⟩) hL
    rw [e1, hℓe _ hp, hφ.injective.extend_apply]
  classical
  have hfr : ∀ p ∈ frontier {p | p ∈ O \ W}, p ∈ φ ⁻¹' β := fun p hp => by
    by_contra hpO
    have hpW : p ∈ W := by
      by_contra hpW
      exact hp.2 (hV.interior_eq.symm ▸ ⟨hpO, hpW⟩)
    obtain ⟨q, hqW, hq⟩ := mem_closure_iff.1 hp.1 W hWo hpW
    exact hq.2 hqW
  have hH : Continuous fun p => if p ∈ O \ W then Complex.exp (L p) else linkField p :=
    continuous_if (fun p hp => hLe p (hfr p hp)) (by fun_prop) continuous_linkField.continuousOn
  obtain ⟨θ, hθ, hθe⟩ := exists_log hH fun p => by
    split_ifs with hp
    · exact Complex.exp_ne_zero _
    · intro hp0
      obtain ⟨t, rfl⟩ := exists_of_linkField_eq_zero hp0
      exact hp (hBV t)
  refine false_of_log_ellipse (hθ.comp hAc) ?_ (a := fun t => (3 - 2 * Real.cos t)⁻¹)
    (fun t => inv_pos.2 (by linarith [Real.cos_le_one t])) fun t => ?_
  · simp [hAdef, Clasper.hopfCircle]
  · rw [← linkField_hopfCircle, Function.comp_apply, hθe, if_neg fun h => h.2 (hAW t)]

/-- Two disjoint embedded discs do not separate the circles of a Hopf link that they miss. -/
theorem exists_linked_component_of_discs {X : Type*} [TopologicalSpace X] [T2Space X]
    {φ : EuclideanSpace ℝ (Fin 3) → X} (hφ : IsOpenEmbedding φ) {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {R : Set Y} (hR : Convex ℝ R) (hRc : IsCompact R) {f g : Y → X}
    (hf : ContinuousOn f R) (hg : ContinuousOn g R) (hfi : InjOn f R) (hgi : InjOn g R)
    (hfg : Disjoint (f '' R) (g '' R))
    (hA : ∀ t, φ (Clasper.hopfCircle false 1 t) ∉ f '' R ∪ g '' R)
    (hB : ∀ t, φ (Clasper.hopfCircle true 1 t) ∉ f '' R ∪ g '' R) :
    ∃ W : Set X, IsOpen W ∧ IsPreconnected W ∧ W ⊆ range φ \ (f '' R ∪ g '' R) ∧
      (∀ t, φ (Clasper.hopfCircle false 1 t) ∈ W) ∧ ∀ t, φ (Clasper.hopfCircle true 1 t) ∈ W := by
  have hfR : IsClosed (f '' R) := (hRc.image_of_continuousOn hf).isClosed
  have hgR : IsClosed (g '' R) := (hRc.image_of_continuousOn hg).isClosed
  refine exists_linked_component hφ (hfR.union hgR) (fun w hw h0 => ?_) hA hB
  obtain ⟨ℓ₁, h₁, e₁⟩ := exists_log_image hR hRc hf hfi hw fun x hx => h0 x (.inl hx)
  obtain ⟨ℓ₂, h₂, e₂⟩ := exists_log_image hR hRc hg hgi hw fun x hx => h0 x (.inr hx)
  classical
  have c₁ : EqOn ((f '' R).piecewise ℓ₁ ℓ₂) ℓ₁ (f '' R) := piecewise_eqOn _ _ _
  have c₂ : EqOn ((f '' R).piecewise ℓ₁ ℓ₂) ℓ₂ (g '' R) :=
    (piecewise_eqOn_compl _ _ _).mono fun x hx hx' => disjoint_left.1 hfg hx' hx
  refine ⟨(f '' R).piecewise ℓ₁ ℓ₂, (h₁.congr c₁).union_of_isClosed (h₂.congr c₂) hfR hgR, ?_⟩
  rintro x (hx | hx)
  · rw [c₁ hx, e₁ x hx]
  · rw [c₂ hx, e₂ x hx]

end FurtherTheory.ClasperFusion
