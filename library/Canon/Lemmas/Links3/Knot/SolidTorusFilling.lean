/-
Filling a hole of a piece of the 3-sphere with a solid torus.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Cone
import Canon.Lemmas.Schoenflies.SphereBall
import Canon.Lemmas.TopManifold.Boundary

/-!
# Filling a piece of the 3-sphere with a solid torus

Let `X` be a piece of the 3-sphere whose boundary is a torus, and suppose that a collar of the torus
and a disc on it with a product neighbourhood are embedded outside `X`, as parts of `S¹ × ℂ`.  The
boundary of the union of these parts is a bicollared sphere, and by the generalized Schoenflies
theorem the sphere bounds a ball off `X`.  With this ball in place of what lies there, the outside
of `X` is a solid torus.

## Main results

* `Published3.exists_filling`: the solid torus.
-/

open Metric Set Function Topology Real

noncomputable section

namespace Published3

/-- An embedded ball can be parametrised such that its boundary has a given parametrisation. -/
theorem exists_ball_boundary {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Y] {f : closedBall (0 : E) 1 → Y} (hf : IsEmbedding f)
    {a : sphere (0 : E) 1 → Y} (ha : Continuous a) (hi : Injective a)
    (h : f '' {q | ‖(q : E)‖ = 1} = range a) :
    ∃ F : closedBall (0 : E) 1 → Y, Continuous F ∧ Injective F ∧ range F = range f ∧
      ∀ v : sphere (0 : E) 1, F ⟨v, sphere_subset_closedBall v.2⟩ = a v := by
  let i : sphere (0 : E) 1 → closedBall (0 : E) 1 := inclusion sphere_subset_closedBall
  have hfi : IsEmbedding (f ∘ i) := hf.comp (.inclusion _)
  have hr : range (f ∘ i) = range a := by
    rw [range_comp, ← h]
    congr 1
    ext q
    exact ⟨fun ⟨v, hv⟩ => hv ▸ mem_sphere_zero_iff_norm.1 v.2,
      fun hq => ⟨⟨q, mem_sphere_zero_iff_norm.2 hq⟩, rfl⟩⟩
  let b (v : sphere (0 : E) 1) : sphere (0 : E) 1 :=
    hfi.toHomeomorph.symm ⟨a v, hr ▸ mem_range_self v⟩
  have hb (v) : f (i (b v)) = a v := congrArg Subtype.val (hfi.toHomeomorph.apply_symm_apply _)
  have hbc : Continuous b := hfi.toHomeomorph.symm.continuous.comp (ha.subtype_mk _)
  obtain ⟨Ψ, hΨs, -, hΨb, hΨi⟩ := BordismPresentation.Generation.exists_radialExtension
    (F := Unit) (⟨fun p => b p.2, hbc.comp continuous_snd⟩ : C((Unit × unitInterval) × _, _))
    (fun _ _ w => by
      obtain ⟨v, hv⟩ := hr.le (mem_range_self w)
      exact ⟨v, hfi.injective ((hb v).trans hv)⟩)
    fun _ _ _ v v' hv => hi (by rw [← hb, ← hb v']; exact congrArg (fun w => f (i w)) hv)
  refine ⟨fun x => f (Ψ ((), x)).2, ?_, fun x y hxy => ?_, ?_, fun v => ?_⟩
  · exact hf.continuous.comp (continuous_snd.comp (Ψ.continuous.comp (by fun_prop)))
  · rcases (hΨi ((), x) ((), y)).1 (Prod.ext rfl (hf.injective hxy)) with e | ⟨_, v, v', e, e', hv⟩
    · exact congrArg Prod.snd e
    · have hv' : v = v' := hi (by rw [← hb, ← hb v']; exact congrArg (fun w => f (i w)) hv)
      exact congrArg Prod.snd (e.trans (hv' ▸ e'.symm))
  · refine Subset.antisymm (range_subset_iff.2 fun x => mem_range_self _) ?_
    rintro _ ⟨q, rfl⟩
    obtain ⟨x, hx⟩ := hΨs ((), q)
    exact ⟨x.2, congrArg (fun p => f p.2) hx⟩
  · exact (congrArg (fun p => f p.2) (hΨb () v)).trans (hb v)

/-- Invariance of domain for maps to the 3-sphere. -/
theorem isOpenEmbedding_sphere {N : Type*} [TopologicalSpace N]
    (hN : ∀ p : N, ∃ φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)), p ∈ φ.source)
    {g : N → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hg : Continuous g) (hi : Injective g) :
    IsOpenEmbedding g :=
  .of_continuous_injective_isOpenMap hg hi (Brouwer.isOpenMap_of_continuous_of_injective
    (E := EuclideanSpace ℝ (Fin 3)) (F := EuclideanSpace ℝ (Fin 3)) rfl continuous_id injective_id
    hN (fun q => ⟨chartAt _ q, mem_chart_source _ q⟩) hg hi)

/-- The part of `S¹ × ℂ` that stays: a sector and the outside of a solid torus. -/
def frame : Set (Circle × ℂ) := {p | -(1 / 10) < (p.1 : ℂ).im ∨ 19 / 10 < ‖p.2‖}

theorem isOpen_frame : IsOpen frame := by
  have h1 : IsOpen {p : Circle × ℂ | -(1 / 10) < (p.1 : ℂ).im} :=
    isOpen_lt continuous_const (by fun_prop)
  have h2 : IsOpen {p : Circle × ℂ | 19 / 10 < ‖p.2‖} := isOpen_lt continuous_const (by fun_prop)
  exact h1.union h2

/-- The part of `S¹ × ℂ` that is replaced by a ball, in the coordinates angle and disc. -/
def plug : Set (ℝ × ℂ) := Icc (-π) 0 ×ˢ closedBall 0 (39 / 20)

/-- The point with a given angle. -/
def wrap (q : ℝ × ℂ) : Circle × ℂ := (Circle.exp q.1, q.2)

@[fun_prop] theorem continuous_wrap : Continuous wrap := by
  unfold wrap
  fun_prop

theorem im_wrap (q : ℝ × ℂ) : ((wrap q).1 : ℂ).im = sin q.1 := by
  rw [wrap, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The boundary of the plug. -/
theorem frontier_plug : frontier plug = {q ∈ plug | q.1 = -π ∨ q.1 = 0 ∨ ‖q.2‖ = 39 / 20} := by
  ext q
  rw [plug, frontier_prod_eq, frontier_Icc (by linarith [pi_pos]),
    frontier_closedBall _ (by norm_num), closure_Icc, isClosed_closedBall.closure_eq]
  simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff,
    mem_sphere_zero_iff_norm, mem_closedBall_zero_iff]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨⟨h, h'.le⟩, .inr (.inr h')⟩
    · refine ⟨⟨?_, h'⟩, h.imp_right .inl⟩
      rcases h with h | h <;> rw [h]
      · exact left_mem_Icc.2 (by linarith [pi_pos])
      · exact right_mem_Icc.2 (by linarith [pi_pos])
  · rintro ⟨⟨h, h'⟩, h1 | h1 | h1⟩
    · exact .inr ⟨.inl h1, h'⟩
    · exact .inr ⟨.inr h1, h'⟩
    · exact .inl ⟨h, h1⟩

/-- The plug is a ball. -/
theorem exists_homeomorph_plug : ∃ g : EuclideanSpace ℝ (Fin 3) ≃ₜ ℝ × ℂ,
    g '' closedBall 0 1 = plug ∧ g '' sphere 0 1 = frontier plug := by
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ := .ofFinrankEq (by
    rw [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_self,
      Complex.finrank_real_complex])
  have hK : IsClosed plug := isClosed_Icc.prod isClosed_closedBall
  have hL (A : Set (ℝ × ℂ)) : L '' (L ⁻¹' A) = A := image_preimage_eq A L.surjective
  have hi : interior (L ⁻¹' plug) = L ⁻¹' interior plug :=
    (L.toHomeomorph.preimage_interior plug).symm
  obtain ⟨h, -, hc, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := L ⁻¹' plug) (((convex_Icc _ _).prod (convex_closedBall _ _)).linear_preimage
      L.toLinearMap) (by
      rw [hi]
      refine (Nonempty.preimage ?_ L.surjective)
      rw [plug, interior_prod_eq, interior_Icc, interior_closedBall _ (by norm_num)]
      exact (nonempty_Ioo.2 (by linarith [pi_pos])).prod ⟨0, mem_ball_self (by norm_num)⟩) (by
      rw [show L ⁻¹' plug = L.symm '' plug from (L.symm.image_eq_preimage_symm plug).symm]
      exact ((isCompact_Icc.prod (isCompact_closedBall _ _)).image L.symm.continuous).isBounded)
  have key (A) : (h.symm.trans L.toHomeomorph) '' (h '' A) = L '' A := by
    rw [image_image]
    simp
  refine ⟨h.symm.trans L.toHomeomorph, ?_, ?_⟩
  · rw [← hc, key, (hK.preimage L.continuous).closure_eq, hL]
  · rw [← hf, key]
    exact (L.toHomeomorph.image_frontier _).trans (congrArg frontier (hL plug))

/-- Points with angles near the plug are determined by their images in `S¹ × ℂ`. -/
theorem injOn_wrap : InjOn wrap (Ioo (-π - 1) 1 ×ˢ univ) := by
  rintro ⟨θ, v⟩ ⟨h1, -⟩ ⟨θ', v'⟩ ⟨h2, -⟩ h
  obtain ⟨h3, rfl⟩ := Prod.ext_iff.1 h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h3
  have hm0 : m = 0 := by
    have hπ := pi_gt_three
    simp only [mem_Ioo] at h1 h2
    have h4 : (-1 : ℝ) < m := by
      by_contra! h
      nlinarith
    have h5 : (m : ℝ) < 1 := by
      by_contra! h
      nlinarith
    have h6 : -1 < m := by exact_mod_cast h4
    have h7 : m < 1 := by exact_mod_cast h5
    omega
  exact Prod.ext (by simpa [hm0] using hm) rfl

variable {Φ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The image of the boundary of the plug is a bicollared sphere. -/
theorem exists_bicollar (hc : ContinuousOn Φ frame) (hi : InjOn Φ frame)
    {g : EuclideanSpace ℝ (Fin 3) ≃ₜ ℝ × ℂ} (hg : g '' sphere 0 1 = frontier plug) :
    ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsOpenEmbedding c ∧ ∀ s, c (s, 0) = Φ (wrap (g s)) := by
  have hO : IsOpen (wrap ⁻¹' frame ∩ Ioo (-π - 1) 1 ×ˢ univ) :=
    (isOpen_frame.preimage continuous_wrap).inter (isOpen_Ioo.prod isOpen_univ)
  have hsub : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆
      g ⁻¹' (wrap ⁻¹' frame ∩ Ioo (-π - 1) 1 ×ˢ univ) := by
    rw [← image_subset_iff, hg, frontier_plug]
    rintro q ⟨⟨⟨h1, h2⟩, -⟩, h⟩
    refine ⟨?_, ⟨by linarith, by linarith⟩, trivial⟩
    rcases h with h | h | h
    · left
      rw [im_wrap, h]
      norm_num
    · left
      rw [im_wrap, h]
      norm_num
    · right
      show 19 / 10 < ‖q.2‖
      rw [h]
      norm_num
  obtain ⟨δ, hδ, hδs⟩ := (isCompact_sphere _ _).exists_thickening_subset_open
    (hO.preimage g.continuous) hsub
  have hδ' : 0 < min δ (1 / 2) := lt_min hδ one_half_pos
  let ψ := OpenPartialHomeomorph.univBall (0 : ℝ) (min δ (1 / 2))
  have hψ (t : ℝ) : |ψ t| < min δ (1 / 2) := by
    have : ψ t ∈ ball (0 : ℝ) (min δ (1 / 2)) := by
      rw [← OpenPartialHomeomorph.univBall_target (0 : ℝ) hδ']
      exact ψ.map_source (by simp [ψ])
    simpa using this
  have hψi : Injective ψ := fun s t h => ψ.injOn (by simp [ψ]) (by simp [ψ]) h
  have hψc : Continuous ψ := by
    rw [← continuousOn_univ]
    simpa [ψ] using ψ.continuousOn
  let m (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) : EuclideanSpace ℝ (Fin 3) :=
    (1 + ψ p.2) • (p.1 : EuclideanSpace ℝ (Fin 3))
  have hpos (t : ℝ) : 0 < 1 + ψ t := by
    have := (abs_lt.1 ((hψ t).trans_le (min_le_right _ _))).1
    linarith
  have hmn (p) : ‖m p‖ = 1 + ψ p.2 := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one, Real.norm_of_nonneg (hpos _).le]
  have hmi : Injective m := fun p q h => by
    have h1 : ψ p.2 = ψ q.2 := by
      have := congrArg norm h
      rw [hmn, hmn] at this
      linarith
    have h2 : (1 + ψ p.2) • (p.1 : EuclideanSpace ℝ (Fin 3)) = (1 + ψ q.2) • (q.1 : _) := h
    rw [h1] at h2
    exact Prod.ext (Subtype.ext (smul_right_injective _ (hpos _).ne' h2)) (hψi h1)
  have hmem (p) : g (m p) ∈ wrap ⁻¹' frame ∩ Ioo (-π - 1) 1 ×ˢ univ := by
    refine hδs (mem_thickening_iff.2 ⟨p.1, p.1.2, ?_⟩)
    rw [dist_eq_norm, show m p - p.1 = ψ p.2 • (p.1 : EuclideanSpace ℝ (Fin 3)) by
      simp [m, add_smul], norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one, Real.norm_eq_abs]
    exact (hψ _).trans_le (min_le_left _ _)
  refine ⟨fun p => Φ (wrap (g (m p))), isOpenEmbedding_sphere (fun p => ?_) ?_ fun p q h => ?_,
    fun s => ?_⟩
  · exact TopManifold.exists_chart_prod (k := 2) (m := 1) ⟨chartAt _ p.1, mem_chart_source _ _⟩
      ⟨(ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by simp)).toHomeomorph.toOpenPartialHomeomorph,
        by simp⟩
  · exact hc.comp_continuous (by fun_prop) fun p => (hmem p).1
  · exact hmi (g.injective (injOn_wrap (hmem p).2 (hmem q).2 (hi (hmem p).1 (hmem q).1 h)))
  · simp [m, ψ, OpenPartialHomeomorph.univBall_apply_zero]

/-- The part of the solid torus of radius two off the plug. -/
def shell : Set (Circle × ℂ) := {p | (39 / 20 < ‖p.2‖ ∨ 0 < (p.1 : ℂ).im) ∧ ‖p.2‖ ≤ 2}

theorem shell_subset : shell ⊆ frame := fun _ h =>
  h.1.symm.imp (fun h => by linarith) fun h => by linarith

theorem isPreconnected_shell : IsPreconnected shell := by
  have h1 : {v : ℂ | 39 / 20 < ‖v‖ ∧ ‖v‖ ≤ 2} =
      (fun p : ℝ × Circle => (p.1 : ℂ) * p.2) '' (Ioc (39 / 20) 2 ×ˢ univ) := by
    ext v
    constructor
    · rintro ⟨h, h'⟩
      refine ⟨(‖v‖, Circle.exp v.arg), ⟨⟨h, h'⟩, trivial⟩, ?_⟩
      show (‖v‖ : ℂ) * Circle.exp v.arg = v
      rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
    · rintro ⟨⟨r, u⟩, ⟨⟨h, h'⟩, -⟩, rfl⟩
      have : ‖(r : ℂ) * u‖ = r := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      exact ⟨h.trans_eq this.symm, this.trans_le h'⟩
  have h2 : {z : Circle | 0 < (z : ℂ).im} = Circle.exp '' Ioo 0 π := by
    ext z
    constructor
    · intro h
      have hz := Complex.arg_mem_Ioc (z : ℂ)
      refine ⟨Complex.arg z, ⟨?_, hz.2.lt_of_ne fun e => ?_⟩, Circle.exp_arg z⟩
      · refine (Complex.arg_nonneg_iff.2 h.le).lt_of_ne fun e => ?_
        exact h.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
      · exact h.ne' (Complex.arg_eq_pi_iff.1 e).2
    · rintro ⟨θ, h, rfl⟩
      show 0 < ((wrap (θ, 0)).1 : ℂ).im
      rw [im_wrap]
      exact sin_pos_of_mem_Ioo h
  have h3 : shell = univ ×ˢ {v : ℂ | 39 / 20 < ‖v‖ ∧ ‖v‖ ≤ 2} ∪
      {z : Circle | 0 < (z : ℂ).im} ×ˢ closedBall 0 2 := by
    ext p
    simp only [shell, mem_union, mem_prod, mem_univ, true_and, mem_closedBall_zero_iff]
    exact or_and_right
  rw [h3]
  refine IsPreconnected.union (Circle.exp (π / 2), 2) ⟨trivial, by norm_num, by norm_num⟩
    ⟨h2.ge ⟨π / 2, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, rfl⟩, by simp⟩
    (isPreconnected_univ.prod ?_) (IsPreconnected.prod ?_ (convex_closedBall _ _).isPreconnected)
  · rw [h1]
    exact (isPreconnected_Ioc.prod isPreconnected_univ).image _ (by fun_prop)
  · rw [h2]
    exact isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn

/-- The angle of a point of the lower half circle. -/
def lowerAngle (z : Circle) : ℝ := -arccos (z : ℂ).re

@[fun_prop] theorem continuous_lowerAngle : Continuous lowerAngle :=
  (continuous_arccos.comp (Complex.continuous_re.comp continuous_subtype_val)).neg

theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := z.normSq_coe
  rw [Complex.normSq_apply] at this
  linarith

theorem exp_lowerAngle {z : Circle} (h : (z : ℂ).im ≤ 0) : Circle.exp (lowerAngle z) = z := by
  have h1 := re_sq_add_im_sq z
  refine Circle.ext (Complex.ext ?_ ?_)
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, lowerAngle, cos_neg,
      cos_arccos (by nlinarith) (by nlinarith)]
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, lowerAngle, sin_neg, sin_arccos,
      show 1 - (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 by linarith, sqrt_sq_eq_abs, abs_of_nonpos h,
      neg_neg]

theorem lowerAngle_of_im_eq_zero {z : Circle} (h : (z : ℂ).im = 0) :
    lowerAngle z = -π ∨ lowerAngle z = 0 := by
  have h1 := re_sq_add_im_sq z
  rw [h] at h1
  rcases mul_self_eq_one_iff.1 (show (z : ℂ).re * (z : ℂ).re = 1 by linarith) with h2 | h2
  · exact .inr (by simp [lowerAngle, h2])
  · exact .inl (by simp [lowerAngle, h2])

/-- The points of the boundary of the plug lie off `X` and off the shell. -/
theorem wrap_mem_of_mem_frontier {q : ℝ × ℂ} (h : q ∈ frontier plug) :
    wrap q ∈ frame ∧ wrap q ∉ shell ∧ ‖(wrap q).2‖ < 2 := by
  rw [frontier_plug] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h⟩ := h
  have h3' : ‖(wrap q).2‖ ≤ 39 / 20 := mem_closedBall_zero_iff.1 h3
  have h4 : ((wrap q).1 : ℂ).im ≤ 0 := by
    rw [im_wrap]
    exact sin_nonpos_of_nonpos_of_neg_pi_le h2 h1
  refine ⟨?_, fun hs => hs.1.elim (fun h => by linarith) fun h => by linarith, by linarith⟩
  rcases h with h | h | h
  · left
    rw [im_wrap, h]
    norm_num
  · left
    rw [im_wrap, h]
    norm_num
  · right
    show 19 / 10 < ‖q.2‖
    rw [h]
    norm_num

/-- **Filling with a solid torus.**  Let `X` be a closed connected set of the 3-sphere, and `Φ` an
embedding of the frame that sends the part of radius at least two to `X` and the rest off `X`, such
that the points of `X` are surrounded by `X` and the image.  Then some open embedding of `S¹ × ℂ`
that agrees with `Φ` from radius two on has a complement of its solid torus of radius two that is
`X`. -/
theorem exists_filling (hc : ContinuousOn Φ frame) (hi : InjOn Φ frame)
    {X : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hX : IsClosed X) (hXc : IsPreconnected X)
    (h2 : ∀ p ∈ frame, Φ p ∈ X ↔ 2 ≤ ‖p.2‖)
    (hn : ∀ x ∈ X, X ∪ Φ '' {p | 39 / 20 < ‖p.2‖} ∈ 𝓝 x) :
    ∃ μ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsOpenEmbedding μ ∧
      (∀ p, 2 ≤ ‖p.2‖ → μ p = Φ p) ∧ (μ '' {p | ‖p.2‖ < 2})ᶜ = X := by
  classical
  obtain ⟨g, hg, hgs⟩ := exists_homeomorph_plug
  obtain ⟨c, hce, hc0⟩ := exists_bicollar hc hi hgs
  have hfr (s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : g s ∈ frontier plug :=
    hgs ▸ mem_image_of_mem g s.2
  have hXΦ : Φ (1, 2) ∈ X := (h2 _ (.inr (by norm_num))).2 (by norm_num)
  have hK : IsPreconnected (X ∪ Φ '' shell) :=
    IsPreconnected.union (Φ (1, 2)) hXΦ
      ⟨(1, 2), ⟨.inl (by norm_num), by norm_num⟩, rfl⟩ hXc
      (isPreconnected_shell.image _ (hc.mono shell_subset))
  have hd : Disjoint (range fun s => c (s, 0)) (X ∪ Φ '' shell) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ h
    obtain ⟨h3, h4, h5⟩ := wrap_mem_of_mem_frontier (hfr s)
    simp only [hc0] at h
    rcases h with h | ⟨p, hp, h⟩
    · exact h5.not_ge ((h2 _ h3).1 h)
    · exact h4 (hi (shell_subset hp) h3 h ▸ hp)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨f, hf, hfs, hfd⟩ := Schoenflies.exists_ball_sphere_disjoint (n := 3) (by norm_num) hce hK
    ⟨_, .inl hXΦ⟩ hd
  obtain ⟨F, hFc, hFi, hFr, hFb⟩ := exists_ball_boundary hf (a := fun s => c (s, 0))
    (hce.continuous.comp (by fun_prop))
    (fun s t h => congrArg Prod.fst (hce.injective h)) hfs
  -- the map of the ball in coordinates
  let G : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    extend Subtype.val F fun _ => F ⟨0, by simp⟩
  have hG (x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) : G x = F x :=
    Subtype.val_injective.extend_apply _ _ _
  have hGc : ContinuousOn G (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hFc.congr fun x => (hG x).symm
  let B : Set (Circle × ℂ) := {p | (p.1 : ℂ).im ≤ 0 ∧ ‖p.2‖ ≤ 39 / 20}
  have hB : IsClosed B := by
    have h1 : IsClosed {p : Circle × ℂ | (p.1 : ℂ).im ≤ 0} :=
      isClosed_le (by fun_prop) continuous_const
    have h2 : IsClosed {p : Circle × ℂ | ‖p.2‖ ≤ 39 / 20} :=
      isClosed_le (by fun_prop) continuous_const
    exact h1.inter h2
  let a (p : Circle × ℂ) : ℝ × ℂ := (lowerAngle p.1, p.2)
  have ha {p} (hp : p ∈ B) : a p ∈ plug :=
    ⟨⟨neg_le_neg (arccos_le_pi _), neg_nonpos.2 (arccos_nonneg _)⟩, mem_closedBall_zero_iff.2 hp.2⟩
  have hwa {p} (hp : p ∈ B) : wrap (a p) = p := Prod.ext (exp_lowerAngle hp.1) rfl
  have hga {p} (hp : p ∈ B) : g.symm (a p) ∈ closedBall 0 1 := by
    obtain ⟨x, hx, hxa⟩ := hg.ge (ha hp)
    rwa [← hxa, g.symm_apply_apply]
  have hcompl {p} (hp : p ∉ B) : p ∈ frame ∧ Φ p ∈ X ∪ Φ '' shell := by
    have h1 : 39 / 20 < ‖p.2‖ ∨ 0 < (p.1 : ℂ).im := by
      by_contra! h
      exact hp ⟨h.2, h.1⟩
    have h3 : p ∈ frame := h1.symm.imp (fun h => by linarith) fun h => by linarith
    refine ⟨h3, ?_⟩
    rcases le_total 2 ‖p.2‖ with h | h
    · exact .inl ((h2 p h3).2 h)
    · exact .inr ⟨p, ⟨h1, h⟩, rfl⟩
  have hball {p} (hp : p ∈ B) : G (g.symm (a p)) ∈ range f := by
    rw [← hFr, show G (g.symm (a p)) = _ from hG ⟨_, hga hp⟩]
    exact mem_range_self _
  let μ := B.piecewise (fun p => G (g.symm (a p))) Φ
  have hμ {p} (hp : p ∈ B) : μ p = G (g.symm (a p)) := piecewise_eq_of_mem _ _ _ hp
  have hμ' {p} (hp : p ∉ B) : μ p = Φ p := piecewise_eq_of_notMem _ _ _ hp
  have hout {p : Circle × ℂ} (hp : 39 / 20 < ‖p.2‖) : p ∉ B := fun h => hp.not_ge h.2
  have hclos : closure Bᶜ ⊆ {p | 0 ≤ (p.1 : ℂ).im ∨ 39 / 20 ≤ ‖p.2‖} := by
    have h1 : IsClosed {p : Circle × ℂ | 0 ≤ (p.1 : ℂ).im} :=
      isClosed_le continuous_const (by fun_prop)
    have h2 : IsClosed {p : Circle × ℂ | 39 / 20 ≤ ‖p.2‖} :=
      isClosed_le continuous_const (by fun_prop)
    refine closure_minimal (fun p hp => ?_) (h1.union h2)
    by_contra! h
    exact hp ⟨(not_le.1 fun h' => h (.inl h')).le, (not_le.1 fun h' => h (.inr h')).le⟩
  have hμc : Continuous μ := by
    refine continuous_piecewise (fun p hp => ?_) ?_ (hc.mono (hclos.trans fun p hp =>
      hp.imp (fun h => by linarith) fun h => by linarith))
    · have hpB : p ∈ B := hB.frontier_subset hp
      have hpf : a p ∈ frontier plug := by
        rw [frontier_plug]
        refine ⟨ha hpB, ?_⟩
        rw [frontier_eq_closure_inter_closure] at hp
        rcases hclos hp.2 with h | h
        · exact (lowerAngle_of_im_eq_zero (le_antisymm hpB.1 h)).imp_right .inl
        · exact .inr (.inr (le_antisymm hpB.2 h))
      obtain ⟨s, hs, hsa⟩ := hgs.ge hpf
      have h1 := hFb ⟨s, hs⟩
      simp only [hc0, hsa, hwa hpB] at h1
      rw [← hsa, g.symm_apply_apply, ← h1]
      exact hG ⟨s, _⟩
    · rw [hB.closure_eq]
      exact hGc.comp (g.symm.continuous.comp (by fun_prop)).continuousOn fun p hp => hga hp
  have hμi : Injective μ := by
    have key {p q} (hp : p ∈ B) (hq : q ∉ B) : μ p ≠ μ q := fun h => by
      rw [hμ hp, hμ' hq] at h
      exact disjoint_left.1 hfd (hball hp) (h ▸ (hcompl hq).2)
    intro p q h
    by_cases hp : p ∈ B <;> by_cases hq : q ∈ B
    · rw [hμ hp, hμ hq, show G (g.symm (a p)) = _ from hG ⟨_, hga hp⟩,
        show G (g.symm (a q)) = _ from hG ⟨_, hga hq⟩] at h
      rw [← hwa hp, ← hwa hq, g.symm.injective (congrArg Subtype.val (hFi h))]
    · exact absurd h (key hp hq)
    · exact absurd h.symm (key hq hp)
    · rw [hμ' hp, hμ' hq] at h
      exact hi (hcompl hp).1 (hcompl hq).1 h
  have hμo : IsOpenEmbedding μ := isOpenEmbedding_sphere (fun p =>
    TopManifold.exists_chart_prod (k := 1) (m := 2) (TopManifold.exists_chart_circle p.1)
      ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, by simp⟩) hμc hμi
  refine ⟨μ, hμo, fun p hp => hμ' (hout (by linarith)), ?_⟩
  have hXμ {p} (hp : ‖p.2‖ < 2) : μ p ∉ X := fun h => by
    by_cases hpB : p ∈ B
    · rw [hμ hpB] at h
      exact disjoint_left.1 hfd (hball hpB) (.inl h)
    · rw [hμ' hpB, h2 p (hcompl hpB).1] at h
      exact hp.not_ge h
  refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
  · have h3 : X ∪ μ '' {p | ‖p.2‖ < 2} = X ∪ μ '' (univ ×ˢ closedBall 0 2) := by
      refine Subset.antisymm (union_subset_union_right _ (image_mono fun p hp => ⟨trivial,
        mem_closedBall_zero_iff.2 (le_of_lt hp)⟩)) (union_subset subset_union_left ?_)
      rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      rcases (mem_closedBall_zero_iff.1 hp).lt_or_eq with h | h
      · exact .inr ⟨p, h, rfl⟩
      · left
        rw [hμ' (hout (by linarith))]
        exact (h2 p (.inr (by linarith))).2 h.ge
    have h4 : IsClopen (X ∪ μ '' {p | ‖p.2‖ < 2}) := by
      refine ⟨?_, isOpen_iff_mem_nhds.2 ?_⟩
      · rw [h3]
        exact hX.union ((isCompact_univ.prod (isCompact_closedBall _ _)).image hμc).isClosed
      · rintro y (hy | hy)
        · refine Filter.mem_of_superset (hn y hy) (union_subset subset_union_left ?_)
          rintro _ ⟨p, hp, rfl⟩
          rcases lt_or_ge ‖p.2‖ 2 with h | h
          · exact .inr ⟨p, h, hμ' (hout hp)⟩
          · exact .inl ((h2 p (hcompl (hout hp)).1).2 h)
        · exact Filter.mem_of_superset ((hμo.isOpenMap _ (isOpen_lt (by fun_prop)
            continuous_const)).mem_nhds hy) subset_union_right
    have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        norm_num) _ _)
    exact ((h4.eq_univ ⟨_, .inl hXΦ⟩).ge (mem_univ x)).resolve_right hx
  · rintro ⟨p, hp, rfl⟩
    exact hXμ hp hx

end Published3
