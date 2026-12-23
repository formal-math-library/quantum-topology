/-
Disjoint annuli through two joined handles of a surface.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.HandleSlide
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Skein.FillPunctures.Push
import Canon.Lemmas.Surface.EmbeddedCircleBand

/-!
# Annuli through two joined handles

Let `ε` and `ε'` be disjoint handles of an oriented surface, and let `E` join them (`IsJoined`):
`E` puts a strip along the circles of `ε` and meets the end of the wedge of `ε'` at the corner of
this strip. Then the last parallels of the strip close up through `ε'`: the first curve runs along
the first circle of `ε` and along a circle of `ε'`, and so does the second one with the second
circle. They are disjoint embedded circles. Each of them crosses a parallel circle of the strip
exactly once, so that the two together do not separate the complement of a closed set which the
handles do not separate.

## Main results

* `IsJoined.isSmoothEmbedding_firstCurve`, `IsJoined.isSmoothEmbedding_secondCurve`: the curves
  through two joined handles are embedded.
* `exists_isAnnulus_subset`: an embedded circle in an open set is the core of an annulus there.
* `IsJoined.exists_isAnnulus`: two joined handles give two disjoint annuli whose cores do not
  separate.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Gompf

/-- The points of the first curve. -/
theorem firstCurve_eq {X : Type} (ε' E : Circle × Circle → X) (r : ℝ) (z : Circle) :
    firstCurve ε' E r z = ε' (1, -1) ∨
      z ≠ Circle.exp r ∧ firstCurve ε' E r z = E (z, Circle.exp r) := by
  by_cases hz : z = Circle.exp r
  exacts [.inl (if_pos hz), .inr ⟨hz, if_neg hz⟩]

/-- The points of the second curve. -/
theorem secondCurve_eq {X : Type} (ε' E : Circle × Circle → X) (r : ℝ) (z : Circle) :
    secondCurve ε' E r z = ε' (-1, 1) ∨
      z ≠ Circle.exp r ∧ secondCurve ε' E r z = E (Circle.exp r, z) := by
  by_cases hz : z = Circle.exp r
  exacts [.inl (if_pos hz), .inr ⟨hz, if_neg hz⟩]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- A curve on the circle which runs with non-zero velocity. -/
theorem mfderiv_circleExp_comp_ne_zero {a : ℝ → ℝ} {t a' : ℝ} (ha : HasDerivAt a a' t)
    (h : a' ≠ 0) : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun x => Circle.exp (a x)) t ≠ 0 := by
  intro h0
  have h1 := ((Manifold.mdifferentiableAt_circleExp (a t)).hasMFDerivAt.comp t
    ha.hasFDerivAt.hasMFDerivAt).mfderiv.symm.trans h0
  have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (a t) ((1 : ℝ) • a') = 0 :=
    DFunLike.congr_fun h1 (1 : ℝ)
  rw [one_smul] at h2
  exact smul_ne_zero h (Manifold.circleExpVelocity_ne_zero (a t))
    ((Manifold.mfderiv_circleExp_apply (a t) a').symm.trans h2)

/-- A curve on the torus which is parallel to the first circle runs with non-zero velocity. -/
theorem regularAt_fst {a : ℝ → ℝ} {t a' : ℝ} (ha : ContDiff ℝ ∞ a) (h : HasDerivAt a a' t)
    (h0 : a' ≠ 0) (z : Circle) :
    ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (fun x => (Circle.exp (a x), z)) t ∧
      mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun x => (Circle.exp (a x), z)) t ≠ 0 := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun x => Circle.exp (a x)) t :=
    (contMDiff_circleExp.comp ha.contMDiff).contMDiffAt
  refine ⟨h1.prodMk contMDiffAt_const, fun hc => mfderiv_circleExp_comp_ne_zero h h0 ?_⟩
  have h2 := mfderiv_comp (g := Prod.fst) t (mdifferentiableAt_fst (I := 𝓡 1) (I' := 𝓡 1))
    ((h1.prodMk (contMDiffAt_const (c := z) (I' := 𝓡 1))).mdifferentiableAt (by simp))
  rw [hc, ContinuousLinearMap.comp_zero] at h2
  exact h2

/-- A curve on the torus which is parallel to the second circle runs with non-zero velocity. -/
theorem regularAt_snd {a : ℝ → ℝ} {t a' : ℝ} (ha : ContDiff ℝ ∞ a) (h : HasDerivAt a a' t)
    (h0 : a' ≠ 0) (z : Circle) :
    ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (fun x => (z, Circle.exp (a x))) t ∧
      mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun x => (z, Circle.exp (a x))) t ≠ 0 := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun x => Circle.exp (a x)) t :=
    (contMDiff_circleExp.comp ha.contMDiff).contMDiffAt
  refine ⟨contMDiffAt_const.prodMk h1, fun hc => mfderiv_circleExp_comp_ne_zero h h0 ?_⟩
  have h2 := mfderiv_comp (g := Prod.snd) t (mdifferentiableAt_snd (I := 𝓡 1) (I' := 𝓡 1))
    (((contMDiffAt_const (c := z) (I' := 𝓡 1)).prodMk h1).mdifferentiableAt (by simp))
  rw [hc, ContinuousLinearMap.comp_zero] at h2
  exact h2

/-- A closed curve is embedded if it is one to one and is locally the image of a curve on the torus
under a local diffeomorphism. -/
theorem isSmoothEmbedding_of_eventuallyEq [T2Space S] {γ : Circle → S} (hi : Injective γ)
    (h : ∀ t : ℝ, ∃ (F : Circle × Circle → S) (c : ℝ → Circle × Circle),
      γ ∘ Circle.exp =ᶠ[𝓝 t] F ∘ c ∧ IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ F (c t) ∧
      ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ c t ∧
      mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) c t ≠ 0) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ := by
  rw [← Manifold.circleDescent_comp_exp γ]
  refine Manifold.isSmoothEmbedding_circleDescent (by simp) (fun t => ?_)
    (fun t => congrArg γ (Circle.periodic_exp t)) (fun t => ?_) fun s t hst => ?_
  · obtain ⟨F, c, he, hF, hc, -⟩ := h t
    exact (hF.contMDiffAt.comp t hc).congr_of_eventuallyEq he
  · obtain ⟨F, c, he, hF, hc, hd⟩ := h t
    rw [he.mfderiv_eq, mfderiv_comp t (hF.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))]
    refine fun h0 => hd (ContinuousLinearMap.ext fun v => ?_)
    exact (hF.mfderivToContinuousLinearEquiv (by simp)).injective
      ((DFunLike.congr_fun h0 v).trans (map_zero _).symm)
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hi hst)
    exact ⟨m, by linarith⟩

/-- The two circles of a handle form a closed set without interior points. -/
theorem isClosed_and_interior_image_wedge [T2Space S] {δ : Circle × Circle → S}
    (hδ : ∀ p ∈ wedge, IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ δ p) :
    IsClosed (δ '' wedge) ∧ interior (δ '' wedge) = ∅ := by
  have h1 : ContMDiff (𝓡 1) (𝓡 2) ∞ fun z => δ (1, z) := fun z =>
    (hδ (1, z) (.inl rfl)).contMDiffAt.comp z (contMDiffAt_const.prodMk contMDiffAt_id)
  have h2 : ContMDiff (𝓡 1) (𝓡 2) ∞ fun z => δ (z, 1) := fun z =>
    (hδ (z, 1) (.inr rfl)).contMDiffAt.comp z (contMDiffAt_id.prodMk contMDiffAt_const)
  have h3 : δ '' wedge = range (fun z => δ (1, z)) ∪ range fun z => δ (z, 1) := by
    ext x
    constructor
    · rintro ⟨⟨a, b⟩, (rfl | rfl), rfl⟩
      exacts [.inl ⟨b, rfl⟩, .inr ⟨a, rfl⟩]
    · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
      exacts [⟨_, .inl rfl, rfl⟩, ⟨_, .inr rfl, rfl⟩]
  have key : ∀ g : Circle → S, ContMDiff (𝓡 1) (𝓡 2) ∞ g →
      IsClosed (range g) ∧ interior (range g) = ∅ := fun g hg => by
    refine ⟨(isCompact_range hg.continuous).isClosed, ?_⟩
    rw [← Circle.exp_surjective.range_comp g]
    exact Manifold.interior_range_eq_empty_of_contMDiff (by simp) (hg.comp contMDiff_circleExp)
  rw [h3]
  exact ⟨(key _ h1).1.union (key _ h2).1,
    (interior_union_isClosed_of_interior_empty (key _ h1).1 (key _ h2).2).trans (key _ h1).2⟩

omit [IsManifold (𝓡 2) ∞ S] in
/-- The images of the two circles through a point of the torus are transverse. -/
theorem sup_range_mfderiv_eq_top {F : Circle × Circle → S} {γ g : Circle → S} {a b : Circle}
    (hF : IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ F (a, b))
    (hγ : γ =ᶠ[𝓝 a] fun z => F (z, b)) (hg : g =ᶠ[𝓝 b] fun z => F (a, z)) :
    MDifferentiableAt (𝓡 1) (𝓡 2) γ a ∧ MDifferentiableAt (𝓡 1) (𝓡 2) g b ∧
      (LinearMap.range (mfderiv (𝓡 1) (𝓡 2) γ a).toLinearMap :
        Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ⊔
          LinearMap.range (mfderiv (𝓡 1) (𝓡 2) g b).toLinearMap = ⊤ := by
  have hFd := hF.mdifferentiableAt (by simp)
  have h1 : MDifferentiableAt (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun z : Circle => (z, b)) a :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have h2 : MDifferentiableAt (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun z : Circle => (a, z)) b :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  refine ⟨(hFd.comp a h1).congr_of_eventuallyEq hγ, (hFd.comp b h2).congr_of_eventuallyEq hg,
    eq_top_iff.2 fun w _ => ?_⟩
  have h3 := mfderiv_comp a hFd h1
  have h4 := mfderiv_comp b hFd h2
  rw [mfderiv_prod_left] at h3
  rw [mfderiv_prod_right] at h4
  obtain ⟨⟨u, v⟩, rfl⟩ := (hF.mfderivToContinuousLinearEquiv (by simp)).surjective w
  rw [hγ.mfderiv_eq, hg.mfderiv_eq]
  refine Submodule.mem_sup.2 ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, ?_⟩
  let A : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) F (a, b)
  have h5 : A (u, 0) + A (0, v) = A (u, v) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 2) => x + y) (DFunLike.congr_fun h3 u)
    (DFunLike.congr_fun h4 v)).trans h5

/-- The point opposite to `1`. -/
theorem circleExp_pi : Circle.exp π = -1 :=
  Circle.ext (by simp [Circle.coe_exp])

/-- The end of the wedge along the first axis. -/
theorem wedgeEnd_fst {x : ℝ} (hx : x ≠ 0) :
    wedgeEnd !₂[x, 0] = (Circle.exp (-2 * Real.arctan x), -1) := by
  have h1 : x / ‖(!₂[x, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = x⁻¹ := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    field_simp
  refine Prod.ext ?_ ?_
  · show Circle.exp (π + 2 * Real.arctan (x / _)) = _
    rw [h1]
    rcases hx.lt_or_gt with h | h
    · rw [Real.arctan_inv_of_neg h]
      congr 1
      ring
    · rw [Real.arctan_inv_of_pos h]
      exact (congrArg Circle.exp (by ring)).trans (Circle.periodic_exp _)
  · show Circle.exp (π - 2 * Real.arctan (0 / _)) = -1
    rw [zero_div, Real.arctan_zero, mul_zero, sub_zero, circleExp_pi]

/-- The end of the wedge along the second axis. -/
theorem wedgeEnd_snd {y : ℝ} (hy : y ≠ 0) :
    wedgeEnd !₂[0, y] = (-1, Circle.exp (2 * Real.arctan y)) := by
  have h1 : y / ‖(!₂[0, y] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = y⁻¹ := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    field_simp
  refine Prod.ext ?_ ?_
  · show Circle.exp (π + 2 * Real.arctan (0 / _)) = -1
    rw [zero_div, Real.arctan_zero, mul_zero, add_zero, circleExp_pi]
  · show Circle.exp (π - 2 * Real.arctan (y / _)) = _
    rw [h1]
    rcases hy.lt_or_gt with h | h
    · rw [Real.arctan_inv_of_neg h]
      exact (congrArg Circle.exp (by ring)).trans (Circle.periodic_exp _)
    · rw [Real.arctan_inv_of_pos h]
      congr 1
      ring

/-- The reflection of an annulus in its core reverses the orientation. -/
theorem preservesAt_neg_annulus (p : Circle × ℝ) :
    (Surface.circleOrientation.prod Manifold.lineOrientation).PreservesAt
      (-(Surface.circleOrientation.prod Manifold.lineOrientation)) (Prod.map id Neg.neg) p := by
  rw [← Manifold.Orientation.prod_neg]
  exact (Surface.circleOrientation.preservesAt_id p.1).prodMap
    (Manifold.Orientation.preservesAt_neg_real_of_deriv_neg rfl rfl (by simp))
    mdifferentiableAt_id differentiableAt_id.neg.mdifferentiableAt

/-- An embedded circle in an open set is the core of a positive annulus in this set. -/
theorem exists_isAnnulus_subset [T2Space S] (o : Manifold.Orientation (𝓡 2) S) {U : Set S}
    (hU : IsOpen U) {γ : Circle → S} (hγ : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ)
    (hγU : range γ ⊆ U) :
    ∃ A : Circle × ℝ → S, IsAnnulus o A ∧ range A ⊆ U ∧ ∀ θ, A (θ, 0) = γ θ := by
  obtain ⟨e, he, heU, heγ⟩ := Surface.EmbeddedCircle.exists_annulus_subset
    finrank_euclideanSpace_fin o hU hγ hγU
  have hd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ e := fun p => by
    have h1 : Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) e p) :=
      Manifold.IsImmersionAt.mfderiv_injective (by simp) (he.isImmersion.isImmersionAt p)
    have h2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun y => he.contMDiff y)
      ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h2).1 h1⟩
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
    (Surface.circleOrientation.prod Manifold.lineOrientation) o (by simp) isPreconnected_univ
      fun p _ => hd p with h | h
  · exact ⟨e, ⟨hd, he.isEmbedding.injective, fun p => h p trivial⟩, heU, heγ⟩
  · have hn : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map id Neg.neg : Circle × ℝ → Circle × ℝ) :=
      ((Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr
        (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph).isLocalDiffeomorph
    refine ⟨e ∘ Prod.map id Neg.neg, ⟨fun p => (hn p).comp _ _ (hd _),
      he.isEmbedding.injective.comp (injective_id.prodMap neg_injective), fun p => ?_⟩,
      (range_comp_subset_range _ _).trans heU, fun θ => by simp [heγ]⟩
    refine Manifold.Orientation.PreservesAt.comp ?_ (preservesAt_neg_annulus p)
      ((hd _).mdifferentiableAt (by simp)) ((hn p).mdifferentiableAt (by simp))
    exact Manifold.Orientation.preservesAt_neg_left_iff.2 (h _ trivial)

variable {o : Manifold.Orientation (𝓡 2) S} {C : Set S} {ε ε' E : Circle × Circle → S} {r : ℝ}

/-- Near an angle that gives the point of `r` all others give other points. -/
theorem eventually_circleExp_ne {t : ℝ} (ht : Circle.exp t = Circle.exp r) :
    ∀ᶠ x in 𝓝[≠] t, Circle.exp x ≠ Circle.exp r ∧ Circle.exp x = Circle.exp (r + (x - t)) := by
  have h1 : ∀ x, Circle.exp x = Circle.exp (r + (x - t)) := fun x => by
    rw [Circle.exp_add, ← ht, ← Circle.exp_add, add_sub_cancel]
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t Real.pi_pos)] with x hx hxt
  have h2 := abs_lt.1 (Real.dist_eq x t ▸ hxt : |x - t| < π)
  exact ⟨fun h => hx (Circle.exp_injOn_Ioc (a := t - π) (b := t + π) (by linarith)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (h.trans ht.symm)), h1 x⟩

/-- The angle along a circle of the second handle. -/
theorem hasDerivAt_mul_arctan_sub (c t : ℝ) :
    HasDerivAt (fun x => c * Real.arctan (x - t)) c t := by
  simpa using (((hasDerivAt_id t).sub_const t).arctan).const_mul c

/-- The angle along a circle of the second handle is smooth. -/
theorem contDiff_mul_arctan_sub (c t : ℝ) : ContDiff ℝ ∞ fun x => c * Real.arctan (x - t) :=
  contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.sub contDiff_const))

namespace IsJoined

/-- The last angle of the strip gives another point than the angles before it. -/
theorem circleExp_ne (hE : IsJoined o C ε ε' E r) {s : ℝ} (hs : s ∈ Ico 0 r) :
    Circle.exp s ≠ Circle.exp r := fun h =>
  hs.2.ne (Circle.exp_injOn_Icc (a := 0) (b := r) (by linarith [hE.lt_one, Real.pi_gt_three])
    ⟨hs.1, hs.2.le⟩ ⟨hE.pos.le, le_rfl⟩ h)

/-- The strip contains the parallels of the second circle. -/
theorem mem_strip_fst (hE : IsJoined o C ε ε' E r) {s : ℝ} (hs : s ∈ Ico 0 r) (z : Circle) :
    (Circle.exp s, z) ∈ strip r :=
  ⟨⟨s, ⟨hs.1, hs.2.le⟩, .inl rfl⟩, fun h => hE.circleExp_ne hs (Prod.ext_iff.1 h).1⟩

/-- The strip contains the parallels of the first circle. -/
theorem mem_strip_snd (hE : IsJoined o C ε ε' E r) {s : ℝ} (hs : s ∈ Ico 0 r) (z : Circle) :
    (z, Circle.exp s) ∈ strip r :=
  ⟨⟨s, ⟨hs.1, hs.2.le⟩, .inr rfl⟩, fun h => hE.circleExp_ne hs (Prod.ext_iff.1 h).2⟩

/-- The parallels of the second circle are embedded. -/
theorem isSmoothEmbedding_fst [T2Space S] (hE : IsJoined o C ε ε' E r) {s : ℝ} (hs : s ∈ Ico 0 r) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ fun z => E (Circle.exp s, z) := by
  refine isSmoothEmbedding_of_eventuallyEq (fun z z' h => (Prod.ext_iff.1 (hE.injOn
    (hE.mem_strip_fst hs z) (hE.mem_strip_fst hs z') h)).2) fun t =>
    ⟨E, fun x => (Circle.exp s, Circle.exp x), .rfl,
      hE.isLocalDiffeomorphAt _ (hE.mem_strip_fst hs _),
      regularAt_snd contDiff_id (hasDerivAt_id t) one_ne_zero _⟩

/-- The parallels of the first circle are embedded. -/
theorem isSmoothEmbedding_snd [T2Space S] (hE : IsJoined o C ε ε' E r) {s : ℝ} (hs : s ∈ Ico 0 r) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ fun z => E (z, Circle.exp s) := by
  refine isSmoothEmbedding_of_eventuallyEq (fun z z' h => (Prod.ext_iff.1 (hE.injOn
    (hE.mem_strip_snd hs z) (hE.mem_strip_snd hs z') h)).1) fun t =>
    ⟨E, fun x => (Circle.exp x, Circle.exp s), .rfl,
      hE.isLocalDiffeomorphAt _ (hE.mem_strip_snd hs _),
      regularAt_fst contDiff_id (hasDerivAt_id t) one_ne_zero _⟩

/-- The strip contains the last parallels less their crossing. -/
theorem mem_strip_last (hE : IsJoined o C ε ε' E r) {z : Circle} (hz : z ≠ Circle.exp r) :
    (z, Circle.exp r) ∈ strip r ∧ (Circle.exp r, z) ∈ strip r :=
  ⟨⟨⟨r, ⟨hE.pos.le, le_rfl⟩, .inr rfl⟩, fun h => hz (Prod.ext_iff.1 h).1⟩,
    ⟨r, ⟨hE.pos.le, le_rfl⟩, .inl rfl⟩, fun h => hz (Prod.ext_iff.1 h).2⟩

/-- Near the crossing the curves run in the second handle. -/
theorem eventually_eq (hE : IsJoined o C ε ε' E r) {v : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hv : Continuous v) (hvt : ∀ x, v x = 0 ↔ x = t) : ∀ᶠ x in 𝓝[≠] t,
      E (Circle.exp (r + v x 0), Circle.exp (r + v x 1)) = ε' (wedgeEnd (v x)) := by
  refine (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩ : Tendsto v (𝓝[≠] t) (𝓝[≠] 0)).eventually hE.eq_wedgeEnd
  · exact (hvt t).2 rfl ▸ hv.continuousAt.continuousWithinAt
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun h => hx ((hvt x).1 h)

/-- The first curve through the two handles is embedded. -/
theorem isSmoothEmbedding_firstCurve [T2Space S] (hE : IsJoined o C ε ε' E r)
    (hε : ∀ p ∈ wedge, IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ ε' p) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (firstCurve ε' E r) := by
  have hm : ((1, -1) : Circle × Circle) ∈ wedge := .inl rfl
  refine isSmoothEmbedding_of_eventuallyEq (fun z z' h => ?_) fun t => ?_
  · unfold firstCurve at h
    split_ifs at h with h1 h2 h2
    · exact h1.trans h2.symm
    · exact (hE.notMem _ (hE.mem_strip_last h2).1 (.inl ⟨_, hm, h⟩)).elim
    · exact (hE.notMem _ (hE.mem_strip_last h1).1 (.inl ⟨_, hm, h.symm⟩)).elim
    · exact (Prod.ext_iff.1 (hE.injOn (hE.mem_strip_last h1).1 (hE.mem_strip_last h2).1 h)).1
  · by_cases ht : Circle.exp t = Circle.exp r
    · refine ⟨ε', fun x => (Circle.exp (-2 * Real.arctan (x - t)), -1),
        eventuallyEq_nhds_of_eventuallyEq_nhdsNE ?_ ((if_pos ht).trans (by simp)),
        by simpa using hε _ hm, regularAt_fst (contDiff_mul_arctan_sub _ t)
          (hasDerivAt_mul_arctan_sub _ t) (by norm_num) _⟩
      filter_upwards [eventually_circleExp_ne ht, self_mem_nhdsWithin, hE.eventually_eq (t := t)
        (v := fun x => !₂[x - t, 0]) (by fun_prop) fun x => by simp [sub_eq_zero]] with x h1 hx h2
      refine (if_neg h1.1).trans ?_
      have h3 : E (Circle.exp (r + (x - t)), Circle.exp (r + 0)) = ε' (wedgeEnd !₂[x - t, 0]) := h2
      rwa [wedgeEnd_fst (sub_ne_zero.2 hx), ← h1.2, add_zero] at h3
    · refine ⟨E, fun x => (Circle.exp x, Circle.exp r), ?_, hE.isLocalDiffeomorphAt _
        (hE.mem_strip_last ht).1, regularAt_fst contDiff_id (hasDerivAt_id t) one_ne_zero _⟩
      filter_upwards [(isOpen_ne_fun Circle.exp.continuous continuous_const).mem_nhds ht] with x hx
      exact if_neg hx

/-- The second curve through the two handles is embedded. -/
theorem isSmoothEmbedding_secondCurve [T2Space S] (hE : IsJoined o C ε ε' E r)
    (hε : ∀ p ∈ wedge, IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ ε' p) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (secondCurve ε' E r) := by
  have hm : ((-1, 1) : Circle × Circle) ∈ wedge := .inr rfl
  refine isSmoothEmbedding_of_eventuallyEq (fun z z' h => ?_) fun t => ?_
  · unfold secondCurve at h
    split_ifs at h with h1 h2 h2
    · exact h1.trans h2.symm
    · exact (hE.notMem _ (hE.mem_strip_last h2).2 (.inl ⟨_, hm, h⟩)).elim
    · exact (hE.notMem _ (hE.mem_strip_last h1).2 (.inl ⟨_, hm, h.symm⟩)).elim
    · exact (Prod.ext_iff.1 (hE.injOn (hE.mem_strip_last h1).2 (hE.mem_strip_last h2).2 h)).2
  · by_cases ht : Circle.exp t = Circle.exp r
    · refine ⟨ε', fun x => (-1, Circle.exp (2 * Real.arctan (x - t))),
        eventuallyEq_nhds_of_eventuallyEq_nhdsNE ?_ ((if_pos ht).trans (by simp)),
        by simpa using hε _ hm, regularAt_snd (contDiff_mul_arctan_sub _ t)
          (hasDerivAt_mul_arctan_sub _ t) two_ne_zero _⟩
      filter_upwards [eventually_circleExp_ne ht, self_mem_nhdsWithin, hE.eventually_eq (t := t)
        (v := fun x => !₂[0, x - t]) (by fun_prop) fun x => by simp [sub_eq_zero]] with x h1 hx h2
      refine (if_neg h1.1).trans ?_
      have h3 : E (Circle.exp (r + 0), Circle.exp (r + (x - t))) = ε' (wedgeEnd !₂[0, x - t]) := h2
      rwa [wedgeEnd_snd (sub_ne_zero.2 hx), ← h1.2, add_zero] at h3
    · refine ⟨E, fun x => (Circle.exp r, Circle.exp x), ?_, hE.isLocalDiffeomorphAt _
        (hE.mem_strip_last ht).2, regularAt_snd contDiff_id (hasDerivAt_id t) one_ne_zero _⟩
      filter_upwards [(isOpen_ne_fun Circle.exp.continuous continuous_const).mem_nhds ht] with x hx
      exact if_neg hx

/-- **Two annuli through two joined handles.** The curves through two joined handles are the cores
of two disjoint annuli, and they do not separate the complement of a closed set which the two
handles do not meet and do not separate. -/
theorem exists_isAnnulus [T2Space S] (h : IsHandleSystem o ![ε, ε']) (hC : IsClosed C)
    (hd : Disjoint (ε '' wedge ∪ ε' '' wedge) C)
    (hc : IsPreconnected (ε '' wedge ∪ ε' '' wedge ∪ C)ᶜ) (hE : IsJoined o C ε ε' E r) :
    ∃ A B : Circle × ℝ → S, IsAnnulus o A ∧ IsAnnulus o B ∧ Disjoint (range A) (range B) ∧
      Disjoint (range A ∪ range B) C ∧ (∀ θ, A (θ, 0) = firstCurve ε' E r θ) ∧
      (∀ θ, B (θ, 0) = secondCurve ε' E r θ) ∧
      IsPreconnected ((range fun θ => A (θ, 0)) ∪ (range fun θ => B (θ, 0)) ∪ C)ᶜ := by
  have hε' : ∀ p ∈ wedge, IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ ε' p :=
    h.isLocalDiffeomorphAt 1
  have h1 := hE.isSmoothEmbedding_firstCurve hε'
  have h2 := hE.isSmoothEmbedding_secondCurve hε'
  have hm1 : ε' (1, -1) ∈ ε' '' wedge := ⟨_, .inl rfl, rfl⟩
  have hm2 : ε' (-1, 1) ∈ ε' '' wedge := ⟨_, .inr rfl, rfl⟩
  have h12 : Disjoint (range (firstCurve ε' E r)) (range (secondCurve ε' E r)) := by
    rw [disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨z', he⟩
    rcases firstCurve_eq ε' E r z with h3 | ⟨h3, h4⟩ <;>
      rcases secondCurve_eq ε' E r z' with h5 | ⟨h5, h6⟩
    · have h7 := (Prod.ext_iff.1 (h.injOn 1 (.inr rfl) (.inl rfl)
        (h5.symm.trans (he.trans h3)))).1
      exact absurd (congrArg (fun z : Circle => (z : ℂ).re) h7) (by norm_num)
    · exact hE.notMem _ (hE.mem_strip_last h5).2 (.inl (h6 ▸ he ▸ h3 ▸ hm1))
    · exact hE.notMem _ (hE.mem_strip_last h3).1 (.inl (h4 ▸ he ▸ h5 ▸ hm2))
    · exact h3 (Prod.ext_iff.1 (hE.injOn (hE.mem_strip_last h3).1 (hE.mem_strip_last h5).2
        (h4.symm.trans (he.symm.trans h6)))).1
  have hεC : ∀ x ∈ ε' '' wedge, x ∉ C := fun x hx => disjoint_left.1 hd (.inr hx)
  have h1C : range (firstCurve ε' E r) ⊆ Cᶜ := by
    rintro _ ⟨z, rfl⟩
    rcases firstCurve_eq ε' E r z with h3 | ⟨h3, h4⟩
    · exact h3 ▸ hεC _ hm1
    · exact h4 ▸ fun hz => hE.notMem _ (hE.mem_strip_last h3).1 (.inr hz)
  have h2C : range (secondCurve ε' E r) ⊆ Cᶜ := by
    rintro _ ⟨z, rfl⟩
    rcases secondCurve_eq ε' E r z with h3 | ⟨h3, h4⟩
    · exact h3 ▸ hεC _ hm2
    · exact h4 ▸ fun hz => hE.notMem _ (hE.mem_strip_last h3).2 (.inr hz)
  obtain ⟨U, V, hU, hV, h1U, h2V, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_range h1.contMDiff.continuous) (isCompact_range h2.contMDiff.continuous) h12
  obtain ⟨A, hA, hAU, hA1⟩ := exists_isAnnulus_subset o (hU.inter hC.isOpen_compl) h1
    (subset_inter h1U h1C)
  obtain ⟨B, hB, hBV, hB2⟩ := exists_isAnnulus_subset o (hV.inter hC.isOpen_compl) h2
    (subset_inter h2V h2C)
  refine ⟨A, B, hA, hB, hUV.mono (hAU.trans inter_subset_left) (hBV.trans inter_subset_left),
    disjoint_compl_left.mono_left (union_subset (hAU.trans inter_subset_right)
      (hBV.trans inter_subset_right)), hA1, hB2, ?_⟩
  -- the complement is connected
  have hCc : IsConnected Cᶜ := by
    refine ⟨⟨_, h1C ⟨1, rfl⟩⟩, hc.subset_closure (compl_subset_compl.2 subset_union_right) ?_⟩
    have h3 := isClosed_and_interior_image_wedge (h.isLocalDiffeomorphAt 0)
    have h4 := isClosed_and_interior_image_wedge hε'
    have h5 : Dense (ε '' wedge ∪ ε' '' wedge)ᶜ := by
      rw [← interior_eq_empty_iff_dense_compl]
      exact (interior_union_isClosed_of_interior_empty h3.1 h4.2).trans h3.2
    rw [compl_union, inter_comm]
    exact h5.open_subset_closure_inter hC.isOpen_compl
  have hr2 : r / 2 ∈ Ico 0 r := ⟨by linarith [hE.pos], by linarith [hE.pos]⟩
  have hne := hE.circleExp_ne hr2
  have hx1 : ∀ z w, firstCurve ε' E r z = E (Circle.exp (r / 2), w) →
      z = Circle.exp (r / 2) ∧ w = Circle.exp r := fun z w h3 => by
    rcases firstCurve_eq ε' E r z with h4 | ⟨h4, h5⟩
    · exact (hE.notMem _ (hE.mem_strip_fst hr2 w) (.inl (h3 ▸ h4 ▸ hm1))).elim
    · have h6 := Prod.ext_iff.1 (hE.injOn (hE.mem_strip_last h4).1 (hE.mem_strip_fst hr2 w)
        (h5.symm.trans h3))
      exact ⟨h6.1, h6.2.symm⟩
  have hx2 : ∀ z w, secondCurve ε' E r z = E (w, Circle.exp (r / 2)) →
      w = Circle.exp r ∧ z = Circle.exp (r / 2) := fun z w h3 => by
    rcases secondCurve_eq ε' E r z with h4 | ⟨h4, h5⟩
    · exact (hE.notMem _ (hE.mem_strip_snd hr2 w) (.inl (h3 ▸ h4 ▸ hm2))).elim
    · have h6 := Prod.ext_iff.1 (hE.injOn (hE.mem_strip_last h4).2 (hE.mem_strip_snd hr2 w)
        (h5.symm.trans h3))
      exact ⟨h6.1.symm, h6.2⟩
  have hc1 : IsConnected (Cᶜ \ range (firstCurve ε' E r)) := by
    have hR : range (firstCurve ε' E r) ∩ range (fun z => E (Circle.exp (r / 2), z)) =
        {E (Circle.exp (r / 2), Circle.exp r)} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨_, if_neg hne⟩, _, rfl⟩)
      rintro _ ⟨⟨z, rfl⟩, w, hw⟩
      rw [← hw, (hx1 z w hw.symm).2]
      rfl
    refine Surface.EmbeddedCircle.isConnected_diff_range_of_odd finrank_euclideanSpace_fin o
      hC.isOpen_compl hCc h1 (hE.isSmoothEmbedding_fst hr2) h1C ?_ (fun z _ w hzw => ?_)
      (hR ▸ finite_singleton _) (by rw [hR, ncard_singleton]; exact odd_one)
    · rintro _ ⟨z, rfl⟩ hz
      exact hE.notMem _ (hE.mem_strip_fst hr2 z) (.inr hz)
    · obtain ⟨rfl, rfl⟩ := hx1 z w hzw
      refine sup_range_mfderiv_eq_top (hE.isLocalDiffeomorphAt _ (hE.mem_strip_fst hr2 _)) ?_ .rfl
      filter_upwards [isOpen_ne.mem_nhds hne] with z hz using if_neg hz
  have hc2 : IsConnected ((Cᶜ \ range (firstCurve ε' E r)) \ range (secondCurve ε' E r)) := by
    have hR : range (secondCurve ε' E r) ∩ range (fun z => E (z, Circle.exp (r / 2))) =
        {E (Circle.exp r, Circle.exp (r / 2))} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨_, if_neg hne⟩, _, rfl⟩)
      rintro _ ⟨⟨z, rfl⟩, w, hw⟩
      rw [← hw, (hx2 z w hw.symm).1]
      rfl
    refine Surface.EmbeddedCircle.isConnected_diff_range_of_odd finrank_euclideanSpace_fin o
      (hC.isOpen_compl.sdiff (isCompact_range h1.contMDiff.continuous).isClosed) hc1 h2
      (hE.isSmoothEmbedding_snd hr2) (subset_sdiff.2 ⟨h2C, h12.symm⟩) ?_ (fun z _ w hzw => ?_)
      (hR ▸ finite_singleton _) (by rw [hR, ncard_singleton]; exact odd_one)
    · rintro _ ⟨w, rfl⟩
      refine ⟨fun hz => hE.notMem _ (hE.mem_strip_snd hr2 w) (.inr hz), fun ⟨z, hz⟩ => ?_⟩
      have h3 : firstCurve ε' E r z = E (w, Circle.exp (r / 2)) := hz
      rcases firstCurve_eq ε' E r z with h4 | ⟨h4, h5⟩
      · exact hE.notMem _ (hE.mem_strip_snd hr2 w) (.inl (h3 ▸ h4 ▸ hm1))
      · exact hne (Prod.ext_iff.1 (hE.injOn (hE.mem_strip_last h4).1 (hE.mem_strip_snd hr2 w)
          (h5.symm.trans h3))).2.symm
    · obtain ⟨rfl, rfl⟩ := hx2 z w hzw
      obtain ⟨h3, h4, h5⟩ := sup_range_mfderiv_eq_top (γ := fun z => E (z, Circle.exp (r / 2)))
        (g := secondCurve ε' E r) (hE.isLocalDiffeomorphAt _ (hE.mem_strip_snd hr2 _)) .rfl (by
          filter_upwards [isOpen_ne.mem_nhds hne] with z hz using if_neg hz)
      exact ⟨h4, h3, (sup_comm _ _).trans h5⟩
  rw [show (fun θ => A (θ, 0)) = firstCurve ε' E r from funext hA1,
    show (fun θ => B (θ, 0)) = secondCurve ε' E r from funext hB2]
  convert hc2.isPreconnected using 1
  ext x
  simp only [mem_compl_iff, mem_union, Set.mem_sdiff]
  tauto

end IsJoined

end HandleCalculus.Gompf
