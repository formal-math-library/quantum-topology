/-
The order along a boundary circle of a marked surface without marked points.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.EdgeOrder
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.ShrunkCollar
import Canon.Lemmas.Skein.BigonCharts
import Canon.Lemmas.StatementNotions.OpenModuli.BoundaryCollars
import Canon.Lemmas.Surface.TorusOrientation

/-!
# The order along a boundary circle without marked points

On a boundary circle of a marked surface without marked points every point comes before every other
one, along a path in the boundary as well as in an oriented chart.  Only such a path leads from a
point to itself.  This is the only difference between the order of the proofs and the official one.

## Main results

* `Published2.Links.MarkedSurface.exists_halfDiscs`: half-discs along a boundary circle.
* `Published2.Links.MarkedSurface.boundaryPrecedes_iff_or`: the two orders.
-/

noncomputable section

open Set Function Filter Canon.Skein Skein Skein.Bigon Skein.HalfPlaneBoundary Manifold
open scoped Manifold ContDiff Real Topology

namespace Published2.Links.MarkedSurface

section Collar

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Along the boundary circle of a collar there are half-discs of any length less than the whole
circle, all of which run in the same direction. -/
theorem exists_isOrientedHalfDisc (o : Manifold.Orientation (𝓡∂ 2) F)
    {c : EuclideanHalfSpace 1 × Circle → F}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hinj : Injective c) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ a b, 0 < a → 3 * a < π → ∃ ψ, IsOrientedHalfDisc o ψ ∧
      ∀ u, ψ (bpt u) = c (halfLineMk 0, Circle.exp (σ * (b - a * u))) := by
  set L := Manifold.Orientation.ofModel (𝓡∂ 1) Manifold.Orientation.line
  obtain ⟨σ, C, hσ, hC, hco⟩ : ∃ (σ : ℝ) (C : Manifold.Orientation (𝓡 1) Circle),
      (σ = 1 ∨ σ = -1) ∧ (∀ a b t : ℝ, 0 < a →
        Manifold3.realLine.PreservesAt C (fun t => Circle.exp (σ * (b - a * t))) t) ∧
      (L.prod C).Preserves o c := by
    have hd (σ a b t : ℝ) : HasDerivAt (fun t => σ * (b - a * t)) (σ * -a) t := by
      simpa using (((hasDerivAt_id t).const_mul a).const_sub b).const_mul σ
    have he (t : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
      (contMDiff_circleExp (m := 1)).mdifferentiable one_ne_zero _
    rcases (L.prod Surface.circleOrientation).forall_preservesAt_or_forall_neg o (n := ∞) (by simp)
      isPreconnected_univ (fun x _ => hc x) with h | h
    · refine ⟨-1, Surface.circleOrientation, .inr rfl, fun a b t ha => ?_,
        fun x => h x (mem_univ x)⟩
      exact Manifold.Orientation.PreservesAt.comp (g := Circle.exp)
        (Surface.preserves_circleExp _)
        (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hd (-1) a b t) (by simpa) _)
        (he _) (hd (-1) a b t).differentiableAt.mdifferentiableAt
    · refine ⟨1, -Surface.circleOrientation, .inl rfl, fun a b t ha => ?_, fun x => ?_⟩
      · exact Manifold.Orientation.PreservesAt.comp (g := Circle.exp)
          (Surface.preserves_circleExp _).neg_neg
          (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hd 1 a b t) (by simpa) _)
          (he _) (hd 1 a b t).differentiableAt.mdifferentiableAt
      · rw [Manifold.Orientation.prod_neg]
        exact (h x (mem_univ x)).of_neg_right
  refine ⟨σ, hσ, fun a b ha ha' => ?_⟩
  have hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun t => Circle.exp (σ * (b - a * t)) :=
    contMDiff_circleExp.comp (ContDiff.contMDiff (by fun_prop))
  have hs : ContMDiff (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ fun z : EuclideanHalfSpace 2 =>
      Prod.map id (fun t => Circle.exp (σ * (b - a * t))) (halfPlaneSplit z) :=
    (contMDiff_id.prodMap hg).comp contMDiff_halfPlaneSplit
  refine ⟨fun z => c (Prod.map id (fun t => Circle.exp (σ * (b - a * t))) (halfPlaneSplit z)),
    ⟨hc.contMDiff.comp hs, fun z => ?_, fun z hz w hw h => ?_, fun z => ?_⟩, fun u => ?_⟩
  · refine Manifold.Orientation.PreservesAt.comp (g := c) (hco _) ?_
      ((hc _).mdifferentiableAt (by simp)) (hs.mdifferentiable (by simp) z)
    refine Manifold.Orientation.PreservesAt.comp
      (g := Prod.map id fun t => Circle.exp (σ * (b - a * t)))
      (Manifold.Orientation.PreservesAt.prodMap ?_ (hC a b _ ha) mdifferentiableAt_id
        (hg.mdifferentiable (by simp) _)) (preserves_halfPlaneSplit z)
      ((contMDiff_id.prodMap hg).mdifferentiable (by simp) _)
      (contMDiff_halfPlaneSplit.mdifferentiable (by simp) z)
    exact Manifold.Orientation.preservesAt_id _ _
  · have h1 := hinj h
    have h0 : z.1 0 = w.1 0 := congrArg (fun p : EuclideanHalfSpace 1 × Circle => p.1.1 0) h1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h1)
    have hm' : σ * (a * (w.1 1 - z.1 1)) = m * (2 * π) := by
      change σ * (b - a * z.1 1) = σ * (b - a * w.1 1) + m * (2 * π) at hm
      linarith
    have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    have hlt : |(m : ℝ)| * (2 * π) < 1 * (2 * π) := by
      have hzw : |w.1 1 - z.1 1| ≤ 6 := (abs_sub _ _).trans (by linarith [hz 1, hw 1])
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, ← hm', abs_mul, hσ', abs_mul, abs_of_pos ha,
        abs_of_pos Real.two_pi_pos]
      nlinarith
    have hm0 : m = 0 := by
      have := lt_of_mul_lt_mul_right hlt Real.two_pi_pos.le
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    rw [hm0] at hm'
    have h1 : z.1 1 = w.1 1 := by
      rcases hσ with rfl | rfl <;> simp [ha.ne'] at hm' <;> linarith
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    exacts [h0, h1]
  · have hb := Set.ext_iff.1 (hc.preimage_boundary (by simp))
      (Prod.map id (fun t => Circle.exp (σ * (b - a * t))) (halfPlaneSplit z))
    rw [ModelWithCorners.boundary_of_boundaryless_right] at hb
    exact hb.trans ((and_iff_left (mem_univ _)).trans
      (mem_boundary_euclideanHalfSpace_iff _))
  · refine congrArg c (Prod.ext (Subtype.ext (PiLp.ext fun i => ?_)) ?_)
    · obtain rfl := Subsingleton.elim i 0
      exact (bpt_val_zero u).trans (max_self (0 : ℝ)).symm
    · change Circle.exp (σ * (b - a * (bpt u).1 1)) = _
      rw [bpt_val_one]

end Collar

variable {S : Canon.MarkedSurface}

/-- **Half-discs along a boundary circle without marked points.**  The circle has a parametrisation
by the angle such that half-discs of any length less than the whole circle follow it. -/
theorem exists_halfDiscs {x : S.punctured} (hx : x ∈ (𝓡∂ 2).boundary S.punctured)
    (hm : ¬ HasMarkedCircle x) : ∃ p : ℝ → S.punctured, p 0 = x ∧ Periodic p (2 * π) ∧
      (∀ y, SameBoundaryEdge x y → ∃ t, p t = y) ∧ ∀ a b, 0 < a → 3 * a < π →
        ∃ ψ, IsOrientedHalfDisc (puncturedOrientation S) ψ ∧ ∀ u, ψ (bpt u) = p (b - a * u) := by
  have hxb : (x : S.carrier) ∈ S.boundary :=
    (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hx
  obtain ⟨c, hc, hinj, hdisj, hcov⟩ :=
    StatementNotions.OpenModuli.exists_circle_collars (Manifold.Orientation.ofOther S.orientation)
  obtain ⟨i, y, hy⟩ := hcov x hxb
  -- the marked points do not lie on the circle
  have hfree (w : Circle) : c i (halfLineMk 0, w) ∉ S.marked := fun h => hm ⟨_, h, by
    have hcb (w : Circle) : c i (halfLineMk 0, w) ∈ S.boundary := by
      refine (Set.ext_iff.1 ((hc i).preimage_boundary (by simp)) _).2 ?_
      rw [ModelWithCorners.boundary_of_boundaryless_right]
      exact ⟨(mem_boundary_euclideanHalfSpace_iff _).2 (max_self 0), mem_univ _⟩
    refine (isPreconnected_range (f := fun w => c i (halfLineMk 0, w))
      ((hc i).contMDiff.continuous.comp (by fun_prop))).subset_connectedComponentIn
      ⟨y, hy⟩ (range_subset_iff.2 hcb) (mem_range_self w)⟩
  obtain ⟨δ, hδm, hδ⟩ : ∃ δ : ℝ, (∀ q ∈ c i ⁻¹' S.marked, δ ≤ halfLineCoord q.1) ∧ 0 < δ := by
    refine (((eventually_all_finite (S.marked.finite_toSet.preimage (hinj i).injOn)).2
      fun q hq => ?_).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
    refine eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds ?_)
    refine q.1.2.lt_of_ne fun h => hfree q.2 ?_
    rwa [show halfLineMk 0 = q.1 from halfLine_ext ((halfLineCoord_mk_of_nonneg le_rfl).trans h)]
  have hcU (q) : shrunkCollar (c i) δ q ∈ S.punctured := fun h =>
    (hδm (_, q.2) h).not_gt (halfLineCoord_halfLineMap_shrink_lt hδ q.1)
  let C (q : EuclideanHalfSpace 1 × Circle) : S.punctured := ⟨shrunkCollar (c i) δ q, hcU q⟩
  have hC : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ C :=
    isLocalDiffeomorph_codRestrict_opens (isLocalDiffeomorph_shrunkCollar (hc i) hδ) _ hcU
  have hCinj : Injective C := fun q q' h =>
    injective_shrunkCollar (hinj i) hδ (congrArg Subtype.val h)
  obtain ⟨σ, hσ, hψ⟩ := exists_isOrientedHalfDisc (puncturedOrientation S) hC hCinj
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective y
  have hx0 : C (halfLineMk 0, Circle.exp θ) = x := Subtype.ext <|
    (shrunkCollar_of_lt hδ ((max_self (0 : ℝ)).trans_lt (by positivity))).trans hy
  have hbd (q) (hq : C q ∈ (𝓡∂ 2).boundary S.punctured) : q.1 = halfLineMk 0 := by
    have h := (Set.ext_iff.1 (hC.preimage_boundary (by simp)) q).1 hq
    rw [ModelWithCorners.boundary_of_boundaryless_right] at h
    exact halfLine_ext (((mem_boundary_euclideanHalfSpace_iff _).1 h.1).trans
      (halfLineCoord_mk_of_nonneg le_rfl).symm)
  refine ⟨fun t => C (halfLineMk 0, Circle.exp (σ * (t + σ * θ))), ?_, fun t => ?_,
    fun z hz => ?_, fun a b ha ha' => ?_⟩
  · beta_reduce
    rw [zero_add, ← mul_assoc, hσσ, one_mul, hx0]
  · refine congrArg (fun w => C (halfLineMk 0, w)) (Circle.exp_eq_exp.2 ?_)
    rcases hσ with rfl | rfl
    exacts [⟨1, by push_cast; ring⟩, ⟨-1, by push_cast; ring⟩]
  · have hK : IsClosed (range fun w : Circle => C (halfLineMk 0, w)) :=
      (isCompact_range (hC.contMDiff.continuous.comp (by fun_prop))).isClosed
    have hd : connectedComponentIn ((𝓡∂ 2).boundary S.punctured) x ∩
        (range C ∩ (range fun w : Circle => C (halfLineMk 0, w))ᶜ) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro _ ⟨hz, ⟨q, rfl⟩, h⟩
      exact h ⟨q.2, congrArg C (Prod.ext (hbd q (connectedComponentIn_subset _ _ hz)).symm rfl)⟩
    obtain h | h := isPreconnected_iff_subset_of_disjoint.1 isPreconnected_connectedComponentIn
      _ _ hC.isOpenMap.isOpen_range hK.isOpen_compl
      (fun z _ => (em _).imp_right fun h ⟨w, hw⟩ => h ⟨_, hw⟩) hd
    · obtain ⟨q, rfl⟩ := h hz
      obtain ⟨φ, hφ⟩ := Circle.exp_surjective q.2
      refine ⟨σ * (φ - θ), congrArg C (Prod.ext
        (hbd q (connectedComponentIn_subset _ _ hz)).symm (Eq.trans ?_ hφ))⟩
      rw [← mul_add, ← mul_assoc, hσσ, one_mul, sub_add_cancel]
    · exact (h (mem_connectedComponentIn hx) ⟨_, hx0⟩).elim
  · obtain ⟨ψ, h, h'⟩ := hψ a (b + σ * θ) ha ha'
    exact ⟨ψ, h, fun u => (h' u).trans (by ring_nf)⟩

/-- **The order along the boundary.**  In the proofs a boundary point comes before another one
exactly when it does so officially, or when the two are one point of a boundary circle without
marked points. -/
theorem boundaryPrecedes_iff_or {x y : S.punctured} : S.BoundaryPrecedes x y ↔
    Skein.BoundaryPrecedes (puncturedOrientation S) x y ∨
      x = y ∧ x ∈ (𝓡∂ 2).boundary S.punctured ∧ ¬ HasMarkedCircle x := by
  by_cases hm : HasMarkedCircle x
  · rw [boundaryPrecedes_iff hm, or_iff_left fun h => h.2.2 hm]
  have hpi := Real.pi_pos
  have key (hx : x ∈ (𝓡∂ 2).boundary S.punctured) (hxy : SameBoundaryEdge x y) :
      S.BoundaryPrecedes x y ∧ (x ≠ y → Skein.BoundaryPrecedes (puncturedOrientation S) x y) := by
    obtain ⟨p, rfl, hp, hc, hψ⟩ := exists_halfDiscs hx hm
    obtain ⟨t, rfl⟩ := hc y hxy
    obtain ⟨s, hs, e⟩ := hp.exists_mem_Ioc Real.two_pi_pos t 0
    rw [zero_add] at hs
    rw [e]
    refine ⟨?_, fun hne => ?_⟩
    · obtain ⟨ψ, h, h'⟩ := hψ 1 s one_pos (by linarith [Real.pi_gt_three])
      have := boundaryPrecedes_of_isOrientedHalfDisc h hs.1
      rwa [h', h', one_mul, sub_self, mul_zero, sub_zero] at this
    · have hs2 : s < 2 * π := hs.2.lt_of_ne fun h => hne (by rw [h, ← hp 0, zero_add])
      obtain ⟨ψ, h, h'⟩ := hψ (s / 6) (s / 2) (by linarith [hs.1]) (by linarith)
      have hd (u : ℝ) (hu : |u| = 3) : bpt u ∈ standardHalfDisc := fun k => by
        fin_cases k
        exacts [by simp [bpt_val_zero], ((congrArg _ (bpt_val_one u)).trans hu).le]
      refine ⟨ψ, h, bpt 3, hd 3 (by norm_num), bpt (-3), hd (-3) (by norm_num), bpt_val_zero _,
        bpt_val_zero _, by norm_num [bpt_val_one], ?_, ?_⟩
      · rw [h']
        ring_nf
      · rw [h']
        ring_nf
  refine ⟨fun h => ?_, ?_⟩
  · have hxy := sameBoundaryEdge h
    by_cases e : x = y
    exacts [.inr ⟨e, hxy.mem_boundary, hm⟩, .inl ((key hxy.mem_boundary hxy).2 e)]
  · rintro (⟨ψ, hψ, v, -, w, -, hv, hw, hlt, rfl, rfl⟩ | ⟨rfl, hx, -⟩)
    · rw [eq_bpt hv, eq_bpt hw]
      exact boundaryPrecedes_of_isOrientedHalfDisc hψ hlt
    · exact (key hx (mem_connectedComponentIn hx)).1

end Published2.Links.MarkedSurface
