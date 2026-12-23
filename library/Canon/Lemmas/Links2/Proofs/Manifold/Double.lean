import Canon.Bridge.Proofs.Manifold.LocalDegree
import Canon.Bridge.Proofs.TuraevViro.Double
import Canon.Lemmas.Links2.Manifold.ConeDerivative
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt

/-!
# Doubles of oriented manifolds

The official double `Manifold.IsDouble` of an oriented manifold with boundary asks that the two
copies be embedded by maps whose differentials are isomorphisms, one preserving and one reversing
orientation. The proofs use a topological notion, `Canon.IsDoubleAlong` and `Canon.IsDouble`: the
copies are embedded by continuous maps, and orientation is read from the local degree at interior
points. So the official doubles are those of the proofs in which both embeddings have bijective
differentials.

## Main results

* `Published2.Links.Double.isDouble_iff`: the comparison for given embeddings.
* `Published2.Links.Double.isDouble_of_exists`: every official double is one in the sense of the
  proofs.
* `Published2.Links.Double.preservesOrientationAt_of_isTopologicallyOrientationPreserving`: local
  degree one at the interior points decides the sign of the differential at the boundary points.
-/

open Filter Function Module Set Metric
open scoped Manifold Topology

noncomputable section

namespace Published2.Links.Double

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) 1 N] {o : Canon.ManifoldOrientation I M}
  {o' : Canon.ManifoldOrientation (𝓡 n) N} {f : M → N}

/-- The local degree at an interior point `y` may be read in the preferred charts at nearby points
`x` and `f x`. -/
theorem isOrientationPreservingAt_chart (hf : Canon.IsTopologicallyOrientationPreserving o o' f)
    (hi : Injective f) {x y : M} (hyx : y ∈ (extChartAt I x).source)
    (hy : extChartAt I x y ∈ interior (extChartAt I x).target)
    (hfy : f y ∈ (extChartAt (𝓡 n) (f x)).source)
    (hp : Canon.PreservesOrientation (tangentCoordChange I x y y).toLinearMap (o.orient x)
      (o.orient y))
    (hp' : Canon.PreservesOrientation (tangentCoordChange (𝓡 n) (f y) (f x) (f y)).toLinearMap
      (o'.orient (f y)) (o'.orient (f x)))
    {L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hL : Canon.PreservesOrientation L.toLinearEquiv.toLinearMap (o.orient x) (o'.orient (f x))) :
    IsOrientationPreservingAt
      (fun v => L.symm (extChartAt (𝓡 n) (f x) (f ((extChartAt I x).symm v))))
      (extChartAt I x y) := by
  have hyI : I.IsInteriorPoint y := (I.isInteriorPoint_iff_of_mem_atlas one_ne_zero
    (chart_mem_atlas H x) (by rwa [extChartAt_source] at hyx)).2 hy
  obtain ⟨K, hK, hdeg⟩ := hf.2 y hyI
  set c := extChartAt I x
  set e := extChartAt I y
  set d := extChartAt (𝓡 n) (f x)
  set g := extChartAt (𝓡 n) (f y)
  have hey : y ∈ e.source := mem_extChartAt_source y
  have hgy : f y ∈ g.source := mem_extChartAt_source (f y)
  have hcy : c.symm (c y) = y := c.left_inv hyx
  have hcont : ∀ {z : N} {a : EuclideanSpace ℝ (Fin n) → M} {v : EuclideanSpace ℝ (Fin n)}
      (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)), ContinuousAt a v →
      f (a v) ∈ (extChartAt (𝓡 n) z).source →
      ContinuousAt (fun v => T (extChartAt (𝓡 n) z (f (a v)))) v := by
    intro z a v T ha hz
    have h1 : ContinuousAt (fun v => f (a v)) v := ContinuousAt.comp hf.1.continuousAt ha
    have h2 : ContinuousAt (fun v => extChartAt (𝓡 n) z (f (a v))) v :=
      ContinuousAt.comp (g := extChartAt (𝓡 n) z) ((continuousOn_extChartAt z).continuousAt
        ((isOpen_extChartAt_source z).mem_nhds hz)) h1
    exact ContinuousAt.comp T.continuous.continuousAt h2
  -- the changes of charts
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofBijective (tangentCoordChange I x y y).toLinearMap
      hp.bijective).toContinuousLinearEquiv
  let B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofBijective (tangentCoordChange (𝓡 n) (f y) (f x) (f y)).toLinearMap
      hp'.bijective).toContinuousLinearEquiv
  have hA : HasFDerivAt (e ∘ c.symm) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (c y) :=
    (hasFDerivWithinAt_tangentCoordChange ⟨hyx, hey⟩).hasFDerivAt
      (mem_of_superset (mem_interior_iff_mem_nhds.1 hy) (extChartAt_target_subset_range x))
  have hB : HasFDerivAt (d ∘ g.symm) (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (g (f y)) :=
    (hasFDerivWithinAt_tangentCoordChange ⟨hgy, hfy⟩).hasFDerivAt (by simp)
  -- continuity near the points
  have hcc : ∀ᶠ v in 𝓝 (c y), ContinuousAt c.symm v := by
    filter_upwards [isOpen_interior.mem_nhds hy] with v hv
    exact (continuousOn_extChartAt_symm x).continuousAt (mem_interior_iff_mem_nhds.1 hv)
  have hcs : ContinuousAt c.symm (c y) := hcc.self_of_nhds
  have hce : ∀ᶠ v in 𝓝 (c y), c.symm v ∈ e.source :=
    hcs.preimage_mem_nhds (hcy.symm ▸ (isOpen_extChartAt_source y).mem_nhds hey)
  have hcg : ∀ᶠ v in 𝓝 (c y), f (c.symm v) ∈ g.source :=
    (hf.1.continuousAt.comp hcs).preimage_mem_nhds
      ((isOpen_extChartAt_source (f y)).mem_nhds (by rwa [comp_apply, hcy]))
  have hcd : ∀ᶠ v in 𝓝 (c y), f (c.symm v) ∈ d.source :=
    (hf.1.continuousAt.comp hcs).preimage_mem_nhds
      ((isOpen_extChartAt_source (f x)).mem_nhds (by rwa [comp_apply, hcy]))
  have hei : e y ∈ interior e.target := I.isInteriorPoint_iff.1 hyI
  have hec : ∀ᶠ v in 𝓝 (e y), ContinuousAt e.symm v ∧ v ∈ e.target := by
    filter_upwards [isOpen_interior.mem_nhds hei] with v hv
    exact ⟨(continuousOn_extChartAt_symm y).continuousAt (mem_interior_iff_mem_nhds.1 hv),
      interior_subset hv⟩
  have hes : e.symm (e y) = y := e.left_inv hey
  have heg : ∀ᶠ v in 𝓝 (e y), f (e.symm v) ∈ g.source :=
    (hf.1.continuousAt.comp hec.self_of_nhds.1).preimage_mem_nhds
      ((isOpen_extChartAt_source (f y)).mem_nhds (by rwa [comp_apply, hes]))
  let h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun v => K.symm (g (f (e.symm v)))
  let Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun v =>
    L.symm ((d ∘ g.symm) (K v))
  have hRy : (e ∘ c.symm) (c y) = e y := congrArg e hcy
  have hhy : K (h (e y)) = g (f y) := by simp only [h, hes, ContinuousLinearEquiv.apply_symm_apply]
  have hcomp : Canon.IsOrientationPreservingAt (Q ∘ h ∘ (e ∘ c.symm)) (c y) := by
    refine Canon.IsOrientationPreservingAt.comp_hasFDerivAt (A := A)
      (B := K.trans (B.trans L.symm)) (hRy ▸ hdeg) hA ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards [hcc, hce] with v hv hv'
      exact ((continuousOn_extChartAt y).continuousAt
        ((isOpen_extChartAt_source y).mem_nhds hv')).comp hv
    · rw [hRy]
      filter_upwards [hec, heg] with v hv hv'
      exact hcont K.symm hv.1 hv'
    · rw [hRy]
      filter_upwards [nhdsWithin_le_nhds hec, nhdsWithin_le_nhds heg, self_mem_nhdsWithin]
        with v hv hv' hne hh
      refine hne (e.symm.injOn hv.2 (interior_subset hei)
        (hi (g.injOn hv' ?_ (K.symm.injective hh))))
      rwa [hes]
    · rw [hRy]
      have h1 : HasFDerivAt (d ∘ g.symm)
        (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (K (h (e y))) := by rwa [hhy]
      exact L.symm.hasFDerivAt.comp _ (h1.comp _ K.hasFDerivAt)
    · have hQ : ∀ᶠ w in 𝓝 (g (f y)), ContinuousAt (d ∘ g.symm) w := by
        have h1 : ContinuousAt g.symm (g (f y)) := continuousAt_extChartAt_symm (f y)
        filter_upwards [(isOpen_extChartAt_target (f y)).mem_nhds (g.map_source hgy),
          h1.preimage_mem_nhds ((isOpen_extChartAt_source (f x)).mem_nhds
            (by rwa [g.left_inv hgy]))] with w hw hw'
        exact ((continuousOn_extChartAt (f x)).continuousAt
          ((isOpen_extChartAt_source (f x)).mem_nhds hw')).comp
            ((continuousOn_extChartAt_symm (f y)).continuousAt
              ((isOpen_extChartAt_target (f y)).mem_nhds hw))
      rw [hRy]
      filter_upwards [K.continuous.continuousAt.eventually (hhy ▸ hQ)] with w hw
      have h1 : ContinuousAt (fun w => (d ∘ g.symm) (K w)) w :=
        ContinuousAt.comp (g := d ∘ g.symm) hw K.continuous.continuousAt
      exact ContinuousAt.comp L.symm.continuous.continuousAt h1
    · refine (Canon.preservesOrientation_self_iff_det_pos _ (o.orient y)).1 ?_
      exact ((hK.comp hp').comp (hL.symm fun v => L.apply_symm_apply v)).comp hp
  refine Bridge.preservingAt_of_otherPreservingAt ?_ ?_
  · filter_upwards [hcc, hcd] with v hv hv'
    exact hcont L.symm hv hv'
  · rw [Canon.isOrientationPreservingAt_iff] at hcomp ⊢
    refine hcomp.congr ?_
    filter_upwards [hce, hcg] with v hv hv'
    simp only [comp_apply, Q, h, ContinuousLinearEquiv.apply_symm_apply, e.left_inv hv,
      g.left_inv hv']

section Boundary

variable [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) 1 M] {o : Canon.ManifoldOrientation (𝓡∂ n) M} {f : M → N}

/-- Where an injective map of a manifold with boundary is differentiable with bijective
differential, at a boundary point or at an interior one, the differential preserves orientation if
the map has local degree one at the interior points. -/
theorem preservesOrientationAt_of_isTopologicallyOrientationPreserving
    (hf : Canon.IsTopologicallyOrientationPreserving o o' f) (hi : Injective f) {x : M}
    (hd : MDifferentiableAt (𝓡∂ n) (𝓡 n) f x) (hb : Bijective (mfderiv (𝓡∂ n) (𝓡 n) f x)) :
    Canon.PreservesOrientationAt o o' f x := by
  obtain ⟨L, hL⟩ := Canon.exists_preservesOrientation (o.orient x) (o'.orient (f x))
  set c := extChartAt (𝓡∂ n) x with hc
  set d := extChartAt (𝓡 n) (f x)
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := mfderiv (𝓡∂ n) (𝓡 n) f x
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp T
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun v => L.symm (d (f (c.symm v)))
  have hFd : HasFDerivWithinAt F D (range (𝓡∂ n)) (c x) :=
    L.symm.hasFDerivAt.comp_hasFDerivWithinAt _ hd.hasMFDerivAt.2
  -- the points near `x` at which the orientations agree with those at `x`
  have hev : ∀ᶠ y in 𝓝 x, f y ∈ d.source ∧
      Canon.PreservesOrientation (tangentCoordChange (𝓡∂ n) x y y).toLinearMap (o.orient x)
        (o.orient y) ∧
      Canon.PreservesOrientation (tangentCoordChange (𝓡 n) (f y) (f x) (f y)).toLinearMap
        (o'.orient (f y)) (o'.orient (f x)) := by
    filter_upwards [hf.1.continuousAt.preimage_mem_nhds
        (extChartAt_source_mem_nhds (I := 𝓡 n) (f x)),
      o.eventually_preserves' x, hf.1.continuousAt.eventually (o'.eventually_preserves (f x))]
      with y h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.1 hev
  let U : Set (EuclideanSpace ℝ (Fin n)) := interior c.target ∩ c.symm ⁻¹' W
  have hU : IsOpen U := ((continuousOn_extChartAt_symm x).mono
    interior_subset).isOpen_inter_preimage isOpen_interior hWo
  have hUr : U ⊆ range (𝓡∂ n) := fun v hv => extChartAt_target_subset_range x (interior_subset hv.1)
  -- a cone over `c x` in these points
  have hS : {v | v ∈ c.target ∧ c.symm v ∈ W} ∈ 𝓝[range (𝓡∂ n)] (c x) := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin x) ?_
    rw [← nhdsWithin_extChartAt_target_eq]
    refine (continuousOn_extChartAt_symm x _ (mem_extChartAt_target x)).preimage_mem_nhdsWithin ?_
    rw [extChartAt_to_inv]
    exact hWo.mem_nhds hxW
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hS
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 2
  have hcone : ∀ s ∈ Ioc (0 : ℝ) (ρ / 4), ∀ v ∈ ball e 1, c x + s • v ∈ U := by
    intro s hs v hv
    have hv0 : 0 < v 0 := by
      have h1 := (PiLp.norm_apply_le (v - e) 0).trans_lt (mem_ball_iff_norm.1 hv)
      have h2 : (v - e) 0 = v 0 - 2 := by simp [e]
      rw [h2, Real.norm_eq_abs, abs_lt] at h1
      linarith [h1.1]
    have hvn : ‖v‖ < 3 := by
      have h1 := norm_le_norm_add_norm_sub' v e
      have h2 : ‖e‖ = 2 := by simp [e]
      linarith [mem_ball_iff_norm.1 hv]
    have hx0 : 0 ≤ c x 0 := by
      have h1 := extChartAt_target_subset_range x (mem_extChartAt_target (I := 𝓡∂ n) x)
      rwa [range_modelWithCornersEuclideanHalfSpace] at h1
    have hq : c x + s • v ∈ ball (c x) ρ ∩ interior (range (𝓡∂ n)) := by
      constructor
      · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
        nlinarith [hs.1, hs.2, norm_nonneg v]
      · rw [interior_range_modelWithCornersEuclideanHalfSpace]
        exact add_pos_of_nonneg_of_pos hx0 (mul_pos hs.1 hv0)
    have hsub : ball (c x) ρ ∩ interior (range (𝓡∂ n)) ⊆ {v | v ∈ c.target ∧ c.symm v ∈ W} :=
      fun w hw => hball ⟨hw.1, interior_subset hw.2⟩
    exact ⟨mem_interior.2 ⟨_, fun w hw => (hsub hw).1, isOpen_ball.inter isOpen_interior, hq⟩,
      (hsub hq).2⟩
  have hDdet : 0 < D.det := by
    have hD0 : D.det ≠ 0 := (LinearEquiv.isUnit_det'
      (LinearEquiv.ofBijective D.toLinearMap (L.symm.bijective.comp hb))).ne_zero
    refine Published2.LocalDegree.det_pos_of_cone hU (by positivity) hcone ?_ ?_
      (hFd.mono hUr) hD0 ?_
    · intro v hv
      have h1 : ContinuousAt c.symm v := (continuousOn_extChartAt_symm x).continuousAt
        (mem_interior_iff_mem_nhds.1 hv.1)
      have h2 : ContinuousAt (fun v => f (c.symm v)) v := ContinuousAt.comp hf.1.continuousAt h1
      have h3 : ContinuousAt (fun v => d (f (c.symm v))) v :=
        ContinuousAt.comp (g := d) ((continuousOn_extChartAt (f x)).continuousAt
          ((isOpen_extChartAt_source (f x)).mem_nhds (hW hv.2).1)) h2
      exact (ContinuousAt.comp L.symm.continuous.continuousAt h3).continuousWithinAt
    · intro v hv w hw hvw
      exact c.symm.injOn (interior_subset hv.1) (interior_subset hw.1)
        (hi (d.injOn (hW hv.2).1 (hW hw.2).1 (L.symm.injective hvw)))
    · have hq := hcone (ρ / 4) ⟨by positivity, le_rfl⟩ e (mem_ball_self one_pos)
      have hqt : c x + (ρ / 4) • e ∈ c.target := interior_subset hq.1
      have hcq : c (c.symm (c x + (ρ / 4) • e)) = c x + (ρ / 4) • e := c.right_inv hqt
      obtain ⟨h1, h2, h3⟩ := hW hq.2
      have h4 := isOrientationPreservingAt_chart hf hi (c.map_target hqt)
        (by rw [← hc, hcq]; exact hq.1) h1 h2 h3 hL
      rwa [← hc, hcq] at h4
  have h1 : Canon.PreservesOrientation D.toLinearMap (o.orient x) (o.orient x) :=
    (Canon.preservesOrientation_self_iff_det_pos _ _).2 hDdet
  have h2 : T.toLinearMap = L.toLinearEquiv.toLinearMap ∘ₗ D.toLinearMap :=
    LinearMap.ext fun v => (L.apply_symm_apply (T v)).symm
  show Canon.PreservesOrientation T.toLinearMap _ _
  rw [h2]
  exact h1.comp hL

/-- **Doubles agree.** Let `j₀` and `j₁` be any maps of the oriented manifold with boundary `M` to
the oriented manifold `N`. They exhibit `N` as the double of `M` in the official sense exactly when
they do so in the sense of the proofs, which is topological, and are differentiable with bijective
differential at every point. -/
theorem isDouble_iff (oM : Manifold.Orientation (𝓡∂ n) M) (oN : Manifold.Orientation (𝓡 n) N)
    (j₀ j₁ : M → N) :
    Manifold.IsDouble oM oN j₀ j₁ ↔
      Canon.IsDoubleAlong (Manifold.Orientation.otherEquiv oM) (Manifold.Orientation.otherEquiv oN)
          j₀ j₁ ∧
        ∀ x, Bijective (mfderiv (𝓡∂ n) (𝓡 n) j₀ x) ∧ Bijective (mfderiv (𝓡∂ n) (𝓡 n) j₁ x) := by
  have hbij : ∀ {o : Manifold.Orientation (𝓡∂ n) M} {o' : Manifold.Orientation (𝓡 n) N} {j : M → N},
      o.Preserves o' j → ∀ x, Bijective (mfderiv (𝓡∂ n) (𝓡 n) j x) := fun h x => by
    obtain ⟨A, hA, -⟩ := h x
    exact (funext hA : (A : _ → _) = mfderiv (𝓡∂ n) (𝓡 n) _ x) ▸ A.bijective
  have hdiff : ∀ {j : M → N}, (∀ x, Bijective (mfderiv (𝓡∂ n) (𝓡 n) j x)) →
      MDifferentiable (𝓡∂ n) (𝓡 n) j := fun h x => by
    by_contra hx
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
    refine hv ((h x).1 ?_)
    rw [mfderiv_zero_of_not_mdifferentiableAt hx]
    rfl
  have hneg : ∀ j : M → N, (-oM).Preserves oN j ↔ oM.Reverses oN j := fun j => by
    rw [Manifold.Orientation.Reverses, ← Manifold.Orientation.preserves_neg_neg_iff,
      Manifold.Orientation.neg_neg]
  constructor
  · rintro ⟨⟨h₀, h₁, hu, he⟩, hp, hr⟩
    have hr' := (hneg j₁).2 hr
    refine ⟨⟨h₀, h₁, ?_, ?_, hu, ?_, fun x hx => (he x x).2 ⟨rfl, hx⟩⟩,
      fun x => ⟨hbij hp x, hbij hr' x⟩⟩
    · exact Canon.isTopologicallyOrientationPreserving_of_mdifferentiable_halfSpace
        (hdiff (hbij hp)) ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hp)
    · exact Canon.isTopologicallyOrientationPreserving_of_mdifferentiable_halfSpace
        (hdiff (hbij hr')) ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hr')
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨x, rfl⟩, y, hy⟩
        exact mem_image_of_mem _ ((he x y).1 hy.symm).2
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨mem_range_self x, x, ((he x x).2 ⟨rfl, hx⟩).symm⟩
  · rintro ⟨h, hb⟩
    refine ⟨⟨h.isClosedEmbedding_left, h.isClosedEmbedding_right, h.union_eq, fun x y => ?_⟩,
      ?_, ?_⟩
    · refine ⟨fun hxy => ?_, fun ⟨hxy, hx⟩ => hxy ▸ h.eq_on_boundary x hx⟩
      obtain ⟨z, hz, hzx⟩ := h.inter_eq.subset ⟨mem_range_self x, y, hxy.symm⟩
      obtain rfl := h.isClosedEmbedding_left.injective hzx
      exact ⟨h.isClosedEmbedding_right.injective ((h.eq_on_boundary z hz).symm.trans hxy), hz⟩
    · exact (Manifold.Orientation.preserves_toOther_iff _ _ _).1 fun x =>
        preservesOrientationAt_of_isTopologicallyOrientationPreserving h.preserving
          h.isClosedEmbedding_left.injective (hdiff (fun x => (hb x).1) x) (hb x).1
    · exact (hneg j₁).1 ((Manifold.Orientation.preserves_toOther_iff _ _ _).1 fun x =>
        preservesOrientationAt_of_isTopologicallyOrientationPreserving h.reversing
          h.isClosedEmbedding_right.injective (hdiff (fun x => (hb x).2) x) (hb x).2)

/-- Every official double of an oriented manifold with boundary is a double in the sense of
`Canon.IsDouble`. Conversely a double in that sense is an official one along the same embeddings
exactly when their differentials are bijective, by `isDouble_iff`. -/
theorem isDouble_of_exists {oM : Manifold.Orientation (𝓡∂ n) M} {oN : Manifold.Orientation (𝓡 n) N}
    (h : ∃ j₀ j₁ : M → N, Manifold.IsDouble oM oN j₀ j₁) :
    Canon.IsDouble (Manifold.Orientation.otherEquiv oM) (Manifold.Orientation.otherEquiv oN) :=
  let ⟨j₀, j₁, hj⟩ := h
  ⟨j₀, j₁, ((isDouble_iff oM oN j₀ j₁).1 hj).1⟩

end Boundary

end Published2.Links.Double
