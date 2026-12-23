/-
The exterior of a link in a closure: the two sides of the tori round the link are connected.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.Copy
import Canon.Lemmas.Knot.ExteriorPathConnected
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.ClosureOrientation
import Canon.Lemmas.FurtherProofs.TightWeb.Exterior
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FundamentalGroup.UnionGeneration
import Canon.Lemmas.Knot.LinkFilling.Basic

/-!
# The exterior of a link in a closure

The interior of the exterior of a link is an open part of every closure.  The tori parallel to the
boundary tori have the link exterior on one side and the product piece on the other, and both sides
are connected.

## Main definition and result

* `FurtherProofs.TightWeb.IsInserted`
* `FurtherProofs.TightWeb.exists_isInserted`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

open GaugeAnalysis.KnotExterior (profile profile_of_le)

variable {N : Type} [TopologicalSpace N] [ChartedSpace Space N] {n : ℕ} {L : Knot.Link (𝓡 3) N n}

section

variable [IsManifold (𝓡 3) ∞ N] {Z : Type} [TopologicalSpace Z] [ChartedSpace Space Z]
  [IsManifold (𝓡 3) ∞ Z]

/-- The map `J` embeds the interior of the exterior of the link in the manifold `Z`.  The parts of
`Z` inside and outside the tori parallel to the boundary are connected. -/
structure IsInserted (T : Knot.Tube L) (oN : Manifold.Orientation (𝓡 3) N)
    (oZ : Manifold.Orientation (𝓡 3) Z) (J : N → Z) : Prop where
  injOn : InjOn J {y | 0 < level T y}
  isLocalDiffeomorphAt : ∀ y, 0 < level T y → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ J y
  preservesAt : ∀ y, 0 < level T y → oN.PreservesAt oZ J y
  isConnected_inside : IsConnected (J '' {y | 3 / 4 < level T y})
  isConnected_outside : IsConnected (J '' {y | 1 / 4 ≤ level T y})ᶜ

end

/-- The profile beyond `1`. -/
private theorem one_le_profile {s : ℝ} (h : 1 ≤ s) : 1 ≤ profile s := by
  have h1 := Real.smoothTransition.le_one (s - 1)
  unfold profile
  nlinarith

/-- The points of small level lie on the tubes. -/
private theorem level_lt_iff (T : Knot.Tube L) {a : ℝ} (ha : a ≤ 1) {y : N} :
    level T y < a ↔ ∃ i t w, T i (t, w) = y ∧ ‖w‖ ^ 2 - 1 < a := by
  have h1 (i : Fin n) (t : ℝ) (w : ℂ) : level T (T i (t, w)) < a ↔ ‖w‖ ^ 2 - 1 < a := by
    rw [level_apply]
    rcases le_total (‖w‖ ^ 2 - 1) 1 with h | h
    · rw [profile_of_le h]
    · exact iff_of_false (ha.trans (one_le_profile h)).not_gt (ha.trans h).not_gt
  constructor
  · intro hy
    obtain ⟨i, ⟨t, w⟩, rfl⟩ : ∃ i, y ∈ range (T i) := by
      by_contra! h
      rw [level, spread_of_notMem T _ h, add_zero] at hy
      exact hy.not_ge ha
    exact ⟨i, t, w, rfl, (h1 i t w).1 hy⟩
  · rintro ⟨i, t, w, rfl, h⟩
    exact (h1 i t w).2 h

/-- The part of the manifold outside thicker tubes is connected. -/
private theorem isConnected_le_level [T2Space N] [ConnectedSpace N] (T : Knot.Tube L) {b : ℝ}
    (h0 : 0 < b) (h1 : b ≤ 1) : IsConnected {y | b ≤ level T y} := by
  have : LocallyPathConnectedSpace N := ChartedSpace.locallyPathConnectedSpace Space N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace L.complement := by
    have h := T.isPathConnected_complementOf Finset.univ
    rw [L.complementOf_univ] at h
    exact isPathConnected_iff_pathConnectedSpace.1 h
  have hc : 0 < √(1 + b) := Real.sqrt_pos.2 (by linarith)
  have h2 : (T.scale _ hc.ne').exterior = {y | b ≤ level T y} := by
    ext y
    refine (not_congr (b := level T y < b) ?_).trans not_lt
    rw [level_lt_iff T h1, Knot.Tube.openTube, mem_iUnion]
    refine exists_congr fun i => ⟨?_, ?_⟩
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      refine ⟨t, _, (T.scale_apply _ hc.ne' i t w).symm, ?_⟩
      have h3 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_pow,
        Real.sq_sqrt (by linarith)]
      nlinarith [pow_lt_one₀ (norm_nonneg w) h3 two_ne_zero]
    · rintro ⟨t, w, rfl, hw⟩
      refine ⟨(t, ((√(1 + b) : ℝ) : ℂ)⁻¹ * w), ⟨trivial, mem_ball_zero_iff.2 ?_⟩, ?_⟩
      · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le, inv_mul_lt_iff₀ hc,
          mul_one]
        exact Real.lt_sqrt_of_sq_lt (by linarith)
      · rw [Knot.Tube.scale_apply, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hc.ne')]
  rw [← h2]
  exact (isPathConnected_iff_pathConnectedSpace.2
    (T.scale _ hc.ne').pathConnectedSpace_exterior).isConnected

private theorem isConnected_lt_level [T2Space N] [ConnectedSpace N] (T : Knot.Tube L) :
    IsConnected {y | 3 / 4 < level T y} := by
  obtain ⟨y, hy⟩ := (isConnected_le_level T one_pos le_rfl).nonempty
  have hy' : 3 / 4 < level T y := lt_of_lt_of_le (by norm_num) hy
  refine ⟨⟨y, hy'⟩, isPreconnected_of_forall_pair fun x hx y hy => ?_⟩
  let b := min (min (level T x) (level T y)) 1
  have hb : 3 / 4 < b := lt_min (lt_min hx hy) (by norm_num)
  have hx' : b ≤ level T x := (min_le_left _ _).trans (min_le_left _ _)
  have hy' : b ≤ level T y := (min_le_left _ _).trans (min_le_right _ _)
  exact ⟨{z | b ≤ level T z}, fun z hz => hb.trans_le hz, hx', hy',
    (isConnected_le_level T (by linarith) (min_le_right _ _)).isPreconnected⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o} {Z : Type} [TopologicalSpace Z] [ChartedSpace Space Z]
  [IsManifold (𝓡 3) ∞ Z] {oZ : Manifold.Orientation (𝓡 3) Z} (C : γ.Closure oZ)

/-- An interior point of a sutured manifold is identified with no other point in a closure. -/
private theorem eq_of_inclM_eq {x x' : M} (hx : x ∉ (𝓡∂ 3).boundary M)
    (h : C.inclM x = C.inclM x') : x = x' := by
  by_cases h' : x' ∈ γ.rMinus
  · exact C.injOn_inclM_minus (fun h1 => hx (γ.boundary_eq.superset (.inl (.inl (.inl h1)))))
      (fun h1 => disjoint_left.1 γ.disjoint_rPlus_rMinus h1 h') h
  · exact C.injOn_inclM_plus (fun h1 => hx (γ.boundary_eq.superset (.inl (.inl (.inr h1))))) h' h

/-- The interior of a sutured manifold misses the product piece of a closure. -/
private theorem inclM_notMem_range_inclT {x : M} (hx : x ∉ (𝓡∂ 3).boundary M) :
    C.inclM x ∉ range C.inclT := by
  rintro ⟨⟨t, y⟩, hty⟩
  obtain ⟨i, z, -, rfl⟩ : ∃ i z, y = C.edge i z ∧ x = γ.collar i (z, (t : ℝ)) := by
    by_cases ht : (t : ℝ) = -1
    · exact C.meet_minus x (fun h => hx (γ.boundary_eq.superset (.inl (.inl (.inl h))))) t
        (by rw [ht]; norm_num) y hty.symm
    · exact C.meet_plus x (fun h => hx (γ.boundary_eq.superset (.inl (.inl (.inr h))))) t ht y
        hty.symm
  exact hx (γ.collar_subset i (mem_range_self _))

variable [IsManifold (𝓡 3) ∞ N] {T : Knot.Tube L} {oN : Manifold.Orientation (𝓡 3) N} {e : M → N}
  {J : N → Z}

/-- The inclusion of the exterior of a link in a closure is continuous. -/
private theorem continuousOn_of_apply (he : γ.IsSideCopy oN (level T) (meridianSign T) e)
    (hJ : ∀ x, J (e x) = C.inclM x) : ContinuousOn J {y | 0 ≤ level T y} := by
  rw [← he.range_eq, continuousOn_iff_continuous_domRestrict]
  refine (C.inclM.continuous.comp he.isEmbedding.toHomeomorph.symm.continuous).congr fun y => ?_
  obtain ⟨x, rfl⟩ := he.isEmbedding.toHomeomorph.surjective y
  rw [Function.comp_apply, Homeomorph.symm_apply_apply]
  exact (hJ x).symm

private theorem notMem_boundary (he : γ.IsSideCopy oN (level T) (meridianSign T) e) {x : M}
    (hx : 0 < level T (e x)) : x ∉ (𝓡∂ 3).boundary M := fun h =>
  hx.ne' (he.image_boundary.subset ⟨x, h, rfl⟩)

/-- The sutures of the exterior of a link lie on the product piece of a closure. -/
private theorem apply_mem_range_inclT (he : γ.IsSideCopy oN (level T) (meridianSign T) e)
    (hJ : ∀ x, J (e x) = C.inclM x) (i : Fin n) : J (T i (0, 1)) ∈ range C.inclT := by
  obtain ⟨x, hxb, hx⟩ := he.image_boundary.superset
    ((level_eq_zero_iff T _).2 ⟨i, 0, 1, norm_one, rfl⟩)
  obtain ⟨δ, hδ, -, hδp, hδm⟩ := he.exists_width
  have h2 : meridianSign T (e x) = 0 := by simp [hx, meridianSign_apply T i 0 norm_one]
  rw [← hx, hJ]
  rcases γ.boundary_eq.subset hxb with ((h | h) | h) | h
  · exact absurd (hδp x h) (by linarith [hδ.1])
  · exact absurd (hδm x h) (by linarith [hδ.1])
  · exact absurd (he.tori_eq.subset h) (notMem_empty x)
  · obtain ⟨k, ⟨z, s⟩, hs, rfl⟩ := mem_iUnion.1 h
    exact ⟨_, C.glue k z ⟨s, Ioo_subset_Icc_self hs⟩⟩

/-- The part of a closure outside the tori parallel to the boundary is the product piece with the
points near the boundary. -/
private theorem compl_image_eq (he : γ.IsSideCopy oN (level T) (meridianSign T) e)
    (hJ : ∀ x, J (e x) = C.inclM x) : (J '' {y | 1 / 4 ≤ level T y})ᶜ =
      range C.inclT ∪ J '' {y | 0 ≤ level T y ∧ level T y < 1 / 4} := by
  ext z
  constructor
  · intro hz
    rcases C.cover.superset (mem_univ z) with ⟨x, rfl⟩ | h
    · exact .inr ⟨e x, ⟨he.range_eq.subset ⟨x, rfl⟩, not_le.1 fun h => hz ⟨e x, h, hJ x⟩⟩, hJ x⟩
    · exact .inl h
  · rintro h ⟨y', hy' : 1 / 4 ≤ level T y', rfl⟩
    obtain ⟨x', rfl⟩ := he.range_eq.superset (show 0 ≤ level T y' by linarith)
    have hx' := notMem_boundary he (x := x') (by linarith)
    rw [hJ] at h
    rcases h with h | ⟨y, ⟨hy, hy1⟩, h⟩
    · exact inclM_notMem_range_inclT C hx' h
    · obtain ⟨x, rfl⟩ := he.range_eq.superset hy
      rw [hJ] at h
      rw [← eq_of_inclM_eq C hx' h.symm] at hy1
      exact hy1.not_ge hy'

/-- The part of a closure outside the tori parallel to the boundary is connected. -/
private theorem isConnected_compl_image (he : γ.IsSideCopy oN (level T) (meridianSign T) e)
    (hJ : ∀ x, J (e x) = C.inclM x) : IsConnected (J '' {y | 1 / 4 ≤ level T y})ᶜ := by
  have : ConnectedSpace C.T := C.isOfType.connectedSpace
  have : ConnectedSpace (Icc (-1 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc (by norm_num))
  have hTc : IsConnected (range C.inclT) := isConnected_range C.inclT.continuous
  obtain ⟨z₀, hz₀⟩ := hTc.nonempty
  rw [compl_image_eq C he hJ]
  refine ⟨⟨z₀, .inl hz₀⟩, isPreconnected_of_forall z₀ fun z hz => ?_⟩
  rcases hz with hz | ⟨y, ⟨hy0, hy⟩, rfl⟩
  · exact ⟨range C.inclT, subset_union_left, hz₀, hz, hTc.isPreconnected⟩
  obtain ⟨i, t, w, rfl, hw⟩ := (level_lt_iff T (by norm_num)).1 hy
  have h1 : 1 ≤ ‖w‖ := not_lt.1 fun h => hy0.not_gt
    ((level_lt_iff T zero_le_one).2 ⟨i, t, w, rfl, by nlinarith [norm_nonneg w]⟩)
  -- a path from the suture to the point
  let p (s : ℝ) : N :=
    T i (s * t, (1 + s * (‖w‖ - 1) : ℝ) * Complex.exp ((s * w.arg : ℝ) * Complex.I))
  have hp : Continuous p := (T.continuous i).comp (by fun_prop)
  have hp0 : p 0 = T i (0, 1) := by simp [p]
  have hp1 : p 1 = T i (t, w) := by
    simp only [p, one_mul, add_sub_cancel, Complex.norm_mul_exp_arg_mul_I]
  have hpl : p '' Icc 0 1 ⊆ {y | 0 ≤ level T y ∧ level T y < 1 / 4} := by
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have h2 : s * (‖w‖ - 1) ≤ ‖w‖ - 1 := mul_le_of_le_one_left (by linarith) hs1
    have h3 : 0 ≤ s * (‖w‖ - 1) := mul_nonneg hs0 (by linarith)
    have h4 : level T (p s) = (1 + s * (‖w‖ - 1)) ^ 2 - 1 := by
      rw [level_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      exact profile_of_le (by nlinarith)
    exact ⟨by rw [h4]; nlinarith, by rw [h4]; nlinarith⟩
  exact ⟨range C.inclT ∪ J '' (p '' Icc 0 1), union_subset_union_right _ (image_mono hpl),
    .inl hz₀, .inr ⟨_, ⟨1, by simp, hp1⟩, rfl⟩, hTc.isPreconnected.union (J (p 0))
      (hp0 ▸ apply_mem_range_inclT C he hJ i) ⟨_, ⟨0, by simp, rfl⟩, rfl⟩
      ((isPreconnected_Icc.image p hp.continuousOn).image J
        ((continuousOn_of_apply C he hJ).mono (hpl.trans fun y hy => hy.1)))⟩

/-- **The exterior of a link in a closure.**  It misses the surface of the closure and the product
piece. -/
theorem exists_isInserted [T2Space N] [ConnectedSpace N] (hn : 0 < n)
    (he : γ.IsSideCopy oN (level T) (meridianSign T) e) (C : γ.Closure oZ) :
    ∃ J : N → Z, IsInserted T oN oZ J ∧
      ∀ y, 0 < level T y → C.dual (J y) ≠ 1 ∧ J y ∉ range C.inclT := by
  have hsurj (y : N) (hy : 0 ≤ level T y) : ∃ x, e x = y := he.range_eq.superset hy
  obtain ⟨x₀, -⟩ := hsurj (T ⟨0, hn⟩ (0, 1)) ((level_eq_zero_iff T _).2
    ⟨_, 0, 1, norm_one, rfl⟩).ge
  let J : N → Z := Function.extend e C.inclM fun _ => C.inclM x₀
  have hJ (x : M) : J (e x) = C.inclM x := he.isEmbedding.injective.extend_apply _ _ x
  have hJe : J ∘ e = C.inclM := funext hJ
  have hint (x : M) (hx : 0 < level T (e x)) : (𝓡∂ 3).IsInteriorPoint x := by
    by_contra h
    exact notMem_boundary he hx (((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).2 h)
  have hloc (x : M) (hx : 0 < level T (e x)) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ J (e x) := by
    obtain ⟨A, hA, -⟩ := he.preservesAt x (hint x hx)
    exact Manifold.isLocalDiffeomorphAt_of_comp_right
      (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (hint x hx)
        (.of_forall fun _ => he.contMDiff.contMDiffAt) ((funext hA : ⇑A = _) ▸ A.bijective))
      (hJe ▸ InstantonKnot.isLocalDiffeomorphAt_inclM C (hint x hx))
  refine ⟨J, ⟨?_, ?_, ?_, ?_, isConnected_compl_image C he hJ⟩, ?_⟩
  · intro y hy y' hy' h
    obtain ⟨x, rfl⟩ := hsurj y (le_of_lt hy)
    obtain ⟨x', rfl⟩ := hsurj y' (le_of_lt hy')
    rw [hJ, hJ] at h
    exact congrArg e (eq_of_inclM_eq C (notMem_boundary he hy) h)
  · intro y hy
    obtain ⟨x, rfl⟩ := hsurj y hy.le
    exact hloc x hy
  · intro y hy
    obtain ⟨x, rfl⟩ := hsurj y hy.le
    refine .of_comp_right (he.preservesAt x (hint x hy)) ?_
      ((hloc x hy).mdifferentiableAt (by simp)) (he.contMDiff.mdifferentiable (by simp) x)
    rw [hJe]
    exact InstantonKnot.preservesAt_inclM C (InstantonKnot.notMem_corners (hint x hy))
  · exact (isConnected_lt_level T).image J ((continuousOn_of_apply C he hJ).mono
      fun y (hy : 3 / 4 < level T y) => (show 0 ≤ level T y by linarith))
  · intro y hy
    obtain ⟨x, rfl⟩ := hsurj y hy.le
    have hx := notMem_boundary he hy
    rw [hJ]
    refine ⟨fun h => ?_, inclM_notMem_range_inclT C hx⟩
    rcases (C.dual_eq_one _).1 h with ⟨x', hx', h'⟩ | ⟨p, -, hp⟩
    · exact hx (γ.boundary_eq.superset (.inl (.inl (.inl (eq_of_inclM_eq C hx h'.symm ▸ hx')))))
    · exact inclM_notMem_range_inclT C hx ⟨p, hp⟩

end FurtherProofs.TightWeb

end
