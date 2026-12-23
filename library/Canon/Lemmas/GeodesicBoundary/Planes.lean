/-
Closed convex regions of hyperbolic 3-space that are locally half-spaces are bounded by planes.
-/
import Canon.Lemmas.Checks.GeodesicBoundaryPlanes
import Canon.Lemmas.Hyperbolic.BallGeometry

/-!
# Convex regions that are locally half-spaces

Let `D` be a closed convex region of hyperbolic 3-space that near each of its points is a closed
half-space, a ball about an interior point being cut out of some half-space as well.  Then each
frontier point of `D` lies on a totally geodesic plane that is contained in the frontier.

* `ComparisonTheorems.GeodesicBoundary.side`: the closed half-space `0 ≤ Re z`.
* `ComparisonTheorems.GeodesicBoundary.subset_image_side_of_convex`: the region lies on one side of the
  plane that bounds it near a point.
* `ComparisonTheorems.GeodesicBoundary.exists_plane_subset_frontier`: the frontier is made of planes.
-/

open Set Metric Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace

namespace ComparisonTheorems.GeodesicBoundary

/-- The closed half-space `0 ≤ Re z` of hyperbolic 3-space, bounded by the vertical plane. -/
def side : Set UpperHalfSpace := {p | 0 ≤ p.z.re}

/-- The real part of the first coordinate is continuous. -/
theorem continuous_re : Continuous fun p : UpperHalfSpace => p.z.re :=
  Complex.continuous_re.comp continuous_fst_coord

/-- The half-space is closed. -/
theorem isClosed_side : IsClosed side := isClosed_le continuous_const continuous_re

/-- The vertical plane lies in the half-space. -/
theorem verticalPlane_subset_side : verticalPlane ⊆ side := fun p (hp : p.z.re = 0) => hp.ge

/-- The points of the half-space off the vertical plane are interior points. -/
theorem side_mem_nhds {p : UpperHalfSpace} (hp : 0 < p.z.re) : side ∈ 𝓝 p :=
  (continuous_re.tendsto p).eventually (lt_mem_nhds hp) |>.mono fun _ h => h.le

/-- The points of the vertical plane are not interior points of the half-space. -/
theorem side_notMem_nhds {p : UpperHalfSpace} (hp : p ∈ verticalPlane) : side ∉ 𝓝 p := by
  intro h
  obtain ⟨⟨q, hq, hlt⟩, -⟩ := exists_re_lt_and_gt_mem (c := 0) hp isOpen_interior
    (mem_interior_iff_mem_nhds.2 h)
  exact absurd (interior_subset hq) (not_le.2 hlt)

/-- The vertical plane is connected. -/
theorem isPreconnected_verticalPlane : IsPreconnected verticalPlane :=
  (isPathConnected_of_convex (D := verticalPlane) ⟨mk 0 1 one_pos, rfl⟩
    fun _ hp _ hq _ h => re_eq_zero_of_dist_add_eq hp hq h).isConnected.isPreconnected

/-- A geodesic line through a point of the vertical plane that is on one side of it before this
point is on the other side afterwards. -/
theorem re_pos_of_re_neg {γ : ℝ → UpperHalfSpace} (hγ : Isometry γ) (h0 : (γ 0).z.re = 0) {d : ℝ}
    (hd : (γ d).z.re < 0) : 0 < (γ (-d)).z.re := by
  have hc : Continuous fun u => (γ u).z.re := continuous_re.comp hγ.continuous
  -- the line meets the plane only at this point
  have hne : ∀ u, u ≠ 0 → (γ u).z.re ≠ 0 := fun u hu h =>
    hd.ne (Checks.GeodesicBoundaryPlanes.re_eq_zero_of_two hγ hu h h0 d)
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hd.ne h0
  -- so the side is constant on either half of the line
  have hsign : ∀ u v : ℝ, 0 < u * v → 0 < (γ u).z.re * (γ v).z.re := by
    intro u v huv
    by_contra! hle
    have hmem : (0 : ℝ) ∈ (fun w => (γ w).z.re) '' uIcc u v := by
      refine intermediate_value_uIcc hc.continuousOn ?_
      rw [mem_uIcc]
      rcases mul_nonpos_iff.1 hle with h | h
      · exact Or.inr ⟨h.2, h.1⟩
      · exact Or.inl h
    obtain ⟨w, hw, hw0⟩ := hmem
    refine hne w ?_ hw0
    rintro rfl
    rw [mem_uIcc] at hw
    rcases hw with h | h <;> nlinarith [h.1, h.2]
  by_contra! hle
  have hneg : (γ (-d)).z.re < 0 := hle.lt_of_ne (hne _ (neg_ne_zero.2 hd0))
  have hall : ∀ u, (γ u).z.re ≤ 0 := by
    intro u
    rcases eq_or_ne u 0 with rfl | hu
    · exact h0.le
    by_contra! hpos
    rcases lt_or_gt_of_ne (mul_ne_zero hu hd0) with h | h
    · have := hsign u (-d) (by linarith [mul_neg u d])
      exact (mul_neg_of_pos_of_neg hpos hneg).not_gt this
    · exact (mul_neg_of_pos_of_neg hpos hd).not_gt (hsign u d h)
  exact hd.ne (Checks.GeodesicBoundaryPlanes.re_eq_zero_of_side hγ h0
    (fun u v => mul_nonneg_of_nonpos_of_nonpos (hall u) (hall v)) d)

variable {D : Set UpperHalfSpace}

/-- A convex region that near a point of the vertical plane is the half-space `0 ≤ Re z` lies in
this half-space. -/
theorem subset_side_of_convex
    (hconv : ∀ p ∈ D, ∀ q ∈ D, ∀ x, dist p x + dist x q = dist p q → x ∈ D)
    {p : UpperHalfSpace} (hp : p ∈ verticalPlane) {r : ℝ} (hr : 0 < r)
    (hD : D ∩ ball p r = side ∩ ball p r) : D ⊆ side := by
  intro q hq
  by_contra hneg
  have hneg : q.z.re < 0 := not_le.1 hneg
  have hpD : p ∈ D := (hD.superset ⟨verticalPlane_subset_side hp, mem_ball_self hr⟩).1
  obtain ⟨γ, hγ, h0, hd⟩ := exists_isometry_geodesic p q
  set d := dist p q
  have hpq : p ≠ q := by
    rintro rfl
    exact hneg.ne hp
  have hdpos : 0 < d := dist_pos.2 hpq
  set s := min (r / 2) (d / 2)
  have hs : 0 < s := lt_min (by linarith) (by linarith)
  have hsr : s ≤ r / 2 := min_le_left _ _
  have hsd : s ≤ d / 2 := min_le_right _ _
  have hγs : γ s ∈ side ∩ ball p r := by
    rw [← hD]
    refine ⟨hconv p hpD q hq _ ?_, ?_⟩
    · rw [← h0, ← hd, hγ.dist_eq, hγ.dist_eq, hγ.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
    · rw [mem_ball, ← h0, hγ.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hs]
      linarith
  have hc : Continuous fun u => (γ u).z.re := continuous_re.comp hγ.continuous
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' (show s ≤ d by linarith) hc.continuousOn
    (show (0 : ℝ) ∈ Icc (γ d).z.re (γ s).z.re from ⟨by rw [hd]; exact hneg.le, hγs.1⟩)
  have := Checks.GeodesicBoundaryPlanes.re_eq_zero_of_two hγ (s := 0) (s' := u)
    (by linarith [hu.1]) (by rw [h0]; exact hp) hu0 d
  rw [hd] at this
  exact hneg.ne this

/-- Convexity is preserved by taking the preimage under an isometry. -/
theorem convex_preimage (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (hconv : ∀ p ∈ D, ∀ q ∈ D, ∀ x, dist p x + dist x q = dist p q → x ∈ D) :
    ∀ p ∈ g ⁻¹' D, ∀ q ∈ g ⁻¹' D, ∀ x, dist p x + dist x q = dist p q → x ∈ g ⁻¹' D :=
  fun p hp q hq x hx => hconv _ hp _ hq _ (by rw [g.dist_eq, g.dist_eq, g.dist_eq, hx])

/-- A region that is a half-space near a point has a preimage of this kind under an isometry. -/
theorem preimage_inter_ball (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) {P : Set UpperHalfSpace}
    {p : UpperHalfSpace} {r : ℝ} (hD : D ∩ ball (g p) r = P ∩ ball (g p) r) :
    g ⁻¹' D ∩ ball p r = g ⁻¹' P ∩ ball p r := by
  have e : ball p r = g ⁻¹' ball (g p) r := by
    ext x
    rw [mem_preimage, mem_ball, mem_ball, g.dist_eq]
  rw [e, ← preimage_inter, hD, preimage_inter]

/-- A convex region that near a point of a plane is a half-space bounded by this plane lies in this
half-space. -/
theorem subset_image_side_of_convex
    (hconv : ∀ p ∈ D, ∀ q ∈ D, ∀ x, dist p x + dist x q = dist p q → x ∈ D)
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} {p : UpperHalfSpace} (hp : p ∈ g '' verticalPlane)
    {r : ℝ} (hr : 0 < r) (hD : D ∩ ball p r = g '' side ∩ ball p r) : D ⊆ g '' side := by
  obtain ⟨p, hp, rfl⟩ := hp
  have h := subset_side_of_convex (convex_preimage g hconv) hp hr (by
    rw [preimage_inter_ball g hD, preimage_image_eq _ g.injective])
  intro q hq
  exact ⟨g.symm q, h (by rwa [mem_preimage, g.apply_symm_apply]), g.apply_symm_apply q⟩

/-- A point of a half-space that is not on its plane is an interior point of it. -/
theorem image_side_mem_nhds {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} {p : UpperHalfSpace}
    (hp : p ∈ g '' side) (hp' : p ∉ g '' verticalPlane) : g '' side ∈ 𝓝 p := by
  obtain ⟨q, hq, rfl⟩ := hp
  have hq0 : 0 < q.z.re := lt_of_le_of_ne hq fun h => hp' ⟨q, h.symm, rfl⟩
  exact g.toHomeomorph.isOpenMap.image_mem_nhds (side_mem_nhds hq0)

/-- A half-ball of hyperbolic space has interior points. -/
theorem interior_image_side_inter_ball_nonempty (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    {p : UpperHalfSpace} (hp : p ∈ g '' side) {r : ℝ} (hr : 0 < r) :
    (interior (g '' side ∩ ball p r)).Nonempty := by
  obtain ⟨q, hq, rfl⟩ := hp
  have hmem : q ∈ g ⁻¹' ball (g q) r := mem_preimage.2 (mem_ball_self hr)
  -- a point near `q` off the plane
  obtain ⟨q', hq', hpos⟩ : ∃ q' ∈ g ⁻¹' ball (g q) r, 0 < q'.z.re := by
    rcases (show (0 : ℝ) ≤ q.z.re from hq).eq_or_lt with h0 | h0
    · exact (exists_re_lt_and_gt_mem h0.symm (isOpen_ball.preimage g.continuous) hmem).2
    · exact ⟨q, hmem, h0⟩
  have h1 : g '' side ∈ 𝓝 (g q') := image_side_mem_nhds ⟨q', hpos.le, rfl⟩ fun ⟨w, hw, e⟩ => by
    rw [← g.injective e] at hpos
    exact hpos.ne' hw
  have h2 : g q' ∈ ball (g q) r := hq'
  exact ⟨g q', mem_interior_iff_mem_nhds.2 (inter_mem h1 (isOpen_ball.mem_nhds h2))⟩

/-- If a region lies in the half-space `0 ≤ Re z` and is a half-space near one of its points
on the vertical plane, it contains the points of the plane near this point. -/
theorem verticalPlane_inter_ball_subset (hside : D ⊆ side) {q : UpperHalfSpace}
    (hq : q ∈ verticalPlane) (hqD : q ∈ D) {r : ℝ} (hr : 0 < r)
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hD : D ∩ ball q r = g '' side ∩ ball q r) :
    verticalPlane ∩ ball q r ⊆ D := by
  have hnot : ∀ z ∈ verticalPlane, D ∉ 𝓝 z := fun z hz h =>
    side_notMem_nhds hz (mem_of_superset h hside)
  have hnear : ∀ z ∈ ball q r, g '' side ∈ 𝓝 z → D ∈ 𝓝 z := fun z hz h =>
    mem_of_superset (inter_mem h (isOpen_ball.mem_nhds hz)) (hD.superset.trans inter_subset_left)
  have hqg : q ∈ g '' side := (hD.subset ⟨hqD, mem_ball_self hr⟩).1
  have hqg' : q ∈ g '' verticalPlane := by
    by_contra h
    exact hnot q hq (hnear q (mem_ball_self hr) (image_side_mem_nhds hqg h))
  rintro z ⟨hz, hzr⟩
  refine (hD.superset ⟨?_, hzr⟩).1
  by_contra hzg
  -- the point opposite to `z` would be an interior point of the region on the plane
  obtain ⟨γ, hγ, h0, hd⟩ := exists_isometry_geodesic q z
  set d := dist q z
  have hqz : q ≠ z := by
    rintro rfl
    exact hzg hqg
  have hdpos : 0 < d := dist_pos.2 hqz
  have hγ' : Isometry fun u => g.symm (γ u) := g.symm.isometry.comp hγ
  have h0' : (g.symm (γ 0)).z.re = 0 := by
    obtain ⟨q', hq', e⟩ := hqg'
    rw [h0, ← e, g.symm_apply_apply]
    exact hq'
  have hd' : (g.symm (γ d)).z.re < 0 := by
    by_contra! h
    exact hzg ⟨g.symm z, by rw [← hd]; exact h, g.apply_symm_apply z⟩
  have hpos : 0 < (g.symm (γ (-d))).z.re := re_pos_of_re_neg hγ' h0' hd'
  have hplane : γ (-d) ∈ verticalPlane :=
    Checks.GeodesicBoundaryPlanes.re_eq_zero_of_two hγ hdpos.ne (by rw [h0]; exact hq)
      (by rw [hd]; exact hz) _
  refine hnot _ hplane (hnear _ ?_ (image_side_mem_nhds ⟨g.symm (γ (-d)), hpos.le,
    g.apply_symm_apply _⟩ ?_))
  · rw [mem_ball, ← h0, hγ.dist_eq, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hdpos]
    rwa [mem_ball, dist_comm] at hzr
  · rintro ⟨w, hw, e⟩
    rw [← e, g.symm_apply_apply] at hpos
    exact hpos.ne' hw

/-- **The frontier of a convex region that is locally a half-space is made of planes.** -/
theorem exists_plane_subset_frontier (hcl : IsClosed D)
    (hconv : ∀ p ∈ D, ∀ q ∈ D, ∀ x, dist p x + dist x q = dist p q → x ∈ D)
    (hloc : ∀ p ∈ D, ∃ r > 0, ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      D ∩ ball p r = g '' side ∩ ball p r) {p : UpperHalfSpace} (hp : p ∈ frontier D) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, p ∈ g '' verticalPlane ∧ D ⊆ g '' side ∧
      g '' verticalPlane ⊆ frontier D := by
  have hpD : p ∈ D := hcl.frontier_subset hp
  obtain ⟨r, hr, g, hD⟩ := hloc p hpD
  have hpg : p ∈ g '' verticalPlane := by
    by_contra h
    have h1 := image_side_mem_nhds (hD.subset ⟨hpD, mem_ball_self hr⟩).1 h
    exact hp.2 (mem_interior_iff_mem_nhds.2 (mem_of_superset
      (inter_mem h1 (isOpen_ball.mem_nhds (mem_ball_self hr)))
      (hD.superset.trans inter_subset_left)))
  have hsub := subset_image_side_of_convex hconv hpg hr hD
  refine ⟨g, hpg, hsub, ?_⟩
  -- move the plane to the vertical plane
  set C := g ⁻¹' D
  have hCcl : IsClosed C := hcl.preimage g.continuous
  have hCside : C ⊆ side := fun x hx => by
    obtain ⟨y, hy, e⟩ := hsub hx
    rwa [← g.injective e]
  have hCconv := convex_preimage g hconv
  have hCloc : ∀ x ∈ C, ∃ r > 0, ∃ k : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      C ∩ ball x r = k '' side ∩ ball x r := by
    intro x hx
    obtain ⟨r, hr, k, hk⟩ := hloc (g x) hx
    refine ⟨r, hr, g⁻¹ * k, ?_⟩
    rw [preimage_inter_ball g hk]
    congr 1
    ext y
    constructor
    · rintro ⟨w, hw, e⟩
      exact ⟨w, hw, by rw [IsometryEquiv.mul_apply, e, IsometryEquiv.inv_apply_self]⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, by rw [IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self]⟩
  have hplane : verticalPlane ⊆ C := by
    have : PreconnectedSpace verticalPlane :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_verticalPlane
    have hclopen : IsClopen {x : verticalPlane | x.1 ∈ C} := by
      refine ⟨hCcl.preimage continuous_subtype_val, isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
      obtain ⟨r, hr, k, hk⟩ := hCloc x.1 hx
      filter_upwards [ball_mem_nhds x hr] with y hy
      exact verticalPlane_inter_ball_subset hCside x.2 hx hr hk ⟨y.2, hy⟩
    obtain ⟨p', hp', e⟩ := hpg
    have huniv := hclopen.eq_univ ⟨⟨p', hp'⟩, show g p' ∈ D by rwa [e]⟩
    exact fun x hx => (huniv.superset (mem_univ (⟨x, hx⟩ : verticalPlane)))
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨subset_closure (hplane hx), fun hint => side_notMem_nhds hx ?_⟩
  exact mem_of_superset (g.continuous.continuousAt.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.1 hint)) hCside

end ComparisonTheorems.GeodesicBoundary
