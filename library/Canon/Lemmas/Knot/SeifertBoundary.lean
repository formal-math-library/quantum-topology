/-
The knot is determined by its Seifert surface; the surface off the knot is connected, and it is a
disc when its loops off the knot are contractible.
-/
import Canon.Lemmas.Knot.EdgeInterior
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Knot.SeifertDiscParam
import Canon.Lemmas.Surface.StandardHole
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.ComplementConnected
import Canon.Lemmas.FundamentalGroup.Generation
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.FundamentalGroup.FreeLoop

/-!
# The boundary of a Seifert surface

A Seifert surface of a knot is a smooth surface without boundary near each of its points off the
knot and a smooth surface with boundary curve the knot near each point of the knot.  The two
local conditions exclude each other, so the knot is exactly the set of points of the surface
near which it is not a smooth surface without boundary: the surface determines the image of the
knot.

* `Knot.IsSurfaceAt.not_isSurfaceWithEdgeAt`
* `Knot.IsSeifertSurface.carrier_eq_setOf`: the knot is the set of points of `F` near which `F`
  is not a surface without boundary.
* `Knot.IsSeifertSurface.carrier_eq`: two knots with a common Seifert surface have the same
  image.

Off the knot the surface is still connected, since near a point of the knot it is a half-disc;
and a Seifert surface in which every loop off the knot is contractible is a disc: on a surface of
positive genus the boundary circle of a hole of the standard model can be pushed off the removed
disc, where it is a loop of interior points that is not contractible.

* `Knot.IsSeifertSurface.isPreconnected_diff`: a Seifert surface without its boundary is
  connected.
* `Surface.IsOfType.eq_zero_of_forall_homotopic_refl`,
  `Knot.IsSeifertSurface.isOfType_zero_of_forall_homotopic_refl`: a surface with one boundary
  circle, or a Seifert surface, in which the loops of interior points are contractible is a disc.
-/

open Set Metric Topology
open scoped Manifold ContDiff

/-! ### A surface with one boundary circle whose interior loops are contractible is a disc -/

namespace Surface

/-- The complement of a closed ball about the origin of the plane is path-connected. -/
theorem isPathConnected_compl_closedBall_plane {r : ℝ} (hr : 0 ≤ r) :
    IsPathConnected (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank]
    simp
  have h1 : IsPathConnected (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ioi r) :=
    (isPathConnected_sphere hrank 0 zero_le_one).prod
      ((convex_Ioi r).isPathConnected ⟨r + 1, by simp⟩)
  have h2 : (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ =
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2 • p.1) '' (sphere 0 1 ×ˢ Ioi r) := by
    ext v
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_image, mem_prod,
      mem_sphere_zero_iff_norm, mem_Ioi, Prod.exists]
    constructor
    · intro hv
      have hv0 : 0 < ‖v‖ := hr.trans_lt hv
      exact ⟨‖v‖⁻¹ • v, ‖v‖, ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne'],
        hv⟩, by rw [smul_smul, mul_inv_cancel₀ hv0.ne', one_smul]⟩
    · rintro ⟨u, s, ⟨hu, hs⟩, rfl⟩
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (hr.trans hs.le)]
      exact hs
  rw [h2]
  exact h1.image (by fun_prop)

/-- **A compact surface with one boundary circle in which the loops of interior points are
contractible is a disc.**  Let `S` be a surface of genus `g` with one boundary circle, and suppose
that every loop in `S` through planar points only is homotopic to a constant loop in `S`.  Then
`g = 0`: otherwise the boundary circle of a hole of the standard surface, pushed off the removed
disc, would be such a loop, and it is not contractible in the standard closed surface. -/
theorem IsOfType.eq_zero_of_forall_homotopic_refl {S : Type*} [TopologicalSpace S] {g : ℕ}
    (h : IsOfType S g 1 0)
    (h1 : ∀ (x : S) (γ : Path x x), (∀ t, IsPlanarAt (γ t)) → γ.Homotopic (Path.refl x)) :
    g = 0 := by
  by_contra hg
  obtain ⟨D, P, hD, -, -, hP, ⟨e⟩⟩ := h
  have hP0 : ∀ x : standard g, x ∉ (P : Set (standard g)) := by
    rw [Finset.card_eq_zero.1 hP]
    simp
  have hpl : ∀ x : standard g, IsPlanarAt x := fun x => StandardModel.exists_chart g x
  have hpc : PathConnectedSpace (standard g) :=
    isPathConnected_iff_pathConnectedSpace.1 (StandardModel.isPathConnected_carrier g)
  have hlpc : LocallyPathConnectedSpace (standard g) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) (standard g)
  have hD₀ := hD 0
  set U : Set (standard g) := (D 0 '' closedBall 0 1)ᶜ with hU
  set V : Set (standard g) := range (D 0) with hV
  have hUo : IsOpen U := ((isCompact_closedBall 0 1).image hD₀.continuous).isClosed.isOpen_compl
  have hVo : IsOpen V := hD₀.isOpen_range
  have hUV : U ∪ V = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ D 0 '' closedBall 0 1
    · exact Or.inr (image_subset_range _ _ hx)
    · exact Or.inl hx
  have hV1 : IsSimplyConnected V :=
    hD₀.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have hA : IsPathConnected (D 0 '' (closedBall 0 1)ᶜ) :=
    (isPathConnected_compl_closedBall_plane zero_le_one).image hD₀.continuous
  have hAU : D 0 '' (closedBall 0 1)ᶜ ⊆ U := by
    rintro x ⟨v, hv, rfl⟩ ⟨v', hv', h⟩
    exact hv (hD₀.injective h ▸ hv')
  have hW : IsPathConnected (U ∩ V) := by
    have : U ∩ V = D 0 '' (closedBall 0 1)ᶜ := by
      refine Subset.antisymm ?_ fun x hx => ⟨hAU hx, image_subset_range _ _ hx⟩
      rintro x ⟨hxU, v, rfl⟩
      exact ⟨v, fun hv => hxU ⟨v, hv, rfl⟩, rfl⟩
    rw [this]
    exact hA
  -- the complement of the closed disc is path-connected
  have hwn : ‖(EuclideanSpace.single 0 2 : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
    rw [PiLp.norm_single]
    norm_num
  have hwA : D 0 (EuclideanSpace.single 0 2) ∈ D 0 '' (closedBall 0 1)ᶜ :=
    ⟨_, by rw [mem_compl_iff, mem_closedBall_zero_iff, hwn]; norm_num, rfl⟩
  have hU0 : IsPathConnected U := by
    rw [← hUo.isConnected_iff_isPathConnected]
    let D₂ : Fin 1 → EuclideanSpace ℝ (Fin 2) → standard g := fun _ v => D 0 ((2 : ℝ) • v)
    have hD₂ : ∀ j, IsOpenEmbedding (D₂ j) := fun _ =>
      hD₀.comp (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).isOpenEmbedding
    have hconn := isConnected_compl_discs D₂ hD₂
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
    have hUeq : U = (⋃ j, D₂ j '' ball 0 1)ᶜ ∪ D 0 '' (closedBall 0 1)ᶜ := by
      refine Subset.antisymm (fun x hx => ?_) (union_subset (fun x hx => ?_) hAU)
      · by_cases hxr : x ∈ range (D 0)
        · obtain ⟨v, rfl⟩ := hxr
          exact Or.inr ⟨v, fun hv => hx ⟨v, hv, rfl⟩, rfl⟩
        · refine Or.inl fun hx' => hxr ?_
          obtain ⟨j, v, -, rfl⟩ := mem_iUnion.1 hx'
          exact mem_range_self _
      · rintro ⟨v, hv, rfl⟩
        refine hx (mem_iUnion.2 ⟨0, (2 : ℝ)⁻¹ • v, ?_, ?_⟩)
        · have hv1 := mem_closedBall_zero_iff.1 hv
          rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_ofNat]
          linarith
        · show D 0 ((2 : ℝ) • (2 : ℝ)⁻¹ • v) = D 0 v
          rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
    rw [hUeq]
    refine IsConnected.union ⟨D 0 (EuclideanSpace.single 0 2), fun hx => ?_, hwA⟩ hconn
      hA.isConnected
    obtain ⟨j, v, hv, hvx⟩ := mem_iUnion.1 hx
    have h2 : (2 : ℝ) • v = EuclideanSpace.single 0 2 := hD₀.injective hvx
    have h3 : ‖(2 : ℝ) • v‖ = 2 := by rw [h2, hwn]
    rw [norm_smul, Real.norm_ofNat] at h3
    have hv1 := mem_ball_zero_iff.1 hv
    linarith
  -- a loop around a hole, based at a point of `U ∩ V`, and pushed into `U`
  have hwUV : D 0 (EuclideanSpace.single 0 2) ∈ U ∩ V := ⟨hAU hwA, mem_range_self _⟩
  let i : Fin g := ⟨0, Nat.pos_of_ne_zero hg⟩
  let η : Path (D 0 (EuclideanSpace.single 0 2)) (holeLoop g i 1) :=
    PathConnectedSpace.somePath _ _
  obtain ⟨q, hqU, hγq⟩ := Path.exists_homotopic_forall_mem_of_isOpen_union hUo hVo hUV hU0 hV1
    hW hwUV ((η.trans (FundamentalGroup.circleLoop (holeLoop g i))).trans η.symm)
  -- the loop in `U` is a loop of planar points of `S`, hence contractible
  have hq : q.Homotopic (Path.refl _) := by
    have hN : ∀ t, q t ∈ ((⋃ j, D j '' ball 0 1) ∪ (P : Set (standard g)))ᶜ := by
      rintro t (hx | hx)
      · obtain ⟨j, v, hv, hvx⟩ := mem_iUnion.1 hx
        rw [Subsingleton.elim j 0] at hvx
        exact hqU t ⟨v, ball_subset_closedBall hv, hvx⟩
      · exact hP0 _ hx
    let q' : Path (⟨_, by simpa using hN 0⟩ :
        ↥((⋃ j, D j '' ball 0 1) ∪ (P : Set (standard g)))ᶜ) ⟨_, by simpa using hN 1⟩ :=
      { toFun := fun t => ⟨q t, hN t⟩
        continuous_toFun := q.continuous.subtype_mk _
        source' := Subtype.ext q.source
        target' := Subtype.ext q.target }
    have hq'pl : ∀ t, IsPlanarAt (q' t) := by
      intro t
      by_contra hnp
      have h2 := (not_isPlanarAt_compl_discs_iff D (P : Set (standard g)) hpl
        (fun j => (hD j).continuous) P.finite_toSet (q' t)).1 hnp
      obtain ⟨j, v, hv, hvx⟩ := mem_iUnion.1 h2
      rw [Subsingleton.elim j 0] at hvx
      exact hqU t ⟨v, sphere_subset_closedBall hv, hvx⟩
    have h2 := h1 _ (q'.map e.symm.continuous) fun t =>
      (isPlanarAt_homeomorph_iff e.symm).2 (hq'pl t)
    let f : C(S, standard g) :=
      ⟨fun s => (e s : standard g), continuous_subtype_val.comp e.continuous⟩
    refine Path.Homotopic.of_forall_eq (fun t => ?_) (fun t => ?_) (h2.map f)
    · exact (congrArg Subtype.val (e.apply_symm_apply (q' t))).symm
    · show _ = ((e (e.symm _) : ↥((⋃ j, D j '' ball 0 1) ∪ (P : Set (standard g)))ᶜ) : standard g)
      rw [e.apply_symm_apply]
      rfl
  -- so the boundary circle of the hole is contractible, which it is not
  have hγ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((η.trans (FundamentalGroup.circleLoop (holeLoop g i))).trans η.symm)) = 1 :=
    Quotient.sound (hγq.trans hq)
  rw [FundamentalGroup.mk_trans_trans_symm] at hγ
  have hhole := (MulEquiv.map_eq_one_iff _).1 hγ
  exact not_nullhomotopic_holeLoop g i
    ((FundamentalGroup.circleLoop_homotopic_refl_iff _).1 (Quotient.exact hhole))

end Surface

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K K' : Link (𝓡 3) M 1} {F : Set M}

/-! ### The knot is the boundary of its Seifert surfaces -/

/-- A set which is a smooth surface without boundary near `p` is not, near `p`, a smooth surface
with a boundary curve through `p`. -/
theorem IsSurfaceAt.not_isSurfaceWithEdgeAt {C : Set M} {p : M} (h : IsSurfaceAt F p)
    (hp : p ∈ C) : ¬ IsSurfaceWithEdgeAt F C p :=
  fun h' => false_of_exists_chart_plane_of_exists_chart_halfPlane hp h h'

/-- A Seifert surface of a knot is not a smooth surface without boundary near any point of the
knot. -/
theorem IsSeifertSurface.not_isSurfaceAt (h : IsSeifertSurface K F) {p : M}
    (hp : p ∈ K.carrier) : ¬ IsSurfaceAt F p :=
  fun h' => h'.not_isSurfaceWithEdgeAt hp (h.2.2 p hp)

/-- The knot is the set of points of its Seifert surface `F` near which `F` is not a smooth
surface without boundary: the boundary of the surface is the knot and nothing else. -/
theorem IsSeifertSurface.carrier_eq_setOf (h : IsSeifertSurface K F) :
    K.carrier = {p | p ∈ F ∧ ¬ IsSurfaceAt F p} := by
  ext p
  constructor
  · intro hp
    exact ⟨h.carrier_subset hp, h.not_isSurfaceAt hp⟩
  · rintro ⟨hpF, hp⟩
    by_contra hpK
    exact hp (h.2.1 p ⟨hpF, hpK⟩)

/-- **The knot is determined by its Seifert surface**: two knots with a common Seifert surface
have the same image. -/
theorem IsSeifertSurface.carrier_eq (h : IsSeifertSurface K F) (h' : IsSeifertSurface K' F) :
    K.carrier = K'.carrier := by
  rw [h.carrier_eq_setOf, h'.carrier_eq_setOf]

/-- A Seifert surface of a knot is not a Seifert surface of a knot with another image. -/
theorem IsSeifertSurface.not_of_carrier_ne (h : IsSeifertSurface K F)
    (hne : K.carrier ≠ K'.carrier) : ¬ IsSeifertSurface K' F :=
  fun h' => hne (h.carrier_eq h')

/-! ### The surface off the knot -/

/-- Near a point `k` of the boundary curve `C` of a surface `F`, the surface without its boundary
curve is connected: `k` has an open neighbourhood `U` such that `U ∩ (F \ C)` is connected and has
`k` in its closure.  In a flattening chart it is an open half-disc. -/
theorem IsSurfaceWithEdgeAt.exists_isOpen_isPreconnected_diff {F C : Set M} {k : M}
    (h : IsSurfaceWithEdgeAt F C k) (hk : k ∈ C) :
    ∃ U : Set M, IsOpen U ∧ k ∈ U ∧ IsPreconnected (U ∩ (F \ C)) ∧ k ∈ closure (U ∩ (F \ C)) := by
  obtain ⟨φ, -, hkφ, hF, hC⟩ := h
  have hy₀ : φ k ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} :=
    hC ▸ mem_image_of_mem φ ⟨hkφ, hk⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ k) hy₀.1
  set D : Set (EuclideanSpace ℝ (Fin 3)) := ball (φ k) ε ∩ {y | y 0 = 0 ∧ 0 < y 1} with hD
  have himg : (φ.source ∩ φ ⁻¹' ball (φ k) ε) ∩ (F \ C) = φ.symm '' D := by
    ext x
    constructor
    · rintro ⟨⟨hxφ, hxb⟩, hxF, hxC⟩
      have h1 : φ x ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} :=
        hF ▸ mem_image_of_mem φ ⟨hxφ, hxF⟩
      refine ⟨φ x, ⟨hxb, h1.2.1, lt_of_le_of_ne h1.2.2 fun h0 => hxC ?_⟩, φ.left_inv hxφ⟩
      have h2 : φ x ∈ φ '' (φ.source ∩ C) := hC ▸ ⟨h1.1, h1.2.1, h0.symm⟩
      obtain ⟨x', ⟨hx'φ, hx'C⟩, hx'⟩ := h2
      rwa [← φ.injOn hx'φ hxφ hx']
    · rintro ⟨y, ⟨hyb, hy0, hy1⟩, rfl⟩
      have h1 : y ∈ φ '' (φ.source ∩ F) := hF ▸ ⟨hball hyb, hy0, hy1.le⟩
      obtain ⟨x, ⟨hxφ, hxF⟩, rfl⟩ := h1
      rw [φ.left_inv hxφ]
      refine ⟨⟨hxφ, hyb⟩, hxF, fun hxC => ?_⟩
      have h2 : φ x ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} :=
        hC ▸ mem_image_of_mem φ ⟨hxφ, hxC⟩
      exact hy1.ne' h2.2.2
  have hconv : Convex ℝ D := by
    refine (convex_ball _ _).inter fun x hx y hy a b ha hb hab => ⟨?_, ?_⟩
    · simp [hx.1, hy.1]
    · have h3 : 0 < a * x 1 + b * y 1 := by
        rcases ha.lt_or_eq with ha' | ha'
        · have h4 := mul_pos ha' hx.2
          have h5 := mul_nonneg hb hy.2.le
          linarith
        · have hb1 : b = 1 := by linarith
          rw [← ha', hb1]
          simpa using hy.2
      simpa using h3
  have hcl : φ k ∈ closure D := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have hm : 0 < min ε δ / 2 := by positivity
    have hn : ‖(min ε δ / 2) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))‖ =
        min ε δ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm]
      simp
    refine ⟨φ k + (min ε δ / 2) • EuclideanSpace.single 1 1, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
      linarith [min_le_left ε δ]
    · simp [hy₀.2.1]
    · simp [hy₀.2.2, hm]
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hn]
      linarith [min_le_right ε δ]
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ k) ε, φ.isOpen_inter_preimage isOpen_ball,
    ⟨hkφ, mem_ball_self hε⟩, ?_, ?_⟩
  · rw [himg]
    exact hconv.isPreconnected.image _ (φ.continuousOn_symm.mono fun y hy => hball hy.1)
  · rw [himg]
    have h1 := (φ.continuousAt_symm hy₀.1).continuousWithinAt (s := D).mem_closure_image hcl
    rwa [φ.left_inv hkφ] at h1

/-- A Seifert surface without its boundary, the knot, is connected. -/
theorem IsSeifertSurface.isPreconnected_diff (h : IsSeifertSurface K F) :
    IsPreconnected (F \ K.carrier) := by
  have hloc : ∀ k ∈ K.carrier, ∃ U : Set M, IsOpen U ∧ k ∈ U ∧
      IsPreconnected (U ∩ (F \ K.carrier)) ∧ k ∈ closure (U ∩ (F \ K.carrier)) := fun k hk =>
    (h.2.2 k hk).exists_isOpen_isPreconnected_diff hk
  have hFS : F ⊆ closure (F \ K.carrier) := by
    intro x hx
    by_cases hxK : x ∈ K.carrier
    · obtain ⟨U, -, -, -, hcl⟩ := hloc x hxK
      exact closure_mono inter_subset_right hcl
    · exact subset_closure ⟨hx, hxK⟩
  rw [isPreconnected_closed_iff]
  rintro t t' ht ht' hSt ⟨a, haS, hat⟩ ⟨b, hbS, hbt'⟩
  by_contra hne
  have hcov : F ⊆ closure (F \ K.carrier ∩ t) ∪ closure (F \ K.carrier ∩ t') := by
    rw [← closure_union]
    refine hFS.trans (closure_mono fun x hx => ?_)
    rcases hSt hx with h1 | h1
    · exact Or.inl ⟨hx, h1⟩
    · exact Or.inr ⟨hx, h1⟩
  obtain ⟨x, hxF, hx1, hx2⟩ := isPreconnected_closed_iff.1 h.isConnected.isPreconnected _ _
    isClosed_closure isClosed_closure hcov ⟨a, haS.1, subset_closure ⟨haS, hat⟩⟩
    ⟨b, hbS.1, subset_closure ⟨hbS, hbt'⟩⟩
  by_cases hxK : x ∈ K.carrier
  · obtain ⟨U, hU, hxU, hpre, -⟩ := hloc x hxK
    obtain ⟨a', ha', ha'U⟩ := mem_closure_iff.1 hx1 U hU hxU
    obtain ⟨b', hb', hb'U⟩ := mem_closure_iff.1 hx2 U hU hxU
    obtain ⟨c, hc, hct⟩ := isPreconnected_closed_iff.1 hpre t t' ht ht'
      (inter_subset_right.trans hSt) ⟨a', ⟨ha', ha'U.1⟩, ha'U.2⟩ ⟨b', ⟨hb', hb'U.1⟩, hb'U.2⟩
    exact hne ⟨c, hc.2, hct⟩
  · exact hne ⟨x, ⟨hxF, hxK⟩, closure_minimal inter_subset_right ht hx1,
      closure_minimal inter_subset_right ht' hx2⟩

/-- **A simply connected Seifert surface is a disc.**  A Seifert surface `F` of the knot `K` in
which every loop that misses the knot is contractible has genus zero. -/
theorem IsSeifertSurface.isOfType_zero_of_forall_homotopic_refl (hF : IsSeifertSurface K F)
    (h1 : ∀ (x : F) (γ : Path x x), (∀ t, (γ t : M) ∉ K.carrier) → γ.Homotopic (Path.refl x)) :
    Surface.IsOfType F 0 1 0 := by
  obtain ⟨g, hg⟩ := hF.1
  have h0 : g = 0 := hg.eq_zero_of_forall_homotopic_refl fun x γ hγ =>
    h1 x γ fun t => (hF.isPlanarAt_iff (γ t)).1 (hγ t)
  rwa [h0] at hg

end Knot
