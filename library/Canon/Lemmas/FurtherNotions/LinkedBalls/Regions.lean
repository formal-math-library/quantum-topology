/-
Diffeomorphisms of the regions of cobordisms of linked balls.
-/
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.Equivalence
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.InnerBall
import Canon.Lemmas.FloerLinks.Ball.ChartExists
import Canon.Lemmas.KhovanovStudies.Ball.AnyPosition
import Canon.Lemmas.FurtherNotions.LinkedBalls.Absorb
import Canon.Lemmas.FurtherNotions.LinkedBalls.Carried
import Canon.Lemmas.FurtherNotions.LinkedBalls.Coordinates

/-!
# Diffeomorphisms of regions

The region of a cobordism of linked balls is a product of the 3-sphere and an interval whose ends
are the spheres of the two balls.  Two cobordisms are the same surface in it when a diffeomorphism
of their regions that is the identity on both spheres carries one surface to the other.  Near the
surface such a diffeomorphism is the last stage of an isotopy of the outer ball that fixes its
sphere.

## Main definitions and results

* `FurtherNotions.LinkedBalls.IsRegionDiffeomorph f f' D`: the diffeomorphism of the regions.
* `FurtherNotions.LinkedBalls.exists_isRegionDiffeomorph`: equivalent cobordisms have one.
* `FurtherNotions.LinkedBalls.IsRegionDiffeomorph.exists_isotopies`,
  `FurtherNotions.LinkedBalls.IsRegionDiffeomorph.exists_isotopy`: it comes from isotopies.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Filter Manifold FoamCat AdditionalLemmas.LinkedBalls

noncomputable section

namespace FurtherNotions.LinkedBalls

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {X Y : BallLink} {framed framed' : Bool}

/-- The map `D` is a diffeomorphism from the region of the cobordism `f` onto that of `f'`, both
with the same ends, which is the identity on the outer sphere and on the inner one, where the two
inner balls are identified, and carries the oriented surface of `f` to that of `f'`. -/
structure IsRegionDiffeomorph (f : BallCobordism X Y framed) (f' : BallCobordism X Y framed')
    (D : Y.space → Y.space) : Prop where
  /-- It is smooth, up to both spheres. -/
  contMDiffOn : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ D (region f)
  /-- It is injective. -/
  injOn : InjOn D (region f)
  /-- Its differentials are bijective. -/
  bijective : ∀ y ∈ region f, Bijective (mfderivWithin (𝓡∂ 4) (𝓡∂ 4) D (region f) y)
  /-- It maps onto the second region. -/
  image_region : D '' region f = region f'
  /-- It fixes the outer sphere. -/
  eq_outer : ∀ y ∈ (𝓡∂ 4).boundary Y.space, D y = y
  /-- It fixes the inner sphere. -/
  eq_inner : ∀ x ∈ (𝓡∂ 4).boundary X.space, D (f.embedding x) = f'.embedding x
  /-- It carries the first surface to the second. -/
  image_carrier : D '' f.surface.carrier = f'.surface.carrier
  /-- It keeps their orientations. -/
  image_frames : Prod.map (tangentMapWithin (𝓡∂ 4) (𝓡∂ 4) D (region f))
    (tangentMapWithin (𝓡∂ 4) (𝓡∂ 4) D (region f)) '' f.surface.frames = f'.surface.frames

variable {f : BallCobordism X Y framed} {f' : BallCobordism X Y framed'} {D : Y.space → Y.space}

/-- A diffeomorphism of regions along the same inner ball, in coordinates, is a diffeomorphism of
the shell that fixes both its spheres. -/
theorem IsRegionDiffeomorph.coordinates (h : IsRegionDiffeomorph f f' D)
    (he : f'.embedding = f.embedding)
    {P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space} {Q : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X.space}
    (hP : ∀ q, P (UnitBall.half q) = f.embedding (Q q)) :
    let D' : E4 → E4 := fun x => coord P (D (point P x))
    ContDiffOn ℝ ∞ D' shell ∧ InjOn D' shell ∧ MapsTo D' shell shell ∧
      (∀ x ∈ shell, Bijective (fderivWithin ℝ D' shell x)) ∧ (∀ x, ‖x‖ = 1 → D' x = x) ∧
      ∀ x, ‖x‖ = 1 / 2 → D' x = x := by
  intro D'
  have hreg : region f = point P '' shell := region_eq_image hP
  have hreg' : region f' = region f := by rw [region, he, region]
  have hpt : ∀ x ∈ shell, point P x ∈ region f := fun x hx => hreg ▸ mem_image_of_mem _ hx
  have hDm : ∀ x ∈ shell, D (point P x) ∈ region f := fun x hx =>
    hreg' ▸ h.image_region ▸ mem_image_of_mem D (hpt x hx)
  have hb : shell ⊆ closedBall (0 : E4) 1 := fun y hy => mem_closedBall_zero_iff.2 hy.2
  have hDs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ D' shell :=
    (contMDiff_coord P).comp_contMDiffOn (h.contMDiffOn.comp ((contMDiffOn_point P).mono hb) hpt)
  refine ⟨contMDiffOn_iff_contDiffOn.1 hDs, fun x hx y hy e => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · have e' := h.injOn (hpt x hx) (hpt y hy) (injective_coord P e)
    rw [← coord_point P hx.2, e', coord_point P hy.2]
  · exact ⟨(FloerLinks.Ball.nested_norms hP _).1.1 (hDm x hx), norm_coord_le P _⟩
  · obtain ⟨A, hA, hd⟩ := exists_hasMFDerivWithinAt_point P hx
    have h1 := ((h.contMDiffOn _ (hpt x hx)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have h2 := ((contMDiff_coord P (D (point P x))).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := h2.comp_hasMFDerivWithinAt x (h1.comp x hd fun y hy => hpt y hy)
    have h4 := (bijective_mfderiv_coord P (D (point P x))).comp
      ((h.bijective _ (hpt x hx)).comp hA)
    have key : ∀ B : E4 →L[ℝ] E4, HasMFDerivWithinAt (𝓡 4) (𝓡 4) D' shell x B → Bijective B →
        Bijective (fderivWithin ℝ D' shell x) := fun B hB hBb => by
      have hB' : HasFDerivWithinAt D' B shell x := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hB
      rwa [hB'.fderivWithin (uniqueDiffOn_shell x hx)]
    exact key _ h3 h4
  · have hx' : point P x ∈ (𝓡∂ 4).boundary Y.space :=
      (FloerLinks.Ball.nested_norms hP _).2.2.2 (by
        rw [show UnitBall.val (P.symm (point P x)) = x from coord_point P hx.le, hx])
    show coord P (D (point P x)) = x
    rw [h.eq_outer _ hx', coord_point P hx.le]
  · have hx1 : ‖x‖ ≤ 1 := hx.le.trans (by norm_num)
    obtain ⟨z, hz, e⟩ := (FloerLinks.Ball.nested_norms hP (point P x)).2.1.2 (by
      rw [show UnitBall.val (P.symm (point P x)) = x from coord_point P hx1, hx])
    show coord P (D (point P x)) = x
    rw [← e, h.eq_inner z hz, he, e, coord_point P hx1]

/-- The surface of a cobordism meets the outer sphere in the link only, so it misses a point of
that sphere. -/
theorem exists_boundary_notMem_surface (f : BallCobordism X Y framed) :
    ∃ y ∈ (𝓡∂ 4).boundary Y.space, y ∉ f.surface.carrier := by
  obtain ⟨c⟩ := FloerLinks.Ball.nonempty_linkChart Y
  refine ⟨c.point, c.isChart'.1, fun hS => c.isChart'.2.1 ?_⟩
  obtain ⟨ε, d, h0, -, hinj, -, h1, -, -, h4, -⟩ := f.collar_outer'
  obtain ⟨⟨p, t⟩, ⟨-, ht⟩, hp⟩ := h1.ge c.isChart'.1
  obtain rfl : t = 0 := ht
  have hD : (p, (0 : ℝ)) ∈ univ ×ˢ Ico 0 ε := ⟨mem_univ _, le_rfl, h0⟩
  obtain ⟨q, ⟨hq, i, s, hs⟩, he⟩ := h4.le ⟨hp.symm ▸ hS, mem_image_of_mem d hD⟩
  rw [hinj hq hD he, hp] at hs
  exact mem_iUnion.2 ⟨i, s, hs.symm⟩

/-- Near a point of the unit sphere off a closed set there is a small ball inside the open unit
ball and off the set. -/
theorem exists_closedBall_subset {S : Set E4} (hS : IsClosed S) {q : E4} (hq : ‖q‖ = 1)
    (hqS : q ∉ S) : ∃ (p : E4) (δ : ℝ), 0 < δ ∧ closedBall p δ ⊆ ball 0 1 ∧
      ∀ x ∈ S, x ∉ closedBall p δ := by
  obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.1 hS.isOpen_compl q hqS
  set η := min ε 1 with hη
  have hη0 : 0 < η := lt_min hε one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hpn : ‖(1 - η / 2) • q‖ = 1 - η / 2 := by
    rw [norm_smul, hq, mul_one, Real.norm_of_nonneg (by linarith)]
  have hpq : dist ((1 - η / 2) • q) q = η / 2 := by
    rw [dist_eq_norm, show (1 - η / 2) • q - q = (-(η / 2)) • q by module, norm_smul, hq, mul_one,
      norm_neg, Real.norm_of_nonneg (by linarith)]
  refine ⟨(1 - η / 2) • q, η / 4, by positivity, fun x hx => ?_, fun x hxS hx => ?_⟩
  · have h := (norm_le_norm_add_norm_sub' x _).trans
      (add_le_add_right (mem_closedBall_iff_norm.1 hx) ‖(1 - η / 2) • q‖)
    rw [hpn] at h
    exact mem_ball_zero_iff.2 (by linarith)
  · refine hεS (mem_ball.2 ?_) hxS
    have h := (dist_triangle x ((1 - η / 2) • q) q).trans
      (add_le_add (mem_closedBall.1 hx) hpq.le)
    linarith [min_le_left ε 1]

/-- An isotopy that is known in coordinates fixes the points whose coordinates it fixes. -/
theorem isIsotopyFixing_of_coord {P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space} {Θ : ℝ → E4 → E4}
    {ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space} (hψ : IsIsotopyFixing ∅ ψ)
    (hΘ : ∀ t y, coord P (ψ t y) = Θ t (coord P y)) {S : Set Y.space}
    (hS : ∀ t, ∀ y ∈ S, Θ t (coord P y) = coord P y) : IsIsotopyFixing S ψ :=
  ⟨hψ.1, hψ.2.1, fun t y hy => injective_coord P ((hΘ t y).trans (hS t y hy))⟩

/-- **Three isotopies.**  Near the surface of the first cobordism, a diffeomorphism of regions
along one inner ball is composed of the last stages of three isotopies of the outer ball: one
fixed near the outer sphere and on the inner one, one fixed near the outer sphere that brings the
inner ball back, and one fixed near the inner ball and on the outer sphere. -/
theorem IsRegionDiffeomorph.exists_isotopies (h : IsRegionDiffeomorph f f' D)
    (he : f'.embedding = f.embedding) :
    ∃ (θ φ η : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space) (V V' U O : Set Y.space),
      (IsOpen V ∧ (𝓡∂ 4).boundary Y.space ⊆ V ∧
        IsIsotopyFixing (V ∪ f.embedding '' (𝓡∂ 4).boundary X.space) θ ∧
        θ 1 '' (f.embedding '' (𝓡∂ 4).interior X.space) =
          f.embedding '' (𝓡∂ 4).interior X.space) ∧
      (IsOpen V' ∧ (𝓡∂ 4).boundary Y.space ⊆ V' ∧ IsIsotopyFixing V' φ ∧
        ∀ x, φ 1 (f.embedding x) = f.embedding x) ∧
      (IsOpen U ∧ range f.embedding ⊆ U ∧ IsIsotopyFixing (U ∪ (𝓡∂ 4).boundary Y.space) η) ∧
      IsOpen O ∧ f.surface.carrier ⊆ O ∧ ∀ y ∈ O ∩ region f, D y = η 1 (φ 1 (θ 1 y)) := by
  obtain ⟨P, Q, -, -, hP⟩ := FloerLinks.Ball.exists_nested_diffeomorph f
  have hn := FloerLinks.Ball.nested_norms hP
  have hcc : Continuous (coord P) := (contMDiff_coord P).continuous
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.coordinates he hP
  obtain ⟨θ, Θ, F, ⟨hθ, hθf, hθb⟩, ⟨hΘ, hΘf, hΘb⟩, ⟨hF, hFi, hFd, C, hC, hCO, hCid⟩, hfac⟩ :=
    exists_shell_factors h1 h2 h3 h4 h5 h6
  -- the isotopy near the inner sphere
  obtain ⟨-, -, -, K, hK, hKO, hKid⟩ := id hθ
  have hθ1 : ∀ t x, ‖θ t x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := fun t x => by
    by_cases hx : x ∈ {x : E4 | 1 / 4 < ‖x‖ ∧ ‖x‖ < 1}
    · exact ⟨fun _ => hx.2.le, fun _ => (hθ.mapsTo t hx).2.le⟩
    · rw [hθ.eq_of_notMem t hx]
  obtain ⟨θ', hθ', hθc⟩ := exists_isotopy_of_family P hθ hθ1
  have hθr : ∀ y, θ' 1 y ∈ region f ↔ y ∈ region f := fun y => by
    have h := (mem_shell_iff_inner hθ hθf hθb 1 (coord P y)).1
    rw [← hθc] at h
    exact (hn _).1.trans ((and_iff_left (norm_coord_le P _)).symm.trans (h.trans
      ((and_iff_left (norm_coord_le P _)).trans (hn _).1.symm)))
  -- the middle isotopy
  obtain ⟨q, hq, hqS⟩ := exists_boundary_notMem_surface f
  have hqn : ‖coord P q‖ = 1 := (hn q).2.2.1 hq
  obtain ⟨T, _, _, _, _, _, oT, ι, hι, -, -, hSc, -, -⟩ := f.surface.exists_parametrization'
  have hclosed : IsClosed ((fun y => coord P (θ' 1 y)) '' f.surface.carrier ∪
      closedBall (0 : E4) (1 / 2)) := by
    refine IsClosed.union ?_ isClosed_closedBall
    rw [hSc]
    exact ((isCompact_range hι.continuous).image (hcc.comp (θ' 1).continuous)).isClosed
  obtain ⟨p, δ, hδ, hp, hpS⟩ := exists_closedBall_subset hclosed hqn (by
    rintro (⟨y, hy, e⟩ | h)
    · have e' : θ' 1 y = q := injective_coord P e
      have e'' : θ' 1 q = q := injective_coord P ((hθc 1 q).trans
        (hKid 1 _ fun hk => (hKO hk).2.ne hqn))
      exact hqS ((θ' 1).injective (e'.trans e''.symm) ▸ hy)
    · rw [mem_closedBall_zero_iff, hqn] at h
      norm_num at h)
  obtain ⟨Φ, hΦ, hΦF⟩ := exists_supportedFamily_eq_off_ball hF hFi hFd hC
    (fun x hx => mem_ball_zero_iff.2 (hCO hx).2) hCid hδ hp
  obtain ⟨-, -, -, K', hK', hKO', hKid'⟩ := id hΦ
  obtain ⟨φ', hφ', hφc⟩ := exists_isotopy_of_family P hΦ fun t x => by
    by_cases hx : x ∈ ball (0 : E4) 1
    · exact ⟨fun _ => (mem_ball_zero_iff.1 hx).le,
        fun _ => (mem_ball_zero_iff.1 (hΦ.mapsTo t hx)).le⟩
    · rw [hΦ.eq_of_notMem t hx]
  -- the isotopy near the outer sphere
  obtain ⟨η', hη', hηc⟩ := exists_isotopy_of_family P hΘ hΘb
  have hfn : ∀ x, ‖coord P (f.embedding x)‖ ≤ 1 / 2 := fun x => by
    have e : coord P (f.embedding x) = UnitBall.val (UnitBall.half (Q.symm x)) := by
      rw [← Q.apply_symm_apply x, ← hP, coord, P.symm_apply_apply, Q.symm_apply_apply]
    rw [e, show UnitBall.val (UnitBall.half (Q.symm x)) = _ from UnitBall.coe_half _,
      norm_half_smul]
    linarith [UnitBall.norm_val_le (Q.symm x)]
  refine ⟨θ', φ', η', coord P ⁻¹' Kᶜ, coord P ⁻¹' K'ᶜ, {y | ‖coord P y‖ < 3 / 4},
    {y | coord P (θ' 1 y) ∉ closedBall p δ}, ⟨hK.isClosed.isOpen_compl.preimage hcc,
      fun y hy hk => (hKO hk).2.ne ((hn y).2.2.1 hy),
      isIsotopyFixing_of_coord hθ' hθc ?_, ?_⟩,
    ⟨hK'.isClosed.isOpen_compl.preimage hcc,
      fun y hy hk => (mem_ball_zero_iff.1 (hKO' hk)).ne ((hn y).2.2.1 hy),
      isIsotopyFixing_of_coord hφ' hφc fun t y hy => hKid' t _ hy, fun x => ?_⟩,
    ⟨isOpen_lt hcc.norm continuous_const,
      range_subset_iff.2 fun x => (hfn x).trans_lt (by norm_num),
      isIsotopyFixing_of_coord hη' hηc ?_⟩,
    isClosed_closedBall.isOpen_compl.preimage (hcc.comp (θ' 1).continuous),
    fun y hy => hpS _ (Or.inl (mem_image_of_mem _ hy)), fun y hy => ?_⟩
  · rintro t y (hy | hy)
    · exact hKid t _ hy
    · exact hθf t _ ((hn y).2.1.1 hy)
  · refine Subset.antisymm ?_ fun z hz => ⟨(θ' 1).symm z, not_not.1 fun h => ?_,
      (θ' 1).apply_symm_apply z⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact not_not.1 fun h => (hθr y).1 h hy
    · have h' := (hθr _).2 h
      rw [(θ' 1).apply_symm_apply] at h'
      exact h' hz
  · refine injective_coord P ((hφc 1 _).trans ?_)
    rw [hΦF _ (hpS _ (Or.inr (mem_closedBall_zero_iff.2 (hfn x)))),
      hCid _ fun hc => absurd (hCO hc).1 (not_lt.2 (hfn x))]
  · rintro t y (hy | hy)
    · exact hΘ.eq_of_notMem t fun h => absurd h.1 (not_lt.2 (le_of_lt hy))
    · exact hΘf t _ ((hn y).2.2.1 hy)
  · refine injective_coord P ?_
    rw [hηc, hφc, hΦF _ hy.1, hθc, ← hfac (coord P y) ⟨(hn y).1.1 hy.2, norm_coord_le P y⟩,
      point_coord]

/-- Where a map of the region is the restriction of a smooth map of the ball it has the same
tangent map. -/
theorem tangentMapWithin_eq_of_eqOn {Ξ : Y.space → Y.space}
    (hΞ : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ Ξ) {O : Set Y.space} (hO : IsOpen O)
    (h : ∀ y ∈ O ∩ region f, D y = Ξ y) {p : TangentBundle (𝓡∂ 4) Y.space}
    (hp : p.proj ∈ O ∩ region f) :
    tangentMapWithin (𝓡∂ 4) (𝓡∂ 4) D (region f) p = tangentMap (𝓡∂ 4) (𝓡∂ 4) Ξ p := by
  have h1 : D =ᶠ[𝓝[region f] p.proj] Ξ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hp.1), self_mem_nhdsWithin]
      with y hy hy' using h y ⟨hy, hy'⟩
  have h2 := mfderivWithin_eq_mfderiv (uniqueMDiffOn_region f _ hp.2)
    ((hΞ p.proj).mdifferentiableAt (by simp))
  exact Bundle.TotalSpace.ext (h _ hp) (heq_of_eq
    (DFunLike.congr_fun ((h1.mfderivWithin_eq (h _ hp)).trans h2) p.2))

/-- A smooth map of the ball that agrees with a diffeomorphism of regions near the surface carries
the oriented surface as it does. -/
theorem IsRegionDiffeomorph.image_surface {Ξ : Y.space → Y.space}
    (h : IsRegionDiffeomorph f f' D) (hΞ : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ Ξ) {O : Set Y.space}
    (hO : IsOpen O) (hfO : f.surface.carrier ⊆ O) (e : ∀ y ∈ O ∩ region f, D y = Ξ y) :
    Ξ '' f.surface.carrier = f'.surface.carrier ∧
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) Ξ) (tangentMap (𝓡∂ 4) (𝓡∂ 4) Ξ) '' f.surface.frames =
        f'.surface.frames := by
  have hS : ∀ y ∈ f.surface.carrier, y ∈ O ∩ region f := fun y hy => ⟨hfO hy, f.surface_subset' hy⟩
  rw [← h.image_carrier, ← h.image_frames]
  refine ⟨image_congr fun y hy => (e y (hS y hy)).symm, image_congr fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := FloerLinks.LinkedBall.UnitCoordinates.proj_eq_of_mem_frames hp
  exact Prod.ext (tangentMapWithin_eq_of_eqOn hΞ hO e (hS _ h1)).symm
    (tangentMapWithin_eq_of_eqOn hΞ hO e (h2 ▸ hS _ h1)).symm

/-- A diffeomorphism of the outer ball that is the identity on both spheres and carries one
cobordism to another restricts to a diffeomorphism of their regions. -/
theorem isRegionDiffeomorph_of_diffeomorph
    {T : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space} (ho : ∀ y ∈ (𝓡∂ 4).boundary Y.space, T y = y)
    (hb : ∀ x ∈ (𝓡∂ 4).boundary X.space, T (f.embedding x) = f'.embedding x)
    (hc : T '' f.surface.carrier = f'.surface.carrier)
    (hf : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) T) (tangentMap (𝓡∂ 4) (𝓡∂ 4) T) ''
      f.surface.frames = f'.surface.frames) : IsRegionDiffeomorph f f' T := by
  have hs : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ T := T.contMDiff
  refine ⟨hs.contMDiffOn, T.injective.injOn, fun y hy => ?_, ?_, ho, hb, hc,
    Eq.trans (image_congr fun p hp => ?_) hf⟩
  · rw [mfderivWithin_eq_mfderiv (uniqueMDiffOn_region f y hy)
      ((hs y).mdifferentiableAt (by simp))]
    exact (T.mfderivToContinuousLinearEquiv (by simp) y).bijective
  · exact (image_compl_eq (f := ⇑T) T.bijective).trans
      (congrArg compl (image_interior_eq (f := f.unframe) (g := f'.unframe) T ho hb))
  · obtain ⟨h1, h2⟩ := FloerLinks.LinkedBall.UnitCoordinates.proj_eq_of_mem_frames hp
    have hr : p.1.proj ∈ univ ∩ region f := ⟨mem_univ _, f.surface_subset' h1⟩
    exact Prod.ext (tangentMapWithin_eq_of_eqOn hs isOpen_univ (fun _ _ => rfl) hr)
      (tangentMapWithin_eq_of_eqOn hs isOpen_univ (fun _ _ => rfl) (h2 ▸ hr))

/-- Equivalent cobordisms have diffeomorphic regions, and the diffeomorphism keeps the framings. -/
theorem exists_isRegionDiffeomorph {f f' : BallCobordism X Y framed} {rel : Bool}
    (h : f.Equivalent f' rel) : ∃ D, IsRegionDiffeomorph f f' D ∧
      tangentMapWithin (𝓡∂ 4) (𝓡∂ 4) D (region f) '' f.framing = f'.framing :=
  let ⟨ψ, hψ, _, he, hc, hf, hn⟩ := h
  ⟨ψ 1, isRegionDiffeomorph_of_diffeomorph (hψ.2.2 1) he hc hf,
    (image_congr fun _ hv => tangentMapWithin_eq_of_eqOn (ψ 1).contMDiff isOpen_univ
      (fun _ _ => rfl) ⟨mem_univ _, f.surface_subset' (f.proj_mem_carrier hv)⟩).trans hn⟩

/-- A diffeomorphism of regions may be followed by a diffeomorphism of the outer ball that fixes
the outer sphere and brings the inner ball of the second cobordism to that of a third. -/
theorem IsRegionDiffeomorph.carry {framed'' : Bool} {g : BallCobordism X Y framed''}
    (h : IsRegionDiffeomorph f f' D) (T : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space)
    (ho : ∀ y ∈ (𝓡∂ 4).boundary Y.space, T y = y)
    (hb : ∀ x ∈ (𝓡∂ 4).boundary X.space, T (f'.embedding x) = g.embedding x)
    (hi : T '' (f'.embedding '' (𝓡∂ 4).interior X.space) =
      g.embedding '' (𝓡∂ 4).interior X.space) :
    IsRegionDiffeomorph f (LinkedBalls.carry f' g T ho hb hi) (T ∘ D) := by
  have hd : ∀ y ∈ region f, mfderivWithin (𝓡∂ 4) (𝓡∂ 4) (T ∘ D) (region f) y =
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) T (D y)).comp (mfderivWithin (𝓡∂ 4) (𝓡∂ 4) D (region f) y) :=
    fun y hy => mfderiv_comp_mfderivWithin y ((T.contMDiff _).mdifferentiableAt (by simp))
      ((h.contMDiffOn y hy).mdifferentiableWithinAt (by simp)) (uniqueMDiffOn_region f y hy)
  refine ⟨T.contMDiff.comp_contMDiffOn h.contMDiffOn, fun x hx y hy e => h.injOn hx hy
    (T.injective e), fun y hy => ?_, ?_, fun y hy => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [hd y hy]
    exact (T.mfderivToContinuousLinearEquiv (by simp) _).bijective.comp (h.bijective y hy)
  · rw [image_comp, h.image_region, region, image_compl_eq (f := ⇑T) T.bijective, hi]
    rfl
  · rw [comp_apply, h.eq_outer y hy, ho y hy]
  · rw [comp_apply, h.eq_inner x hx, hb x hx]
    rfl
  · rw [image_comp, h.image_carrier]
    rfl
  · show _ = Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) T) (tangentMap (𝓡∂ 4) (𝓡∂ 4) T) ''
      f'.surface.frames
    rw [← h.image_frames, ← image_comp, Prod.map_comp_map]
    have hp : ∀ p : TangentBundle (𝓡∂ 4) Y.space, p.proj ∈ region f →
        tangentMapWithin (𝓡∂ 4) (𝓡∂ 4) (T ∘ D) (region f) p =
          tangentMap (𝓡∂ 4) (𝓡∂ 4) T (tangentMapWithin (𝓡∂ 4) (𝓡∂ 4) D (region f) p) :=
      fun p hp => Bundle.TotalSpace.ext rfl (heq_of_eq (DFunLike.congr_fun (hd _ hp) p.2))
    refine image_congr fun p hpf => ?_
    obtain ⟨h1, h2⟩ := FloerLinks.LinkedBall.UnitCoordinates.proj_eq_of_mem_frames hpf
    exact Prod.ext (hp _ (f.surface_subset' h1)) (hp _ (h2 ▸ f.surface_subset' h1))

/-- **One isotopy.**  Near the surface of the first cobordism a diffeomorphism of regions is the
last stage of an isotopy of the outer ball that fixes its sphere. -/
theorem IsRegionDiffeomorph.exists_isotopy (h : IsRegionDiffeomorph f f' D) :
    ∃ (ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space) (O : Set Y.space),
      IsIsotopyFixing ((𝓡∂ 4).boundary Y.space) ψ ∧
      (∀ x ∈ (𝓡∂ 4).boundary X.space, ψ 1 (f.embedding x) = f'.embedding x) ∧
      IsOpen O ∧ f.surface.carrier ⊆ O ∧ ∀ y ∈ O ∩ region f, D y = ψ 1 y := by
  -- the second inner ball is brought to the first, and back in the end
  obtain ⟨W, ψ, -, hbW, hψ, hf⟩ := KhovanovStudies.Ball.exists_isotopy_carrying
    f'.contMDiff_embedding' f.contMDiff_embedding' f'.injective_embedding' f.injective_embedding'
    f'.preserves_embedding' f.preserves_embedding' f'.range_subset_interior'
    f.range_subset_interior'
  obtain ⟨χ, hχ, hχψ⟩ := exists_isotopy_symm hψ
  obtain ⟨θ, φ, η, V, V', U, O, ⟨-, hbV, hθ, -⟩, ⟨-, hbV', hφ, hφf⟩, ⟨-, hfU, hη⟩, hO, hfO, hD⟩ :=
    (h.carry (g := f) (ψ 1) (fun y hy => hψ.2.2 1 y (hbW hy)) (fun x _ => hf x)
      ((image_image _ _ _).trans (image_congr fun x _ => hf x))).exists_isotopies rfl
  refine ⟨fun t => (((θ t).trans (φ t)).trans (η t)).trans (χ t), O, ⟨?_, fun y => ?_,
    fun t y hy => ?_⟩, fun x hx => ?_, hO, hfO, fun y hy => ?_⟩
  · exact hχ.1.comp (contMDiff_fst.prodMk (hη.1.comp (contMDiff_fst.prodMk
      (hφ.1.comp (contMDiff_fst.prodMk hθ.1)))))
  · show χ 0 (η 0 (φ 0 (θ 0 y))) = y
    rw [hθ.2.1, hφ.2.1, hη.2.1, hχ.2.1]
  · show χ t (η t (φ t (θ t y))) = y
    rw [hθ.2.2 t y (Or.inl (hbV hy)), hφ.2.2 t y (hbV' hy), hη.2.2 t y (Or.inr hy),
      hχ.2.2 t y (hbW hy)]
  · show χ 1 (η 1 (φ 1 (θ 1 (f.embedding x)))) = f'.embedding x
    rw [hθ.2.2 1 _ (Or.inr (mem_image_of_mem _ hx)), hφf,
      hη.2.2 1 _ (Or.inl (hfU (mem_range_self x))), ← hf, hχψ]
  · show D y = χ 1 (η 1 (φ 1 (θ 1 y)))
    rw [← hD y hy, comp_apply, hχψ]

end FurtherNotions.LinkedBalls

end
