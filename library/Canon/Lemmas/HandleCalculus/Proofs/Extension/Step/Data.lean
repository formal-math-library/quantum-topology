/-
One handle step for diffeomorphisms of the boundaries of four-manifolds.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Balls
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Engine
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Moves
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Chart

/-!
# One handle step

A handle step from a pair `j' : M' → W'` to a pair `j : M → W` consists of a collared
non-separating sphere `S` of `M`, two balls in `M'`, and an injection of `W'` into `W` which on the
boundary carries the complement of the two balls onto all of `M` but a band around `S`, together
with two symmetries of `S` which extend over `W`.

## Main definitions

* `HandleCalculus.IsSphereTransitive o`: non-separating spheres are carried to one another by
  diffeomorphisms which preserve the orientation `o`.
* `HandleCalculus.HandleStep j j'`: a handle step.

## Main results

* `HandleCalculus.HandleStep.exists_extends_of_support`: what is supported off the balls and
  extends over `W'` is carried to what extends over `W`.
* `HandleCalculus.HandleStep.exists_push`: a compact set off the sphere is pushed into the image.
* `HandleCalculus.HandleStep.exists_pullback`: a sphere in the image is pulled back.
-/

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Non-separating collared spheres are carried to one another by diffeomorphisms which preserve
the orientation. -/
def IsSphereTransitive {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] (o : Canon.ManifoldOrientation (𝓡 3) M) : Prop :=
  ∀ c c' : S2 × ℝ → M, IsSphereChart c → IsSphereChart c' → IsPreconnected (core c)ᶜ →
    IsPreconnected (core c')ᶜ →
    ∃ g : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Canon.IsOrientationPreserving o o g ∧ g '' core c = core c'

/-- The complement of the two closed balls of radius one half. -/
def stepDomain {M' : Type*} (e : Fin 2 → E3 → M') : Set M' :=
  (e 0 '' closedBall 0 (1 / 2) ∪ e 1 '' closedBall 0 (1 / 2))ᶜ

section Charts

variable {F : Type*} [TopologicalSpace F] [ChartedSpace E3 F] {c : S2 × ℝ → F}

/-- A collared sphere in an open set has a collar inside the set with the same sides. -/
theorem IsSphereChart.exists_squeeze_into (hc : IsSphereChart c) {O : Set F} (hO : IsOpen O)
    (hcO : core c ⊆ O) :
    ∃ c' : S2 × ℝ → F, IsSphereChart c' ∧ core c' = core c ∧ range c' ⊆ O ∩ range c ∧
      ∀ v t, ∃ s, c' (v, t) = c (v, s) ∧ (0 < t → 0 < s) ∧ (t < 0 → s < 0) := by
  obtain ⟨u, w, -, hw, hu1, hw0, huw⟩ := generalized_tube_lemma (isCompact_univ (X := S2))
    (isCompact_singleton (x := (0 : ℝ))) (hO.preimage hc.isOpenEmbedding.continuous) (by
      rintro ⟨v, t⟩ ⟨-, rfl : t = 0⟩
      exact hcO (mem_core c v))
  obtain ⟨δ, hδ, hδw⟩ := nhds_basis_ball.mem_iff.1 (hw.mem_nhds (hw0 rfl))
  obtain ⟨c', hc', h0, hr, hs⟩ := hc.exists_squeeze 0 hδ
  refine ⟨c', hc', congrArg range (funext h0), fun x hx => ?_, hs⟩
  obtain ⟨⟨v, t⟩, ⟨-, ht⟩, rfl⟩ := hr hx
  refine ⟨huw ⟨hu1 (mem_univ v), hδw ?_⟩, mem_range_self _⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

omit [ChartedSpace E3 F] in
/-- Round balls of a manifold off a compact set have a little room. -/
theorem exists_radius {e : E3 → F} (he : Continuous e) {L : Set F} (hL : IsClosed L)
    (hd : Disjoint (e '' closedBall 0 (1 / 2)) L) :
    ∃ R : ℝ, 1 / 2 < R ∧ R ≤ 1 ∧ Disjoint (e '' closedBall 0 R) L := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : E3) (1 / 2)).exists_cthickening_subset_open
    (hL.isOpen_compl.preimage he) fun u hu => disjoint_left.1 hd (mem_image_of_mem e hu)
  rw [cthickening_closedBall hδ.le (by norm_num)] at hsub
  refine ⟨min 1 (δ + 1 / 2), lt_min (by norm_num) (by linarith), min_le_left _ _,
    disjoint_left.2 ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hsub (closedBall_subset_closedBall (min_le_right _ _) hu)

/-- A parametrised ball has a copy of space inside, which holds a given smaller ball in one
compact part. -/
theorem exists_shrunk_ball {e : E3 → F} (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e)
    (hei : Injective e) {r R : ℝ} (hR : 0 < R) (hr : r < R) :
    ∃ (e' : E3 → F) (R₀ : ℝ), IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e' ∧ Injective e' ∧
      range e' ⊆ e '' closedBall 0 R ∧ e '' closedBall 0 r ⊆ e' '' closedBall 0 R₀ ∧
      e' 0 = e 0 := by
  set b := OpenPartialHomeomorph.univBall (0 : E3) R
  have hbs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hbt : b.target = ball 0 R := OpenPartialHomeomorph.univBall_target _ hR
  have hsub : closedBall (0 : E3) r ⊆ b.target := hbt ▸ closedBall_subset_ball hr
  obtain ⟨R₀, hR₀⟩ := ((isCompact_closedBall (0 : E3) r).image_of_continuousOn
    (b.continuousOn_symm.mono hsub)).isBounded.subset_closedBall 0
  refine ⟨e ∘ b, R₀, fun u => IsLocalDiffeomorphAt.comp _ _
    (Canon.isLocalDiffeomorphAt_univBall hR u) (he _),
    hei.comp fun x y h => b.injOn (hbs ▸ mem_univ x) (hbs ▸ mem_univ y) h, ?_, ?_,
    congrArg e (OpenPartialHomeomorph.univBall_apply_zero _ _)⟩
  · rintro _ ⟨u, rfl⟩
    exact mem_image_of_mem e (ball_subset_closedBall (hbt ▸ b.map_source (hbs ▸ mem_univ u)))
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨b.symm u, hR₀ (mem_image_of_mem _ hu), congrArg e (b.right_inv (hsub hu))⟩

end Charts

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W]
  {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
  [IsManifold (𝓡∂ 4) ∞ W']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E3 M'] [IsManifold (𝓡 3) ∞ M']

/-- A handle step from `j'` to `j`. -/
structure HandleStep (j : M → W) (j' : M' → W') where
  /-- The collar of the sphere. -/
  c : S2 × ℝ → M
  /-- The two balls. -/
  e : Fin 2 → E3 → M'
  /-- The injection of the four-manifolds. -/
  κ : W' → W
  /-- The injection on the boundaries, off the balls. -/
  a : M' → M
  /-- The symmetry which exchanges the sides of the sphere. -/
  τ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M
  /-- The symmetry which reflects the sphere. -/
  ρ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M
  /-- The collar is a collared sphere. -/
  isSphereChart : IsSphereChart c
  /-- The sphere does not separate. -/
  isPreconnected_compl : IsPreconnected (core c)ᶜ
  /-- The balls are smooth. -/
  isLocalDiffeomorph_ball : ∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e i)
  /-- Each ball is embedded. -/
  injective_ball : ∀ i, Injective (e i)
  /-- The balls are disjoint. -/
  disjoint_ball : Disjoint (range (e 0)) (range (e 1))
  /-- The injection of the four-manifolds is injective. -/
  injective_κ : Injective κ
  /-- It is smooth away from the balls. -/
  isLocalDiffeomorphAt_κ : ∀ p, (∀ y, y ∉ stepDomain e → j' y ≠ p) →
    IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ κ p
  /-- The injection on the boundaries is smooth off the balls. -/
  isLocalDiffeomorphAt_a : ∀ y ∈ stepDomain e, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ a y
  /-- It is injective off the balls. -/
  injOn_a : InjOn a (stepDomain e)
  /-- The two injections agree on the boundary. -/
  comm : ∀ y ∈ stepDomain e, j (a y) = κ (j' y)
  /-- The image holds all but a band of the sphere. -/
  compl_band_subset : (c '' univ ×ˢ Ioo (-1) 1)ᶜ ⊆ a '' stepDomain e
  /-- The image misses the sphere. -/
  disjoint_core : Disjoint (a '' stepDomain e) (core c)
  /-- The first symmetry extends. -/
  extends_τ : Extends j τ
  /-- The second symmetry extends. -/
  extends_ρ : Extends j ρ
  /-- The first symmetry exchanges the sides. -/
  τ_apply : ∀ v t, τ (c (v, t)) = c (v, -t)
  /-- The second symmetry reflects the sphere and keeps the sides. -/
  ρ_apply : ∀ v t, ρ (c (v, t)) = c (flipSphere v, t)

namespace HandleStep

variable {j : M → W} {j' : M' → W'} (D : HandleStep j j')

omit [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡∂ 4) ∞ W']
  [IsManifold (𝓡 3) ∞ M'] in
/-- A ball is an open embedding. -/
theorem isOpenEmbedding_ball (i : Fin 2) : IsOpenEmbedding (D.e i) :=
  .of_continuous_injective_isOpenMap (D.isLocalDiffeomorph_ball i).contMDiff.continuous
    (D.injective_ball i) (D.isLocalDiffeomorph_ball i).isLocalHomeomorph.isOpenMap

omit [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡∂ 4) ∞ W']
  [IsManifold (𝓡 3) ∞ M'] in
/-- A point of the domain is in neither ball of radius one half. -/
theorem notMem_ball_of_mem {y : M'} (hy : y ∈ stepDomain D.e) (i : Fin 2) :
    y ∉ D.e i '' closedBall 0 (1 / 2) := fun h => hy (by
  fin_cases i
  exacts [.inl h, .inr h])

omit [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡∂ 4) ∞ W']
  [IsManifold (𝓡 3) ∞ M'] in
/-- The domain is open. -/
theorem isOpen_stepDomain [T2Space M'] : IsOpen (stepDomain D.e) :=
  (((isCompact_closedBall _ _).image (D.isOpenEmbedding_ball 0).continuous).union
    ((isCompact_closedBall _ _).image (D.isOpenEmbedding_ball 1).continuous)).isClosed.isOpen_compl

omit [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡∂ 4) ∞ W']
  [IsManifold (𝓡 3) ∞ M'] in
/-- The image of the domain is open. -/
theorem isOpen_image [T2Space M'] : IsOpen (D.a '' stepDomain D.e) :=
  isOpen_image_of_isLocalDiffeomorphAt D.isOpen_stepDomain D.isLocalDiffeomorphAt_a

omit [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡∂ 4) ∞ W']
  [IsManifold (𝓡 3) ∞ M'] in
/-- A point off the wide band is in the image. -/
theorem mem_image_of_notMem_band {x : M} (hx : x ∉ D.c '' univ ×ˢ Icc (-3) 3) :
    x ∈ D.a '' stepDomain D.e :=
  D.compl_band_subset fun ⟨p, hp, h⟩ => hx ⟨p, ⟨mem_univ _,
    ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩, h⟩

omit [IsManifold (𝓡∂ 4) ∞ W'] [IsManifold (𝓡 3) ∞ M'] in
/-- A compact set off the sphere is pushed into the image, keeping the sphere, by a
diffeomorphism which extends. -/
theorem exists_push [T2Space W] [CompactSpace W] [T2Space M] [CompactSpace M]
    (hj : IsBoundaryMap j) {L : Set M} (hL : IsClosed L) (hd : Disjoint L (core D.c)) :
    ∃ h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Extends j h ∧ h '' core D.c = core D.c ∧
      h '' L ⊆ D.a '' stepDomain D.e := by
  obtain ⟨g, hg, hg0, hgd⟩ := D.isSphereChart.exists_isIsotopicToIdIn_stretch hL hd
  obtain ⟨Φ, rfl⟩ := hg.exists_diffeomorph
  refine ⟨Φ, hj.extends_of_isotopic hg, ?_, fun x hx =>
    D.mem_image_of_notMem_band (disjoint_left.1 hgd hx)⟩
  rw [core, ← range_comp]
  exact congrArg range (funext hg0)

/-- What is supported off the balls and extends over `W'` is carried to what extends over `W`. -/
theorem exists_extends_of_support [T2Space W] [T2Space W'] [CompactSpace W'] [T2Space M]
    [CompactSpace M'] (hj : IsBoundaryMap j) (hj' : IsBoundaryMap j') {K : Set M'}
    (hK : IsCompact K) (hKU : K ⊆ stepDomain D.e) {f : M' ≃ₘ⟮𝓡 3, 𝓡 3⟯ M'}
    (hfK : ∀ y, y ∉ K → f y = y) (hf : Extends j' f) :
    ∃ φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Extends j φ ∧ (∀ y ∈ stepDomain D.e, φ (D.a y) = D.a (f y)) ∧
      ∀ x, x ∉ D.a '' stepDomain D.e → φ x = x := by
  have : T2Space M' := hj'.t2Space
  obtain ⟨φ, hφa, hφK⟩ := exists_transplant D.isOpen_stepDomain D.injOn_a
    D.isLocalDiffeomorphAt_a hK hKU f hfK
  refine ⟨φ, extends_of_transplant hj hj' D.injective_κ hK (fun p hp =>
    D.isLocalDiffeomorphAt_κ p fun y hy => hp y fun h => hy (hKU h)) hfK hf (fun x y hxy => ?_)
    (fun x hx => hφK x ?_), hφa, fun x hx => hφK x fun h => hx (image_mono hKU h)⟩
  · by_cases hy : y ∈ stepDomain D.e
    · have hx : x = D.a y := hj.injective (hxy.trans (D.comm y hy).symm)
      have hfy : f y ∈ stepDomain D.e := by
        by_contra h
        exact h ((f.injective (hfK _ fun h' => h (hKU h'))).symm ▸ hy)
      rw [hx, hφa y hy, D.comm _ hfy]
    · rw [hfK y fun h => hy (hKU h), hφK x ?_, hxy]
      rintro ⟨z, hz, rfl⟩
      exact hy (hj'.injective (D.injective_κ ((D.comm z (hKU hz)).symm.trans hxy)) ▸ hKU hz)
  · rintro ⟨z, hz, rfl⟩
    exact hx ⟨j' z, mem_image_of_mem j' hz, (D.comm z (hKU hz)).symm⟩

omit [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡∂ 4) ∞ W']
  [IsManifold (𝓡 3) ∞ M'] in
/-- A collared sphere in the image is pulled back. -/
theorem exists_pullback [T2Space M'] [Nonempty M'] {cX : S2 × ℝ → M} (hX : IsSphereChart cX)
    (hr : range cX ⊆ D.a '' stepDomain D.e) :
    ∃ c' : S2 × ℝ → M', IsSphereChart c' ∧ range c' ⊆ stepDomain D.e ∧
      ∀ p, D.a (c' p) = cX p := by
  refine ⟨invFunOn D.a (stepDomain D.e) ∘ cX,
    hX.comp (invFunOn_injOn_image _ _) hr fun y hy => ?_, ?_, fun p => invFunOn_eq (hr ⟨p, rfl⟩)⟩
  · obtain ⟨x, hx, rfl⟩ := hy
    exact isLocalDiffeomorphAt_invFunOn D.isOpen_stepDomain D.injOn_a hx
      (D.isLocalDiffeomorphAt_a x hx)
  · rintro _ ⟨p, rfl⟩
    exact invFunOn_mem (hr ⟨p, rfl⟩)

omit [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡∂ 4) ∞ W'] [IsManifold (𝓡 3) ∞ M'] in
/-- The symmetry which exchanges the sides reverses orientations. -/
theorem isOrientationReversing_τ [PreconnectedSpace M] (o : Canon.ManifoldOrientation (𝓡 3) M) :
    Canon.IsOrientationReversing o o D.τ := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨v⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  set x := D.c (v, 0)
  have hb : ∀ y, Bijective (Canon.differential (𝓡 3) (𝓡 3) D.τ y) := fun y =>
    Canon.bijective_differential (D.τ.isLocalDiffeomorph y) (by simp)
  have hcm : ∀ y, ContMDiffAt (𝓡 3) (𝓡 3) 1 D.τ y := fun y =>
    D.τ.contMDiff.contMDiffAt.of_le (by simp)
  intro y
  refine Canon.PreservesOrientationAt.of_isPreconnected isPreconnected_univ (fun y _ => hcm y)
    (fun y _ => hb y) (mem_univ x) ?_ (mem_univ y)
  refine (Canon.preservesOrientationAt_or_neg (o := o) (o' := o) (hb x)).resolve_left fun h => ?_
  have hx : D.τ x = x := by
    show D.τ (D.c (v, 0)) = D.c (v, 0)
    rw [D.τ_apply, neg_zero]
  unfold Canon.PreservesOrientationAt at h
  rw [hx, Canon.preservesOrientation_self_iff_det_pos] at h
  -- the differential is conjugate to that of the change of the parameter
  let L := lineReparam (-1) 0 (by norm_num)
  have hτc : (D.τ ∘ D.c : S2 × ℝ → M) = D.c ∘ L := funext fun p => by
    simp [L, D.τ_apply p.1 p.2]
  have hcd := D.isSphereChart.isLocalDiffeomorph (v, 0)
  have hL0 : L (v, 0) = (v, 0) := by simp [L]
  have hLd : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) L (v, 0)
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prodMap
        (-ContinuousLinearMap.id ℝ ℝ)) := by
    have h1' : HasMFDerivAt (𝓡 2) (𝓡 2) (id : S2 → S2) v _ := hasMFDerivAt_id v
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -1 * t + 0) 0
        (-ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).neg.congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp)).hasMFDerivAt
    have h4 := HasMFDerivAt.prodMap (p := (v, (0 : ℝ))) h1' h1
    rw [h1'.mfderiv, h1.mfderiv] at h4
    exact h4
  have hDc := (hcd.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := (D.τ.contMDiff.mdifferentiable (by simp) x).hasMFDerivAt.comp (v, 0) hDc
  rw [hτc] at h2
  have h3 : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.c ∘ L) (v, 0) _ :=
    HasMFDerivAt.comp (v, 0) (hL0.symm ▸ hDc) hLd
  have hdiff := hasMFDerivAt_unique h2 h3
  let C : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗ[ℝ] E3 :=
    (hcd.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  have hconj : (Canon.differential (𝓡 3) (𝓡 3) D.τ x).toLinearMap =
      C.toLinearMap ∘ₗ (LinearMap.id.prodMap (-LinearMap.id)) ∘ₗ C.symm.toLinearMap := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨z, rfl⟩ := C.surjective w
    have hC : ∀ z, C z = mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) D.c (v, 0) z := fun z =>
      DFunLike.congr_fun (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hcd (by simp)) z
    have := DFunLike.congr_fun hdiff z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, C.symm_apply_apply]
    rw [hL0] at this
    rw [hC, hC]
    exact this
  rw [hconj, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul,
    ← neg_one_smul ℝ (LinearMap.id : ℝ →ₗ[ℝ] ℝ), LinearMap.det_smul,
    LinearMap.det_id] at h
  norm_num at h

end HandleStep

end HandleCalculus
