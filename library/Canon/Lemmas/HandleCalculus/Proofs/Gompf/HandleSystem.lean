/-
The handles of the surface over a triangle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.CellRegular
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.FibreTube
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.HandleTubes
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SurfaceEnd
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SurfaceHandles
import Canon.Lemmas.Topology.SimplexBall

/-!
# The handles of the surface over a triangle

Let a map to a triangulated four-manifold be standard over the edges of a triangle and regular over
the triangle, and let the part of its source over the triangle be connected.  Then this part is a
surface with one boundary circle, with as many disjoint handles as its genus, and has an Arf
invariant.

## Main results

* `HandleCalculus.Gompf.exists_hasArf_of_isConnected`: the handles.
-/

open Set Function Topology Metric AbstractSimplicialComplex
open HandleCalculus.Wall (ClosedFour squash squash_eq_zero_iff injective_squash
  isLocalDiffeomorph_squash preserves_squash)
open EulerVect (coords carrier mem_carrier_iff_pos mem_simplex_iff_carrier_subset
  carrier_subset_iff)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- A simplex of a triangulation as a ball, whose proper faces form the sphere. -/
theorem exists_ballCoordinate {X : Type*} [TopologicalSpace X] [T2Space X] {T : TriangulationB X}
    {k : ℕ} (s : T.Simplex k) : ∃ θ : ↥(T.simplex s.1) → EuclideanSpace ℝ (Fin k),
      Continuous θ ∧ Injective θ ∧ range θ = closedBall 0 1 ∧
        ∀ q : ↥(T.simplex s.1), ‖θ q‖ = 1 ↔ carrier T (q : X) ⊂ s.1 := by
  obtain ⟨φ, hφ, hφi, hφr, hφb⟩ := SimplexBall.exists_map_closedBall k
  have hr : range s.toSingular = T.simplex s.1 := by
    ext q
    rw [mem_simplex_iff_carrier_subset]
    constructor
    · rintro ⟨x, rfl⟩
      refine carrier_subset_iff.2 ?_
      rw [show coords T (s.toSingular x) = stdSimplex.map s.vertex x from
        EulerVect.coords_toHomeomorph _]
      exact map_mem_closedFace _ (Finset.orderEmbOfFin_mem _ _) _
    · intro h
      obtain ⟨x, hx⟩ := s.mem_range_toSingular (y := T.toHomeomorph.symm q) (carrier_subset_iff.1 h)
      exact ⟨x, hx.trans (T.toHomeomorph.apply_symm_apply _)⟩
  let e : stdSimplex ℝ (Fin (k + 1)) ≃ₜ ↥(T.simplex s.1) :=
    s.isEmbedding_toSingular.toHomeomorph.trans (.setCongr hr)
  refine ⟨φ ∘ e.symm, hφ.comp e.symm.continuous, hφi.comp e.symm.injective, ?_, fun q => ?_⟩
  · rw [e.symm.surjective.range_comp, hφr]
  obtain ⟨x, rfl⟩ := e.surjective q
  have hx : ∀ j, coords T (s.toSingular x) (s.vertex j) = x j := fun j => by
    rw [show coords T (s.toSingular x) = stdSimplex.map s.vertex x from
      EulerVect.coords_toHomeomorph _, s.map_vertex_apply]
  rw [comp_apply, e.symm_apply_apply, hφb]
  constructor
  · rintro ⟨j, hj⟩
    refine (mem_simplex_iff_carrier_subset.1 (e x).2).ssubset_of_ne fun h => ?_
    have h1 : s.vertex j ∈ carrier T (s.toSingular x) :=
      h.symm ▸ Finset.orderEmbOfFin_mem _ _ _
    rw [mem_carrier_iff_pos, hx] at h1
    exact h1.ne' hj
  · intro hq
    obtain ⟨i, hi, hix⟩ := Finset.exists_of_ssubset hq
    obtain ⟨j, rfl⟩ := exists_vertex_eq hi
    rw [mem_carrier_iff_pos, not_lt] at hix
    exact ⟨j, le_antisymm ((hx j).symm.trans_le hix) (x.2.1 j)⟩

/-- An open part of a closed ball which misses the sphere is open in the space. -/
theorem isOpenEmbedding_of_norm_lt {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] {θ : X → E} (hθ : IsEmbedding θ) (hr : range θ = closedBall 0 1)
    {k : Y → X} (hk : IsOpenEmbedding k) (h : ∀ y, ‖θ (k y)‖ < 1) : IsOpenEmbedding (θ ∘ k) := by
  refine ⟨hθ.comp hk.isEmbedding, ?_⟩
  obtain ⟨O, hO, he⟩ := hθ.isInducing.isOpen_iff.1 hk.isOpen_range
  convert hO.inter (isOpen_ball : IsOpen (ball (0 : E) 1))
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨he.superset (mem_range_self y), mem_ball_zero_iff.2 (h y)⟩
  · rintro ⟨hx, hx1⟩
    obtain ⟨q, rfl⟩ := hr.superset (ball_subset_closedBall hx1)
    obtain ⟨y, rfl⟩ := he.subset hx
    exact mem_range_self y

variable {M N : ClosedFour}

/-- A tube made thinner. -/
theorem IsCellTube.thin_normal {k l : ℕ} {φ : CellModel k l → N.carrier} (hφ : IsCellTube N φ)
    {ε : ℝ} (hε : 0 < ε) : IsCellTube N (φ ∘ Prod.map id (squash ε)) := by
  have h : IsLocalDiffeomorph ((𝓡 k).prod (𝓡 l)) ((𝓡 k).prod (𝓡 l)) ∞
      (Prod.map id (squash ε) : CellModel k l → CellModel k l) := fun p =>
    ((Diffeomorph.refl (𝓡 k) _ ∞).isLocalDiffeomorph _).prodMap (isLocalDiffeomorph_squash hε _)
  refine ⟨fun p => (h p).comp _ _ (hφ.isLocalDiffeomorph _),
    hφ.injective.comp (injective_id.prodMap (injective_squash hε)), fun p => ?_⟩
  exact (hφ.preserves _).comp
    ((Manifold.Orientation.Preserves.id _).prodMap (preserves_squash hε) mdifferentiable_id
      ((isLocalDiffeomorph_squash hε).mdifferentiable (by simp)) p)
    ((hφ.isLocalDiffeomorph _).mdifferentiableAt (by simp)) ((h p).mdifferentiableAt (by simp))

/-- A map which is standard or regular over a disc is regular over the tubes about it. -/
theorem IsCellTube.isRegularFibre {f : C(M.carrier, N.carrier)} {D : Set N.carrier}
    {φ : CellModel 2 2 → N.carrier} (hφ : IsCellTube N φ) (hφD : ∀ p, φ p ∈ D ↔ p.2 = 0)
    (hr : ∀ y, f y ∈ D → IsStandardAt f (f y) ∨ IsRegularOver f D y) : IsRegularFibre f φ :=
  fun y hy => by
  have hyD : f y ∈ D := by
    obtain ⟨p, hp, hpy⟩ := hy
    exact hpy ▸ (hφD p).2 hp
  have hyr : f y ∈ range φ := image_subset_range _ _ hy
  rcases hr y hyD with h | h
  · have h1 : IsStandardOver f {f y} := fun q hq => hq ▸ h
    exact ⟨h1.eventually_contMDiffAt rfl, hφ.surjective_mfderiv (h1.isLocalDiffeomorphAt rfl) hyr⟩
  · exact ⟨h.choose_spec.2.2.2.1, h.surjective_mfderiv hyD hφ hφD hyr⟩

/-- **The handles of the surface over a triangle.** -/
theorem exists_hasArf_of_isConnected {T : TriangulationB N.carrier} (hT : T.IsOfClass (𝓡∂ 4) ∞)
    {f : C(M.carrier, N.carrier)} {s : T.Simplex 2}
    (hb : ∀ q, carrier T q ⊂ s.1 → IsStandardAt f q)
    (hr : ∀ y, f y ∈ T.simplex s.1 → IsStandardAt f (f y) ∨ IsRegularOver f (T.simplex s.1) y)
    (hc : IsConnected (f ⁻¹' T.simplex s.1)) : ∃ a, HasArf f (T.simplex s.1) a := by
  have hD : IsClosed (T.simplex s.1) := isClosed_simplex s.1
  have : CompactSpace ↥(T.simplex s.1) := isCompact_iff_compactSpace.1 hD.isCompact
  obtain ⟨θ, hθ, hθi, hθr, hθb⟩ := exists_ballCoordinate s
  have hθ1 : ∀ q, ‖θ q‖ ≤ 1 := fun q => mem_closedBall_zero_iff.1 (hθr.subset (mem_range_self q))
  -- a tube about the triangle, near whose end the map is standard
  obtain ⟨φ, hφ, hφs, hφD, hφU, hφV⟩ := exists_isCellTube_simplex hT s (l := 2) rfl
    (isOpen_setOf_isStandardAt f.continuous) hb
  have hreg := hφ.isRegularFibre hφD hr
  obtain ⟨F, _, _, _, o, τ, hτ, hτi, hτo, hτr, ε, hε, hτf⟩ := hreg.exists_fibreTube hφ 2
  have hφo : IsOpenEmbedding φ :=
    hφ.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective hφ.injective
  have hτo' : IsOpenEmbedding τ := hτ.isLocalHomeomorph.isOpenEmbedding_of_injective hτi
  -- the triangle as a disc
  let k : EuclideanSpace ℝ (Fin 2) → ↥(T.simplex s.1) := fun x => ⟨φ (x, 0), (hφD (x, 0)).2 rfl⟩
  have hk : IsOpenEmbedding k := by
    refine ⟨(hφo.isEmbedding.comp (isEmbedding_prodMkLeft 0)).codRestrict _ _, ?_⟩
    convert hφo.isOpen_range.preimage (continuous_subtype_val (p := (· ∈ T.simplex s.1)))
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨p, hp⟩
      have h0 : (p.1, 0) = p := Prod.ext rfl ((hφD p).1 (hp ▸ q.2)).symm
      exact ⟨p.1, Subtype.ext ((congrArg φ h0).trans hp)⟩
  have hk1 : ∀ x, ‖θ (k x)‖ < 1 := fun x => lt_of_le_of_ne (hθ1 _) fun h =>
    ((hθb _).1 h).not_subset (hφs _)
  have hd : IsOpenEmbedding (θ ∘ k) :=
    isOpenEmbedding_of_norm_lt (hθ.isClosedEmbedding hθi).isEmbedding hθr hk hk1
  have hkm : ∀ (A : Set (EuclideanSpace ℝ (Fin 2))) (q : ↥(T.simplex s.1)),
      θ q ∈ θ ∘ k '' A ↔ (q : N.carrier) ∈ φ '' {p | p.1 ∈ A ∧ p.2 = 0} := fun A q => by
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨(x, 0), ⟨hx, rfl⟩, congrArg Subtype.val (hθi h)⟩
    · rintro ⟨⟨x, v⟩, ⟨hx, rfl : v = 0⟩, h⟩
      exact ⟨x, hx, congrArg θ (Subtype.ext h)⟩
  let ν : ↥(f ⁻¹' T.simplex s.1) → EuclideanSpace ℝ (Fin 2) := fun y => θ ⟨f y, y.2⟩
  have hν : Continuous ν :=
    hθ.comp ((f.continuous.comp continuous_subtype_val).subtype_mk _)
  have : CompactSpace ↥(f ⁻¹' T.simplex s.1) :=
    isCompact_iff_compactSpace.1 (hD.preimage f.continuous).isCompact
  have : ConnectedSpace ↥(f ⁻¹' T.simplex s.1) := isConnected_iff_connectedSpace.1 hc
  have hst : ∀ q : ↥(T.simplex s.1), θ q ∉ θ ∘ k '' ball 0 1 → IsStandardAt f q := fun q hq =>
    (hφU q.2).resolve_right fun ⟨p, hp, he⟩ =>
      hq ((hkm _ q).2 ⟨p, ⟨mem_ball_zero_iff.2 hp.1, hp.2⟩, he⟩)
  have hex : ∀ x, ‖x‖ ≤ 1 → x ∉ θ ∘ k '' ball 0 1 → ∃ z, ν z = x := fun x hx hxd => by
    obtain ⟨q, rfl⟩ := hθr.superset (mem_closedBall_zero_iff.2 hx)
    obtain ⟨p, hp, -⟩ := hst q hxd
    have hpq : f p = q := hp.superset (mem_singleton p)
    exact ⟨⟨p, show f p ∈ _ from hpq ▸ q.2⟩, congrArg θ (Subtype.ext hpq)⟩
  have hi : InjOn ν {z | ν z ∉ θ ∘ k '' ball 0 1} := fun y hy y' hy' h => by
    obtain ⟨p, hp, -⟩ := hst _ hy
    have h1 : f y = f y' := congrArg Subtype.val (hθi h)
    exact Subtype.ext ((hp.subset (mem_singleton (f y))).trans
      (hp.subset (show f y' = f y from h1.symm)).symm)
  have hsub : θ ∘ k '' ball 0 1 ⊆ θ ∘ k '' ball 0 (3 / 2) :=
    image_mono (ball_subset_ball (by norm_num))
  have himg : ∀ A : Set (EuclideanSpace ℝ (Fin 2)), Subtype.val '' (ν ⁻¹' (θ ∘ k '' A)) =
      f ⁻¹' (φ '' {p | p.1 ∈ A ∧ p.2 = 0}) := fun A => by
    ext y
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hkm A _).1 hy
    · intro hy
      obtain ⟨p, hp, he⟩ := id hy
      exact ⟨⟨y, mem_preimage.2 (he ▸ (hφD p).2 hp.2)⟩, (hkm A _).2 hy, rfl⟩
  -- the type of the surface
  have hcon : IsConnected (f ⁻¹' (φ '' {p | p.2 = 0})) := by
    have h := (isConnected_preimage_disc hν hd one_pos (fun x hx => hex _ (hk1 x).le fun h => by
      rw [hd.injective.mem_set_image, mem_ball_zero_iff] at h
      exact h.not_ge hx) hi).image _ continuous_subtype_val.continuousOn
    rw [← image_univ, himg] at h
    simpa using h
  obtain ⟨g, hg⟩ := hreg.exists_isOfType hφ (fun q hq => hφV hq) hcon
  have hball : ∀ r : ℝ, Subtype.val '' (ν ⁻¹' (θ ∘ k '' closedBall 0 r)) =
      f ⁻¹' (φ '' {p | ‖p.1‖ ≤ r ∧ p.2 = 0}) := fun r => by
    rw [himg]
    simp only [mem_closedBall_zero_iff]
  have hX : Surface.IsOfType ↥(f ⁻¹' T.simplex s.1) g 1 0 :=
    isOfType_of_disc hν (fun y => hθ1 _) hd hk1 (by norm_num)
      (fun x hx hxd => hex x hx fun h => hxd (hsub h)) (hi.mono fun z hz h => hz (hsub h))
      (fun y hy => by
        have hjD : ∀ z, τ (z, 0) ∈ f ⁻¹' T.simplex s.1 := fun z => by
          obtain ⟨p, hp, he⟩ := hτr.subset (mem_range_self z)
          exact mem_preimage.2 (he ▸ (hφD p).2 hp.2)
        have hjr : range (fun z => (⟨τ (z, 0), hjD z⟩ : ↥(f ⁻¹' T.simplex s.1))) =
            ν ⁻¹' (θ ∘ k '' ball 0 2) := Subtype.val_injective.image_injective (by
          rw [← range_comp, himg]
          simp only [mem_ball_zero_iff]
          exact hτr)
        obtain ⟨z, rfl⟩ := hjr.superset (image_mono (sphere_subset_ball (by norm_num)) hy)
        exact Surface.IsPlanarAt.map ⟨(hτo'.isEmbedding.comp (isEmbedding_prodMkLeft 0)).codRestrict
          _ hjD, hjr ▸ (hd.isOpenMap _ isOpen_ball).preimage hν⟩
            ⟨chartAt (EuclideanSpace ℝ (Fin 2)) z, by simp⟩)
      ((hg (3 / 2) (by norm_num)).1.of_homeomorph
        ((IsEmbedding.subtypeVal.homeomorphImage _).trans (.setCongr (hball _))).symm)
  have hF : Surface.IsOfType F g 0 1 := (hg 2 one_lt_two).2.of_homeomorph
    ((hτo'.isEmbedding.comp (isEmbedding_prodMkLeft 0)).toHomeomorph.trans (.setCongr hτr)).symm
  -- the handles of the surface
  obtain ⟨ε', h⟩ := exists_isHandleSystem o hF
  have hd : ∀ i, ∀ p ∈ wedge, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2))
      ((𝓡 2).prod (𝓡 2)) ∞ (Prod.map (ε' i) id) (p, (0 : EuclideanSpace ℝ (Fin 2))) :=
    fun i p hp => (h.isLocalDiffeomorphAt i p hp).prodMap
      ((Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph _)
  refine ⟨_, hr, g, fun i q => τ (ε' i q.1, q.2), hX, fun i => ⟨fun p hp => ?_, fun p hp => ?_,
    fun p hp q hq hpq => ?_, _, hφ.thin_normal hε, fun p => ?_, fun p hp => ?_⟩, fun i i' hii => ?_,
    rfl⟩
  · exact (hd i p hp).comp _ _ (hτ _)
  · exact (hτo _).comp (f := Prod.map (ε' i) id)
      (Manifold.Orientation.PreservesAt.prodMap (h.preservesAt i p hp)
        (Manifold.Orientation.preservesAt_id _ 0)
        ((h.isLocalDiffeomorphAt i p hp).mdifferentiableAt (by simp)) mdifferentiableAt_id)
      ((hτ _).mdifferentiableAt (by simp)) ((hd i p hp).mdifferentiableAt (by simp))
  · exact h.injOn i hp hq (congrArg Prod.fst (hτi hpq))
  · exact (hφD _).trans (squash_eq_zero_iff hε)
  · exact .of_forall fun q => by
      obtain ⟨x, hx⟩ := hτf (ε' i q.1) q.2
      exact ⟨x, hx⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    exact disjoint_left.1 (h.disjoint hii) ⟨p, hp, rfl⟩ ⟨q, hq, congrArg Prod.fst (hτi hqp)⟩

end HandleCalculus.Gompf
