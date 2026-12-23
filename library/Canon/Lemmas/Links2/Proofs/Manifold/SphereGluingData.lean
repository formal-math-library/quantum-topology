import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.Links2.Proofs.Manifold.OrientedSmoothing
import Canon.Lemmas.Links2.Proofs.Manifold.SphereGluingExists
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SphereGluing

/-!
# Smooth and topological gluing along spheres

Closed oriented three-manifolds can be glued along the boundary spheres of pairs of topological
discs, with a continuous gluing map on the complement of the open discs, or along pairs of smooth
balls with collars, with a smooth gluing map outside their centres.  Smooth balls are topological
discs, and every family of topological discs corresponds to one of smooth balls.  Both ways of
gluing give the same manifolds, and their gluing maps differ by homeomorphisms.

## Main definitions

* `Published2.Links.SphereGluing.toData`: pairs of smooth balls as pairs of topological discs.

## Main results

* `Published2.Links.SphereGluing.isGlued_toData_iff`: smooth balls give the same manifolds in both
  senses.
* `Published2.Links.SphereGluing.isGluedBy_toData_iff`: the gluing maps of smooth balls in the
  topological sense.
* `Published2.Links.SphereGluing.exists_smooth`: topological discs correspond to smooth balls.
* `Published2.Links.SphereGluing.exists_isGluedBy_iff`: manifolds and gluing maps for topological
  discs in terms of smooth balls.
* `Published2.Links.SphereGluing.isGlued_pair_iff`,
  `Published2.Links.SphereGluing.exists_isGlued_pair_iff`: the same for connected sums.
-/

noncomputable section

open Set Metric Function Topology EuclideanGeometry BordismB
open scoped Manifold ContDiff

namespace Published2.Links.SphereGluing

open Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

section Smooth

variable {ι κ : Type} [Finite ι] [Finite κ] {M : ι → BordismB.ClosedOrientedManifold 3}
  (D : Published2.SphereGluing M κ)

/-- The manifold that contains a ball. -/
def piece (k : κ) (s : Bool) : ι := (exists_piece D k s).choose

/-- A ball as a map into its manifold. -/
def disc (k : κ) (s : Bool) : E → (M (piece D k s)).carrier :=
  (exists_piece D k s).choose_spec.choose

/-- A ball as a map into the disjoint union. -/
theorem ball_eq (k : κ) (s : Bool) : D.ball k s = Sigma.mk (piece D k s) ∘ disc D k s :=
  (exists_piece D k s).choose_spec.choose_spec.1

/-- The balls are smooth. -/
theorem isLocalDiffeomorph_disc (k : κ) (s : Bool) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (disc D k s) :=
  (exists_piece D k s).choose_spec.choose_spec.2.1

/-- The first ball of a pair preserves orientation and the second reverses it. -/
theorem preserves_disc (k : κ) (s : Bool) :
    (ballOrientation 3 s).Preserves (M (piece D k s)).orientation (disc D k s) :=
  (exists_piece D k s).choose_spec.choose_spec.2.2

/-- Each ball is embedded. -/
theorem injective_ball (k : κ) (s : Bool) : Injective (D.ball k s) := fun u v h =>
  congrArg (fun p => p.2.2) (D.injective_ball (a₁ := (k, s, u)) (a₂ := (k, s, v)) h)

/-- The smooth balls as topological discs. -/
def toData : SphereGluingData ι κ where
  part i := (M i).toOther
  piece := piece D
  disc := disc D
  isOpenEmbedding k s := (isLocalDiffeomorph_disc D k s).isLocalHomeomorph
    |>.isOpenEmbedding_of_injective fun u v h =>
      injective_ball D k s (by rw [ball_eq]; exact congrArg (Sigma.mk _) h)
  orientation_true k := isTopologicallyOrientationPreserving_of_mdifferentiable
    ((isLocalDiffeomorph_disc D k true).mdifferentiable (by simp)) <| by
      rw [← Manifold.Orientation.toOther_euclidean]
      exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2 (preserves_disc D k true)
  orientation_false k := isTopologicallyOrientationPreserving_of_mdifferentiable
    ((isLocalDiffeomorph_disc D k false).mdifferentiable (by simp)) <| by
      rw [← Manifold.Orientation.toOther_euclidean]
      exact (Manifold.Orientation.reverses_toOther_iff _ _ _).2 fun u =>
        Manifold.Orientation.preservesAt_neg_left_iff.1 (preserves_disc D k false u)
  disjoint := fun x y hxy => disjoint_left.2 <| by
    rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩ ⟨_, ⟨v, -, rfl⟩, h⟩
    have := @D.injective_ball (y.1, y.2, v) (x.1, x.2, u) (by
      show D.ball y.1 y.2 v = D.ball x.1 x.2 u
      rw [ball_eq, ball_eq]
      exact h)
    exact hxy (Prod.ext (congrArg (fun p => p.1) this).symm (congrArg (fun p => p.2.1) this).symm)

variable {D}

/-- The disc of a pair, as a map into the disjoint union, is the ball. -/
theorem discIn_toData (k : κ) (s : Bool) (u : E) : (toData D).discIn k s u = D.ball k s u := by
  rw [ball_eq]
  rfl

/-- The points outside the open balls. -/
theorem mem_exterior {x : Σ i, (M i).carrier} : x ∈ (toData D).exterior ↔
    ∀ k s, ∀ u : E, ‖u‖ < 1 → x ≠ D.ball k s u :=
  SphereGluingData.mem_exterior_iff.trans <| forall₂_congr fun k s => forall₂_congr fun u _ =>
    Iff.of_eq (congrArg (fun z => x ≠ z) (discIn_toData k s u))

/-- The centres lie in the open balls. -/
theorem ne_centre {x : Σ i, (M i).carrier} (hx : x ∈ (toData D).exterior) (k : κ) (s : Bool) :
    D.ball k s 0 ≠ x :=
  (mem_exterior.1 hx k s 0 (by simp)).symm

/-- The inversion inverts norms. -/
theorem norm_inversion (u : E) : ‖inversion 0 1 u‖ = ‖u‖⁻¹ := by
  simpa using dist_inversion_center (0 : E) u 1

/-- A map that glues the smooth data glues the topological data. -/
theorem isGluedBy_toData {P : BordismB.ClosedOrientedManifold 3}
    {j : (Σ i, (M i).carrier) → P.carrier} (h : D.IsGluedBy P j) :
    (toData D).IsGluedBy (fun _ : Unit => P.toOther) (fun _ => ()) fun i x => j ⟨i, x⟩ := by
  obtain ⟨h1, h2, h3⟩ := h
  have hmap : (toData D).gluingMap (fun _ : Unit => P.toOther) (fun _ => ())
      (fun i x => j ⟨i, x⟩) = fun p => ⟨(), j p⟩ := rfl
  refine ⟨?_, ?_, fun x hx y hy => ?_, fun i => ?_⟩
  · rintro ⟨i, x⟩ hx
    refine ContinuousAt.continuousWithinAt ?_
    rw [hmap]
    refine (continuous_sigmaMk (σ := fun _ : Unit => P.carrier)).continuousAt.comp ?_
    exact (IsOpenEmbedding.sigmaMk.continuousAt_iff (g := j)).1
      (h1 i x (ne_centre hx)).1.contMDiffAt.continuousAt
  · rintro ⟨⟨⟩, y⟩ -
    obtain ⟨p, hp, rfl⟩ := h2 y
    by_cases hx : p ∈ (toData D).exterior
    · exact ⟨p, hx, rfl⟩
    rw [mem_exterior] at hx
    push Not at hx
    obtain ⟨k, s, u, hu, rfl⟩ := hx
    have hu0 : u ≠ 0 := fun h => hp k s (by rw [h])
    have hq : D.ball k (!s) (inversion 0 1 u) ∈ (toData D).exterior := by
      refine mem_exterior.2 fun k' s' v hv e => ?_
      have := congrArg (fun p => p.2.2)
        (D.injective_ball (a₁ := (k, !s, inversion 0 1 u)) (a₂ := (k', s', v)) e)
      have hv' : ‖v‖ = ‖u‖⁻¹ := (congrArg norm this).symm.trans (norm_inversion u)
      rw [hv', inv_lt_one₀ (norm_pos_iff.2 hu0)] at hv
      exact hv.not_gt hu
    exact ⟨_, hq, congrArg (Sigma.mk (β := fun _ : Unit => P.carrier) ())
      ((h3 _ _ hp (ne_centre hq)).2 (.inr ⟨k, s, u, rfl, rfl⟩)).symm⟩
  · refine (sigma_mk_injective (β := fun _ : Unit => P.carrier) (i := ())).eq_iff.trans
      ((h3 x y (ne_centre hx) (ne_centre hy)).trans (or_congr_right ?_))
    constructor
    · rintro ⟨k, s, u, rfl, rfl⟩
      have hu : 1 ≤ ‖u‖ := not_lt.1 fun hu => mem_exterior.1 hx k s u hu rfl
      have hu' : 1 ≤ ‖u‖⁻¹ := norm_inversion u ▸ not_lt.1 fun hu =>
        mem_exterior.1 hy k (!s) _ hu rfl
      have h1 : u ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.2
        (le_antisymm ((one_le_inv₀ (one_pos.trans_le hu)).1 hu') hu)
      exact ⟨k, s, u, h1, (discIn_toData k s u).symm, by
        rw [inversion_of_mem_sphere h1]; exact (discIn_toData k (!s) u).symm⟩
    · rintro ⟨k, s, u, hu, rfl, rfl⟩
      exact ⟨k, s, u, discIn_toData k s u, by
        rw [inversion_of_mem_sphere hu]; exact discIn_toData k (!s) u⟩
  · have hx : ∀ x : (toData D).interior i, ∀ k s, D.ball k s 0 ≠ ⟨i, x.1⟩ := fun x =>
      ne_centre (SphereGluingData.mk_mem_exterior_of_mem_interior x.2)
    have hv : MDifferentiable (𝓡 3) (𝓡 3) (Subtype.val : (toData D).interior i → (M i).carrier) :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)
    refine isTopologicallyOrientationPreserving_of_mdifferentiable (fun x =>
      ((h1 i x.1 (hx x)).1.mdifferentiableAt (by simp)).comp x (hv x)) fun x => ?_
    exact PreservesOrientationAt.comp (o' := (M i).toOther.orientation) (g := fun y => j ⟨i, y⟩)
      ((Manifold.Orientation.preservesAt_iff_other _ _ _ _).1 (h1 i x.1 (hx x)).2)
      (ManifoldOrientation.isOrientationPreserving_restrict (M := (M i).carrier)
        (M i).toOther.orientation ((toData D).interior i) x)
      ((h1 i x.1 (hx x)).1.mdifferentiableAt (by simp)) (hv x)

omit [Finite ι] [Finite κ] in
/-- Two continuous maps of a compact space onto Hausdorff spaces with the same fibres differ by a
homeomorphism. -/
theorem exists_homeomorph_of_fibres {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z] {F : X → Y} {G : X → Z}
    (hF : Continuous F) (hG : Continuous G) (hFs : Surjective F) (hGs : Surjective G)
    (h : ∀ x y, F x = F y ↔ G x = G y) : ∃ e : Y ≃ₜ Z, ∀ x, e (F x) = G x := by
  have hq : IsQuotientMap F := hF.isClosedMap.isQuotientMap hF hFs
  have : CompactSpace Y := hFs.compactSpace hF
  have hf : FactorsThrough (⟨G, hG⟩ : C(X, Z)) (⟨F, hF⟩ : C(X, Y)) := fun a b => (h a b).1
  let l : C(Y, Z) := IsQuotientMap.lift (f := ⟨F, hF⟩) hq ⟨G, hG⟩ hf
  have hl : ∀ x, l (F x) = G x := fun x =>
    DFunLike.congr_fun (IsQuotientMap.lift_comp (f := ⟨F, hF⟩) hq ⟨G, hG⟩ hf) x
  have hb : Bijective l := by
    refine ⟨fun y y' e => ?_, fun z => ?_⟩
    · obtain ⟨x, rfl⟩ := hFs y
      obtain ⟨x', rfl⟩ := hFs y'
      exact (h x x').2 (by rw [← hl, ← hl, e])
    · obtain ⟨x, rfl⟩ := hGs z
      exact ⟨F x, hl x⟩
  exact ⟨l.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective l hb), hl⟩

/-- A diffeomorphism that preserves orientation carries a result of gluing to one. -/
theorem isGluedBy_comp {P P' : BordismB.ClosedOrientedManifold 3}
    {j : (Σ i, (M i).carrier) → P.carrier} (h : D.IsGluedBy P j)
    (Φ : P.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ P'.carrier) (hΦ : P.orientation.Preserves P'.orientation Φ) :
    D.IsGluedBy P' (Φ ∘ j) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i x hx => ⟨(h1 i x hx).1.comp _ _ (Φ.isLocalDiffeomorph _),
    Manifold.Orientation.PreservesAt.comp (g := Φ) (hΦ _) (h1 i x hx).2
      (Φ.mdifferentiable (by simp) _) ((h1 i x hx).1.mdifferentiableAt (by simp))⟩, fun y => ?_,
    fun p q hp hq => Φ.injective.eq_iff.trans (h3 p q hp hq)⟩
  obtain ⟨p, hp, e⟩ := h2 (Φ.symm y)
  exact ⟨p, hp, by rw [comp_apply, e, Φ.apply_symm_apply]⟩

/-- **Smooth data give the same manifolds in both senses.** -/
theorem isGlued_toData_iff {N : BordismB.ClosedOrientedManifold 3} :
    (toData D).IsGlued N.toOther ↔ ∃ j, D.IsGluedBy N j := by
  refine ⟨fun h => ?_, fun ⟨j, hj⟩ => ⟨_, isGluedBy_toData hj⟩⟩
  obtain ⟨P, j, hj⟩ := exists_isGluedBy D
  obtain ⟨e, he⟩ := SphereGluingData.IsGlued.areOrientedHomeomorphic ⟨_, isGluedBy_toData hj⟩ h
  obtain ⟨Φ, hΦ⟩ := OrientedSmoothing.exists_diffeomorph e
  exact ⟨_, isGluedBy_comp hj Φ ((Manifold.Orientation.preserves_toOther_iff _ _ _).1 (hΦ _ _ he))⟩

omit [Finite ι] [Finite κ] in
/-- A map preserves orientation if its composition with an open embedding that does preserves
orientation. -/
theorem preservesAt_of_comp {X Y Z : Canon.ClosedOrientedManifold 3} {g : Y.carrier → Z.carrier}
    (hg : IsOpenEmbedding g)
    (hgo : IsTopologicallyOrientationPreserving Y.orientation Z.orientation g)
    {f : X.carrier → Y.carrier} {U : Set X.carrier} (hU : IsOpen U) (hf : ContinuousOn f U)
    (hfi : InjOn f U) {x : X.carrier} (hx : x ∈ U)
    (h : IsTopologicallyOrientationPreservingAt X.orientation Z.orientation (g ∘ f) x) :
    IsTopologicallyOrientationPreservingAt X.orientation Y.orientation f x := by
  have : Nonempty Y.carrier := ⟨f x⟩
  let φ := hg.toOpenPartialHomeomorph g
  have hφ : ∀ y, φ.symm (g y) = y := fun y => φ.left_inv (mem_univ y)
  have hr : ContinuousOn φ.symm (range g) := by
    have := φ.continuousOn_symm
    rwa [show φ.target = range g from hg.toOpenPartialHomeomorph_target] at this
  have hri : InjOn φ.symm (range g) := by
    rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ e
    rw [hφ, hφ] at e
    rw [e]
  have h1 : IsTopologicallyOrientationPreservingAt Z.orientation Y.orientation φ.symm (g (f x)) :=
    (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ _)
      hg.continuous.continuousOn hg.injective.injOn hg.isOpen_range (mem_range_self _) hr hri
      (hgo.at _)).1 (((isTopologicallyOrientationPreserving_of_mdifferentiable mdifferentiable_id
        (isOrientationPreserving_id Y.orientation)).at (f x)).congr
        (Filter.Eventually.of_forall fun y => (hφ y).symm))
  exact ((isTopologicallyOrientationPreservingAt_comp_iff (g := φ.symm) hU hx
    (hg.continuous.comp_continuousOn hf) (hg.injective.injOn.comp hfi (mapsTo_univ _ _))
    hg.isOpen_range (mem_range_self _) hr hri h).2 h1).congr
      (Filter.Eventually.of_forall fun y => hφ (f y))

variable {γ : Type} {Q : γ → Canon.ClosedOrientedManifold 3} {q : ι → γ}
  {f : ∀ i, (M i).carrier → (Q (q i)).carrier}

/-- **The topological gluing maps of smooth data** are, outside the open balls, the smooth ones
followed by a homeomorphism that preserves orientation. -/
theorem isGluedBy_toData_iff : (toData D).IsGluedBy Q q f ↔
    ∃ (P : BordismB.ClosedOrientedManifold 3) (j : (Σ i, (M i).carrier) → P.carrier)
      (e : P.carrier ≃ₜ Σ c, (Q c).carrier), D.IsGluedBy P j ∧
      (∀ c, IsTopologicallyOrientationPreserving (Q c).orientation P.toOther.orientation
        fun y => e.symm ⟨c, y⟩) ∧
      ∀ x ∈ (toData D).exterior, (toData D).gluingMap Q q f x = e (j x) := by
  constructor
  · intro h
    obtain ⟨P, j, hj⟩ := exists_isGluedBy D
    have hg := isGluedBy_toData hj
    have hsnd : Continuous fun z : Σ _ : Unit, P.carrier => z.2 :=
      continuous_sigma fun _ => continuous_id
    have hinj : ∀ a b : P.carrier, (⟨(), a⟩ : Σ _ : Unit, P.carrier) = ⟨(), b⟩ ↔ a = b :=
      fun a b => sigma_mk_injective.eq_iff
    have : CompactSpace (toData D).exterior :=
      isCompact_iff_compactSpace.1 SphereGluingData.isCompact_exterior
    obtain ⟨e, he⟩ := exists_homeomorph_of_fibres (F := fun x : (toData D).exterior => j x.1)
      (G := fun x : (toData D).exterior => (toData D).gluingMap Q q f x.1)
      (continuousOn_iff_continuous_domRestrict.1 (hsnd.comp_continuousOn hg.continuousOn))
      (continuousOn_iff_continuous_domRestrict.1 h.continuousOn)
      (fun y => by
        obtain ⟨x, hx, e⟩ := hg.surjOn (mem_univ (⟨(), y⟩ : Σ _ : Unit, P.carrier))
        exact ⟨⟨x, hx⟩, congrArg Sigma.snd e⟩)
      (fun y => let ⟨x, hx, e⟩ := h.surjOn (mem_univ y); ⟨⟨x, hx⟩, e⟩)
      fun x y => (hinj _ _).symm.trans ((hg.eq_iff x x.2 y y.2).trans (h.eq_iff x x.2 y y.2).symm)
    refine ⟨P, j, e, hj, fun c => ?_, fun x hx => (he ⟨x, hx⟩).symm⟩
    have hc : IsOpenEmbedding fun y : (Q c).carrier => e.symm ⟨c, y⟩ :=
      e.symm.isOpenEmbedding.comp (IsOpenEmbedding.sigmaMk (σ := fun c => (Q c).carrier))
    refine isTopologicallyOrientationPreserving_of_dense hc.continuous hc.injective
      (S := (fun y => (⟨c, y⟩ : Σ c, (Q c).carrier)) ⁻¹'
        ((toData D).gluingMap Q q f '' {x | x.2 ∈ (toData D).interior x.1}))
      (fun y => ?_) ?_
    · refine (IsOpenEmbedding.sigmaMk (σ := fun c => (Q c).carrier)).isOpenMap
        |>.preimage_closure_subset_closure_preimage ?_
      obtain ⟨x, hx, e⟩ := h.surjOn (mem_univ (⟨c, y⟩ : Σ c, (Q c).carrier))
      refine (e ▸ ((h.continuousOn x hx).mono fun z hz => ?_).mem_closure_image
        (SphereGluingData.exterior_subset_closure hx) : _)
      exact SphereGluingData.mk_mem_exterior_of_mem_interior hz
    · rintro y ⟨⟨a, x⟩, hx, hxy⟩
      obtain ⟨rfl, hxy⟩ := Sigma.mk.inj_iff.1 hxy
      obtain rfl := eq_of_heq hxy
      refine (isTopologicallyOrientationPreservingAt_comp_iff ((toData D).interior a).isOpen hx
        (h.continuousOn_interior a) (h.injOn_interior a) isOpen_univ (mem_univ _)
        hc.continuous.continuousOn hc.injective.injOn (h.at_interior hx)).1
        ((hg.at_interior hx).congr ?_)
      filter_upwards [((toData D).interior a).isOpen.mem_nhds hx] with z hz
      exact ((e.symm_apply_eq).2 (he ⟨_, SphereGluingData.mk_mem_exterior_of_mem_interior hz⟩).symm
        ).symm
  · rintro ⟨P, j, e, hj, ho, he⟩
    have hg := isGluedBy_toData hj
    have hsnd : Continuous fun z : Σ _ : Unit, P.carrier => z.2 :=
      continuous_sigma fun _ => continuous_id
    have hcont : ContinuousOn ((toData D).gluingMap Q q f) (toData D).exterior :=
      (e.continuous.comp_continuousOn (hsnd.comp_continuousOn hg.continuousOn)).congr he
    refine ⟨hcont, fun z _ => ?_, fun x hx y hy => ?_, fun a => ?_⟩
    · obtain ⟨x, hx, h⟩ := hg.surjOn (mem_univ (⟨(), e.symm z⟩ : Σ _ : Unit, P.carrier))
      exact ⟨x, hx, by rw [he x hx, show j x = e.symm z from congrArg Sigma.snd h,
        e.apply_symm_apply]⟩
    · rw [he x hx, he y hy, e.injective.eq_iff]
      exact (sigma_mk_injective (β := fun _ : Unit => P.carrier) (i := ())).eq_iff.symm.trans
        (hg.eq_iff x hx y hy)
    · let U : Set (M a).carrier := ((toData D).interior a : Set ((toData D).part a).carrier)
      have hU : IsOpen U := ((toData D).interior a).isOpen
      have hmem : ∀ x ∈ U, (⟨a, x⟩ : Σ i, (M i).carrier) ∈ (toData D).exterior :=
        fun x hx => SphereGluingData.mk_mem_exterior_of_mem_interior hx
      have hfc : ContinuousOn (f a) U :=
        (IsEmbedding.sigmaMk (σ := fun c => (Q c).carrier) (i := q a)).isInducing.continuousOn_iff.2
          (hcont.comp (continuous_sigmaMk (σ := fun i => (M i).carrier) (i := a)).continuousOn hmem)
      have hfe : ∀ x ∈ U, e.symm ⟨q a, f a x⟩ = j ⟨a, x⟩ := fun x hx =>
        e.symm_apply_eq.2 (he ⟨a, x⟩ (hmem x hx))
      have hfi : InjOn (f a) U := fun x hx y hy h => hg.injOn_interior a hx hy <| by
        show j ⟨a, x⟩ = j ⟨a, y⟩
        rw [← hfe x hx, ← hfe y hy, h]
      refine isTopologicallyOrientationPreserving_iff_forall_at.2
        ⟨continuousOn_iff_continuous_domRestrict.1 hfc, fun x =>
          (isTopologicallyOrientationPreservingAt_restrict_iff x).2 ?_⟩
      refine preservesAt_of_comp (X := (M a).toOther)
        (e.symm.isOpenEmbedding.comp (IsOpenEmbedding.sigmaMk (σ := fun c => (Q c).carrier)))
        (ho (q a)) hU hfc hfi x.2 ((hg.at_interior x.2).congr ?_)
      filter_upwards [hU.mem_nhds x.2] with z hz
      exact (hfe z hz).symm

end Smooth

section Topological

variable {ι σ : Type}

/-- The map of the disjoint unions given by homeomorphisms of the pieces. -/
def move {S T : SphereGluingData ι σ} (e : ∀ a, (S.part a).carrier ≃ₜ (T.part a).carrier)
    (x : S.Parts) : T.Parts := ⟨x.1, e x.1 x.2⟩

variable {S T : SphereGluingData ι σ} (e : ∀ a, (S.part a).carrier ≃ₜ (T.part a).carrier)

/-- The map of the disjoint unions is injective. -/
theorem injective_move : Injective (move e) := by
  rintro ⟨a, x⟩ ⟨b, y⟩ hxy
  obtain ⟨rfl, hxy⟩ := Sigma.mk.inj_iff.1 hxy
  exact congrArg (Sigma.mk a) ((e a).injective (eq_of_heq hxy))

variable {e} (hd : ∀ s b (v : E), ‖v‖ ≤ 1 → move e (S.discIn s b v) = T.discIn s b v)
include hd

/-- The closed discs correspond. -/
theorem move_eq_discIn_iff {y : S.Parts} {s : σ} {b : Bool} {v : E} (hv : ‖v‖ ≤ 1) :
    move e y = T.discIn s b v ↔ y = S.discIn s b v := by
  rw [← hd s b v hv, (injective_move e).eq_iff]

/-- The complements of the open discs correspond. -/
theorem move_mem_exterior_iff {y : S.Parts} : move e y ∈ T.exterior ↔ y ∈ S.exterior := by
  simp only [SphereGluingData.mem_exterior_iff]
  exact forall₂_congr fun s b => forall₂_congr fun v hv => (move_eq_discIn_iff hd hv.le).not

variable [Finite σ] {γ : Type} {Q : γ → Canon.ClosedOrientedManifold 3} {q : ι → γ}

/-- Homeomorphisms of the pieces that preserve orientation and carry discs to discs carry gluing
maps to gluing maps. -/
theorem isGluedBy_comp_homeomorph
    (he : ∀ a, IsTopologicallyOrientationPreserving (S.part a).orientation (T.part a).orientation
      (e a)) {f : ∀ a, (T.part a).carrier → (Q (q a)).carrier} (h : T.IsGluedBy Q q f) :
    S.IsGluedBy Q q fun a => f a ∘ e a := by
  have hc : Continuous (move e) := continuous_sigma fun a =>
    (continuous_sigmaMk (σ := fun a => (T.part a).carrier)).comp (e a).continuous
  have hint : ∀ a, ∀ x ∈ S.interior a, e a x ∈ T.interior a := fun a x hx h' => by
    obtain ⟨s, hs⟩ := mem_iUnion.1 h'
    obtain ⟨b, v, hv, ev⟩ := mem_iUnion.1 hs
    rw [mem_closedBall_zero_iff] at hv
    exact SphereGluingData.notMem_interior_of_eq_discIn hv
      ((move_eq_discIn_iff hd (y := ⟨a, x⟩) hv).1 ev.symm) hx
  refine ⟨h.continuousOn.comp hc.continuousOn fun y => (move_mem_exterior_iff hd).2,
    fun z _ => ?_, fun x hx y hy => ?_, fun a => ?_⟩
  · obtain ⟨⟨a, x⟩, hx, hxz⟩ := h.surjOn (mem_univ z)
    have hy : move e ⟨a, (e a).symm x⟩ = ⟨a, x⟩ := congrArg (Sigma.mk a) ((e a).apply_symm_apply x)
    exact ⟨⟨a, (e a).symm x⟩, (move_mem_exterior_iff hd).1 (hy ▸ hx),
      (congrArg (T.gluingMap Q q f) hy).trans hxz⟩
  · refine (h.eq_iff _ ((move_mem_exterior_iff hd).2 hx) _ ((move_mem_exterior_iff hd).2 hy)).trans
      (or_congr (injective_move e).eq_iff (exists₂_congr fun s b => exists_congr fun v =>
        and_congr_right fun hv => and_congr ?_ ?_)) <;>
    exact move_eq_discIn_iff hd (mem_sphere_zero_iff_norm.1 hv).le
  · refine isTopologicallyOrientationPreserving_iff_forall_at.2
      ⟨((h.continuousOn_interior a).comp_continuous
        ((e a).continuous.comp continuous_subtype_val) fun x => hint a x.1 x.2 :), fun x => ?_⟩
    refine (isTopologicallyOrientationPreservingAt_restrict_iff (f := f a ∘ e a) x).2 ?_
    exact (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ _)
      (e a).continuous.continuousOn (e a).injective.injOn (T.interior a).isOpen (hint a x x.2)
      (h.continuousOn_interior a) (h.injOn_interior a) ((he a).at _)).2
      (h.at_interior (hint a x x.2))

/-- Under such homeomorphisms the gluing maps of the two families correspond. -/
theorem isGluedBy_comp_homeomorph_iff
    (he : ∀ a, IsTopologicallyOrientationPreserving (S.part a).orientation (T.part a).orientation
      (e a)) {f : ∀ a, (S.part a).carrier → (Q (q a)).carrier} :
    S.IsGluedBy Q q f ↔ T.IsGluedBy Q q fun a => f a ∘ (e a).symm := by
  refine ⟨isGluedBy_comp_homeomorph (e := fun a => (e a).symm) (fun s b v hv => ?_)
    fun a => (he a).homeomorph_symm, fun h => ?_⟩
  · rw [← hd s b v hv]
    exact congrArg (Sigma.mk (S.piece s b)) ((e _).symm_apply_apply _)
  · convert isGluedBy_comp_homeomorph hd he h using 2 with a
    funext x
    simp

end Topological

section General

variable {ι σ : Type} [Finite ι] [Finite σ]

/-- **Every topological gluing datum corresponds to a smooth one** under homeomorphisms of the
pieces that preserve orientation. -/
theorem exists_smooth (S : SphereGluingData ι σ) :
    ∃ (D : Published2.SphereGluing
        (fun a => BordismB.ClosedOrientedManifold.ofOther (S.part a)) σ)
      (e : ∀ a, (S.part a).carrier ≃ₜ (S.part a).carrier),
      (∀ a, IsTopologicallyOrientationPreserving (S.part a).orientation (S.part a).orientation
        (e a)) ∧
      ∀ s b (v : E), ‖v‖ ≤ 1 → D.ball s b v = ⟨S.piece s b, e _ (S.disc s b v)⟩ := by
  -- the discs of one piece
  let k : ι → Type := fun a => {p : σ × Bool // S.piece p.1 p.2 = a}
  let i : ∀ a, k a → E → (S.part a).carrier := fun a p v => p.2 ▸ S.disc p.1.1 p.1.2 v
  have hi : ∀ a p, IsOpenEmbedding (i a p) := by
    rintro _ ⟨⟨s, b⟩, rfl⟩
    exact S.isOpenEmbedding s b
  have hin : ∀ a (p : k a) v, (⟨a, i a p v⟩ : S.Parts) = S.discIn p.1.1 p.1.2 v := by
    rintro _ ⟨⟨s, b⟩, rfl⟩ v
    rfl
  have hdis : ∀ a, Pairwise fun p p' : k a =>
      Disjoint (i a p '' closedBall 0 1) (i a p' '' closedBall 0 1) := by
    intro a p p' hp
    refine disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
    have e : S.discIn p'.1.1 p'.1.2 w = S.discIn p.1.1 p.1.2 v := by rw [← hin, ← hin, h]
    obtain ⟨h1, h2, -⟩ := SphereGluingData.eq_of_discIn_eq (mem_closedBall_zero_iff.1 hw)
      (mem_closedBall_zero_iff.1 hv) e
    exact hp (Subtype.ext (Prod.ext h1.symm h2.symm))
  choose e β ho hβ hβi he using fun a => OrientedSmoothing.exists_smooth_balls (hi a) (hdis a)
  have hor : ∀ s b (o : ManifoldOrientation (𝓡 3) (S.part (S.piece s b)).carrier),
      IsTopologicallyOrientationPreserving (standardOrientation 3) o (S.disc s b) →
      IsOrientationPreserving (standardOrientation 3) o (β _ ⟨(s, b), rfl⟩) := fun s b o h =>
    OrientedSmoothing.preserves_smooth_ball (ho _ o) h (hβ _ ⟨(s, b), rfl⟩)
      (fun v w hvw => congrArg Prod.snd (@hβi _ (⟨(s, b), rfl⟩, v) (⟨(s, b), rfl⟩, w) hvw))
      (he _ ⟨(s, b), rfl⟩)
  let B : σ → Bool → E → S.Parts := fun s b v => ⟨S.piece s b, β _ ⟨(s, b), rfl⟩ v⟩
  have hB : ∀ a (p : k a) v, B p.1.1 p.1.2 v = ⟨a, β a p v⟩ := by
    rintro _ ⟨⟨s, b⟩, rfl⟩ v
    rfl
  refine ⟨{ ball := B
            injective_ball := ?_
            preserves_ball := fun s => ⟨_, β _ ⟨(s, true), rfl⟩, rfl, hβ _ _, ?_⟩
            reverses_ball := fun s => ⟨_, β _ ⟨(s, false), rfl⟩, rfl, hβ _ _, ?_⟩ },
    e, fun a => ho a _, fun s b v hv => congrArg (Sigma.mk _) (he _ ⟨(s, b), rfl⟩ v hv).symm⟩
  · rintro ⟨s, b, v⟩ ⟨s', b', v'⟩ (h : B s b v = B s' b' v')
    have hp : S.piece s b = S.piece s' b' := congrArg Sigma.fst h
    rw [hB _ ⟨(s, b), hp⟩, hB _ ⟨(s', b'), rfl⟩] at h
    have := @hβi _ (⟨(s, b), hp⟩, v) (⟨(s', b'), rfl⟩, v') (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    simp only [Prod.mk.injEq] at this
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := this
    rfl
  · refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_
    rw [Manifold.Orientation.toOther_euclidean]
    exact hor s true _ (S.orientation_true s)
  · refine (Manifold.Orientation.reverses_toOther_iff _ _ _).1 ?_
    rw [Manifold.Orientation.toOther_euclidean]
    exact hor s false _ (S.orientation_false s)

/-- **Topological gluing along spheres is smooth gluing.**  For every family of closed oriented
three-manifolds with pairs of topological discs there are pairs of smooth balls in the same
manifolds, corresponding to the discs under homeomorphisms of the pieces, such that

* the same manifolds are glued from the discs in the topological sense and from the balls in the
  official sense;
* the topological gluing maps, into any number of manifolds, are outside the open discs the official
  ones, moved by these homeomorphisms and by a homeomorphism that preserves orientation. -/
theorem exists_isGluedBy_iff (S : SphereGluingData ι σ) :
    ∃ (D : Published2.SphereGluing
        (fun a => BordismB.ClosedOrientedManifold.ofOther (S.part a)) σ)
      (ε : ∀ a, (S.part a).carrier ≃ₜ (S.part a).carrier),
      (∀ a, IsTopologicallyOrientationPreserving (S.part a).orientation (S.part a).orientation
        (ε a)) ∧
      (∀ s b (v : E), ‖v‖ ≤ 1 → D.ball s b v = ⟨S.piece s b, ε _ (S.disc s b v)⟩) ∧
      (∀ N : Canon.ClosedOrientedManifold 3, S.IsGlued N ↔
        ∃ j, D.IsGluedBy (BordismB.ClosedOrientedManifold.ofOther N) j) ∧
      ∀ {γ : Type} (Q : γ → Canon.ClosedOrientedManifold 3) (q : ι → γ)
        (f : ∀ a, (S.part a).carrier → (Q (q a)).carrier), S.IsGluedBy Q q f ↔
        ∃ (P : BordismB.ClosedOrientedManifold 3) (j : S.Parts → P.carrier)
          (e : P.carrier ≃ₜ Σ c, (Q c).carrier), D.IsGluedBy P j ∧
          (∀ c, IsTopologicallyOrientationPreserving (Q c).orientation P.toOther.orientation
            fun y => e.symm ⟨c, y⟩) ∧
          ∀ x ∈ S.exterior, S.gluingMap Q q f x = e (j ⟨x.1, ε x.1 x.2⟩) := by
  obtain ⟨D, ε, hε, hd⟩ := exists_smooth S
  have hd' : ∀ s b (v : E), ‖v‖ ≤ 1 →
      (⟨S.piece s b, ε _ (S.disc s b v)⟩ : (toData D).Parts) = (toData D).discIn s b v :=
    fun s b v hv => (hd s b v hv).symm.trans (discIn_toData s b v).symm
  have hT : ∀ {γ : Type} {Q : γ → Canon.ClosedOrientedManifold 3} {q : ι → γ}
      {f : ∀ a, (S.part a).carrier → (Q (q a)).carrier}, S.IsGluedBy Q q f ↔
        (toData D).IsGluedBy Q q fun a => f a ∘ (ε a).symm :=
    isGluedBy_comp_homeomorph_iff (T := toData D) (e := ε) hd' hε
  refine ⟨D, ε, hε, hd, fun N => ?_, fun {γ} Q q f => ?_⟩
  · refine Iff.trans ?_ (isGlued_toData_iff (D := D) (N := .ofOther N))
    refine ⟨fun ⟨f, hf⟩ => ⟨_, hT.1 hf⟩, fun ⟨f, hf⟩ => ⟨fun a => f a ∘ ε a, hT.2 ?_⟩⟩
    have h : (fun a => (f a ∘ ε a) ∘ (ε a).symm) = f :=
      funext fun a => funext fun x => congrArg (f a) ((ε a).apply_symm_apply x)
    exact h.symm ▸ hf
  · refine hT.trans (isGluedBy_toData_iff.trans (exists₃_congr fun P j e =>
      and_congr_right fun _ => and_congr_right fun _ => ⟨fun h x hx => ?_, fun h x hx => ?_⟩))
    · refine Eq.trans ?_ (h (move ε x) ((move_mem_exterior_iff hd').2 hx))
      exact congrArg (fun z => Sigma.mk (β := fun c => (Q c).carrier) (q x.1) (f x.1 z))
        ((ε x.1).symm_apply_apply x.2).symm
    · have hy : move (T := toData D) ε ⟨x.1, (ε x.1).symm x.2⟩ = x :=
        congrArg (Sigma.mk x.1) ((ε x.1).apply_symm_apply x.2)
      exact (h ⟨x.1, (ε x.1).symm x.2⟩ ((move_mem_exterior_iff hd').1 (hy.symm ▸ hx))).trans
        (congrArg (fun z => e (j z)) hy)

end General

section Pair

/-- **Connected sums.**  Two manifolds are glued along one pair of topological discs to the same
manifolds as along a pair of smooth balls, if homeomorphisms of the two manifolds that preserve
orientation carry the discs to the balls; for instance if the discs are the balls. -/
theorem isGlued_pair_iff {M N R : BordismB.ClosedOrientedManifold 3} {a : E → M.carrier}
    {b : E → N.carrier} (ha : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ a) (ha' : Injective a)
    (hb : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ b) (hb' : Injective b)
    (hM : (Manifold.Orientation.euclidean 3).Preserves M.orientation a)
    (hN : (Manifold.Orientation.euclidean 3).Reverses N.orientation b)
    {i : E → M.carrier} {j : E → N.carrier} (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (oi : IsTopologicallyOrientationPreserving (standardOrientation 3) M.toOther.orientation i)
    (oj : IsTopologicallyOrientationPreserving (standardOrientation 3) (-N.toOther.orientation) j)
    (ε : M.carrier ≃ₜ M.carrier) (δ : N.carrier ≃ₜ N.carrier)
    (hε : IsTopologicallyOrientationPreserving M.toOther.orientation M.toOther.orientation ε)
    (hδ : IsTopologicallyOrientationPreserving N.toOther.orientation N.toOther.orientation δ)
    (hε' : ∀ v, ‖v‖ ≤ 1 → ε (i v) = a v) (hδ' : ∀ v, ‖v‖ ≤ 1 → δ (j v) = b v) :
    (SphereGluingData.pair M.toOther N.toOther i j hi hj oi oj).IsGlued R.toOther ↔
      ∃ f, (Published2.SphereGluing.pair M N a b ha ha' hb hb' hM hN).IsGluedBy R f := by
  let S := SphereGluingData.pair M.toOther N.toOther i j hi hj oi oj
  let T := toData (Published2.SphereGluing.pair M N a b ha ha' hb hb' hM hN)
  let e : ∀ c, (S.part c).carrier ≃ₜ (T.part c).carrier := fun
    | true => ε
    | false => δ
  have hd : ∀ s c (v : E), ‖v‖ ≤ 1 → move e (S.discIn s c v) = T.discIn s c v := by
    rintro s (_ | _) v hv
    · refine Eq.trans ?_ (discIn_toData s false v).symm
      exact congrArg (Sigma.mk (β := fun c => (T.part c).carrier) false) (hδ' v hv)
    · refine Eq.trans ?_ (discIn_toData s true v).symm
      exact congrArg (Sigma.mk (β := fun c => (T.part c).carrier) true) (hε' v hv)
  have he : ∀ c, IsTopologicallyOrientationPreserving (S.part c).orientation (T.part c).orientation
      (e c) := fun
    | true => hε
    | false => hδ
  refine Iff.trans ?_ isGlued_toData_iff
  refine ⟨fun ⟨f, hf⟩ => ⟨_, (isGluedBy_comp_homeomorph_iff hd he).1 hf⟩,
    fun ⟨f, hf⟩ => ⟨_, isGluedBy_comp_homeomorph hd he hf⟩⟩

/-- Every connected sum along topological discs is one along smooth balls: there are such balls in
the two manifolds which give the same sums. -/
theorem exists_isGlued_pair_iff (P Q : Canon.ClosedOrientedManifold 3) {i : E → P.carrier}
    {j : E → Q.carrier} (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (oi : IsTopologicallyOrientationPreserving (standardOrientation 3) P.orientation i)
    (oj : IsTopologicallyOrientationPreserving (standardOrientation 3) (-Q.orientation) j) :
    ∃ a b ha ha' hb hb' hM hN, ∀ N : Canon.ClosedOrientedManifold 3,
      (SphereGluingData.pair P Q i j hi hj oi oj).IsGlued N ↔
        ∃ f, (Published2.SphereGluing.pair (.ofOther P) (.ofOther Q) a b ha ha' hb hb' hM
          hN).IsGluedBy (.ofOther N) f := by
  obtain ⟨ε, a, hε, -, ha, ha', -, hε'⟩ :=
    OrientedSmoothing.exists_smooth_ball hi isClosed_empty (disjoint_empty _)
  obtain ⟨δ, b, hδ, -, hb, hb', -, hδ'⟩ :=
    OrientedSmoothing.exists_smooth_ball hj isClosed_empty (disjoint_empty _)
  refine ⟨a, b, ha, ha', hb, hb', (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_,
    (Manifold.Orientation.reverses_toOther_iff _ _ _).1 ?_, fun N =>
      isGlued_pair_iff (M := .ofOther P) (N := .ofOther Q) (R := .ofOther N) ha ha' hb hb' _ _
        hi hj oi oj ε δ (hε _) (hδ _) hε' hδ'⟩ <;>
  rw [Manifold.Orientation.toOther_euclidean]
  · exact OrientedSmoothing.preserves_smooth_ball (hε _) oi ha ha' hε'
  · exact OrientedSmoothing.preserves_smooth_ball (hδ _) oj hb hb' hδ'

end Pair

end Published2.Links.SphereGluing

end
