/-
The boundary tori of the exterior of a framed link as oriented surfaces.
-/
import Canon.Lemmas.Bordism.CylinderRecognition
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Bordism.GlueSmooth
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.CollarCompare
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.PlanarDomain.PolarDiffeo
import Canon.Published2.TubeExterior

/-!
# The boundary tori of an exterior

The framing of a link identifies every boundary torus of its exterior with the standard torus
`S¹ × S¹`.  When the solid tori around the components preserve orientation and the boundary tori are
the incoming end of the exterior, this identification preserves orientation: outside a solid torus
the exterior has the polar collar of the standard torus.

## Main results

* `Published2.TubeExterior.IsExterior.isLocalDiffeomorph_collar`: the polar collar.
* `Published2.TubeExterior.IsExterior.preserves_tori`: the identification preserves orientation.
-/

open BordismB Filter Function Manifold PlanarDomain Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.TubeExterior

/-- The part of the open solid torus outside the unit one, in polar coordinates. -/
def outer (q : EuclideanHalfSpace 1 × Circle × Circle) : Circle × ℂ :=
  (q.2.2, polar 0 1 (halfLineCoord q.1, q.2.1))

/-- At the height zero the polar coordinates are those of the boundary torus of the unit solid
torus. -/
theorem outer_zero (p : Circle × Circle) : outer (halfLineMk 0, p) = (p.2, (p.1 : ℂ)) := by
  simp [outer, polar, kappa_zero]

/-- The distance of a point from the core depends on the height only. -/
theorem norm_outer (q : EuclideanHalfSpace 1 × Circle × Circle) :
    ‖(outer q).2‖ = kappa (halfLineCoord q.1) := by
  have h := norm_polar_sub 0 one_pos (halfLineCoord q.1, q.2.1)
  rwa [sub_zero, one_mul] at h

/-- The polar coordinates are smooth. -/
theorem contMDiff_outer :
    ContMDiff ((𝓡∂ 1).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ outer := by
  have h1 : ContMDiff ((𝓡∂ 1).prod ((𝓡 1).prod (𝓡 1))) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      fun q : EuclideanHalfSpace 1 × Circle × Circle => (halfLineCoord q.1, q.2.1) :=
    (contMDiff_halfLineCoord.comp contMDiff_fst).prodMk (contMDiff_fst.comp contMDiff_snd)
  have h2 : ContMDiff ((𝓡∂ 1).prod ((𝓡 1).prod (𝓡 1))) (𝓡 1) ∞
      fun q : EuclideanHalfSpace 1 × Circle × Circle => q.2.2 := contMDiff_snd.comp contMDiff_snd
  exact h2.prodMk ((contMDiff_polar 0 1).comp h1)

/-- The polar coordinates preserve orientation. -/
theorem preserves_outer : (halfLine.prod Surface.torusOrientation).Preserves
    (Surface.circleOrientation.prod planeOrientation) outer := fun q => by
  let P : EuclideanHalfSpace 1 × Circle → ℂ := fun p => polar 0 1 (halfLineCoord p.1, p.2)
  have hP : MDifferentiable ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) P :=
    (contMDiff_polar_halfLineCoord 0 1).mdifferentiable (by simp)
  have h1 : ((halfLine.prod Surface.circleOrientation).prod Surface.circleOrientation).Preserves
      (planeOrientation.prod Surface.circleOrientation) (Prod.map P id) :=
    Orientation.Preserves.prodMap (preservesAt_polar 0 one_pos)
      Surface.circleOrientation.preservesAt_id hP mdifferentiable_id
  have h2 : (planeOrientation.prod Surface.circleOrientation).Preserves
      (Surface.circleOrientation.prod planeOrientation) Prod.swap :=
    Orientation.preserves_prod_swap_of_even _ _ (by simp)
  have hs : MDifferentiable (𝓘(ℝ, ℂ).prod (𝓡 1)) ((𝓡 1).prod 𝓘(ℝ, ℂ))
      (Prod.swap : ℂ × Circle → Circle × ℂ) :=
    (Diffeomorph.prodComm 𝓘(ℝ, ℂ) (𝓡 1) ℂ Circle ∞).mdifferentiable (by simp)
  have ha : ContMDiff (((𝓡∂ 1).prod (𝓡 1)).prod (𝓡 1)) ((𝓡∂ 1).prod ((𝓡 1).prod (𝓡 1))) ∞
      (Equiv.prodAssoc (EuclideanHalfSpace 1) Circle Circle) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
  have h3 : ((halfLine.prod Surface.circleOrientation).prod Surface.circleOrientation).PreservesAt
      (Surface.circleOrientation.prod planeOrientation)
      (outer ∘ Equiv.prodAssoc (EuclideanHalfSpace 1) Circle Circle) ((q.1, q.2.1), q.2.2) :=
    Orientation.PreservesAt.comp (f := Prod.map P id) (g := Prod.swap) (h2 _) (h1 _) (hs _)
      (hP.prodMap mdifferentiable_id _)
  exact Orientation.PreservesAt.of_comp_right (w := ((q.1, q.2.1), q.2.2)) (ψ := outer)
    (Orientation.preserves_prodAssoc halfLine Surface.circleOrientation Surface.circleOrientation _)
    h3 (contMDiff_outer.mdifferentiable (by simp) _) (ha.mdifferentiable (by simp) _)

/-- The inverse of the polar coordinates. -/
def outerInv (p : Circle × ℂ) : EuclideanHalfSpace 1 × Circle × Circle :=
  (halfLineMk (polarInv 0 1 p.2).1, (polarInv 0 1 p.2).2, p.1)

/-- The inverse applied to the polar coordinates. -/
theorem outerInv_outer (q : EuclideanHalfSpace 1 × Circle × Circle) : outerInv (outer q) = q := by
  have h : polarInv 0 1 (outer q).2 = (halfLineCoord q.1, q.2.1) := polarInv_polar 0 one_pos _
  rw [outerInv, h]
  exact Prod.ext (halfLineMk_coord _) rfl

/-- The polar coordinates reach all points up to the radius `3 / 2`. -/
theorem outer_outerInv {p : Circle × ℂ} (h1 : 1 ≤ ‖p.2‖) (h2 : ‖p.2‖ < 3 / 2) :
    outer (outerInv p) = p := by
  have h : 0 ≤ (polarInv 0 1 p.2).1 := kappaInv_nonneg (by simpa using h1) (by simpa using h2)
  refine Prod.ext rfl ?_
  show polar 0 1 (halfLineCoord (halfLineMk (polarInv 0 1 p.2).1), (polarInv 0 1 p.2).2) = p.2
  rw [halfLineCoord_mk_of_nonneg h]
  exact polar_polarInv 0 one_pos (by rw [sub_zero]; linarith) (by rw [sub_zero]; linarith)

namespace IsExterior

variable {κ : Type*} {T N : ClosedOrientedManifold 2}
  {W : BordismB (ClosedOrientedManifold.empty 2) N} {X : BordismB T N}
  {ν : κ → Circle × ℂ → W.carrier} {θ : T.carrier ≃ κ × Circle × Circle} {ι : X.carrier → W.carrier}

/-- Different points of the solid tori are different points of the manifold. -/
theorem injective_tubes (h : IsExterior ν θ ι) :
    Injective fun q : κ × Circle × ℂ => ν q.1 q.2 := by
  rintro ⟨i, p⟩ ⟨j, q⟩ hpq
  by_cases hij : i = j
  · subst hij
    exact congrArg (Prod.mk i) ((h.isFramed.1.isOpenEmbedding i).injective hpq)
  · exact absurd ⟨q, hpq.symm⟩ (Set.disjoint_left.1 (h.isFramed.1.disjoint hij) ⟨p, rfl⟩)

/-- A point of a solid torus is in the exterior when it is not in the open unit solid torus. -/
theorem tube_mem_range_iff (h : IsExterior ν θ ι) {i : κ} {p : Circle × ℂ} :
    ν i p ∈ range ι ↔ 1 ≤ ‖p.2‖ := by
  rw [h.range_eq, mem_compl_iff, ← not_lt, not_iff_not]
  refine ⟨fun hp => ?_, fun hp => mem_iUnion.2 ⟨i, p, hp, rfl⟩⟩
  obtain ⟨j, q, hq, hqp⟩ := mem_iUnion.1 hp
  have hz := h.injective_tubes (a₁ := (j, q)) (a₂ := (i, p)) hqp
  exact (congrArg (fun z : κ × Circle × ℂ => ‖z.2.2‖) hz).symm.trans_lt hq

/-- The points outside the unit solid tori are in the exterior. -/
theorem exists_eq_outer (h : IsExterior ν θ ι) (i : κ)
    (q : EuclideanHalfSpace 1 × Circle × Circle) : ∃ x, ι x = ν i (outer q) :=
  h.tube_mem_range_iff.2 (by
    rw [norm_outer]
    exact one_le_kappa_iff.2 (halfLineCoord_nonneg _))

/-- The polar collar of a boundary torus of the exterior. -/
def collar (h : IsExterior ν θ ι) (i : κ) (q : EuclideanHalfSpace 1 × Circle × Circle) :
    X.carrier :=
  (h.exists_eq_outer i q).choose

/-- The points of the polar collar in the manifold. -/
theorem collar_spec (h : IsExterior ν θ ι) (i : κ) (q : EuclideanHalfSpace 1 × Circle × Circle) :
    ι (h.collar i q) = ν i (outer q) :=
  (h.exists_eq_outer i q).choose_spec

/-- At the height zero the polar collar is the incoming end. -/
theorem collar_zero (h : IsExterior ν θ ι) (t : T.carrier) :
    h.collar (θ t).1 (halfLineMk 0, (θ t).2) = X.inEnd t :=
  h.injective (by rw [h.collar_spec, outer_zero, h.inEnd])

/-- The polar collar is smooth. -/
theorem contMDiff_collar (h : IsExterior ν θ ι) (i : κ) :
    ContMDiff ((𝓡∂ 1).prod ((𝓡 1).prod (𝓡 1))) (𝓡∂ 3) ∞ (h.collar i) := fun q => by
  refine h.contMDiffAt_of_comp _ _ q ?_
  rw [show ι ∘ h.collar i = ν i ∘ outer from funext (h.collar_spec i)]
  exact ((h.isFramed.2 i).contMDiff.comp contMDiff_outer) q

/-- The polar collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_collar (h : IsExterior ν θ ι) (i : κ) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod ((𝓡 1).prod (𝓡 1))) (𝓡∂ 3) ∞ (h.collar i) := fun q => by
  have hν := h.isFramed.1.isOpenEmbedding i
  have hinv : LeftInverse (invFun (ν i)) (ν i) := leftInverse_invFun hν.injective
  have hU : IsOpen {p : Circle × ℂ | ‖p.2‖ < 3 / 2} := isOpen_lt (by fun_prop) continuous_const
  refine ⟨{ toFun := h.collar i
            invFun := fun x => outerInv (invFun (ν i) (ι x))
            source := univ
            target := ι ⁻¹' (ν i '' {p | ‖p.2‖ < 3 / 2})
            map_source' := fun r _ => ⟨outer r, ?_, (h.collar_spec i r).symm⟩
            map_target' := fun _ _ => mem_univ _
            left_inv' := fun r _ => ?_
            right_inv' := ?_
            open_source := isOpen_univ
            open_target := (hν.isOpenMap _ hU).preimage h.contMDiff.continuous
            contMDiffOn_toFun := (h.contMDiff_collar i).contMDiffOn
            contMDiffOn_invFun := ?_ }, mem_univ q, fun _ _ => rfl⟩
  · exact (norm_outer r).trans_lt (kappa_lt _)
  · show outerInv (invFun (ν i) (ι (h.collar i r))) = r
    rw [h.collar_spec, hinv, outerInv_outer]
  · rintro x ⟨p, hp, hpx⟩
    refine h.injective ?_
    rw [h.collar_spec, ← hpx, hinv, outer_outerInv (h.tube_mem_range_iff.1 ⟨x, hpx.symm⟩) hp]
  · rintro x ⟨p, hp, hpx⟩
    have hx : invFun (ν i) (ι x) = p := by rw [← hpx, hinv]
    have h1 : 1 ≤ ‖p.2‖ := h.tube_mem_range_iff.1 ⟨x, hpx.symm⟩
    have h2 : ‖p.2‖ < 3 / 2 := hp
    have hc : ContMDiffAt (𝓡∂ 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (fun x => invFun (ν i) (ι x)) x := by
      have h3 := (h.isFramed.2 i p).contMDiffAt_of_comp (f := invFun (ν i)) (by
        rw [hinv.comp_eq_id]
        exact contMDiffAt_id)
      rw [hpx] at h3
      exact h3.comp x (h.contMDiff x)
    have hpol : ContMDiffAt (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
        (fun x => polarInv 0 1 (invFun (ν i) (ι x)).2) x :=
      ContMDiffAt.comp x (contMDiffAt_polarInv 0 one_pos (by rw [hx, sub_zero]; linarith)
        (by rw [hx, sub_zero]; linarith)) hc.snd
    refine (ContMDiffAt.prodMk ?_ (hpol.snd.prodMk hc.fst)).contMDiffWithinAt
    rw [contMDiffAt_iff_halfLineCoord_comp]
    refine hpol.fst.congr_of_eventuallyEq ?_
    filter_upwards [((hν.isOpenMap _ hU).preimage h.contMDiff.continuous).mem_nhds
      (show x ∈ _ from ⟨p, hp, hpx⟩)] with y ⟨r, hr, hry⟩
    refine halfLineCoord_mk_of_nonneg ?_
    rw [← hry, hinv]
    exact kappaInv_nonneg (by simpa using h.tube_mem_range_iff.1 ⟨y, hry.symm⟩) (by simpa using hr)

/-- The polar collar preserves orientation. -/
theorem preserves_collar (h : IsExterior ν θ ι) (i : κ) :
    (halfLine.prod Surface.torusOrientation).Preserves X.orientation (h.collar i) := fun q => by
  refine Orientation.PreservesAt.of_comp_left (h.preserves _) ?_
    (h.contMDiff.mdifferentiable (by simp) _) ((h.contMDiff_collar i).mdifferentiable (by simp) _)
  rw [show ι ∘ h.collar i = ν i ∘ outer from funext (h.collar_spec i)]
  exact (h.preserves_tubes i _).comp (preserves_outer q)
    ((h.isFramed.2 i).contMDiff.mdifferentiable (by simp) _)
    (contMDiff_outer.mdifferentiable (by simp) _)

/-- The polar collar is injective. -/
theorem injective_collar (h : IsExterior ν θ ι) (i : κ) : Injective (h.collar i) := by
  intro q r hqr
  have h1 := congrArg ι hqr
  rw [h.collar_spec, h.collar_spec] at h1
  rw [← outerInv_outer q, (h.isFramed.1.isOpenEmbedding i).injective h1, outerInv_outer]

/-- The component to which a boundary torus belongs is locally constant. -/
theorem eventually_component_eq (h : IsExterior ν θ ι) (t : T.carrier) :
    ∀ᶠ t' in 𝓝 t, (θ t').1 = (θ t).1 := by
  have ho : IsOpen (range (ν (θ t).1)) := (h.isFramed.1.isOpenEmbedding _).isOpen_range
  filter_upwards [(ho.preimage (h.contMDiff.continuous.comp X.inEnd.continuous)).mem_nhds
    (show t ∈ _ from ⟨_, (h.inEnd t).symm⟩)] with t' ⟨p, hp⟩
  have hz := h.injective_tubes (a₁ := ((θ t').1, _)) (a₂ := ((θ t).1, p))
    ((h.inEnd t').symm.trans hp.symm)
  exact congrArg (fun z : κ × Circle × ℂ => z.1) hz

/-- The link has finitely many components. -/
theorem finite_components (h : IsExterior ν θ ι) : Finite κ := by
  have hl : IsLocallyConstant fun t => (θ t).1 :=
    (IsLocallyConstant.iff_eventually_eq _).2 h.eventually_component_eq
  refine Set.finite_univ_iff.1 (hl.range_finite.subset fun i _ => ⟨θ.symm (i, 1, 1), ?_⟩)
  simp

/-- The identification of the boundary tori with standard tori is smooth. -/
theorem contMDiff_tori (h : IsExterior ν θ ι) :
    ContMDiff (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ fun t => (θ t).2 := fun t => by
  have hinv := leftInverse_invFun (h.injective_collar (θ t).1)
  have h1 := (h.isLocalDiffeomorph_collar (θ t).1 (halfLineMk 0, (θ t).2)).contMDiffAt_of_comp
    (f := fun x => (invFun (h.collar (θ t).1) x).2) (I'' := (𝓡 1).prod (𝓡 1)) (by
      rw [show (fun x => (invFun (h.collar (θ t).1) x).2) ∘ h.collar (θ t).1 = Prod.snd from
        funext fun q => congrArg Prod.snd (hinv q)]
      exact contMDiffAt_snd)
  rw [h.collar_zero] at h1
  refine (h1.comp t (X.contMDiff_inEnd t)).congr_of_eventuallyEq ?_
  filter_upwards [h.eventually_component_eq t] with t' ht'
  show (θ t').2 = (invFun (h.collar (θ t).1) (X.inEnd t')).2
  rw [← h.collar_zero, ht', hinv]

/-- Near a point of a boundary torus the incoming end is the bottom of the polar collar. -/
theorem collar_eventuallyEq (h : IsExterior ν θ ι) (t : T.carrier) :
    (fun t' => h.collar (θ t).1 (halfLineMk 0, (θ t').2)) =ᶠ[𝓝 t] X.inEnd := by
  filter_upwards [h.eventually_component_eq t] with t' ht'
  rw [← ht', h.collar_zero]

/-- The identification of the boundary tori with standard tori is a local diffeomorphism. -/
theorem isLocalDiffeomorph_tori (h : IsExterior ν θ ι) :
    IsLocalDiffeomorph (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ fun t => (θ t).2 := fun t => by
  have hd : MDifferentiableAt (𝓡 2) ((𝓡 1).prod (𝓡 1)) (fun t => (θ t).2) t :=
    h.contMDiff_tori.mdifferentiable (by simp) t
  have hc : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡∂ 3) ∞
      fun p => h.collar (θ t).1 (halfLineMk 0, p) :=
    (h.contMDiff_collar _).comp (contMDiff_const.prodMk contMDiff_id)
  have hinj : Injective (mfderiv (𝓡 2) ((𝓡 1).prod (𝓡 1)) (fun t => (θ t).2) t) := by
    intro v w hvw
    refine X.injective_mfderiv_inEnd t ?_
    have h2 := mfderiv_comp t (hc.mdifferentiable (by simp) _) hd
    rw [← (h.collar_eventuallyEq t).mfderiv_eq]
    exact (DFunLike.congr_fun h2 v).trans ((congrArg _ hvw).trans (DFunLike.congr_fun h2 w).symm)
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡 2) ((𝓡 1).prod (𝓡 1)) (fun t => (θ t).2) t
  exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall h.contMDiff_tori) ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) (by simp)).1 hinj⟩

/-- The framing identifies the boundary tori with standard tori **as oriented surfaces**. -/
theorem preserves_tori (h : IsExterior ν θ ι) :
    T.orientation.Preserves Surface.torusOrientation fun t => (θ t).2 := fun t => by
  let g : T.carrier → Circle × Circle := fun t => (θ t).2
  have hg : IsLocalDiffeomorphAt (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ g t := h.isLocalDiffeomorph_tori t
  have hid : IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ (id : EuclideanHalfSpace 1 → _) (halfLineMk 0) :=
    (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph _
  have hc : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞
      (h.collar (θ t).1 ∘ Prod.map id g) (halfLineMk 0, t) :=
    (hid.prodMap hg).comp _ _ (h.isLocalDiffeomorph_collar _ _)
  have hb : (𝓡∂ 3).IsBoundaryPoint ((h.collar (θ t).1 ∘ Prod.map id g) (halfLineMk 0, t)) := by
    have h1 : X.inEnd t ∈ (𝓡∂ 3).boundary X.carrier := X.range_sumElim_ends.subset ⟨.inl t, rfl⟩
    rw [← h.collar_zero] at h1
    exact h1
  have h1 := Orientation.PreservesAt.of_eventuallyEq_bottom (X.preserves_inCollar _) hc
    (X.isLocalDiffeomorph_inCollar _) (h.collar_eventuallyEq t) hb
  have h2 : (halfLine.prod T.orientation).PreservesAt (halfLine.prod Surface.torusOrientation)
      (Prod.map id g) (halfLineMk 0, t) :=
    Orientation.PreservesAt.of_comp_left (h.preserves_collar _ _) h1
      ((h.contMDiff_collar _).mdifferentiable (by simp) _)
      ((hid.prodMap hg).mdifferentiableAt (by simp))
  exact h2.snd_of_prodMap (halfLine.preservesAt_id _)
    (hg.mfderivToContinuousLinearEquiv (by simp)).bijective mdifferentiableAt_id
    (hg.mdifferentiableAt (by simp))

end IsExterior

end Published2.TubeExterior
