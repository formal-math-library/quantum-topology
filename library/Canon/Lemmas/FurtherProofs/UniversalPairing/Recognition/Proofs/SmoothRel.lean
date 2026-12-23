/-
Manifolds bounded by a surface which are homeomorphic relative to it.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Topology.RelativeSmoothing
import Canon.Lemmas.BordismPresentation.Generation.Handle.LocalSign
import Canon.Lemmas.BordismPresentation.Model.CollarInset
import Canon.Lemmas.Manifold.Orientation.LocalSignPush
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Lemmas.UniversalPairing.Union

/-!
# A homeomorphism relative to the surface gives an equivalence

Let `A` and `B` be compact oriented three-manifolds bounded by the surface `S`.  If a homeomorphism
`A → B` is the identity on `S` and preserves orientation at one point of every component of `A`
without boundary, then `A` and `B` are equivalent: the homeomorphism is straightened along collars
of the boundaries, after which it is smooth near the boundary, and is then smoothed in the interior
by an isotopy.  So the class of `A` depends on the topology of the pair alone.

## Main results

* `UniversalPairing.exists_diffeomorph_of_homeomorph`: the diffeomorphism.
* `UniversalPairing.equiv_of_homeomorph_of_sign`, `UniversalPairing.equiv_of_homeomorph`: the
  equivalence, with and without closed components.
* `UniversalPairing.classMk_eq_of_homeomorph`: the classes are equal.
-/

open Function Set Filter Topology Manifold BordismB

open scoped ContDiff unitInterval

noncomputable section

namespace UniversalPairing

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}

/-- A collar of the boundary is an open embedding. -/
theorem isOpenEmbedding_of_isCollar {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
    (ha : A.IsCollar a) : IsOpenEmbedding a :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap ha.1.contMDiff.continuous ha.2.1
    ha.1.isOpenMap

/-- An isotopy from the identity which fixes the boundary preserves orientation. -/
theorem homeomorphPreserves_of_isIsotopicToIdRel {K : Set A.carrier} (hK : range A.boundaryMap ⊆ K)
    {T : A.carrier ≃ₜ A.carrier} (hT : Canon.IsIsotopicToIdRel K T) :
    A.orientation.HomeomorphPreserves A.orientation T := by
  obtain ⟨H, hH, hHK⟩ := hT.exists_homotopy
  let F : I → A.carrier ≃ₜ A.carrier := fun t =>
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hH t))
      (H.continuous.comp (by fun_prop))
  have h1 : F 1 = T := Homeomorph.ext fun x => H.map_one_left x
  rw [← h1]
  refine Surface.homeomorphPreserves_of_isotopy (F := F) H.continuous
    (Homeomorph.ext fun x => H.map_zero_left x) (fun s y hy => ?_) 1
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hy ⊢
  intro hb
  have hr : F s y ∈ range A.boundaryMap := by
    rw [A.isBoundary_boundaryMap.2.2.1]
    exact hb
  have hy' : F s y = y := (F s).injective (hHK s _ (hK hr))
  exact hy (hy' ▸ hb)

/-- The end of a collar line lies in the component of its points. -/
theorem boundaryMap_mem_connectedComponent {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
    (ha : A.IsCollar a) (q : EuclideanHalfSpace 1 × S.carrier) :
    A.boundaryMap q.2 ∈ connectedComponent (a q) := by
  have hc : Continuous fun t : ℝ => a (halfLineMk t, q.2) :=
    ha.1.contMDiff.continuous.comp (continuous_halfLineMk.prodMk continuous_const)
  refine (isPreconnected_range hc).subset_connectedComponent ⟨halfLineCoord q.1, ?_⟩ ⟨0, ha.2.2 _⟩
  simp

/-- **Smoothing relative to the surface.**  A homeomorphism which is the identity on the surface
gives a diffeomorphism which is the identity there and preserves orientation near it.  On the
components without boundary the two maps differ by an isotopy. -/
theorem exists_diffeomorph_of_homeomorph (ψ : A.carrier ≃ₜ B.carrier)
    (hψ : ∀ p, ψ (A.boundaryMap p) = B.boundaryMap p) :
    ∃ (d : A.carrier ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ B.carrier) (T : A.carrier ≃ₜ A.carrier),
      (∀ p, d (A.boundaryMap p) = B.boundaryMap p) ∧
      (∀ p, A.orientation.PreservesAt B.orientation d (A.boundaryMap p)) ∧
      A.orientation.HomeomorphPreserves A.orientation T ∧
      (∀ x, T x ∈ connectedComponent x) ∧
      ∀ x, (∀ p, A.boundaryMap p ∉ connectedComponent x) → d (T x) = ψ x := by
  obtain ⟨a, ha⟩ := A.exists_isCollar
  obtain ⟨b, hb⟩ := B.exists_isCollar
  have h0 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  obtain ⟨ψ₁, hψ₁, hψ₁'⟩ := BordismPresentation.exists_homeomorph_collar_eq
    (isOpenEmbedding_of_isCollar ha) (isOpenEmbedding_of_isCollar hb) ψ
    (fun p => by rw [ha.2.2, hb.2.2, hψ]) one_pos
  have hnear : ∀ q : EuclideanHalfSpace 1 × S.carrier, halfLineCoord q.1 < 1 →
      ∀ᶠ u in 𝓝 q, ψ₁ (a u) = b u := fun q hq =>
    eventually_of_mem ((isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds hq) fun u hu => hψ₁ u (le_of_lt hu)
  have hbd : range A.boundaryMap ⊆ a '' {q | halfLineCoord q.1 ≤ 1 / 2} := by
    rintro _ ⟨p, rfl⟩
    exact ⟨(halfLineMk 0, p), by simp [h0], ha.2.2 p⟩
  obtain ⟨d, T, hT, hdT, hd⟩ := DefectTQFT.exists_diffeomorph_rel ψ₁
    (A := a '' {q | halfLineCoord q.1 ≤ 1 / 2})
    (isClosed_image_halfLineCoord_le ha.1.contMDiff.continuous _)
    (by rwa [← A.isBoundary_boundaryMap.2.2.1])
    (by
      rintro _ ⟨q, hq, rfl⟩
      exact isLocalDiffeomorphAt_of_eventually_comp_eq (ha.1 q) (hb.1 q)
        (hnear q (lt_of_le_of_lt hq (by norm_num))))
  have hda : ∀ p : S.carrier, ∀ᶠ u in 𝓝 ((halfLineMk 0, p) : EuclideanHalfSpace 1 × S.carrier),
      d (a u) = b u := by
    intro p
    have h1 : (d : A.carrier → B.carrier) =ᶠ[𝓝 (a (halfLineMk 0, p))] ψ₁ :=
      hd _ ⟨(halfLineMk 0, p), by simp [h0], rfl⟩
    filter_upwards [ha.1.contMDiff.continuous.continuousAt.eventually h1,
      hnear (halfLineMk 0, p) (by simp [h0])] with u hu hu'
    exact hu.trans hu'
  refine ⟨d, T.symm, fun p => ?_, fun p => ?_,
    homeomorphPreserves_of_isIsotopicToIdRel hbd hT.symm, fun x => ?_, fun x hx => ?_⟩
  · rw [← ha.2.2, ← hb.2.2]
    exact (hda p).self_of_nhds
  · rw [← ha.2.2]
    exact Orientation.preservesAt_neg_neg_iff.1 (Orientation.PreservesAt.of_comp_right
      (A.isBoundary_boundaryMap.reverses_collar ha.1 ha.2.2 (halfLineMk 0, p))
      ((B.isBoundary_boundaryMap.reverses_collar hb.1 hb.2.2
        (halfLineMk 0, p)).congr_of_eventuallyEq ((hda p).mono fun _ h => h.symm))
      (d.mdifferentiable (by simp) _) ((ha.1 _).mdifferentiableAt (by simp)))
  · obtain ⟨H, -, -⟩ := hT.symm.exists_homotopy
    exact (isPreconnected_range (f := fun t => H (t, x)) (by fun_prop)).subset_connectedComponent
      ⟨0, H.map_zero_left x⟩ ⟨1, H.map_one_left x⟩
  · rw [hdT, T.apply_symm_apply]
    have h1 := hψ₁' x
    rwa [collarTwist_of_notMem_range, collarTwist_of_notMem_range] at h1
    · rintro ⟨q, hq⟩
      have h2 := (isPreconnected_connectedComponent.image ψ.symm
        ψ.symm.continuous.continuousOn).subset_connectedComponent
        (mem_image_of_mem _ mem_connectedComponent)
        (mem_image_of_mem ψ.symm (boundaryMap_mem_connectedComponent hb q))
      rw [hq, ψ.symm_apply_apply, ψ.symm_apply_eq.2 (hψ _).symm] at h2
      exact hx _ h2
    · rintro ⟨q, rfl⟩
      exact hx _ (boundaryMap_mem_connectedComponent ha q)

/-- **A homeomorphism which is the identity on the surface gives an equivalence**, if it has the
same local sign as the identity at one point of every component without boundary: some continuous
injective map `f` of an open set of space into the component has the same sign as the composite of
`f` with the homeomorphism. -/
theorem equiv_of_homeomorph_of_sign (ψ : A.carrier ≃ₜ B.carrier)
    (hψ : ∀ p, ψ (A.boundaryMap p) = B.boundaryMap p)
    (hsign : ∀ x, (∀ p, A.boundaryMap p ∉ connectedComponent x) →
      ∃ (f : E3 → A.carrier) (U : Set E3) (z : E3) (s : ℤ), IsOpen U ∧ z ∈ U ∧ ContinuousOn f U ∧
        InjOn f U ∧ f z ∈ connectedComponent x ∧ A.orientation.HasLocalSign f z s ∧
        B.orientation.HasLocalSign (ψ ∘ f) z s) :
    A.Equiv B := by
  obtain ⟨d, T, hd, hdp, hT, hTx, hdT⟩ := exists_diffeomorph_of_homeomorph ψ hψ
  refine ⟨d, DefectTQFT.preserves_of_meets_components d.isLocalDiffeomorph fun x => ?_, hd⟩
  by_cases hx : ∃ p, A.boundaryMap p ∈ connectedComponent x
  · obtain ⟨p, hp⟩ := hx
    exact ⟨_, hp, hdp p⟩
  replace hx := not_exists.1 hx
  obtain ⟨f, U, z, s, hU, hz, hc, hi, hfx, hA, hB⟩ := hsign x hx
  -- the point of the closed component, moved by the isotopy
  have hlc := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) A.carrier
  have hcl : ∀ y ∈ connectedComponent x, (𝓡∂ 3).IsInteriorPoint y := fun y hy => by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    have hr : y ∈ range A.boundaryMap := by
      rw [A.isBoundary_boundaryMap.2.2.1]
      exact hb
    obtain ⟨p, rfl⟩ := hr
    exact hx p hy
  have hTf : T (f z) ∈ connectedComponent x := connectedComponent_eq hfx ▸ hTx (f z)
  have hfz := hc.continuousAt (hU.mem_nhds hz)
  have hTz : ContinuousAt (T ∘ f) z := T.continuous.continuousAt.comp hfz
  refine ⟨_, hTf, ?_⟩
  have hbij : Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) d (T (f z))) := by
    rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (d.isLocalDiffeomorph _)
      (by simp)]
    exact ((d.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).bijective
  refine (Orientation.preservesAt_or_neg A.orientation B.orientation hbij).resolve_right
    fun hneg => ?_
  have h1 := (hA.comp_homeomorphPreserves hfz (hcl _ hfx) hT).comp_preservesAt hU
    (T.continuous.comp_continuousOn hc) (fun v hv w hw h => hi hv hw (T.injective h)) hz
    (d.isLocalDiffeomorph _) hneg
  have h2 : B.orientation.HasLocalSign (d ∘ T ∘ f) z s := hB.congr <| by
    filter_upwards [hfz.eventually_mem (isOpen_connectedComponent.mem_nhds hfx)] with w hw
    exact (hdT _ fun p hp => hx p (connectedComponent_eq hw ▸ hp)).symm
  have h3 : B.orientation.HasLocalSign (d ∘ T ∘ f) z (-s) := by
    simpa [Orientation.neg_neg] using h1.neg
  have h4 := h2.unique hU ((d.continuous.comp T.continuous).comp_continuousOn hc)
    (fun v hv w hw h => hi hv hw (T.injective (d.injective h))) hz h3
  rcases hA.eq_one_or_neg_one with rfl | rfl <;> norm_num at h4

/-- **A homeomorphism which is the identity on the surface gives an equivalence**, if every
component of the source has a boundary point. -/
theorem equiv_of_homeomorph
    (hconn : ∀ x : A.carrier, ∃ p, A.boundaryMap p ∈ connectedComponent x)
    (ψ : A.carrier ≃ₜ B.carrier) (hψ : ∀ p, ψ (A.boundaryMap p) = B.boundaryMap p) :
    A.Equiv B :=
  equiv_of_homeomorph_of_sign ψ hψ fun x hx => absurd (hconn x) (not_exists.2 hx)

/-- Manifolds which are homeomorphic relative to the surface have the same class. -/
theorem classMk_eq_of_homeomorph
    (hconn : ∀ x : A.carrier, ∃ p, A.boundaryMap p ∈ connectedComponent x)
    (ψ : A.carrier ≃ₜ B.carrier) (hψ : ∀ p, ψ (A.boundaryMap p) = B.boundaryMap p) :
    SigmaManifold.Class.mk A = SigmaManifold.Class.mk B :=
  SigmaManifold.Class.mk_eq_mk.2 (equiv_of_homeomorph hconn ψ hψ)

end UniversalPairing
