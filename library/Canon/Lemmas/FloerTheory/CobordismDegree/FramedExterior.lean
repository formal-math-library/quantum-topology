/-
Pushing the solid tori of framed circles out to their boundaries.
-/
import Canon.Lemmas.FloerTheory.CobordismDegree.FramedTubes
import Canon.Lemmas.FloerTheory.CobordismDegree.Link.Handle
import Canon.Lemmas.FloerTheory.CobordismDegree.Reciprocity
import Canon.Lemmas.Knot.CompanionTube

/-!
# The exterior of framed circles

A closed one-cochain on the exterior of disjoint framed circles in a three-manifold comes, by
pushing the solid tori out to their boundaries, from a one-cochain of the manifold which is closed
off thinner solid tori.

## Main results

* `FloerTheory.CobordismDegree.exists_pushOut`: the map.
* `FloerTheory.CobordismDegree.exists_cochain_of_exterior`: the cochain.
-/

open Set Metric Function Module AlgebraicTopology FloerAnalysis SingularCochain SingularSimplex
open FundamentalGroup
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerTheory.CobordismDegree

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {ι : Type} [Finite ι]
  {S : ι → Manifold.FramedSphere.Embedding o 1 2}

/-- Every point of the open disc is a squeezed point. -/
theorem exists_discSqueeze_eq {v : ℂ} (hv : ‖v‖ < 1) : ∃ z, discSqueeze z = v := by
  have h1 : 0 < 1 - ‖v‖ := sub_pos.2 hv
  rcases le_total ‖v‖ (2 / 3) with h | h
  · have hz : ‖(3 : ℝ) • v‖ ≤ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by simp)]
      linarith
    exact ⟨(3 : ℝ) • v, by rw [discSqueeze_of_norm_le hz, inv_smul_smul₀ (by norm_num)]⟩
  · refine ⟨(1 - ‖v‖)⁻¹ • v, ?_⟩
    have hz : 1 + ‖(1 - ‖v‖)⁻¹ • v‖ = (1 - ‖v‖)⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
      ring
    have h3 : 3 ≤ (1 - ‖v‖)⁻¹ := (le_inv_comm₀ (by norm_num) h1).2 (by linarith)
    rw [discSqueeze, hz, max_eq_right h3, inv_inv, smul_inv_smul₀ h1.ne']

omit [Finite ι] in
/-- The range of the open solid torus consists of the points of the open discs. -/
theorem mem_range_framedTube {S : Manifold.FramedSphere.Embedding o 1 2} {x : M} :
    x ∈ range (framedTube S) ↔ ∃ p, S.toFun p = x ∧ ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ < 1 := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨_, rfl, (norm_conjSqueeze q.2).trans_lt (norm_discSqueeze_lt q.2)⟩
  · rintro ⟨⟨u, v⟩, rfl, hp⟩
    obtain ⟨u, rfl⟩ := Circle.homeomorphSphere.surjective u
    obtain ⟨z, hz⟩ := exists_discSqueeze_eq (v := conj (planeIso (v : EuclideanSpace ℝ (Fin 2))))
      (by rwa [Complex.norm_conj, LinearIsometryEquiv.norm_map])
    refine ⟨(u, z), congrArg (fun v => S.toFun (Circle.homeomorphSphere u, v)) (Subtype.ext ?_)⟩
    show planeIso.symm (conj (discSqueeze z)) = _
    rw [hz, Complex.conj_conj, LinearIsometryEquiv.symm_apply_apply]

/-- **Pushing out.**  A map of the manifold fixes the exterior of disjoint framed circles and pushes
the points of their discs with distance at least one third from the core out to the boundary. -/
theorem exists_pushOut (hS : Pairwise fun a b => Disjoint (range (S a).toFun) (range (S b).toFun)) :
    ∃ R : C(M, M), (∀ x, (∀ a p, (S a).toFun p = x → 1 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖) →
        R x = x) ∧ ∀ a u (v w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      3⁻¹ ≤ ‖(v : EuclideanSpace ℝ (Fin 2))‖ →
        (w : EuclideanSpace ℝ (Fin 2)) = ‖(v : EuclideanSpace ℝ (Fin 2))‖⁻¹ • (v : _) →
          R ((S a).toFun (u, v)) = (S a).toFun (u, w) := by
  classical
  let push : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun v => ⟨(max 3⁻¹ ‖(v : EuclideanSpace ℝ (Fin 2))‖)⁻¹ • (v : EuclideanSpace ℝ (Fin 2)), by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
        inv_mul_le_one₀ (by positivity)]
      exact le_max_right _ _⟩, by
      refine Continuous.subtype_mk (((continuous_const.max (continuous_norm.comp
        continuous_subtype_val)).inv₀ fun v => ?_).smul continuous_subtype_val) _
      positivity⟩
  let f : M → M := fun x => if h : ∃ a p, (S a).toFun p = x then
    (S h.choose).toFun (h.choose_spec.choose.1, push h.choose_spec.choose.2) else x
  have hf : ∀ a p, f ((S a).toFun p) = (S a).toFun (p.1, push p.2) := fun a p => by
    have h : ∃ a' p', (S a').toFun p' = (S a).toFun p := ⟨a, p, rfl⟩
    have key : ∀ a' p', (S a').toFun p' = (S a).toFun p →
        (S a').toFun (p'.1, push p'.2) = (S a).toFun (p.1, push p.2) := fun a' p' e => by
      rcases eq_or_ne a' a with rfl | hne
      · rw [(S a').injective' e]
      · exact (disjoint_left.1 (hS hne) ⟨p', e⟩ ⟨p, rfl⟩).elim
    exact (dif_pos h).trans (key _ _ h.choose_spec.choose_spec)
  have hf' : ∀ x, (∀ a p, (S a).toFun p = x → 1 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖) →
      f x = x := fun x hx => by
    by_cases h : ∃ a p, (S a).toFun p = x
    · obtain ⟨a, p, rfl⟩ := h
      have h1 := hx a p rfl
      have h2 : ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.1 p.2.2) h1
      refine (hf a p).trans (congrArg (S a).toFun (Prod.ext rfl (Subtype.ext ?_)))
      show (max 3⁻¹ ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖)⁻¹ • (p.2 : EuclideanSpace ℝ (Fin 2)) = _
      rw [h2, max_eq_right (by norm_num), inv_one, one_smul]
    · exact dif_neg h
  have hSc : ∀ a, Continuous (S a).toFun := fun a => continuous_framedSphere (S a)
  have hcont : Continuous f := by
    let C : Option ι → Set M := fun i =>
      i.elim (⋃ a, range (framedTube (S a)))ᶜ fun a => range (S a).toFun
    refine (locallyFinite_of_finite C).continuous (eq_univ_of_forall fun x => ?_) ?_ ?_
    · by_cases h : ∃ a p, (S a).toFun p = x
      · obtain ⟨a, p, rfl⟩ := h
        exact mem_iUnion.2 ⟨some a, p, rfl⟩
      · refine mem_iUnion.2 ⟨none, fun hx => ?_⟩
        obtain ⟨a, ha⟩ := mem_iUnion.1 hx
        obtain ⟨p, hp, -⟩ := mem_range_framedTube.1 ha
        exact h ⟨a, p, hp⟩
    · rintro (_ | a)
      · exact (isOpen_iUnion fun a => (Knot.isOpenEmbedding_of_injective_circleProdComplex
          (framedTube (S a)).continuous (injective_framedTube (S a))).isOpen_range).isClosed_compl
      · exact (isCompact_range (hSc a)).isClosed
    · rintro (_ | a)
      · refine continuousOn_id.congr fun x hx => hf' x fun a p hp => not_lt.1 fun h => hx ?_
        exact mem_iUnion.2 ⟨a, mem_range_framedTube.2 ⟨p, hp, h⟩⟩
      · show ContinuousOn f (range (S a).toFun)
        rw [← image_univ,
          ((hSc a).isClosedEmbedding (S a).injective').isInducing.continuousOn_image_iff,
          continuousOn_univ]
        exact ((hSc a).comp (continuous_fst.prodMk (push.continuous.comp continuous_snd))).congr
          fun p => (hf a p).symm
  refine ⟨⟨f, hcont⟩, hf', fun a u v w hv hw => ?_⟩
  refine (hf a (u, v)).trans (congrArg (fun w => (S a).toFun (u, w)) (Subtype.ext ?_))
  rw [hw]
  exact congrArg (fun r : ℝ => r⁻¹ • (v : EuclideanSpace ℝ (Fin 2))) (max_eq_right hv)

section Exterior

variable {M : BordismB.ClosedOrientedManifold 3} {n : ℕ}
  {S : Fin n → Manifold.FramedSphere.Embedding M.orientation 1 2}

/-- The points of the exterior are off the open discs. -/
theorem mem_linkExterior {x : M.carrier} : x ∈ linkExterior S ↔
    ∀ a p, (S a).toFun p = x → 1 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ := by
  refine ⟨fun h a p hp => not_lt.1 fun h1 => h (mem_iUnion.2 ⟨a, p, h1, hp⟩), fun h hx => ?_⟩
  obtain ⟨a, p, h1, hp⟩ := mem_iUnion.1 hx
  exact (h a p hp).not_gt h1

/-- The points over the unit circle of the disc are in the exterior. -/
theorem mem_linkExterior_of_norm
    (hS : Pairwise fun a b => Disjoint (range (S a).toFun) (range (S b).toFun)) (a : Fin n)
    {p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hp : ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ = 1) : (S a).toFun p ∈ linkExterior S := by
  refine mem_linkExterior.2 fun b q hq => ?_
  rcases eq_or_ne b a with rfl | hne
  · rw [(S b).injective' hq, hp]
  · exact (disjoint_left.1 (hS hne) ⟨q, hq⟩ ⟨p, rfl⟩).elim

/-- The meridian of a framed circle in the exterior. -/
def framedMeridian (hS : Pairwise fun a b => Disjoint (range (S a).toFun) (range (S b).toFun))
    (a : Fin n) : C(Circle, ↥(linkExterior S)) :=
  ⟨fun u => ⟨(S a).toFun (Circle.homeomorphSphere 1,
      ⟨Circle.homeomorphSphere u, sphere_subset_closedBall (Circle.homeomorphSphere u).2⟩),
    mem_linkExterior_of_norm hS a (norm_eq_of_mem_sphere (Circle.homeomorphSphere u))⟩,
    Continuous.subtype_mk ((continuous_framedSphere (S a)).comp (continuous_const.prodMk
      ((continuous_subtype_val.comp Circle.homeomorphSphere.continuous).subtype_mk _))) _⟩

/-- **One-cochains of the exterior.**  A closed one-cochain on the exterior of disjoint framed
circles comes from a one-cochain of the manifold which is closed off the solid tori. -/
theorem exists_cochain_of_exterior
    (hS : Pairwise fun a b => Disjoint (range (S a).toFun) (range (S b).toFun))
    (g : oneCocycles ↥(linkExterior S) ℚ) :
    ∃ G ∈ cocyclesOn (⋃ a, framedTube (S a) '' (univ ×ˢ closedBall 0 1))ᶜ 1,
      (∀ γ : C(Circle, ↥(linkExterior S)),
        G (ofPath (circleLoop (((ContinuousMap.id M.carrier).restrict (linkExterior S)).comp γ))) =
          g.1 (ofPath (circleLoop γ))) ∧
      ∀ a, G (ofPath (circleLoop ((framedTube (S a)).comp (tubeMeridian 2)))) =
        -g.1 (ofPath (circleLoop (framedMeridian hS a))) := by
  obtain ⟨G₀, hG₀, hG₀g⟩ := exists_cochain_extension g
  obtain ⟨R, hR, hR'⟩ := exists_pushOut hS
  have hval : ∀ γ : C(Circle, ↥(linkExterior S)),
      G₀ (ofPath (circleLoop (((ContinuousMap.id M.carrier).restrict (linkExterior S)).comp γ))) =
        g.1 (ofPath (circleLoop γ)) := fun γ =>
    (singularCochainMap_circleLoop _ G₀ γ).symm.trans (congrFun hG₀g _)
  refine ⟨singularCochainMap ℚ ℚ 1 R G₀, cocyclesOn_anti (fun x hx => ?_) 1
    (singularCochainMap_mem_cocyclesOn R hG₀), fun γ => ?_, fun a => ?_⟩
  · show R x ∈ linkExterior S
    by_cases h : ∃ a p, (S a).toFun p = x
    · obtain ⟨a, ⟨u, v⟩, rfl⟩ := h
      have h3 : 3⁻¹ < ‖(v : EuclideanSpace ℝ (Fin 2))‖ := by
        by_contra h3
        have hz : ‖(3 : ℝ) • conj (planeIso (v : EuclideanSpace ℝ (Fin 2)))‖ ≤ 1 := by
          rw [norm_smul, Complex.norm_conj, LinearIsometryEquiv.norm_map,
            Real.norm_of_nonneg (by simp)]
          linarith [not_lt.1 h3]
        obtain ⟨u, rfl⟩ := Circle.homeomorphSphere.surjective u
        refine hx (mem_iUnion.2 ⟨a, (u, (3 : ℝ) • conj (planeIso (v : EuclideanSpace ℝ (Fin 2)))),
          ⟨mem_univ _, mem_closedBall_zero_iff.2 hz⟩,
          congrArg (fun v => (S a).toFun (Circle.homeomorphSphere u, v)) (Subtype.ext ?_)⟩)
        show planeIso.symm (conj (discSqueeze _)) = _
        rw [discSqueeze_of_norm_le (hz.trans (by norm_num)), inv_smul_smul₀ (by norm_num),
          Complex.conj_conj, LinearIsometryEquiv.symm_apply_apply]
      have hv : ‖(v : EuclideanSpace ℝ (Fin 2))‖ ≠ 0 := by linarith
      have hw : ‖‖(v : EuclideanSpace ℝ (Fin 2))‖⁻¹ • (v : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv]
      rw [hR' a u v ⟨_, mem_closedBall_zero_iff.2 hw.le⟩ h3.le rfl]
      exact mem_linkExterior_of_norm hS a hw
    · have h0 : ∀ a p, (S a).toFun p = x → 1 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ :=
        fun a p hp => (h ⟨a, p, hp⟩).elim
      rw [hR x h0]
      exact mem_linkExterior.2 h0
  · rw [singularCochainMap_circleLoop, ← hval γ]
    exact congrArg (fun γ => G₀ (ofPath (circleLoop γ)))
      (ContinuousMap.ext fun u => hR _ (mem_linkExterior.1 (γ u).2))
  · let γ : C(Circle, ↥(linkExterior S)) := (framedMeridian hS a).comp ⟨fun u => u⁻¹, by fun_prop⟩
    have h1 : R.comp ((framedTube (S a)).comp (tubeMeridian 2)) =
        ((ContinuousMap.id M.carrier).restrict (linkExterior S)).comp γ :=
        ContinuousMap.ext fun u => by
      have hd : discSqueeze ((2 : ℝ) * (u : ℂ)) = (3 : ℝ)⁻¹ • ((2 : ℝ) * (u : ℂ)) :=
        discSqueeze_of_norm_le (by simp [Circle.norm_coe])
      have hn : ‖(conjSqueeze ((2 : ℝ) * (u : ℂ)) : EuclideanSpace ℝ (Fin 2))‖ = 2 / 3 := by
        rw [norm_conjSqueeze, hd]
        simp [Circle.norm_coe]
        norm_num
      refine hR' a (Circle.homeomorphSphere 1) (conjSqueeze ((2 : ℝ) * (u : ℂ)))
        ⟨Circle.homeomorphSphere u⁻¹, sphere_subset_closedBall (Circle.homeomorphSphere u⁻¹).2⟩
        ((by norm_num : (3⁻¹ : ℝ) ≤ 2 / 3).trans_eq hn.symm) ?_
      rw [hn]
      show planeIso.symm ((u⁻¹ : Circle) : ℂ) =
        (2 / 3 : ℝ)⁻¹ • planeIso.symm (conj (discSqueeze ((2 : ℝ) * (u : ℂ))))
      rw [hd, ← map_smul, Circle.coe_inv_eq_conj]
      congr 1
      simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
      push_cast
      ring
    rw [singularCochainMap_circleLoop, h1, hval,
      map_circleLoop_of_inv g (γ := framedMeridian hS a) fun _ => rfl]

/-- **Reciprocity for framed circles.**  Let a knot have a positively oriented tube disjoint from
framed circles, let `θ` be a one-cochain which is closed off the tube and `g` a closed one-cochain
on the exterior of the framed circles.  The values of `θ` on the cores times those of `g` on the
meridians add up to minus the value of `g` on the knot times that of `θ` on its meridian. -/
theorem sum_core_mul_framedMeridian
    (hS : Pairwise fun a b => Disjoint (range (S a).toFun) (range (S b).toFun))
    {K : Knot.Link (𝓡 3) M.carrier 1} {U : Knot.Tube K} (hU : U.PreservesOrientation M.orientation)
    (hd : ∀ a, Disjoint (range (S a).toFun) (range (U 0)))
    (g : oneCocycles ↥(linkExterior S) ℚ) {θ : singularCochain M.carrier ℚ 1}
    (hθ : θ ∈ cocyclesOn (knotTube U '' (univ ×ˢ closedBall 0 1))ᶜ 1)
    {κ : C(Circle, ↥(linkExterior S))} (hκ : ∀ u, (κ u : M.carrier) = knotTube U (u, 0)) :
    ∑ a, θ (ofPath (circleLoop ((framedTube (S a)).comp tubeCore))) *
        g.1 (ofPath (circleLoop (framedMeridian hS a))) =
      -(g.1 (ofPath (circleLoop κ)) *
        θ (ofPath (circleLoop ((knotTube U).comp (tubeMeridian 2))))) := by
  have : IsManifold (𝓡 3) 1 M.carrier := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨G, hG, hGE, hGm⟩ := exists_cochain_of_exterior hS g
  have hsub : ∀ a, range (framedTube (S a)) ⊆ range (S a).toFun := fun a => by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, rfl⟩
  have hsubU : range (knotTube U) ⊆ range (U 0) := by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, rfl⟩
  have hO := Manifold.isOrientation_isLocalCycleAt (-M.orientation) (n := 3) (by simp) (by decide)
    fun _ => BoundarylessManifold.isInteriorPoint
  have h := sum_core_mul_meridian hO
    (hO.pullback (p := knotTube U) U.isOpenEmbedding_apply_arg.isLocalHomeomorph)
    (τ := fun a => framedTube (S a)) (ν := knotTube U) (fun a => injective_framedTube (S a))
    U.isOpenEmbedding_apply_arg.injective
    (fun a b hab => (hS hab).mono (hsub a) (hsub b)) (fun a => (hd a).mono (hsub a) hsubU)
    (fun a y hy c hc => isLocalCycleAt_push_framedTube (S a) hU hy hc)
    (mapsOrientation_pullbackOrientation_self hO U.isOpenEmbedding_apply_arg.injective) hG hθ
  have hκ' : (knotTube U).comp tubeCore =
      ((ContinuousMap.id M.carrier).restrict (linkExterior S)).comp κ :=
    ContinuousMap.ext fun u => (hκ u).symm
  rw [hκ', hGE] at h
  simp only [hGm, mul_neg, Finset.sum_neg_distrib] at h
  rw [← h, neg_neg]

end Exterior

end FloerTheory.CobordismDegree

end
