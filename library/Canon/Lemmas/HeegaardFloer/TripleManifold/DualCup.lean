/-
The cup products of the classes of dual maps are the intersection numbers of the circles.
-/
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.BordismPresentation.Signature.Model.TorusDegree
import Canon.Lemmas.BordismPresentation.Signature.Model.TorusForm
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.IntersectionForm
import Canon.Lemmas.HeegaardFloer.TripleManifold.DualMap
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Lemmas.FurtherNotions.PantsBundle.Duality

/-!
# Cup products of dual maps

On a closed Riemann surface let `u` be the dual map of an embedded circle `γ` which another embedded
circle crosses once.  The cup product of the real class of `u` with the class of a map `v` to the
circle is minus the degree of `v` along `γ`.  This holds for the dual map of the crossing circle, by
the local degree of `(u, v)` at the crossing, and for a map that is constant on `γ`, when `(u, v)`
misses a point of the torus.

## Main definitions

* `FloerAnalysis.TripleManifold.realClass`: the real class of a class of maps to the circle.

## Main results

* `FloerAnalysis.TripleManifold.IsDualMap.cupOn_eq_algebraicIntersection`: two dual maps.
* `FloerAnalysis.TripleManifold.IsDualMap.cupOn_realClass`: the cup product is minus the degree.
-/

open Set Function Filter Module Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily
open AlgebraicTopology BordismPresentation.SignatureLayer Manifold
open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FloerAnalysis.TripleManifold

open FloerTheory.AbsoluteGrading hiding circleClass circleClass_apply

variable {S : Type} [TopologicalSpace S] {w : singularChain S (1 + 1)}

/-- Classes pulled back along a map that makes the cycle bound have the cup product zero. -/
theorem cupOn_map_eq_zero (hw0 : singularChainBoundary S (1 + 1) w = 0) {Y : Type}
    [TopologicalSpace Y] (f : C(S, Y)) (hf : ∃ c, singularChainBoundary Y (1 + 1 + 1) c =
      singularChainPush (1 + 1) f w) (x y : singularCohomologyB ℝ Y ℝ 1) :
    cupOn hw0 (singularCohomologyB.map ℝ ℝ 1 f x) (singularCohomologyB.map ℝ ℝ 1 f y) = 0 := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq y
  rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk, cupOn_mk]
  have h := singularCochainMap_cochainCupAux (R := ℝ) (LinearMap.mul ℝ ℝ) 1 1 (1 + 1) f φ.1 ψ.1
  refine (congrArg (fun θ => Finsupp.linearCombination ℤ θ w) h.symm).trans
    ((linearCombination_singularCochainMap_eq (R := ℝ) (1 + 1) f _ w).trans ?_)
  obtain ⟨c, hc⟩ := hf
  exact (linearCombination_eq_of_homologous (μ' := 0)
    (cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ) φ.2 ψ.2) ⟨c, by rw [hc, sub_zero]⟩).trans
      (map_zero _)

/-- Two maps to the circle which never take two values together have the cup product zero. -/
theorem cupOn_circleClass_eq_zero (hw0 : singularChainBoundary S (1 + 1) w = 0)
    {u v : C(S, UnitAddCircle)} {α β : UnitAddCircle} (h : ∀ x, u x = α → v x ≠ β) :
    cupOn hw0 (circleClass u) (circleClass v) = 0 := by
  let f : C(S, FlatTorus 2) := FlatTorus.ofProd.comp (u.prodMk v)
  set y : FlatTorus 2 := FlatTorus.ofProd (α, β)
  have hf : ∀ x, f x ≠ y := fun x hx => h x (congrArg (fun t => (FlatTorus.toProd t).1) hx)
    (congrArg (fun t => (FlatTorus.toProd t).2) hx)
  have hcf : singularChainBoundary (FlatTorus 2) 2 (singularChainPush 2 f w) = 0 := by
    rw [singularChainBoundary_singularChainPush, hw0, map_zero]
  obtain ⟨k, c, hc⟩ := exists_boundary_eq_sub_zsmul_flatTorus hcf
  have hk : k = 0 := by
    by_contra hk
    refine IsLocalCycleAt.zsmul_not_homologousRel_zero (d := 1) finrank_euclideanSpace_fin
      (isInteriorPoint_flatTorus y)
      ((isFundamentalCycle_iff.1 FlatTorus.isFundamentalCycle_fundamentalCycle).2.2 _
        (isInteriorPoint_flatTorus y)) hk
        ⟨c, -singularChainPush 2 f w, Submodule.neg_mem _
          (singularChainPush_mem_singularChainsIn_of_forall _ f hf _), ?_⟩
    rw [hc]
    abel
  rw [hk, zero_smul, sub_zero] at hc
  have h₁ : circleClass u = singularCohomologyB.map ℝ ℝ 1 f (FlatTorus.windingClassOne ℝ) := by
    rw [show u = fstMap.comp (u.prodMk v) from rfl, circleClass_comp, circleClass_fst,
      show u.prodMk v = FlatTorus.toProd.comp f from rfl, singularCohomologyB.map_comp]
    rfl
  have h₂ : circleClass v = singularCohomologyB.map ℝ ℝ 1 f (FlatTorus.windingClassTwo ℝ) := by
    rw [show v = sndMap.comp (u.prodMk v) from rfl, circleClass_comp, circleClass_snd,
      show u.prodMk v = FlatTorus.toProd.comp f from rfl, singularCohomologyB.map_comp]
    rfl
  rw [h₁, h₂]
  exact cupOn_map_eq_zero hw0 f ⟨c, hc⟩ _ _

/-- The maps to `ℝ / ℤ` are those to the unit circle. -/
def unitMapEquiv : C(S, UnitAddCircle) ≃+ Additive C(S, Circle) where
  toFun u := .ofMul (unitMap u)
  invFun f :=
    ((AddCircle.homeomorphCircle one_ne_zero).symm : C(Circle, UnitAddCircle)).comp f.toMul
  left_inv u := ContinuousMap.ext fun x => by
    exact (congrArg _ (AddCircle.homeomorphCircle_apply one_ne_zero _).symm).trans
      ((AddCircle.homeomorphCircle one_ne_zero).symm_apply_apply _)
  right_inv f := congrArg Additive.ofMul (ContinuousMap.ext fun x => by
    exact (AddCircle.homeomorphCircle_apply one_ne_zero _).symm.trans
      ((AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply _))
  map_add' u v := congrArg Additive.ofMul (ContinuousMap.ext fun x => AddCircle.toCircle_add _ _)

/-- The angle of a real number, as a fraction of the whole turn. -/
theorem toCircle_div (r : ℝ) :
    AddCircle.toCircle ((r / (2 * π) : ℝ) : UnitAddCircle) = Circle.exp r := by
  rw [AddCircle.toCircle_apply_mk]
  congr 1
  field_simp

/-- The class of a map with a logarithm is zero. -/
theorem circleClass_eq_zero_of_isNull {u : C(S, UnitAddCircle)} (h : IsNull (unitMap u)) :
    circleClass u = 0 := by
  obtain ⟨F, hF⟩ := h
  refine (circleClass_eq_of_lift (g := 0) ⟨fun x => F x / (2 * π), by fun_prop⟩ fun x =>
    AddCircle.injective_toCircle one_ne_zero ((hF x).trans
      ((toCircle_div _).symm.trans (congrArg _ (zero_add _).symm)))).symm.trans ?_
  simpa using circleClass_add (X := S) 0 0 0 0

/-- The class in real cohomology of a class of maps to the circle. -/
def realClass : H1 S →ₗ[ℤ] singularCohomologyB ℝ S ℝ 1 :=
  (QuotientAddGroup.lift _ ((AddMonoidHom.mk' circleClass fun u v => by
    simpa using circleClass_add u v 1 1).comp (unitMapEquiv (S := S)).symm.toAddMonoidHom)
    fun f hf => by
      obtain ⟨u, rfl⟩ := unitMapEquiv.surjective f
      exact (congrArg circleClass (unitMapEquiv.symm_apply_apply u)).trans
        (circleClass_eq_zero_of_isNull hf)).toIntLinearMap

/-- The real class of a map. -/
theorem realClass_cls_unitMap (u : C(S, UnitAddCircle)) :
    realClass (cls (unitMap u)) = circleClass u :=
  congrArg circleClass (unitMapEquiv.symm_apply_apply u)

variable [ChartedSpace ℂ S] [RiemannSurface S] {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  {γ δ : Circle → S} {u v : C(S, UnitAddCircle)}

/-- The dual maps of two circles that meet in one point, where the second crosses the first from
the right to the left, have the cup product one. -/
theorem IsDualMap.cupOn_eq_one (hu : IsDualMap γ u) (hv : IsDualMap δ v)
    (hoS : ∀ p, oS.toFun p = PlanarDomain.complexOrientation)
    (hw : Manifold.IsFundamentalCycle oS w) (hw0 : singularChainBoundary S (1 + 1) w = 0)
    {s t : Circle} (h : γ s = δ t) (honce : ∀ x ∈ range γ ∩ range δ, x = γ s)
    (hpos : 0 < (conj (velocity γ s) * velocity δ t).im) :
    cupOn hw0 (circleClass u) (circleClass v) = 1 := by
  obtain ⟨τ, k, hk, hτ, huτ, hτd, hτv⟩ := hu.exists_lift s
  obtain ⟨τ', k', hk', hτ', hvτ, hτd', hτv'⟩ := hv.exists_lift t
  rw [← h] at hτ' hvτ hτd' hτv'
  let F : S → EuclideanSpace ℝ (Fin 2) := fun x => !₂[τ x, τ' x]
  have hF : (FlatTorus.ofProd.comp (u.prodMk v) : S → FlatTorus 2) =ᶠ[𝓝 (γ s)]
      FlatTorus.proj ∘ F := by
    filter_upwards [huτ, hvτ] with x h1 h2
    refine funext fun i => ?_
    fin_cases i
    · exact h1
    · exact h2
  let e : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp <|
      ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ]
  have he : ∀ p, e p = !₂[p.1, p.2] := fun p => by
    ext i
    fin_cases i <;> rfl
  have hFe : F = e ∘ fun x => (τ x, τ' x) := funext fun x => (he (τ x, τ' x)).symm
  have hpr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (fun x => (τ x, τ' x)) (γ s) :=
    hτd.prodMk_space hτd'
  have hed : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e p := fun p =>
    e.differentiableAt.mdifferentiableAt
  have hFd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) F (γ s) := hFe ▸ (hed _).comp _ hpr
  let dF : ℂ → EuclideanSpace ℝ (Fin 2) := fun v => mfderiv 𝓘(ℝ, ℂ) (𝓡 2) F (γ s) v
  have hFv : ∀ v : ℂ, dF v =
      !₂[k * (conj (velocity γ s) * v).im, k' * (conj (velocity δ t) * v).im] := fun v => by
    have h1 : ∀ i, dF v i =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun x => F x i) (γ s) v := fun i => by
      let q : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
      have h2 := mfderiv_comp_apply (γ s) (g := q) q.differentiableAt.mdifferentiableAt hFd v
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h2
      exact h2.symm
    ext i
    fin_cases i
    · exact (h1 0).trans (hτv v)
    · exact (h1 1).trans (hτv' v)
  have hFo : oS.PreservesAt (Manifold.Orientation.euclidean 2) F (γ s) := by
    refine Manifold.Orientation.preservesAt_of_basis_det_pos Complex.finrank_real_complex
      finrank_euclideanSpace_fin Complex.basisOneI (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      ((hoS _).trans (Basis.orientation_reindex _ _).symm) (Basis.orientation_reindex _ _).symm ?_
    have hd : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det (fun i => dF (Complex.basisOneI i)) =
        k * k' * (conj (velocity γ s) * velocity δ t).im := by
      simp only [hFv, Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply]
      simp
      ring
    exact lt_of_lt_of_eq (mul_pos (mul_pos hk hk') hpos) hd.symm
  have hpd : MDifferentiableAt (𝓡 2) (𝓡 2) (FlatTorus.proj : EuclideanSpace ℝ (Fin 2) → FlatTorus 2)
    (F (γ s)) := (FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero
  refine cupValue_eq_one hw hw0 (fun φ ψ => ?_) u v (γ s) BoundarylessManifold.isInteriorPoint
    ((hpd.comp _ hFd).congr_of_eventuallyEq hF)
    (((FlatTorus.preserves_proj 2 _).comp hFo hpd hFd).congr_of_eventuallyEq hF.symm)
    fun y h1 h2 => ?_
  · rw [cupOn_mk, cochainCup_eq_cochainCupAux]
  · refine honce y ⟨(hu.eq_half_iff y).1 ?_, (hv.eq_half_iff y).1 ?_⟩
    · rw [h1, hu.eq_half_iff]
      exact mem_range_self s
    · rw [h2, hv.eq_half_iff, h]
      exact mem_range_self t

/-- **The cup product of the dual maps of two circles that meet once** is their intersection
number. -/
theorem IsDualMap.cupOn_eq_algebraicIntersection (hu : IsDualMap γ u) (hv : IsDualMap δ v)
    (hoS : ∀ p, oS.toFun p = PlanarDomain.complexOrientation)
    (hw : Manifold.IsFundamentalCycle oS w) (hw0 : singularChainBoundary S (1 + 1) w = 0)
    (hγ : Function.Injective γ) (hδ : Function.Injective δ) {p : S} (hp : range γ ∩ range δ = {p})
    (htr : ∀ s t, γ s = δ t → crossingSign γ δ s t ≠ 0) :
    cupOn hw0 (circleClass u) (circleClass v) = (algebraicIntersection γ δ : ℝ) := by
  obtain ⟨⟨s, hs⟩, t, ht⟩ : p ∈ range γ ∩ range δ := hp ▸ rfl
  have hst : γ s = δ t := hs.trans ht.symm
  have honce : ∀ x ∈ range γ ∩ range δ, x = γ s := fun x hx => (hp ▸ hx).trans hs.symm
  have hset : {q : Circle × Circle | γ q.1 = δ q.2} = {(s, t)} := by
    ext q
    refine ⟨fun h : γ q.1 = δ q.2 => ?_, fun h => by rw [mem_singleton_iff.1 h]; exact hst⟩
    have h' := honce _ ⟨mem_range_self q.1, q.2, h.symm⟩
    exact Prod.ext (hγ h') (hδ ((h.symm.trans h').trans hst))
  rw [algebraicIntersection, hset, finsum_mem_singleton]
  rcases lt_trichotomy (conj (velocity γ s) * velocity δ t).im 0 with h | h | h
  · have h' : 0 < (conj (velocity δ t) * velocity γ s).im := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
      linarith
    rw [← FurtherNotions.PantsBundle.cupOn_isAlt.neg_eq, hv.cupOn_eq_one hu hoS hw hw0 hst.symm
      (fun x hx => (honce x hx.symm).trans hst) h', crossingSign, sign_neg h]
    simp
  · exact absurd (by rw [crossingSign, h, sign_zero]; rfl) (htr s t hst)
  · rw [hu.cupOn_eq_one hv hoS hw hw0 hst honce h, crossingSign, sign_pos h]
    simp

/-- A class of degree zero along a circle has a map that is constant on the circle. -/
theorem exists_eq_zero_on_of_degree_eq_zero [CompactSpace S]
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) {y : H1 S}
    (hy : degree (circleMap hγ) y = 0) :
    ∃ v : C(S, UnitAddCircle), cls (unitMap v) = y ∧ ∀ s, v (γ s) = 0 := by
  obtain ⟨f, rfl⟩ := cls_surjective y
  obtain ⟨v, hv⟩ := unitMapEquiv.surjective (.ofMul f)
  obtain rfl : unitMap v = f := hv
  obtain ⟨F, hF⟩ := isNull_iff_degree_eq_zero.2 hy
  obtain ⟨G, hG⟩ := F.exists_extension
    (hγ.isEmbedding.continuous.isClosedEmbedding hγ.isEmbedding.injective)
  let g : C(S, UnitAddCircle) := ⟨fun x => ((G x / (2 * π) : ℝ) : UnitAddCircle), by fun_prop⟩
  refine ⟨v - g, ?_, fun s => sub_eq_zero.2
    (AddCircle.injective_toCircle one_ne_zero ((hF s).trans ?_))⟩
  · have h : cls (unitMap (v - g)) = cls (unitMap v) - cls (unitMap g) :=
      congrArg (fun f => (QuotientAddGroup.mk f : H1 S)) (map_sub unitMapEquiv v g)
    exact h.trans (sub_eq_self.2 (cls_eq_zero_iff.2 ⟨G, fun x => toCircle_div _⟩))
  · rw [← hG]
    exact (toCircle_div _).symm

/-- **The cup product with the class of a dual map is minus the degree** along the circle, if an
embedded circle crosses it once. -/
theorem IsDualMap.cupOn_realClass [CompactSpace S] (hu : IsDualMap γ u)
    (hoS : ∀ p, oS.toFun p = PlanarDomain.complexOrientation)
    (hw : Manifold.IsFundamentalCycle oS w) (hw0 : singularChainBoundary S (1 + 1) w = 0)
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ) {p : S} (hp : range γ ∩ range δ = {p})
    (htr : ∀ s t, γ s = δ t → crossingSign γ δ s t ≠ 0) (x : H1 S) :
    cupOn hw0 (circleClass u) (realClass x) = -(degree (circleMap hγ) x : ℝ) := by
  obtain ⟨v, hv⟩ := exists_isDualMap hδ
  have hzero : ∀ y, degree (circleMap hγ) y = 0 → cupOn hw0 (circleClass u) (realClass y) = 0 :=
    fun y hy => by
      obtain ⟨v, rfl, hv⟩ := exists_eq_zero_on_of_degree_eq_zero hγ hy
      rw [realClass_cls_unitMap]
      refine cupOn_circleClass_eq_zero hw0 (α := ((1 / 2 : ℝ) : UnitAddCircle))
        (β := ((1 / 2 : ℝ) : UnitAddCircle)) fun x hx h => ?_
      obtain ⟨s, rfl⟩ := (hu.eq_half_iff x).1 hx
      rw [hv, eq_comm, AddCircle.coe_eq_zero_iff] at h
      obtain ⟨n, hn⟩ := h
      have h2 : (2 * n : ℤ) = 1 := by
        rw [zsmul_one] at hn
        exact_mod_cast (by linarith : (2 * n : ℝ) = 1)
      omega
  set e := algebraicIntersection γ δ
  have he : e * e = 1 := algebraicIntersection_mul_self_of_meet_once hγ.isEmbedding.injective
    hδ.isEmbedding.injective hp htr
  have hV : degree (circleMap hγ) (cls (unitMap v)) = -e :=
    (hv.isDualClass hδ γ hγ fun s t h h0 => htr t s h.symm (by
      rw [Reflection.crossingSign_swap, h0, neg_zero])).trans (algebraicIntersection_swap _ _)
  have h3 := hzero (x + (e * degree (circleMap hγ) x) • cls (unitMap v)) (by
    rw [map_add, map_smul, smul_eq_mul, hV]
    linear_combination -(degree (circleMap hγ) x) * he)
  rw [map_add, map_smul, map_add, realClass_cls_unitMap, map_zsmul,
    hu.cupOn_eq_algebraicIntersection hv hoS hw hw0 hγ.isEmbedding.injective
      hδ.isEmbedding.injective hp htr, zsmul_eq_mul] at h3
  have he' : (e : ℝ) * e = 1 := by exact_mod_cast he
  push_cast at h3
  linear_combination h3 - (degree (circleMap hγ) x : ℝ) * he'

end FloerAnalysis.TripleManifold
