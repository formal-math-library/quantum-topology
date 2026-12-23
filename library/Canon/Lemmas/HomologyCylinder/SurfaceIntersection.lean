/-
The fundamental group and the intersection form of a surface with one boundary circle.
-/
import Canon.Lemmas.AlgebraicTopology.CupIntersection
import Canon.Lemmas.GroupTheory.LieClassUnique
import Canon.Lemmas.HomologyCylinder.JohnsonTensor
import Canon.Lemmas.HomologyCylinder.SurfaceTop
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.SingularHomology.DetectionGenerator
import Canon.Lemmas.SingularHomology.NoncompactVanishing
import Canon.Lemmas.Surface.BoundaryDuality
import Canon.Lemmas.Surface.OneBoundaryType
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.RelativeFundamentalClass

/-!
# The boundary word and the intersection form of `Σ_{g,1}`

The boundary of a surface with one boundary circle is a circle through the base point, the
fundamental group is free on `2 g` generators in which this circle is the surface relator, and the
second homology vanishes.  The intersection form exists: in the classes of such generators it is a
sign times the standard symplectic form, in particular it is unimodular.

## Main results

* `Surface.OneBoundary.exists_boundaryBasis`
* `Surface.OneBoundary.exists_isFundamentalChain`
* `Surface.OneBoundary.exists_isIntersectionForm_symplectic`
* `Surface.OneBoundary.exists_isIntersectionForm_bijective`
* `Surface.OneBoundary.IsIntersectionForm.eq`: uniqueness of the form.
* `Surface.OneBoundary.isJohnsonTensor_iff_pairTensor`: the tensor of an automorphism for given
  form and isomorphism.
-/

open CategoryTheory AlgebraicTopology TopManifold Set Simplicial Opposite

noncomputable section

namespace Surface.OneBoundary

variable {g : ℕ} (S : OneBoundary g)

/-- The fundamental group is free on `2 g` generators in which the boundary circle, started at
the base point, is the surface relator. -/
theorem exists_boundaryBasis :
    ∃ (γ : C(Circle, S.carrier)) (hx : γ 1 = S.basepoint)
      (e : FundamentalGroup S.carrier S.basepoint ≃* FreeGroup (Fin g ⊕ Fin g)),
      Function.Injective γ ∧ range γ = S.boundary ∧
      e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm))) = surfaceRelator g := by
  obtain ⟨γ, hγ, hrange, hx⟩ := S.isOfType.exists_boundaryCircle S.basepoint_mem
  have hb : ∀ z, ¬ IsPlanarAt (γ z) := fun z => by
    have h : γ z ∈ TopManifold.boundary 2 S.carrier := hrange ▸ mem_range_self z
    rwa [S.isOfType.topManifold_boundary_eq_setOf_not_isPlanarAt] at h
  refine ⟨γ, hx, ?_⟩
  generalize S.basepoint = x₀ at hx ⊢
  subst hx
  obtain ⟨e, he⟩ := S.isOfType.exists_mulEquiv_circleClass γ hγ hb
  exact ⟨e, hγ, hrange, he⟩

/-- A free basis of the fundamental group, on the index type of the statements. -/
theorem nonempty_freeGroupBasis :
    Nonempty (FreeGroupBasis (Fin (2 * g)) (FundamentalGroup S.carrier S.basepoint)) := by
  obtain ⟨-, -, e, -⟩ := S.exists_boundaryBasis
  exact ⟨(FreeGroupBasis.ofRepr e).reindex (finSumFinEquiv.trans (finCongr (two_mul g).symm))⟩

/-- A fundamental chain has its boundary on the boundary circle and the fundamental class as its
relative class. -/
theorem IsFundamentalChain.spec {μ : singularChain S.carrier 2} (hμ : S.IsFundamentalChain μ) :
    singularChainBoundary S.carrier 2 μ ∈ singularChainsIn S.carrier S.boundary 1 ∧
      relChainClass S.boundary 2 μ = S.fundamentalClass := by
  obtain ⟨c, hc, hcl, rfl⟩ := hμ
  set d := singularChainLinearEquivFinsupp ℤ (univ : Set S.carrier) 2 c
  set μ := Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.ofHom
      ((ContinuousMap.id S.carrier).restrict univ))).app (op ⦋2⦌)) d
  have hid : (toUniv S.carrier).comp ((ContinuousMap.id S.carrier).restrict univ) =
      ContinuousMap.id _ := by
    ext x
    rfl
  have hcd : ((singularChainMap ℤ (toUniv S.carrier)).f 2).hom
      ((singularChainLinearEquivFinsupp ℤ S.carrier 2).symm μ) = c := by
    rw [singularChainMap_symm_apply]
    have h : singularChainPush 2 (toUniv S.carrier) μ = d := by
      show singularChainPush 2 (toUniv S.carrier)
        (singularChainPush 2 ((ContinuousMap.id S.carrier).restrict univ) d) = d
      rw [← singularChainPush_comp, hid, singularChainPush, Finsupp.lmapDomain_apply]
      exact Finsupp.mapDomain_id
    rw [h]
    exact LinearEquiv.symm_apply_apply _ c
  have htr : toRelativeChain S.boundary 2 μ =
      ((toRelativeChainComplex ℤ univ S.boundary (subset_univ _)).f 2).hom c := by
    rw [toRelativeChain_apply, hcd]
  refine ⟨?_, ?_⟩
  · rw [← toRelativeChain_eq_zero_iff, toRelativeChain_singularChainBoundary, htr]
    exact (isCycle_succ_iff ℤ 1 _).1 hc
  · rw [relChainClass, htr]
    exact hcl

/-- A fundamental chain exists. -/
theorem exists_isFundamentalChain : ∃ μ, S.IsFundamentalChain μ := by
  obtain ⟨z, hz, hcl⟩ := exists_relChainClass_eq S.boundary 1 S.fundamentalClass
  refine ⟨z, ((singularChainMap ℤ (toUniv S.carrier)).f 2).hom
    ((singularChainLinearEquivFinsupp ℤ S.carrier 2).symm z), isCycle_toRelativeChain hz, hcl, ?_⟩
  rw [singularChainMap_symm_apply, LinearEquiv.apply_symm_apply]
  show singularChainPush 2 ((ContinuousMap.id S.carrier).restrict univ)
    (singularChainPush 2 (toUniv S.carrier) z) = z
  rw [← singularChainPush_comp]
  exact Finsupp.mapDomain_id

/-- The fundamental class is indivisible. -/
theorem mul_self_eq_one_of_fundamentalClass_eq_zsmul {k : ℤ}
    {c : relativeHomology ℤ (univ : Set S.carrier) S.boundary (subset_univ _) 2}
    (h : S.fundamentalClass = k • c) : k * k = 1 := by
  have hM := S.isOfType.isTopologicalManifold
  have := S.isOfType.t2Space
  have := S.isOfType.pathConnectedSpace
  obtain ⟨μ, hμ⟩ := S.exists_orientation
  -- an interior point with a plane chart
  obtain ⟨x, hx⟩ : ∃ x : S.carrier, x ∉ S.boundary := S.exists_notMem_boundary
  rcases hM.exists_chart x with ⟨Φ, hΦ⟩ | ⟨Φ, hΦ, h0⟩
  swap
  · exact absurd ⟨Φ, hΦ, h0⟩ hx
  have key := homologyAlong.exists_bijective_smul_singleton_of_isOpenEmbedding ℤ
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Φ.source, S.carrier))
    Φ.open_source.isOpenEmbedding_subtypeVal
    (⟨Φ.source.domRestrict Φ, Φ.isOpenEmbedding_restrict.continuous⟩ :
      C(↥Φ.source, EuclideanSpace ℝ (Fin 2))) Φ.isOpenEmbedding_restrict ⟨x, hΦ⟩
    isClosed_singleton
  rw [finrank_euclideanSpace_fin] at key
  obtain ⟨m, hm⟩ := key
  -- the restriction of the class to that point is a generator
  let xx : ↥(manifoldBoundary 2 S.carrier)ᶜ := ⟨x, hx⟩
  have hBc : IsClosed (manifoldBoundary 2 S.carrier) := by
    show IsClosed (TopManifold.boundary 2 S.carrier)
    obtain ⟨γ, -, -, -, hrange, -⟩ := S.exists_boundaryBasis
    rw [show TopManifold.boundary 2 S.carrier = S.boundary from rfl, ← hrange]
    exact (isCompact_range γ.continuous).isClosed
  let R := relativeHomology.map ℤ (ContinuousMap.id S.carrier)
    (subset_univ (manifoldBoundary 2 S.carrier)) (subset_univ ({x}ᶜ : Set S.carrier))
    (mapsTo_univ _ _) (mapsTo_id_compl_singleton_val xx) 2
  have hspan : Submodule.span ℤ {R.hom S.fundamentalClass} = ⊤ := by
    rw [hμ xx]
    exact LinearMap.span_singleton_apply_eq_top _
      (relativeHomology.bijective_map_val_compl_singleton ℤ hBc xx isClosed_singleton 2).2
      (μ.toFun xx).span_eq_top
  let L : homologyAlong ℤ ({x} : Set S.carrier) 2 ≃ₗ[ℤ] ℤ :=
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ m) hm).symm
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
    (hspan ▸ Submodule.mem_top : L.symm 1 ∈ _)
  have h2 : L (R.hom S.fundamentalClass) = k * L (R.hom c) := by
    rw [h, map_zsmul, map_zsmul, smul_eq_mul]
  have h1 := congrArg L ha
  rw [LinearEquiv.map_smul, L.apply_symm_apply, smul_eq_mul, h2] at h1
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (u := k) (v := a * L (R.hom c))
    (by linear_combination h1) with rfl | rfl <;> rfl

/-- **The intersection form on a boundary basis.**  In free generators in which the boundary is
the surface relator, there is an intersection form which is a sign times the standard symplectic
form, and it is unimodular; the sign is the multiplicity with which the oriented boundary runs
along the circle. -/
theorem exists_isIntersectionForm_symplectic {γ : C(Circle, S.carrier)} (hγ : Function.Injective γ)
    (hrange : range γ = S.boundary) (hx : γ 1 = S.basepoint)
    (e : FundamentalGroup S.carrier S.basepoint ≃* FreeGroup (Fin g ⊕ Fin g))
    (he : e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm))) = surfaceRelator g) :
    ∃ (ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))) (k : ℤ),
      k * k = 1 ∧ S.IsIntersectionForm ω ∧
      (∀ x y, ω (S.homologyClass (e.symm (FreeGroup.of x)))
          (S.homologyClass (e.symm (FreeGroup.of y))) =
        k * symplecticSum (Pi.single x 1) (Pi.single y 1)) ∧
      Function.Bijective ω.flip ∧
      ∃ w : singularChain S.carrier 2,
        singularChainBoundary S.carrier 2 w =
          Finsupp.single (Hurewicz.pathSimplex (FundamentalGroup.circleLoop γ)) 1 ∧
        S.fundamentalClass = k • relChainClass S.boundary 2 w := by
  classical
  have := S.isOfType.t2Space
  have := S.isOfType.pathConnectedSpace
  obtain ⟨μ, hμ⟩ := S.exists_isFundamentalChain
  obtain ⟨hμS, hμc⟩ := IsFundamentalChain.spec S hμ
  obtain ⟨k, A, hk, ⟨w, hw, hclass⟩, hA⟩ := exists_dual_cocycles γ hγ hx S.subsingleton_homology_two e he
    (μ := μ) (hrange ▸ hμS) fun j w hw hrel => by
      rw [hrange] at hw hrel
      exact S.mul_self_eq_one_of_fundamentalClass_eq_zsmul (hμc ▸ hrel)
  let b : FreeGroupBasis (Fin g ⊕ Fin g) (FundamentalGroup S.carrier S.basepoint) :=
    FreeGroupBasis.ofRepr e
  let E := LinearEquiv.ofBijective (S.basisClass b) (basisClass_bijective b)
  let σ : LinearMap.BilinForm ℤ ((Fin g ⊕ Fin g) →₀ ℤ) :=
    LinearMap.mk₂ ℤ (fun v w => k * symplecticSum ⇑v ⇑w)
      (fun v v' w => by
        simp only [symplecticSum, Finsupp.coe_add, Pi.add_apply, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring)
      (fun c v w => by
        simp only [symplecticSum, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring)
      (fun v w w' => by
        simp only [symplecticSum, Finsupp.coe_add, Pi.add_apply, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring)
      (fun c v w => by
        simp only [symplecticSum, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring)
  let ω := σ.compl₁₂ E.symm.toLinearMap E.symm.toLinearMap
  have hE : ∀ v, ∑ x, v x • S.homologyClass (b x) = E v := fun v => by
    conv_rhs => rw [← Finsupp.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finsupp.smul_single_one, LinearEquiv.map_smul]
    exact (congrArg (v x • ·) (basisClass_single b x).symm).trans (int_smul_eq_zsmul _ _ _).symm
  have hω : ∀ v w, ω (E v) (E w) = k * symplecticSum ⇑v ⇑w := fun v w => by
    show σ (E.symm (E v)) (E.symm (E w)) = _
    rw [E.symm_apply_apply, E.symm_apply_apply]
    rfl
  have hgenE : ∀ x, S.homologyClass (e.symm (FreeGroup.of x)) = E (Finsupp.single x 1) :=
    fun x => (basisClass_single b x).symm
  refine ⟨ω, k, hk, ⟨μ, hμ, fun a c => ?_⟩, fun x y => ?_, ?_, w, hw,
    hμc.symm.trans (hrange ▸ hclass)⟩
  · refine ⟨A ⇑(E.symm a), A ⇑(E.symm c), hrange ▸ (hA _).1, hrange ▸ (hA _).1, ?_, ?_, ?_⟩
    · refine ((hA _).2.1.trans ?_).symm
      exact (hE (E.symm a)).trans (E.apply_symm_apply a)
    · refine ((hA _).2.1.trans ?_).symm
      exact (hE (E.symm c)).trans (E.apply_symm_apply c)
    · exact ((hA _).2.2 _).symm
  · rw [hgenE, hgenE, hω, Finsupp.single_eq_pi_single, Finsupp.single_eq_pi_single]
  · refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun φ => ?_⟩
    · obtain ⟨w, rfl⟩ := E.surjective c
      suffices hw : w = 0 by rw [hw, map_zero]
      have hval : ∀ x, k * symplecticSum (Pi.single x 1) ⇑w = 0 := fun x => by
        have h := LinearMap.congr_fun hc (E (Finsupp.single x 1))
        rw [LinearMap.BilinForm.flip_apply, hω, Finsupp.single_eq_pi_single] at h
        exact h
      have hk0 : k ≠ 0 := fun h => by simp [h] at hk
      ext (i | i)
      · have h := (mul_eq_zero.1 (hval (Sum.inr i))).resolve_left hk0
        rw [symplecticSum, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at h
        simpa using h
      · have h := (mul_eq_zero.1 (hval (Sum.inl i))).resolve_left hk0
        rw [symplecticSum, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at h
        simpa using h
    · refine ⟨E (Finsupp.equivFunOnFinite.symm
        (dualVector k fun x => φ (E (Finsupp.single x 1)))), ?_⟩
      refine LinearMap.ext fun a => ?_
      obtain ⟨v, rfl⟩ := E.surjective a
      refine LinearMap.congr_fun (g := φ.comp E.toLinearMap)
        (f := (ω.flip _).comp E.toLinearMap) ?_ v
      refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
      show ω (E (Finsupp.single x 1)) (E _) = φ (E (Finsupp.single x 1))
      rw [hω, Finsupp.single_eq_pi_single,
        Finsupp.coe_equivFunOnFinite_symm, symplecticSum_single_dualVector hk]

/-- The values of the intersection form on a boundary basis: a sign times the standard
symplectic matrix. -/
theorem symplecticSum_single_apply (i j : Fin g) :
    symplecticSum (Pi.single (Sum.inl i) 1) (Pi.single (Sum.inr j) 1) =
        (if i = j then 1 else 0 : ℤ) ∧
      symplecticSum (Pi.single (Sum.inr j) 1) (Pi.single (Sum.inl i) 1) =
        (if i = j then -1 else 0 : ℤ) ∧
      symplecticSum (Pi.single (Sum.inl i) (1 : ℤ)) (Pi.single (Sum.inl j) 1) = 0 ∧
      symplecticSum (Pi.single (Sum.inr i) (1 : ℤ)) (Pi.single (Sum.inr j) 1) = 0 := by
  classical
  by_cases h : i = j
  · subst h
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [symplecticSum, Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
      simp
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [symplecticSum, Finset.sum_eq_zero fun l _ => by
        by_cases hl : l = i
        · subst hl; simp [h]
        · simp [hl]]
      all_goals simp [h]

/-- A unimodular intersection form exists. -/
theorem exists_isIntersectionForm_bijective :
    ∃ ω, S.IsIntersectionForm ω ∧ Function.Bijective ω.flip := by
  obtain ⟨γ, hx, e, hγ, hrange, he⟩ := S.exists_boundaryBasis
  obtain ⟨ω, k, -, hω, -, hbij, -⟩ := S.exists_isIntersectionForm_symplectic hγ hrange hx e he
  exact ⟨ω, hω, hbij⟩

variable {S}

/-- The form does not depend on the fundamental chain or on the dual cocycles: for every such
chain and relative cocycles, the intersection number of the dual classes is the value of the cup
product. -/
theorem IsIntersectionForm.apply_cup
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hω : S.IsIntersectionForm ω) {μ : singularChain S.carrier 2} (hμ : S.IsFundamentalChain μ)
    {α β : singularCochain S.carrier ℤ 1} (hα : α ∈ relativeCocycles ℤ S.carrier ℤ S.boundary 1)
    (hβ : β ∈ relativeCocycles ℤ S.carrier ℤ S.boundary 1) :
    ω (cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
        ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm (capChain 1 1 2 α μ)))
      (cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
        ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm (capChain 1 1 2 β μ))) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1 α β) μ := by
  obtain ⟨μ', hμ', h⟩ := hω
  obtain ⟨hμS, hμc⟩ := IsFundamentalChain.spec S hμ
  obtain ⟨hμS', hμc'⟩ := IsFundamentalChain.spec S hμ'
  obtain ⟨α', β', hα', hβ', ha, hb, e⟩ := h
    (cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
      ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm (capChain 1 1 2 α μ)))
    (cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
      ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm (capChain 1 1 2 β μ)))
  rw [e]
  exact linearCombination_cochainCup_eq_of_cycleClass_eq hα' hβ' hα hβ hμS' hμS
    (hμc'.trans hμc.symm) ha.symm hb.symm

/-- The intersection form is unique. -/
theorem IsIntersectionForm.eq
    {ω ω' : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hω : S.IsIntersectionForm ω) (hω' : S.IsIntersectionForm ω') : ω' = ω := by
  obtain ⟨μ, hμ, h⟩ := hω'
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  obtain ⟨α, β, hα, hβ, rfl, rfl, e⟩ := h a b
  rw [e, hω.apply_cup hμ hα hβ]

open scoped TensorProduct

variable {X : Type} {b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint)} {k : ℕ}
  {σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
    (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 1))}
  {τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
    Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)}

/-- The Johnson homomorphism of an automorphism is unique. -/
theorem IsJohnsonHom.eq {τ' : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)}
    (h : S.IsJohnsonHom k σ τ) (h' : S.IsJohnsonHom k σ τ') : τ = τ' := by
  refine AddMonoidHom.ext fun c => ?_
  obtain ⟨x, rfl⟩ := S.homologyClass_surjective c
  exact Additive.toMul.injective (Subtype.ext (mul_right_cancel ((h x).symm.trans (h' x))))

/-- The tensor of an automorphism, for its Johnson homomorphism, the intersection form and the
isomorphism of the basis, is the tensor of these with the sign `(-1) ^ k`. -/
theorem isJohnsonTensor_iff_pairTensor
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    {Φ : Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) ≃+
      FreeLieAlgebra.gradedPart ℤ X (k + 1)}
    (hτ : S.IsJohnsonHom k σ τ) (hI : S.IsIntersectionForm ω) (hL : b.IsLieClassEquiv k Φ)
    (t : (X →₀ ℤ) ⊗[ℤ] FreeLieAlgebra ℤ X) :
    S.IsJohnsonTensor b k σ t ↔ S.IsJohnsonPairTensor b ω Φ τ ((-1 : ℤ) ^ k • t) := by
  have hs : ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  constructor
  · rintro ⟨τ', ω', Φ', hτ', hI', hL', hr, hc⟩
    rw [hτ'.eq hτ, hI.eq hI', hL'.eq hL] at hc
    refine ⟨⟨hI, hL⟩, Submodule.smul_mem _ _ hr, fun h => ?_⟩
    rw [map_zsmul, map_zsmul, hc h, smul_smul, hs, one_smul]
  · rintro ⟨-, hr, hc⟩
    refine ⟨τ, ω, Φ, hτ, hI, hL, ?_, fun h => ?_⟩
    · rcases neg_one_pow_eq_or ℤ k with e | e
      · simpa [e] using hr
      · rw [e, neg_one_zsmul] at hr
        exact neg_mem_iff.1 hr
    · rw [← hc h, map_zsmul, map_zsmul, smul_smul, hs, one_smul]

end Surface.OneBoundary

end
