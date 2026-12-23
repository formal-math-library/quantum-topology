/-
The abelianised group of a link on the class of a further knot.
-/
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.FurtherProofs.RationalSurgery.Alexander.LinkAbelianization
import Canon.Lemmas.FurtherProofs.RationalSurgery.Knot.PeripheralLoops

/-!
# Linking numbers in the abelianised group of a link

Let `ψ` send the meridians of a link of the 3-sphere to the standard basis.  On the class of a
further knot it takes the vector of the linking numbers of that knot with the components.

## Main results

* `FurtherProofs.IntegralGamma.monoidHom_ext_toAdd`
* `FurtherProofs.IntegralGamma.toAdd_monoidHom_eq_sphereLinkingNumber`
-/

noncomputable section

open FundamentalGroup Knot Knot.Tube FurtherProofs.RationalSurgery.Knot.Tube Set
open scoped Manifold ContDiff unitInterval
open Metric (sphere)

namespace FurtherProofs.RationalSurgery.IntegralGamma

open FurtherProofs.RationalSurgery

@[reducible] private def S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {K : Link (𝓡 3) S3 n} {x : K.complement}

/-- Homomorphisms of the group of a link to a commutative group agree if they agree on elements
whose images in `ℤⁿ` are the standard basis. -/
theorem monoidHom_ext_toAdd {A : Type*} [CommGroup A]
    {ψ : FundamentalGroup K.complement x →* Multiplicative (Fin n → ℤ)}
    (hψ : ψ.ker = commutator (FundamentalGroup K.complement x))
    {w w' : FundamentalGroup K.complement x →* A} (g : Fin n → FundamentalGroup K.complement x)
    (hg : ∀ i, ψ (g i) = Multiplicative.ofAdd (Pi.single i 1)) (h : ∀ i, w (g i) = w' (g i)) :
    w = w' := by
  ext a
  obtain ⟨b, hb, hb'⟩ : ∃ b, ψ b = ψ a ∧ ∀ v : FundamentalGroup K.complement x →* A,
      v b = ∏ i, v (g i) ^ (ψ a).toAdd i := by
    refine ⟨(List.ofFn fun i => g i ^ (ψ a).toAdd i).prod, ?_, fun v => ?_⟩
    · rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
      refine Multiplicative.toAdd.injective ?_
      simp only [Function.comp_apply, map_zpow, hg, toAdd_prod, toAdd_zpow, toAdd_ofAdd]
      exact (Finset.univ_sum_single ((ψ a).toAdd)).symm ▸ Finset.sum_congr rfl fun i _ => by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
    · rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
      simp
  have hker : b⁻¹ * a ∈ commutator (FundamentalGroup K.complement x) := by
    rw [← hψ, MonoidHom.mem_ker, map_mul, map_inv, hb, inv_mul_cancel]
  have key : ∀ v : FundamentalGroup K.complement x →* A, v a = v b := fun v => by
    have h' := MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker v hker)
    rw [map_mul, map_inv, inv_mul_eq_one] at h'
    exact h'.symm
  rw [key w, key w', hb', hb']
  exact Finset.prod_congr rfl fun i _ => by rw [h i]

/-- A tube of a link, without its last solid torus. -/
theorem exists_tube_castSucc {M : Link (𝓡 3) S3 (n + 1)} (T : Tube M) :
    ∃ T' : Tube (M.sublink Fin.castSuccEmb), ∀ i, T' i = T i.castSucc :=
  ⟨{ toFun := fun i => T i.castSucc
     contMDiff' := fun i => T.contMDiff i.castSucc
     periodic' := fun i => T.periodic i.castSucc
     mfderiv_injective' := fun i => T.mfderiv_injective i.castSucc
     injective' := fun _ _ _ _ _ _ h =>
       ⟨Fin.castSucc_injective n (T.injective h).1, (T.injective h).2⟩
     core' := fun i => T.core i.castSucc }, fun _ => rfl⟩

/-- **The class of a further knot.**  Its coordinates are the linking numbers with the components
of the link. -/
theorem toAdd_monoidHom_eq_sphereLinkingNumber {M : Link (𝓡 3) S3 (n + 1)}
    (hM : ∀ i t, M i.castSucc t = K i t)
    {ψ : FundamentalGroup K.complement x →* Multiplicative (Fin n → ℤ)}
    (hψk : ψ.ker = commutator (FundamentalGroup K.complement x))
    (hψ : ∀ i g, K.IsMeridian i g → ψ g = Multiplicative.ofAdd (Pi.single i 1))
    {y : K.complement} (l : Path y y)
    (hl : ∀ s : I, (l s : S3) = M (Fin.last n) (2 * Real.pi * s)) (δ : Path y x) (i : Fin n) :
    (ψ (fundamentalGroupMulEquivOfPath δ (fromPath (Path.Homotopic.Quotient.mk l)))).toAdd i =
      M.sphereLinkingNumber i.castSucc (Fin.last n) := by
  obtain rfl : K = M.sublink Fin.castSuccEmb := Link.ext fun i t => (hM i t).symm
  have := (M.sublink Fin.castSuccEmb).pathConnectedSpace_complement_sphere
  obtain ⟨T, -, hT, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere M isOpen_univ (subset_univ _)
  obtain ⟨T', hT'⟩ := exists_tube_castSucc T
  have hTo : T'.PreservesOrientation (Manifold.sphereOrientation 3) := fun j => by
    rw [hT']
    exact hT j.castSucc
  let q : ∀ k, Path (T'.basePoint k) x := fun k => PathConnectedSpace.somePath _ _
  -- the coordinate is read in the complement of the component
  let f := (M.sublink Fin.castSuccEmb).complementInclusion i
  let μ := (T'.torusLoop i 1 0).map f.continuous
  obtain ⟨φ, -, -, hφ⟩ := T.exists_monoidHom_ker_eq_commutator_sphere i.castSucc μ fun s => by
    rw [← hT']
    exact T'.coe_torusLoop_one_zero i s
  let p := ((q i).map f.continuous).symm
  have key : (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) i)).comp ψ =
      φ.comp ((fundamentalGroupMulEquivOfPath p).toMonoidHom.comp (FundamentalGroup.map f x)) := by
    refine monoidHom_ext_toAdd hψk
      (fun k => fundamentalGroupMulEquivOfPath (q k) (T'.meridianClass k))
      (fun k => hψ k _ ⟨T', hTo, q k, rfl⟩) fun k => ?_
    show Multiplicative.ofAdd ((ψ _).toAdd i) =
      φ (fundamentalGroupMulEquivOfPath p (FundamentalGroup.map f x _))
    rw [hψ k _ ⟨T', hTo, q k, rfl⟩, toAdd_ofAdd, map_fundamentalGroupMulEquivOfPath]
    by_cases h : k = i
    · subst h
      rw [Pi.single_eq_same, fundamentalGroupMulEquivOfPath_symm_apply]
      exact hφ.symm
    · rw [Pi.single_eq_of_ne (Ne.symm h),
        (M.sublink Fin.castSuccEmb).map_complementInclusion_meridianClass_of_ne T' h,
        map_one, map_one]
      exact (map_one φ).symm
  have h := congrArg (fun v => (v (fundamentalGroupMulEquivOfPath δ
    (fromPath (Path.Homotopic.Quotient.mk l)))).toAdd) key
  refine h.trans ?_
  show (φ (fundamentalGroupMulEquivOfPath p (FundamentalGroup.map f x _))).toAdd = _
  rw [map_fundamentalGroupMulEquivOfPath, ← fundamentalGroupMulEquivOfPath_trans]
  exact congrArg Multiplicative.toAdd (T.monoidHom_component_eq_sphereLinkingNumber
    (Fin.castSucc_ne_last i) ((preservesOrientation_sphere_iff T).1 hT i.castSucc (0, 0))
    (l.map f.continuous) μ _ hl (fun s => by
      rw [← hT']
      exact T'.coe_torusLoop_one_zero i s) φ hφ)

/-- The last component of a link, as a loop in the complement of the others. -/
theorem exists_path_last {M : Link (𝓡 3) S3 (n + 1)} (hM : ∀ i t, M i.castSucc t = K i t) :
    ∃ (y : K.complement) (l : Path y y),
      ∀ s : I, (l s : S3) = M (Fin.last n) (2 * Real.pi * s) := by
  have hmem : ∀ t, M (Fin.last n) t ∈ K.complement := fun t ht => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 ht
    exact Fin.castSucc_ne_last i (M.injective ((hM i s).trans hs)).1
  refine ⟨⟨M (Fin.last n) 0, hmem 0⟩,
    { toFun := fun s => ⟨M (Fin.last n) (2 * Real.pi * s), hmem _⟩
      continuous_toFun :=
        ((M.contMDiff (Fin.last n)).continuous.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simpa using M.periodic (Fin.last n) 0) }, fun s => rfl⟩

/-- **A homeomorphism of complements carries Alexander polynomials along**, with the change `A` of
exponents, when it changes the linking vectors of some knots, with the standard basis as linking
vectors, by `A`. -/
theorem isMultivariableAlexanderPolynomial_of_homeomorph {K' : Link (𝓡 3) S3 n}
    (h : K.complement ≃ₜ K'.complement) (A : (Fin n → ℤ) ≃+ (Fin n → ℤ))
    (hA : ∀ j : Fin n, ∃ M M' : Link (𝓡 3) S3 (n + 1), (∀ i t, M i.castSucc t = K i t) ∧
      (∀ i t, M' i.castSucc t = K' i t) ∧
      (∀ (y : K.complement) t, (y : S3) = M (Fin.last n) t → (h y : S3) = M' (Fin.last n) t) ∧
      (∀ i, M.sphereLinkingNumber i.castSucc (Fin.last n) = Pi.single (M := fun _ => ℤ) j 1 i) ∧
      ∀ i, M'.sphereLinkingNumber i.castSucc (Fin.last n) = A (Pi.single j 1) i)
    {Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)} (hΔ : K.IsMultivariableAlexanderPolynomial Δ) :
    K'.IsMultivariableAlexanderPolynomial (AddMonoidAlgebra.mapDomainRingEquiv ℤ A Δ) := by
  obtain ⟨x, ψ, hψ, hker, hmer, hord⟩ := hΔ
  obtain ⟨ψ', hψ', hker', hmer'⟩ := K'.exists_monoidHom_meridian (h x)
  have := K.pathConnectedSpace_complement_sphere
  let e : FundamentalGroup K.complement x ≃* FundamentalGroup K'.complement (h x) :=
    MulEquiv.ofBijective (FundamentalGroup.map (h : C(K.complement, K'.complement)) x)
      (map_homeomorph_bijective h x)
  refine ⟨h x, ψ', hψ', hker', hmer',
    (Alexander.isOrder_multiModule_congr ψ hψ ψ' hψ' e A (fun g => ?_) Δ).2 hord⟩
  choose M M' hM hM' hMM' hl hl' using hA
  choose y l hyl using fun j => exists_path_last (hM j)
  have key : ψ'.comp e.toMonoidHom = A.toAddMonoidHom.toMultiplicative.comp ψ := by
    have hg : ∀ j, ψ (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (y j) x)
        (fromPath (Path.Homotopic.Quotient.mk (l j)))) = Multiplicative.ofAdd (Pi.single j 1) :=
      fun j => Multiplicative.toAdd.injective (funext fun i =>
        (toAdd_monoidHom_eq_sphereLinkingNumber (hM j) hker hmer (l j) (hyl j) _ i).trans (hl j i))
    refine monoidHom_ext_toAdd hker _ hg fun j => Multiplicative.toAdd.injective ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hg]
    refine funext fun i => Eq.trans ?_ (hl' j i)
    show (ψ' (FundamentalGroup.map (h : C(K.complement, K'.complement)) x _)).toAdd i = _
    rw [map_fundamentalGroupMulEquivOfPath]
    exact toAdd_monoidHom_eq_sphereLinkingNumber (hM' j) hker' hmer' ((l j).map h.continuous)
      (fun s => hMM' j _ _ (hyl j s)) _ i
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun key g)

end FurtherProofs.RationalSurgery.IntegralGamma

end
