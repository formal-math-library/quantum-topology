import Canon.Lemmas.AffineGroup.Cohomological.Covering
import Canon.Lemmas.AffineGroup.Cohomological.InvariantLift
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Subgroup.OpenChart
import Canon.Lemmas.RingTheory.OpenOrbit

/-!
# Semi-invariants of a closed subgroup with affine cosets where they are invertible

For a closed subgroup `Spec H'` of an affine group `Spec H` over an algebraically closed
field of characteristic zero there are semi-invariant functions of one weight for right
translation by the subgroup, spanning a space stable under left translation, without common zero,
such that the localisation at each of them has a total integral. They are left translates by
rational points of the restriction of a semi-invariant of `GL_n`.

## Main results

* `LanglandsSpectral.exists_isTotalIntegral_away_map`: total integrals move along equivariant
  maps of comodule algebras.
* `LanglandsSpectral.exists_semiInvariants`: the semi-invariants.
-/

noncomputable section

universe u

open TensorProduct Coalgebra WithConv RightComodule RightComodule.IsAlgebraCoaction DerivedGeometry

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']

/-- A total integral on the localisation at a semi-invariant moves along an equivariant map. -/
theorem exists_isTotalIntegral_away_map {A A' : Type u} [CommRing A] [Algebra k A] [CommRing A']
    [Algebra k A'] {P : RightComodule k H A} {P' : RightComodule k H A'}
    (hP : P.IsAlgebraCoaction) (hP' : P'.IsAlgebraCoaction) (g : A →ₐ[k] A')
    (hg : P.IsEquivariant P' g.toLinearMap) {q : A} (hq : P.IsSemiInvariant q) {q' : A'}
    (hq' : P'.IsSemiInvariant q') (hgq : IsUnit (algebraMap A' (Localization.Away q') (g q)))
    {φ : H →ₗ[k] Localization.Away q}
    (hφ : (hP.away (Localization.Away q) q hq).IsTotalIntegral φ) :
    ∃ φ', (hP'.away (Localization.Away q') q' hq').IsTotalIntegral φ' := by
  let i : A' →ₐ[k] Localization.Away q' := IsScalarTower.toAlgHom k _ _
  let f : Localization.Away q →ₐ[k] Localization.Away q' :=
    IsLocalization.Away.liftAlgHom q (f := i.comp g) hgq
  have hf : f.comp (IsScalarTower.toAlgHom k A (Localization.Away q)) = i.comp g :=
    AlgHom.ext fun a ↦ IsLocalization.Away.lift_eq (S := Localization.Away q) q hgq a
  refine ⟨f.toLinearMap ∘ₗ φ, hφ.map ?_ (map_one f)⟩
  refine hP.isEquivariant_away_of_comp (Localization.Away q) q hq
    (hP'.isAlgebraCoaction_away _ _ _) ?_
  rw [hf, AlgHom.comp_toLinearMap]
  exact (hP'.isEquivariant_algebraMap_away _ _ _).comp hg

/-- Contraction of the first leg of the comultiplication with a functional. -/
def contractLeft (ψ : H →ₗ[k] k) : H →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap ∘ₗ ψ.rTensor H ∘ₗ comul

/-- Translation of functions on the left by a rational point. -/
def pointTranslate (x : H →ₐ[k] k) : H →ₐ[k] H :=
  ((Algebra.TensorProduct.lid k H).toAlgHom.comp (Algebra.TensorProduct.map x (AlgHom.id k H))).comp
    (Bialgebra.comulAlgHom k H)

/-- Translation on the left is a contraction of the first leg. -/
theorem toLinearMap_pointTranslate (x : H →ₐ[k] k) :
    (pointTranslate x).toLinearMap = contractLeft x.toLinearMap :=
  rfl

/-- Translation on the left is the contraction of the first leg of the comultiplication. -/
theorem pointTranslate_apply (x : H →ₐ[k] k) (a : H) :
    pointTranslate x a = TensorProduct.lid k H (x.toLinearMap.rTensor H (comul a)) :=
  rfl

/-- Contraction of the first leg commutes with the comultiplication on the second leg. -/
theorem isEquivariant_contractLeft (ψ : H →ₗ[k] k) :
    (RightComodule.self k H).IsEquivariant (RightComodule.self k H) (contractLeft ψ) := by
  refine LinearMap.ext fun a ↦ ?_
  have h₁ : ∀ z : H ⊗[k] H, comul (TensorProduct.lid k H (ψ.rTensor H z)) =
      TensorProduct.lid k (H ⊗[k] H)
        (ψ.rTensor (H ⊗[k] H) ((comul (R := k) (A := H)).lTensor H z)) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul b c => simp
  have h₂ : ∀ z : H ⊗[k] H, (contractLeft ψ).rTensor H z =
      TensorProduct.lid k (H ⊗[k] H) (ψ.rTensor (H ⊗[k] H)
        (TensorProduct.assoc k H H H ((comul (R := k) (A := H)).rTensor H z))) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul b c =>
      simp only [LinearMap.rTensor_tmul, contractLeft, LinearMap.comp_apply, LinearEquiv.coe_coe]
      induction comul (R := k) b using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, add_tmul, hu, hv]
      | tmul d e => simp [smul_tmul']
  show (contractLeft ψ).rTensor H (comul a) = comul (contractLeft ψ a)
  rw [show contractLeft ψ a = TensorProduct.lid k H (ψ.rTensor H (comul a)) from rfl, h₁, h₂,
    Coalgebra.coassoc_apply]

/-- Contraction of the first leg commutes with translation on the right by a closed subgroup. -/
theorem isEquivariant_contractLeft_subgroup (π : H →ₐc[k] H') (ψ : H →ₗ[k] k) :
    (subgroupCoaction π).IsEquivariant (subgroupCoaction π) (contractLeft ψ) := by
  refine LinearMap.ext fun a ↦ ?_
  have h : ∀ z : H ⊗[k] H, (contractLeft ψ).rTensor H'
      (Algebra.TensorProduct.map (AlgHom.id k H) (π : H →ₐ[k] H') z) =
      Algebra.TensorProduct.map (AlgHom.id k H) (π : H →ₐ[k] H')
        ((contractLeft ψ).rTensor H z) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul b c => simp
  exact (h (comul a)).trans (congrArg _ ((isEquivariant_contractLeft ψ).apply a))

/-- The translate by the inverse of the point `y` at `y` is the value at the unit. -/
theorem apply_pointTranslate_comp_antipode (y : H →ₐ[k] k) (a : H) :
    y (pointTranslate (toConv (y : H →ₐ[k] k))⁻¹.ofConv a) = counit (R := k) a := by
  have key := congrArg (fun g : WithConv (H →ₐ[k] k) ↦ g.ofConv a)
    (inv_mul_cancel (toConv (y : H →ₐ[k] k)))
  simp only [AlgHom.convMul_apply, AlgHom.convOne_apply, Algebra.algebraMap_self, RingHom.id_apply]
    at key
  rw [← key, pointTranslate_apply]
  induction comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul b c => simp

variable [IsAlgClosed k]

/-- **Semi-invariants of a closed subgroup with affine cosets where they are invertible.** -/
theorem exists_semiInvariants [CharZero k] [Algebra.FiniteType k H] (π : H →ₐc[k] H')
    (hπ : Function.Surjective π) :
    ∃ (u : H') (m : ℕ) (v : Fin m → H) (e : Fin m → Fin m → H),
      IsUnit u ∧ comul u = u ⊗ₜ[k] u ∧ counit (R := k) u = 1 ∧
      FDComod.IsComatrix (k := k) e ∧ (∀ j, comul (v j) = ∑ l, e j l ⊗ₜ[k] v l) ∧
      (∀ j, (subgroupCoaction π).coact (v j) = v j ⊗ₜ u) ∧ Ideal.span (Set.range v) = ⊤ ∧
      ∀ j (h : (subgroupCoaction π).IsSemiInvariant (v j)),
        ∃ φ, ((isAlgebraCoaction_subgroupCoaction π).away (Localization.Away (v j)) (v j)
          h).IsTotalIntegral φ := by
  classical
  have : IsReduced H := HopfAlgebra.isReduced_of_charZero (k := k)
  have hS := isAlgebraCoaction_subgroupCoaction π
  obtain ⟨n, c, hc, htop⟩ := HopfAlgebra.exists_comatrix_adjoin_eq_top k H
  let c' : Fin n → Fin n → H' := fun i j ↦ π (c i j)
  have hc' : FDComod.IsComatrix (k := k) c' := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ (CoalgHomClass.counit_comp_apply π (c i j)).trans (hc.2 i j)⟩
    refine (CoalgHomClass.map_comp_comul_apply π (c i j)).symm.trans ?_
    rw [hc.1, map_sum]
    rfl
  have htop' : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c' p.1 p.2) = ⊤ := by
    rw [show (Set.range fun p : Fin n × Fin n ↦ c' p.1 p.2) =
      (π : H →ₐ[k] H') '' Set.range fun p : Fin n × Fin n ↦ c p.1 p.2 from Set.range_comp _ _,
      ← AlgHom.map_adjoin, htop, Algebra.map_top, AlgHom.range_eq_top]
    exact hπ
  obtain ⟨q, hq0, hq, φ, hφ⟩ := AffineGroup.exists_semiInvariant_totalIntegral hc' htop'
  let G : AffineGroup.GLCoord n k →ₐ[k] H :=
    IsLocalization.Away.liftAlgHom (Matrix.genDet (Fin n) k)
      (f := MvPolynomial.aeval fun s : Fin n × Fin n ↦ c s.1 s.2) <| by
      convert AffineGroup.isUnit_det_comatrix hc
      refine (AlgHom.map_det _ (Matrix.mvPolynomialX (Fin n) (Fin n) k)).trans ?_
      congr 1
      ext i j
      simp
  have hG : ∀ i j, G (AffineGroup.entry n k (i, j)) = c i j := fun i j ↦ by
    simp [G, AffineGroup.entry, AffineGroup.toGLCoord_apply]
  have hGeq : (AffineGroup.coordComodule hc').IsEquivariant (subgroupCoaction π)
      G.toLinearMap := by
    refine (isEquivariant_algHom_iff (AffineGroup.isAlgebraCoaction_coordComodule hc') hS G).2 ?_
    refine AffineGroup.glCoord_algHom_ext fun i j ↦ ?_
    change Algebra.TensorProduct.map G (AlgHom.id k H')
      (AffineGroup.coordCoact hc' (AffineGroup.entry n k (i, j))) =
        Algebra.TensorProduct.map (AlgHom.id k H) (π : H →ₐ[k] H')
          (comul (G (AffineGroup.entry n k (i, j))))
    rw [AffineGroup.coordCoact_entry, hG, hc.1, map_sum, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [hG, c']
  -- a translate that does not vanish at the unit
  obtain ⟨h, hh⟩ : ∃ h, counit (R := k) (G (AffineGroup.leftTranslate h q)) ≠ 0 := by
    by_contra! H0
    have hle : Ideal.span (Set.range fun h ↦ AffineGroup.leftTranslate h q) ≤
        RingHom.ker ((Bialgebra.counitAlgHom k H).comp G) :=
      Ideal.span_le.2 (Set.range_subset_iff.2 H0)
    rw [AffineGroup.span_range_leftTranslate_eq_top hq0] at hle
    exact one_ne_zero ((map_one ((Bialgebra.counitAlgHom k H).comp G)).symm.trans
      (hle Submodule.mem_top))
  let f := G (AffineGroup.leftTranslate h q)
  have hf0 : f ≠ 0 := fun e ↦ hh (by rw [show G (AffineGroup.leftTranslate h q) = f from rfl, e,
    map_zero])
  obtain ⟨u, hu, hqu⟩ := AffineGroup.isSemiInvariant_leftTranslate hc' h hq
  have hfu : (subgroupCoaction π).coact f = f ⊗ₜ u := by
    refine (hGeq.apply (AffineGroup.leftTranslate h q)).symm.trans ?_
    rw [hqu, LinearMap.rTensor_tmul]
    rfl
  obtain ⟨huΔ, huε⟩ := comul_eq_tmul_self_of_coact_eq hf0 hfu
  obtain ⟨φ₁, hφ₁⟩ := AffineGroup.exists_totalIntegral_leftTranslate hc' h hq hφ
  obtain ⟨φ₂, hφ₂⟩ := exists_isTotalIntegral_away_map
    (AffineGroup.isAlgebraCoaction_coordComodule hc') hS G hGeq
    (AffineGroup.isSemiInvariant_leftTranslate hc' h hq) (q' := f) ⟨u, hu, hfu⟩
    (IsLocalization.Away.algebraMap_isUnit f) hφ₁
  -- the translates by points
  let tr : (H →ₐ[k] k) → H := fun x ↦ pointTranslate x f
  have htr : ∀ x, (subgroupCoaction π).coact (tr x) = tr x ⊗ₜ u := fun x ↦ by
    refine ((isEquivariant_contractLeft_subgroup π x.toLinearMap).apply f).symm.trans ?_
    rw [hfu, LinearMap.rTensor_tmul]
    rfl
  obtain ⟨L, hL⟩ := TensorProduct.exists_finset (comul (R := k) f)
  let W₀ : Submodule k H := Submodule.span k (L.image Prod.snd : Finset H)
  have : Module.Finite k W₀ := Module.Finite.span_of_finite k (Finset.finite_toSet _)
  have htrW : Set.range tr ⊆ W₀ := Set.range_subset_iff.2 fun x ↦ by
    show pointTranslate x f ∈ W₀
    rw [pointTranslate_apply, hL, map_sum, map_sum]
    exact W₀.sum_mem fun l hl ↦ by
      simpa using W₀.smul_mem _
        (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hl)))
  let W : Submodule k H := Submodule.span k (Set.range tr)
  have : Module.Finite k W :=
    Submodule.finiteDimensional_of_le (Submodule.span_le.2 htrW)
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent k (Set.range tr)
  have : Finite b := by
    have hmem : ∀ x : b, (x : H) ∈ W := fun x ↦ Submodule.subset_span (hbsub x.2)
    exact (LinearIndependent.of_comp (v := fun x : b ↦ (⟨x, hmem x⟩ : W)) W.subtype hbli).finite
  let m := Nat.card b
  let v : Fin m → H := fun j ↦ ((Finite.equivFin b).symm j : b)
  have hvrange : Set.range v = b := by
    rw [show v = (Subtype.val : b → H) ∘ (Finite.equivFin b).symm from rfl, EquivLike.range_comp,
      Subtype.range_coe]
  have hvli : LinearIndependent k v := hbli.comp _ (Finite.equivFin b).symm.injective
  have hvspan : Submodule.span k (Set.range v) = W := by rw [hvrange, hbspan]
  -- `Δ f` lies in `H ⊗ W`
  have hfW : comul (R := k) f ∈ LinearMap.range (W.subtype.lTensor H) := by
    rw [← (lTensor_exact H (LinearMap.exact_subtype_mkQ W) W.mkQ_surjective).linearMap_ker_eq,
      LinearMap.mem_ker]
    let bq := Module.Basis.ofVectorSpace k (H ⧸ W)
    refine (TensorProduct.equivFinsuppOfBasisRight (M := H) bq).injective ?_
    ext i
    rw [map_zero, Finsupp.zero_apply]
    refine OpenOrbit.eq_zero_of_forall_point (k := k) _ fun x ↦ ?_
    have hco : ∀ z : H ⊗[k] H, x (TensorProduct.equivFinsuppOfBasisRight bq (W.mkQ.lTensor H z) i) =
        bq.coord i (W.mkQ (TensorProduct.lid k H (x.toLinearMap.rTensor H z))) := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp only [map_add, Finsupp.add_apply, hy, hz]
      | tmul a c => simp [mul_comm]
    rw [hco, ← pointTranslate_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero W).2 (Submodule.subset_span ⟨x, rfl⟩), map_zero]
  -- the coefficients
  have hvW : ∀ j, comul (R := k) (v j) ∈ LinearMap.range (W.subtype.lTensor H) := fun j ↦ by
    obtain ⟨x, hx⟩ : v j ∈ Set.range tr := hbsub (hvrange ▸ Set.mem_range_self j)
    obtain ⟨y, hy⟩ := hfW
    refine ⟨(pointTranslate x).toLinearMap.rTensor W y, ?_⟩
    have e := (isEquivariant_contractLeft x.toLinearMap).apply f
    rw [← hx]
    refine Eq.trans ?_ e
    show _ = (pointTranslate x).toLinearMap.rTensor H (comul f)
    rw [← hy, ← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]
  let bW : Module.Basis (Fin m) k W :=
    (Module.Basis.span hvli).map (LinearEquiv.ofEq _ _ hvspan)
  have hbW : ∀ l, (bW l : H) = v l := fun l ↦ by simp [bW, Module.Basis.span_apply]
  choose y hy using hvW
  let e : Fin m → Fin m → H := fun j l ↦ TensorProduct.equivFinsuppOfBasisRight bW (y j) l
  have he : ∀ j, comul (R := k) (v j) = ∑ l, e j l ⊗ₜ[k] v l := fun j ↦ by
    have h := (TensorProduct.equivFinsuppOfBasisRight (M := H) bW).symm_apply_apply (y j)
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    rw [← hy j, ← h, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [LinearMap.lTensor_tmul,
        Submodule.subtype_apply, hbW]
  have hsep : ∀ {N : Type u} [AddCommGroup N] [Module k N] (a a' : Fin m → N),
      ∑ l, a l ⊗ₜ[k] v l = ∑ l, a' l ⊗ₜ[k] v l → a = a' := by
    intro N _ _ a a' haa
    have hw : ∑ l, a l ⊗ₜ[k] bW l = ∑ l, a' l ⊗ₜ[k] bW l := by
      refine Module.Flat.lTensor_preserves_injective_linearMap (M := N) W.subtype
        Subtype.val_injective ?_
      simpa [map_sum, hbW] using haa
    funext l
    simpa [map_sum, Finsupp.single_apply] using congrArg
      (fun z ↦ TensorProduct.equivFinsuppOfBasisRight bW z l) hw
  refine ⟨u, m, v, e, hu, huΔ, huε, ⟨fun i l ↦ ?_, fun i l ↦ ?_⟩, he, fun j ↦ ?_, ?_, ?_⟩
  · -- comultiplicative
    refine congrFun (hsep (fun l ↦ comul (R := k) (e i l)) (fun l ↦ ∑ s, e i s ⊗ₜ e s l) ?_) l
    have h := Coalgebra.coassoc_symm_apply (R := k) (v i)
    rw [he] at h
    simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, he, tmul_sum, sum_tmul,
      TensorProduct.assoc_symm_tmul] at h ⊢
    rw [← h, Finset.sum_comm]
  · refine congrFun (hsep (fun l ↦ counit (R := k) (e i l))
      (fun l ↦ if i = l then (1 : k) else 0) ?_) l
    have h := Coalgebra.rTensor_counit_comul (R := k) (v i)
    rw [he] at h
    simp only [map_sum, LinearMap.rTensor_tmul] at h
    rw [h]
    simp [ite_tmul]
  · obtain ⟨x, hx⟩ : v j ∈ Set.range tr := hbsub (hvrange ▸ Set.mem_range_self j)
    rw [← hx]
    exact htr x
  · -- no common zero
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    let _ := Ideal.Quotient.field M
    have : Module.Finite k (H ⧸ M) := finite_of_finite_type_of_isJacobsonRing k (H ⧸ M)
    let y : H →ₐ[k] k := (AlgEquiv.ofBijective (Algebra.ofId k (H ⧸ M))
      IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k M)
    have hy : ∀ a ∈ W, y a = 0 := fun a ha ↦ by
      rw [← hvspan] at ha
      induction ha using Submodule.span_induction with
      | mem a ha => simp [y, Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ha))]
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul r a _ ha => rw [map_smul, ha, smul_zero]
    exact hh ((apply_pointTranslate_comp_antipode y f).symm.trans
      (hy _ (Submodule.subset_span ⟨_, rfl⟩)))
  · intro j hj
    obtain ⟨x, hx⟩ : v j ∈ Set.range tr := hbsub (hvrange ▸ Set.mem_range_self j)
    exact exists_isTotalIntegral_away_map hS hS (pointTranslate x)
      (toLinearMap_pointTranslate x ▸ isEquivariant_contractLeft_subgroup π _) ⟨u, hu, hfu⟩ hj
      (by rw [show pointTranslate x f = v j from hx]; exact IsLocalization.Away.algebraMap_isUnit _)
      hφ₂

end LanglandsSpectral
