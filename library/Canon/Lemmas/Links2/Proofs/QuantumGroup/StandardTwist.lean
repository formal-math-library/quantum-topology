/-
The twist of the integral representations of a reductive group: official version and balancing.
-/
import Canon.Bridge.Proofs.QuantumGroup.RepQ.Braided
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralBraiding.Ribbon
import Canon.QuantumGroup.LusztigRepRibbon

/-!
# The twist of `Rep_q^fd(G)`

The official ribbon category `Rep_q^fd(G)` over `ℤ[T, T⁻¹]` is equivalent to the category of
integral representations of the root datum of `G`. The equivalence carries the official twist of
a homomorphism `φ : Λ → ℤ/2` to the balancing `Canon.RepQFd.standardTwist`, up to the sign
`(-1) ^ φ(x)` on vectors of weight `x`.

## Main results

* `Published2.Links.StandardTwist.map_twist_apply`: the comparison of the twists.
* `Published2.Links.StandardTwist.map_twist`: for `φ = 0` they agree.
* `Published2.Links.StandardTwist.map_twist_apply_eq_iff`: they agree on a vector of weight `x`
  only if `φ(x) = 0`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped LaurentPolynomial

namespace Published2.Links.StandardTwist

open QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

/-- The sums of the positive roots agree as weights. -/
theorem rootHom_twoRho {J X : Type*} [AddCommGroup X] (eI : J ≃ I) (eX : X ≃+ Λ) :
    eX ((G.otherRootDatum eI eX).rootHom (G.otherCartan eI).twoRho) = G.twoRho := by
  classical
  have : Fintype J := Fintype.ofEquiv I eI.symm
  have h : ((G.otherCartan eI).twoRho).mapDomain eI = G.cartan.twoRho := by
    refine DFunLike.coe_injective (G.isFiniteType.toWeight_injective (funext fun i => ?_))
    have h' := (G.isReductive_otherRootDatum eI eX).finiteType.coroot_twoRho (eI.symm i)
    rw [G.isFiniteType.toWeight_twoRho_apply, CartanDatum.toWeight_apply, ← eI.sum_comp, ← h']
    simp [Canon.CartanDatum.rootLattice, Finsupp.linearCombination_apply, Finsupp.sum_fintype,
      Finsupp.mapDomain_apply eI.injective]
  rw [ReductiveDatum.twoRho, ← eI.sum_comp, ← h]
  simp [Canon.RootDatum.rootHom, Finsupp.linearCombination_apply, Finsupp.sum_fintype,
    Finsupp.mapDomain_apply eI.injective]

variable {q : ℤ[T;T⁻¹]ˣ} (D : RibbonDatum G ℤ[T;T⁻¹] q)

/-- The automorphism of the scalars is its own inverse. -/
theorem ringHomInvPair : RingHomInvPair D.scalarFlip.toRingHom D.scalarFlip.toRingHom :=
  ⟨RingHom.ext D.scalarFlip_scalarFlip, RingHom.ext D.scalarFlip_scalarFlip⟩

variable {J X : Type} [AddCommGroup X] (eI : J ≃ I) (eX : X ≃+ Λ)
  (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)

/-- The functor from the official category `Rep_q^fd(G)` to the integral representations. -/
def toIntegral :
    (D.laurentRibbon hD).Obj ⥤ Canon.RepQFd (G.otherRootDatum eI eX) D.otherDenom :=
  letI := ringHomInvPair D
  FreeLusztigRep.toRepQFd (G := G) (σ := D.scalarFlip.toRingHom) (D.map_scalarFlip_q hD) eI eX

/-- The functor is an equivalence of categories. -/
theorem isEquivalence_toIntegral : (toIntegral D eI eX hD).IsEquivalence :=
  letI := ringHomInvPair D
  FreeLusztigRep.toRepQFd.isEquivalence (σ := D.scalarFlip.toRingHom) (D.map_scalarFlip_q hD)
    (D.isBraidingForm_otherForm eI eX).pos eI eX

variable [BraidedCategory (Canon.RepQFd (G.otherRootDatum eI eX) D.otherDenom)]
  (hW : Canon.RepQFd.IsStandardBraiding (R := G.otherRootDatum eI eX) (d := D.otherDenom)
    (D.otherForm eX)) (V : (D.laurentRibbon hD).Obj)

include hW

/-- **The two twists.** On the vectors of weight `x` the official twist of `Rep_q^fd(G)` is the
balancing of the integral representations times the sign `(-1) ^ φ(x)`. -/
theorem map_twist_apply {x : X} {v : ((toIntegral D eI eX hD).obj V).obj.space}
    (hv : v ∈ ((toIntegral D eI eX hD).obj V).obj.weightSpace x) :
    ((toIntegral D eI eX hD).map ((D.laurentRibbon hD).twist.hom.app V)).hom.toLinearMap v =
      ((-1) ^ (D.parity (eX x)).val : ℤ[T;T⁻¹]) •
        Canon.RepQFd.standardTwistMap (G.isReductive_otherRootDatum eI eX).finiteType
          (D.isBraidingForm_otherForm eI eX) ((toIntegral D eI eX hD).obj V) v := by
  have := ringHomInvPair D
  have hfin := (G.isReductive_otherRootDatum eI eX).finiteType
  have hform := D.isBraidingForm_otherForm eI eX
  let W := (toIntegral D eI eX hD).obj V
  let f : W.obj ⟶ W.obj :=
    ((toIntegral D eI eX hD).map ((D.laurentRibbon hD).twist.hom.app V)).hom
  let g : W.obj ⟶ W.obj := (Canon.RepQFd.standardTwist hfin hform W).hom.hom
  let s := W.obj.weightScalar fun x => ((-1) ^ (D.parity (eX x)).val : ℤ[T;T⁻¹])
  let E : Bool → W.obj.space →ₗ[ℤ[T;T⁻¹]] W.obj.space := fun t =>
    if t then f.toLinearMap - s ∘ₗ g.toLinearMap else 0
  have hsF : ∀ i, s ∘ₗ W.obj.F i = W.obj.F i ∘ₗ s := fun i =>
    W.obj.ext_weight fun μ v hv => by
      have h : D.parity (eX (μ - (G.otherRootDatum eI eX).root i)) = D.parity (eX μ) := by
        rw [map_sub, map_sub, ReductiveDatum.otherRootDatum_root, eX.apply_symm_apply,
          D.parity_root, sub_zero]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, W.obj.weightScalar_apply _ hv,
        W.obj.weightScalar_apply _ (W.obj.F_mem i μ v hv), map_smul, h]
  have key : E true = 0 := by
    refine Canon.WeightRepresentation.eq_zero_of_forall_singular hfin
      (Canon.RepQFd.parameter_pow_ne_one hform.pos) W.obj E
      (fun i t => ⟨false, W.obj.F i, LinearMap.ext fun φ => ?_⟩) (fun μ u hu hE t => ?_) true
    · cases t
      · simp [E]
      · have h := LinearMap.congr_fun (hsF i) (g.toLinearMap φ)
        simp only [LinearMap.comp_apply] at h
        simp only [E, if_true, Bool.false_eq_true, if_false, LinearMap.zero_comp, sub_zero,
          LinearMap.comp_apply, LinearMap.sub_apply, map_sub, f.comm_F, g.comm_F, h]
    · cases t
      · simp [E]
      · obtain ⟨u, hu, rfl⟩ := hu
        have hE' : ∀ (i : I) (n : ℕ), n ≠ 0 →
            V.obj.ρ (RestrictedUq.E G.latticeDatum ℤ[T;T⁻¹] q i n) u = 0 := fun i n hn => by
          refine FreeLusztigRep.rho_E_eq_zero_of_one (σ := D.scalarFlip.toRingHom)
            (D.map_scalarFlip_q hD) hform.pos V ?_ hn
          have h : twistEnd D.scalarFlip.toRingHom
              (V.obj.ρ (RestrictedUq.E G.latticeDatum ℤ[T;T⁻¹] q (eI (eI.symm i)) 1))
              (toTwisted D.scalarFlip.toRingHom V.obj.V u) = 0 := hE (eI.symm i)
          rw [twistEnd_apply, eI.apply_symm_apply] at h
          exact (LinearEquiv.map_eq_zero_iff _).1 h
        have h₁ := (D.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent
          hD).exists.choose_spec.2.2 V (eX μ) u hu hE'
        let t : W.obj.space := toTwisted D.scalarFlip.toRingHom V.obj.V u
        have ht : t ∈ W.obj.weightSpace μ := ⟨u, hu, rfl⟩
        have h₂ : g.toLinearMap t = _ :=
          Canon.RepQFd.standardTwist_highest hW hfin hform (V := W) ht hE
        have h₃ : f.toLinearMap t = D.scalarFlip (((-1) ^ (D.parity (eX μ)).val *
            D.bicharacter (eX μ) (eX μ + G.twoRho) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • t :=
          ((FreeLusztigRep.toRepQFd_map_apply (σ := D.scalarFlip.toRingHom)
            (D.map_scalarFlip_q hD) eI eX _ u).trans (congrArg _ h₁)).trans (map_smulₛₗ _ _ _)
        have h₄ : Canon.RepQFd.standardTwistExponent (G.otherRootDatum eI eX) (D.otherForm eX) μ =
            D.denom.sign * D.form (eX μ) (eX μ + G.twoRho) := by
          rw [Canon.RepQFd.standardTwistExponent, D.otherForm_apply, D.otherForm_apply,
            rootHom_twoRho, map_add, mul_add, D.form_symm G.twoRho]
        have h₅ := congrArg Units.val
          (D.map_scalarFlip_qRoot_zpow hD (D.form (eX μ) (eX μ + G.twoRho)))
        show f.toLinearMap t - s (g.toLinearMap t) = 0
        rw [h₃, h₂, map_smul, W.obj.weightScalar_apply _ ht, smul_smul, h₄, ← h₅, sub_eq_zero,
          mul_comm]
        congr 1
        rw [Units.val_mul, map_mul, Units.val_pow_eq_pow_val, map_pow, Units.val_neg,
          Units.val_one, map_neg, map_one]
        rfl
  have h := LinearMap.congr_fun (sub_eq_zero.1 key) v
  refine h.trans ?_
  exact W.obj.weightScalar_apply _ (g.map_mem _ _ hv)

/-- **The two twists agree** for the homomorphism `φ = 0`. -/
theorem map_twist (hφ : D.parity = 0) :
    (toIntegral D eI eX hD).map ((D.laurentRibbon hD).twist.hom.app V) =
      (Canon.RepQFd.standardTwist (G.isReductive_otherRootDatum eI eX).finiteType
        (D.isBraidingForm_otherForm eI eX) ((toIntegral D eI eX hD).obj V)).hom :=
  ObjectProperty.hom_ext _ (Canon.WeightRepresentation.hom_ext
    (((toIntegral D eI eX hD).obj V).obj.ext_weight fun x v hv => by
      refine (map_twist_apply D eI eX hD hW V hv).trans ?_
      rw [hφ, AddMonoidHom.zero_apply, ZMod.val_zero, pow_zero, one_smul]))

/-- **Where the two twists agree.** On a nonzero vector of weight `x` the official twist and the
balancing have the same value exactly when `φ(x) = 0`. -/
theorem map_twist_apply_eq_iff {x : X} {v : ((toIntegral D eI eX hD).obj V).obj.space}
    (hv : v ∈ ((toIntegral D eI eX hD).obj V).obj.weightSpace x) (h0 : v ≠ 0) :
    ((toIntegral D eI eX hD).map ((D.laurentRibbon hD).twist.hom.app V)).hom.toLinearMap v =
      Canon.RepQFd.standardTwistMap (G.isReductive_otherRootDatum eI eX).finiteType
        (D.isBraidingForm_otherForm eI eX) ((toIntegral D eI eX hD).obj V) v ↔
      D.parity (eX x) = 0 := by
  rw [map_twist_apply D eI eX hD hW V hv]
  set θ := Canon.RepQFd.standardTwist (G.isReductive_otherRootDatum eI eX).finiteType
    (D.isBraidingForm_otherForm eI eX) ((toIntegral D eI eX hD).obj V)
  have hθ : θ.hom.hom.toLinearMap v ≠ 0 := fun h => h0 <| by
    have h' := congrArg (fun f => f.hom.toLinearMap v) θ.hom_inv_id
    exact h'.symm.trans ((congrArg θ.inv.hom.toLinearMap h).trans (map_zero _))
  constructor
  · intro h
    by_contra hp
    have hp' : D.parity (eX x) = 1 := by
      generalize D.parity (eX x) = p at hp
      revert hp
      revert p
      decide
    rw [hp', ZMod.val_one, pow_one, neg_one_smul, neg_eq_iff_add_eq_zero, ← two_smul ℤ[T;T⁻¹],
      smul_eq_zero] at h
    exact h.elim RibbonDatum.laurentPolynomial_two_ne_zero hθ
  · intro h
    rw [h, ZMod.val_zero, pow_zero, one_smul]

end Published2.Links.StandardTwist

end
