import Canon.Lemmas.Algebra.Lie.TensorContraction
import Canon.Lemmas.GroupTheory.LieClassEquiv
import Canon.Lemmas.HomologyCylinder.JohnsonHom

/-!
# Tensors of Johnson homomorphisms

For a basis of the fundamental group of the surface the classes of its elements are a basis of
first homology. If the intersection form is unimodular, a homomorphism from first homology to a
piece of the free Lie ring is a unique tensor, and the tensors for two bases differ by the change
of basis.

## Main results

* `Surface.OneBoundary.basisClass_bijective`: the basis of first homology.
* `Surface.OneBoundary.exists_isJohnsonPairTensor`, `Surface.OneBoundary.IsJohnsonPairTensor.eq`:
  existence and uniqueness of the tensor.
* `Surface.OneBoundary.IsJohnsonPairTensor.changeBasis`: change of basis.
-/

noncomputable section

open AlgebraicTopology
open scoped TensorProduct

namespace Surface.OneBoundary

/-- The tensor `t` corresponds to `τ` under the duality of `ω` and the isomorphism `Φ`, for an
intersection form `ω` and the isomorphism `Φ` of the basis in Mathlib's product of loops. -/
def IsJohnsonPairTensor {g : ℕ} (S : OneBoundary g) {X : Type}
    (b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint))
    (ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))) {k : ℕ}
    (Φ : Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) ≃+
      FreeLieAlgebra.gradedPart ℤ X (k + 1))
    (τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k))
    (t : (X →₀ ℤ) ⊗[ℤ] FreeLieAlgebra ℤ X) : Prop :=
  (S.IsIntersectionForm ω ∧ b.IsLieClassEquiv k Φ) ∧
  t ∈ LinearMap.range
      (LinearMap.lTensor (X →₀ ℤ) (FreeLieAlgebra.gradedPart ℤ X (k + 1)).subtype) ∧
    ∀ h : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier),
      TensorProduct.lid ℤ (FreeLieAlgebra ℤ X)
        (LinearMap.rTensor (FreeLieAlgebra ℤ X) ((ω.flip h).comp (S.basisClass b)) t) =
        ((Φ (τ h) : FreeLieAlgebra.gradedPart ℤ X (k + 1)) : FreeLieAlgebra ℤ X)

variable {g : ℕ} {S : OneBoundary g} {X : Type}
  (b b₀ : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint))

/-- The homology class of a product is the sum of the classes. -/
theorem homologyClass_mul (x y : FundamentalGroup S.carrier S.basepoint) :
    S.homologyClass (x * y) = S.homologyClass x + S.homologyClass y :=
  (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) (ULift.moduleEquiv (R := ℤ) (M := ℤ))
    S.basepoint).map_add' (Additive.ofMul x) (Additive.ofMul y)

/-- The homology class of the neutral element is zero. -/
theorem homologyClass_one : S.homologyClass 1 = 0 :=
  (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) (ULift.moduleEquiv (R := ℤ) (M := ℤ))
    S.basepoint).map_zero'

/-- The basis map sends the basis vector of a generator to its class. -/
theorem basisClass_single (x : X) :
    S.basisClass b (Finsupp.single x 1) = S.homologyClass (b x) := by
  rw [basisClass, Finsupp.linearCombination_single]
  exact @one_smul ℤ _ _
    ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier)).isModule.toMulAction _

/-- The homology class of an element is read from its exponent sums. -/
theorem basisClass_exponentVector (z : FreeGroup X) :
    S.basisClass b (FreeGroup.exponentVector X z).toAdd = S.homologyClass (b.repr.symm z) := by
  induction z using FreeGroup.induction_on with
  | C1 => simpa using (homologyClass_one (S := S)).symm
  | of x =>
    rw [FreeGroup.exponentVector, FreeGroup.lift_apply_of, toAdd_ofAdd, basisClass_single]
    rfl
  | inv_of x ih =>
    have h := homologyClass_mul (S := S) (b.repr.symm (FreeGroup.of x))⁻¹
      (b.repr.symm (FreeGroup.of x))
    rw [inv_mul_cancel, homologyClass_one, eq_comm, add_eq_zero_iff_eq_neg] at h
    rw [map_inv, toAdd_inv, map_neg, ih, map_inv, h]
  | mul u v hu hv => rw [map_mul, toAdd_mul, map_add, hu, hv, map_mul, homologyClass_mul]

/-- Exponent sums take every value. -/
theorem exponentVector_surjective (X : Type) :
    Function.Surjective (FreeGroup.exponentVector X) := by
  intro v
  suffices h : ∀ w : X →₀ ℤ, ∃ z, FreeGroup.exponentVector X z = Multiplicative.ofAdd w by
    obtain ⟨z, hz⟩ := h v.toAdd
    exact ⟨z, hz⟩
  intro w
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨1, map_one _⟩
  | add u w hu hw =>
    obtain ⟨z, hz⟩ := hu
    obtain ⟨z', hz'⟩ := hw
    exact ⟨z * z', by rw [map_mul, hz, hz', ofAdd_add]⟩
  | single x c =>
    exact ⟨FreeGroup.of x ^ c, by
      simp [FreeGroup.exponentVector, ← ofAdd_zsmul]⟩

/-- The classes of a basis of the fundamental group are a basis of first homology. -/
theorem basisClass_bijective : Function.Bijective (S.basisClass b) := by
  have := Surface.IsOfType.pathConnectedSpace S.isOfType
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun c => ?_⟩
  · obtain ⟨z, hz⟩ := exponentVector_surjective X (Multiplicative.ofAdd v)
    have h : S.homologyClass (b.repr.symm z) = S.homologyClass 1 := by
      rw [← basisClass_exponentVector, hz, toAdd_ofAdd, hv, homologyClass_one]
    have hab := (Hurewicz.loopClass_eq_iff (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)) S.basepoint _ _).1 h
    have he := congrArg
      (Abelianization.lift ((FreeGroup.exponentVector X).comp b.repr.toMonoidHom)) hab
    simp only [Abelianization.lift_apply_of, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply, map_one, hz] at he
    exact congrArg Multiplicative.toAdd he
  · obtain ⟨x, rfl⟩ := S.homologyClass_surjective c
    exact ⟨(FreeGroup.exponentVector X (b.repr x)).toAdd, by
      rw [basisClass_exponentVector, MulEquiv.symm_apply_apply]⟩

variable {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))} {k : ℕ}
  {Φ Φ₀ : Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) ≃+
    FreeLieAlgebra.gradedPart ℤ X (k + 1)}
  {τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
    Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)}
  {t t' : (X →₀ ℤ) ⊗[ℤ] FreeLieAlgebra ℤ X}

/-- For a unimodular form every coordinate in a basis of first homology is the form against some
class. -/
theorem exists_dual (hω : Function.Surjective ω.flip) (x : X) :
    ∃ h, (ω.flip h).comp (S.basisClass b) = Finsupp.lapply x := by
  let e := LinearEquiv.ofBijective (S.basisClass b) (basisClass_bijective b)
  obtain ⟨h, hh⟩ := hω ((Finsupp.lapply x).comp e.symm.toLinearMap)
  refine ⟨h, LinearMap.ext fun v => ?_⟩
  rw [hh, LinearMap.comp_apply, LinearMap.comp_apply]
  exact congrArg (Finsupp.lapply x) (e.symm_apply_apply v)

/-- The tensor of a homomorphism is unique when the form is unimodular. -/
theorem IsJohnsonPairTensor.eq (hω : Function.Surjective ω.flip)
    (h : S.IsJohnsonPairTensor b ω Φ τ t) (h' : S.IsJohnsonPairTensor b ω Φ τ t') : t = t' := by
  refine FreeLieAlgebra.eq_of_forall_contract_lapply_eq fun x => ?_
  obtain ⟨c, hc⟩ := exists_dual b hω x
  rw [← hc]
  exact (h.2.2 c).trans (h'.2.2 c).symm

/-- Every homomorphism has a tensor when the form is unimodular. -/
theorem exists_isJohnsonPairTensor [Fintype X] (hI : S.IsIntersectionForm ω)
    (hL : b.IsLieClassEquiv k Φ) (hω : Function.Bijective ω.flip) :
    ∃ t, S.IsJohnsonPairTensor b ω Φ τ t := by
  choose d hd using exists_dual b hω.2
  -- `τ` read in the free Lie ring, additive because the graded part is abelian
  let L : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      FreeLieAlgebra.gradedPart ℤ X (k + 1) := Φ.toAddMonoidHom.comp τ
  refine ⟨∑ x, Finsupp.single x (1 : ℤ) ⊗ₜ[ℤ] (L (d x) : FreeLieAlgebra ℤ X), ⟨hI, hL⟩,
    FreeLieAlgebra.sum_single_tmul_mem_range _ Finset.univ id _ fun x _ => (L (d x)).2,
    fun h => ?_⟩
  have hsum : h = ∑ x, (ω.flip h) (S.basisClass b (Finsupp.single x 1)) • d x := by
    refine hω.1 ?_
    have hcomp : (ω.flip h).comp (S.basisClass b) = (ω.flip (∑ x,
        (ω.flip h) (S.basisClass b (Finsupp.single x 1)) • d x)).comp (S.basisClass b) := by
      classical
      refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
      have hy : ∀ x, (ω.flip (d x)) (S.basisClass b (Finsupp.single y 1)) =
          (Finsupp.single y (1 : ℤ) : X →₀ ℤ) x := fun x => LinearMap.congr_fun (hd x) _
      rw [_root_.map_sum, LinearMap.sum_apply, Finset.sum_eq_single y]
      · rw [map_zsmul, LinearMap.smul_apply, hy, Finsupp.single_eq_same, smul_eq_mul,
          mul_one]
      · intro x _ hxy
        rw [map_zsmul, LinearMap.smul_apply, hy, Finsupp.single_eq_of_ne hxy, smul_zero]
      · simp
    refine LinearMap.ext fun c => ?_
    obtain ⟨v, rfl⟩ := (basisClass_bijective b).2 c
    exact LinearMap.congr_fun hcomp v
  refine (FreeLieAlgebra.contract_sum _ Finset.univ id _).trans ?_
  change _ = (L h : FreeLieAlgebra ℤ X)
  conv_rhs => rw [hsum, map_sum]
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_zsmul]
  rfl

/-- The change of generators from the basis `b₀` to the basis `b`. -/
abbrev changeHom : FreeGroup X →* FreeGroup X :=
  b.repr.toMonoidHom.comp b₀.repr.symm.toMonoidHom

/-- The change of generators keeps homology classes. -/
theorem basisClass_comp_changeHom :
    (S.basisClass b).comp (FreeGroup.linMap (changeHom b b₀)) = S.basisClass b₀ := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [FreeGroup.linMap, Finsupp.linearCombination_single, one_smul, basisClass_exponentVector,
    basisClass_single]
  refine congrArg S.homologyClass ?_
  simp [changeHom]
  rfl

/-- The change of generators keeps leading Lie elements. -/
theorem termLie_eq_lieMap
    (z : (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k) :
    ((b.termLie k z).toAdd : FreeLieAlgebra ℤ X) =
      FreeGroup.lieMap (changeHom b b₀) ((b₀.termLie k z).toAdd : FreeLieAlgebra ℤ X) :=
  FreeGroup.leadingLie_map (changeHom b b₀) (b₀.termRepr k z) (b.termRepr k z)
    (by simp [changeHom, FreeGroupBasis.termRepr])

/-- The tensor in the basis `b` is the image of that in the basis `b₀` under the change of
generators. -/
theorem IsJohnsonPairTensor.changeBasis (hL : b.IsLieClassEquiv k Φ)
    (hΦ : ∀ z, Φ (Additive.ofMul (FreeGroupBasis.toPiece k z)) = (b.termLie k z).toAdd)
    (hΦ₀ : ∀ z, Φ₀ (Additive.ofMul (FreeGroupBasis.toPiece k z)) = (b₀.termLie k z).toAdd)
    (h : S.IsJohnsonPairTensor b₀ ω Φ₀ τ t) :
    S.IsJohnsonPairTensor b ω Φ τ (TensorProduct.map (FreeGroup.linMap (changeHom b b₀))
      (FreeGroup.lieMap (changeHom b b₀)).toLinearMap t) := by
  refine ⟨⟨h.1.1, hL⟩, FreeLieAlgebra.tensorMap_mem_range _ h.2.1, fun c => ?_⟩
  refine (FreeLieAlgebra.contract_tensorMap _ _ t).trans ?_
  rw [LinearMap.comp_assoc, basisClass_comp_changeHom]
  obtain ⟨z, hz, hzp⟩ := (τ c).toMul.2
  have hzp' : τ c = Additive.ofMul (FreeGroupBasis.toPiece k ⟨z, hz⟩) :=
    Additive.toMul.injective (Subtype.ext hzp.symm)
  refine (congrArg (fun z => FreeGroup.lieMap (changeHom b b₀) z) (h.2.2 c)).trans ?_
  rw [hzp', hΦ, hΦ₀]
  exact (termLie_eq_lieMap b b₀ _).symm

end Surface.OneBoundary

end
