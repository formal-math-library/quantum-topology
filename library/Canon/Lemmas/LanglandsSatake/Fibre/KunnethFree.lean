import Canon.LanglandsSatake.ExternalProduct
import Canon.Lemmas.LanglandsSatake.ExternalProduct.FrameProduct
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Stalk
import Canon.Lemmas.LanglandsSatake.Fibre.FreeOnStalk
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact
import Canon.Lemmas.LanglandsStatement.Semipurity.FreeStalks

/-!
# The external product of two free modules on affine opens

For affine opens `U` and `V` with coordinates the external product of the free D-modules on `U`
and `V` is the free D-module on their product: on stalks the monomials of the product frame carry
the product of the two generators to the products of the monomials of the factors.

## Main results

* `LanglandsSatake.isIso_freePairingHom`: for a pairing with the stalks of an external product.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands SheafOfModules
open scoped TensorProduct

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

/-- A module free on one element over a ring with a frame is free over the functions on the
monomials applied to it. -/
theorem exists_frameBasis {R D M : Type u} [CommRing R] [Ring D] [AddCommGroup M] [Module D M]
    [Module R M] {n : ℕ} (Φ : DifferentialFrame R D n)
    (hcoe : ∀ (r : R) (m : M), r • m = Φ.coeff r • m) (g : M)
    (hg : Function.Bijective fun P : D => P • g) :
    ∃ b : Module.Basis (Fin n →₀ ℕ) R M, ∀ α, b α = Φ.opMonomial α • g := by
  let L : MvPolynomial (Fin n) R →ₗ[R] M :=
    { toFun := fun f => Φ.nf f • g
      map_add' := fun f f' => by rw [map_add, add_smul]
      map_smul' := fun r f => by
        rw [RingHom.id_apply, hcoe, ← MvPolynomial.C_mul', Φ.nf_C_mul, mul_smul] }
  have hL : Function.Bijective L := hg.comp Φ.nf.bijective
  refine ⟨(MvPolynomial.basisMonomials (Fin n) R).map (LinearEquiv.ofBijective L hL), fun α => ?_⟩
  rw [Module.Basis.map_apply, MvPolynomial.coe_basisMonomials]
  change Φ.nf (MvPolynomial.monomial α 1) • g = _
  rw [Φ.nf_monomial, map_one, one_mul]

variable {k : Type u} [Field k] [CharZero k]

/-- A linear map which takes one basis to another is bijective. -/
theorem bijective_of_basis {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {ι κ : Type*} (b : Module.Basis ι R M) (c : Module.Basis κ R N)
    (e : ι ≃ κ) (L : M →ₗ[R] N) (h : ∀ i, L (b i) = c (e i)) : Function.Bijective L := by
  rw [show L = (b.equiv c e).toLinearMap from b.ext fun i =>
    (h i).trans (b.equiv_apply i c e).symm]
  exact (b.equiv c e).bijective

section Pairing

variable {X Y Z : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X} {q : Z ⟶ Y}
  {U : X.left.Opens} {V : Y.left.Opens}
  {E : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  (φ : DModulePairing p q (freeOn (differentialOperatorSheaf X) U)
    (freeOn (differentialOperatorSheaf Y) V) E)

/-- The map of the free module on the product which sends the generator to the product of the
generators. -/
def freePairingHom : freeOn (differentialOperatorSheaf Z) (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V) ⟶ E :=
  (freeOnEquiv _ E).symm
    (φ.app U V (freeOnSection (differentialOperatorSheaf X) U)
      (freeOnSection (differentialOperatorSheaf Y) V))

omit [CharZero k] in
theorem freePairingHom_app : (freePairingHom φ).val.app (op (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V))
      (freeOnSection (differentialOperatorSheaf Z) (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V)) =
    φ.app U V (freeOnSection (differentialOperatorSheaf X) U)
      (freeOnSection (differentialOperatorSheaf Y) V) :=
  (app_freeOnSection _).trans ((freeOnEquiv _ E).apply_symm_apply _)

/-- **The product of the free modules on affine opens with coordinates is free on the product.** -/
theorem isIso_freePairingHom (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hW : IsAffineOpen (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V)) {r s : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin r)) (e : CoordinateSystem k Γ(Y.left, V) (Fin s))
    (c' : CoordinateSystem k Γ(Z.left, p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V) (Fin (r + s)))
    (hc' : c'.coord = Fin.append (fun i => pullbackSections p inf_le_left (c.coord i))
      fun j => pullbackSections q inf_le_right (e.coord j))
    (hT : ∀ z : Z.left,
      letI := (p.left.stalkMap z).hom.toAlgebra
      letI := (q.left.stalkMap z).hom.toAlgebra
      ∃ T : (Z.left.presheaf.stalk z ⊗[X.left.presheaf.stalk (p.left z)]
            ↑(TopCat.Presheaf.stalk
              (freeOn (differentialOperatorSheaf X) U).val.presheaf (p.left z)))
          ⊗[Z.left.presheaf.stalk z]
            (Z.left.presheaf.stalk z ⊗[Y.left.presheaf.stalk (q.left z)]
            ↑(TopCat.Presheaf.stalk
              (freeOn (differentialOperatorSheaf Y) V).val.presheaf (q.left z))) →ₗ[
          Z.left.presheaf.stalk z] ↑(TopCat.Presheaf.stalk E.val.presheaf z),
        Function.Bijective T ∧ ∀ a b, T ((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)) = germPairing φ z a b) :
    IsIso (freePairingHom φ) := by
  refine isIso_of_stalkAb _ fun z => (ConcreteCategory.isIso_iff_bijective _).2 ?_
  let := (p.left.stalkMap z).hom.toAlgebra
  let := (q.left.stalkMap z).hom.toAlgebra
  obtain ⟨T, hTb, hT1⟩ := hT z
  let F := freeOn (differentialOperatorSheaf Z) (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V)
  change Function.Bijective (stalkLinearMap (freePairingHom φ) z)
  by_cases hz : z ∈ p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V
  · obtain ⟨bX, hbX⟩ := exists_frameBasis (stalkFrame X hU c hz.1) (fun _ _ => rfl) _
      (bijective_smul_germ_freeOnSection (U := U) hz.1)
    obtain ⟨bY, hbY⟩ := exists_frameBasis (stalkFrame Y hV e hz.2) (fun _ _ => rfl) _
      (bijective_smul_germ_freeOnSection (U := V) hz.2)
    obtain ⟨bZ, hbZ⟩ := exists_frameBasis (stalkFrame Z hW c' hz) (fun _ _ => rfl) _
      (bijective_smul_germ_freeOnSection (U := p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V) hz)
    refine bijective_of_basis bZ
      (((bX.baseChange (Z.left.presheaf.stalk z)).tensorProduct
        (bY.baseChange (Z.left.presheaf.stalk z))).map (LinearEquiv.ofBijective T hTb))
      (splitExponent r s).toEquiv _ fun γ => ?_
    rw [Module.Basis.map_apply, Module.Basis.tensorProduct_apply', Module.Basis.baseChange_apply,
      Module.Basis.baseChange_apply, LinearEquiv.ofBijective_apply, hT1, hbX, hbY, hbZ]
    refine (map_smul ((DerivedTensor.moduleStalk (differentialOperatorSheaf Z).obj z).map
      (freePairingHom φ).val).hom _ _).trans ?_
    refine Eq.trans ?_ (opMonomial_smul_germPairing φ hU hV hW c e c' hc' hz.1 hz.2 γ _ _)
    refine congrArg (fun v : StalkModule Z E z => (stalkFrame Z hW c' hz).opMonomial γ • v) ?_
    refine (stalkLinearMap_germ (freePairingHom φ) hz _).trans ?_
    exact (congrArg (DerivedTensor.moduleGerm E.val _ z hz) (freePairingHom_app φ)).trans
      (germPairing_germ φ hz.1 hz.2 _ _).symm
  · have h₀ : Subsingleton (↑(TopCat.Presheaf.stalk F.val.presheaf z) : Type u) :=
      AddCommGrpCat.subsingleton_of_isZero (isZero_stalkAb_freeOn hz)
    have h : p.left z ∉ U ∨ q.left z ∉ V := not_and_or.1 hz
    have h₁ : Subsingleton (↑(TopCat.Presheaf.stalk E.val.presheaf z) : Type u) := by
      refine @Function.Surjective.subsingleton _ _ _ ?_ hTb.2
      refine subsingleton_of_forall_eq 0 fun t => ?_
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | add a b ha hb => rw [ha, hb, add_zero]
      | tmul a b =>
        rcases h with h | h
        · have : Subsingleton (↑(TopCat.Presheaf.stalk (freeOn (differentialOperatorSheaf X)
              U).val.presheaf (p.left z)) : Type u) :=
            AddCommGrpCat.subsingleton_of_isZero (isZero_stalkAb_freeOn h)
          rw [(subsingleton_of_forall_eq 0 fun t => by
            induction t using TensorProduct.induction_on with
            | zero => rfl
            | add a b ha hb => rw [ha, hb, add_zero]
            | tmul c m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero] :
              Subsingleton (Z.left.presheaf.stalk z ⊗[X.left.presheaf.stalk (p.left z)]
                ↑(TopCat.Presheaf.stalk (freeOn (differentialOperatorSheaf X)
                  U).val.presheaf (p.left z)))).elim a 0, TensorProduct.zero_tmul]
        · have : Subsingleton (↑(TopCat.Presheaf.stalk (freeOn (differentialOperatorSheaf Y)
              V).val.presheaf (q.left z)) : Type u) :=
            AddCommGrpCat.subsingleton_of_isZero (isZero_stalkAb_freeOn h)
          rw [(subsingleton_of_forall_eq 0 fun t => by
            induction t using TensorProduct.induction_on with
            | zero => rfl
            | add a b ha hb => rw [ha, hb, add_zero]
            | tmul c m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero] :
              Subsingleton (Z.left.presheaf.stalk z ⊗[Y.left.presheaf.stalk (q.left z)]
                ↑(TopCat.Presheaf.stalk (freeOn (differentialOperatorSheaf Y)
                  V).val.presheaf (q.left z)))).elim b 0, TensorProduct.tmul_zero]
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ b⟩⟩

end Pairing

end LanglandsSatake

end
