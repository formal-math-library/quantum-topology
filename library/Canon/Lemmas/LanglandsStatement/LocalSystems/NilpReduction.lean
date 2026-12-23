/-
Nilpotency of a section of the coadjoint bundle read on a reduction of the torsor.
-/
import Canon.ClassicalLanglands.AssociatedDeRham
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.Pairing
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.Hopf.CartierReduced
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpAnnihilator

/-!
# Nilpotency of a coadjoint section on a reduction

An invariant polynomial takes on a section of the coadjoint bundle a value that is invariant
under the group, so a function on the base.  It is therefore zero once it is zero after pulling
back along any map to the torsor through which functions on the base are seen, for example the
inclusion of a reduction to a subgroup.  So a section that kills the Lie algebra of a parabolic on
a reduction to it is nilpotent.

## Main results

* `HopfAlgebra.adjointPolynomialCoact_eq_tmul_one`: invariant polynomials are fixed by the
  universal point.
* `ClassicalLanglands.projMap_lift_coadjointValue`: their values at sections are invariant.
* `ClassicalLanglands.isNilpotentCoadjoint_of_reduction`: the criterion.
-/

noncomputable section

universe u v

open CategoryTheory Limits TopologicalSpace TensorProduct Opposite AlgebraicGeometry WithConv

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

omit [Algebra.FiniteType k H] in
/-- The value of a sum of coadjoint vectors. -/
theorem coadjointValue_map_add {A : Type*} [CommRing A] [Algebra k A]
    (s t : A ⊗[k] Module.Dual k (PointDerivation k H)) :
    coadjointValue (s + t) = coadjointValue s + coadjointValue t :=
  map_add _ s t

omit [Algebra.FiniteType k H] in
/-- The value of the zero coadjoint vector. -/
theorem coadjointValue_map_zero {A : Type*} [CommRing A] [Algebra k A] :
    coadjointValue (0 : A ⊗[k] Module.Dual k (PointDerivation k H)) = 0 :=
  map_zero _

omit [Algebra.FiniteType k H] in
/-- The value of a coadjoint vector after a change of coefficients. -/
theorem coadjointValue_rTensor {A : Type*} [CommRing A] [Algebra k A] {B : Type*} [CommRing B]
    [Algebra k B] (ψ : A →ₐ[k] B) (s : A ⊗[k] Module.Dual k (PointDerivation k H))
    (ξ : PointDerivation k H) :
    coadjointValue (ψ.toLinearMap.rTensor _ s) ξ = ψ (coadjointValue s ξ) := by
  induction s using TensorProduct.induction_on with
  | zero => simp [coadjointValue_map_zero]
  | add x y hx hy => simp only [coadjointValue_map_add, map_add, LinearMap.add_apply, hx, hy]
  | tmul a φ => simp [coadjointValue]

omit [Algebra.FiniteType k H] in
/-- The values of invariant polynomials commute with changes of coefficients. -/
theorem lift_coadjointValue_rTensor {A : Type*} [CommRing A] [Algebra k A] {B : Type*}
    [CommRing B] [Algebra k B] (ψ : A →ₐ[k] B)
    (s : A ⊗[k] Module.Dual k (PointDerivation k H))
    (f : SymmetricAlgebra k (PointDerivation k H)) :
    SymmetricAlgebra.lift (coadjointValue (ψ.toLinearMap.rTensor _ s)) f =
      ψ (SymmetricAlgebra.lift (coadjointValue s) f) :=
  have key : SymmetricAlgebra.lift (coadjointValue (ψ.toLinearMap.rTensor _ s)) =
      ψ.comp (SymmetricAlgebra.lift (coadjointValue s)) :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ => by simp [coadjointValue_rTensor])
  DFunLike.congr_fun key f

end HopfAlgebra

namespace ClassicalLanglands

open HopfAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π)

/-- The twisted section takes at a vector the value of the section at its conjugate. -/
theorem coadjointValue_actTwist (U : Y.Opens)
    (s : totalSections f π U ⊗[k] coadjointComodule k H) (ξ : PointDerivation k H) :
    coadjointValue (actTwist f π α hα (coadjointComodule k H) U s) ξ =
      LinearMap.mul' k (productSections (H := H) f π U) (TensorProduct.map
        ((actMap f π α hα U).toLinearMap ∘ₗ coadjointValue s)
        ((groupMap f π U).toLinearMap ∘ₗ HopfAlgebra.antipode k)
        (show PointDerivation k H ⊗[k] H from (adjointComodule k H).coact ξ)) := by
  induction s using TensorProduct.induction_on with
  | zero =>
    rw [map_zero]
    erw [coadjointValue_map_zero, coadjointValue_map_zero]
    rw [LinearMap.comp_zero, TensorProduct.map_zero_left, LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero]
  | add x y hx hy =>
    rw [map_add]
    erw [coadjointValue_map_add, coadjointValue_map_add]
    rw [LinearMap.comp_add, TensorProduct.map_add_left, LinearMap.add_apply, LinearMap.add_apply,
      map_add]
    exact congrArg₂ (· + ·) hx hy
  | tmul a φ =>
    have h : ∀ z : Module.Dual k (PointDerivation k H) ⊗[k] H,
        coadjointValue (actMap f π α hα U a •
          TensorProduct.comm k _ (productSections (H := H) f π U)
          ((groupMap f π U).toLinearMap.lTensor _ z)) ξ =
          actMap f π α hα U a * groupMap f π U (dualTensorHomEquiv k _ H z ξ) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp [coadjointValue_map_zero]
      | add x y hx hy =>
        simp only [coadjointValue_map_add, map_add, smul_add, LinearMap.add_apply, mul_add, hx, hy]
      | tmul ψ b =>
        rw [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, TensorProduct.smul_tmul', smul_eq_mul]
        simp [coadjointValue]
    rw [actTwist_tmul]
    refine (h ((coadjointComodule k H).coact φ)).trans ?_
    change actMap f π α hα U a * groupMap f π U (dualTensorHomEquiv k _ H
      ((dualTensorHomEquiv k _ H).symm (LinearMap.llcomp k _ H H (HopfAlgebra.antipode k)
        (TensorProduct.curry (FDComod.coeffTensor (adjointComodule k H)) φ))) ξ) = _
    rw [LinearEquiv.apply_symm_apply]
    change actMap f π α hα U a * groupMap f π U (HopfAlgebra.antipode k
      (TensorProduct.lid k H ((show Module.Dual k (PointDerivation k H) from φ).rTensor H
        (show PointDerivation k H ⊗[k] H from (adjointComodule k H).coact ξ)))) = _
    generalize (show PointDerivation k H ⊗[k] H from (adjointComodule k H).coact ξ) = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul η b =>
      let φ' : Module.Dual k (PointDerivation k H) := φ
      change actMap f π α hα U a * groupMap f π U (HopfAlgebra.antipode k (φ' η • b)) =
        actMap f π α hα U (φ' η • a) * groupMap f π U (HopfAlgebra.antipode k b)
      rw [map_smul, map_smul, map_smul, mul_smul_comm, smul_mul_assoc]

/-- The value of an invariant polynomial at a section of the coadjoint bundle is invariant. -/
theorem projMap_lift_coadjointValue [IsAlgClosed k] [CharZero k] (U : Y.Opens)
    (s : equivariantSections f π α hα (coadjointComodule k H) U)
    {p : SymmetricAlgebra k (PointDerivation k H)}
    (hinv : ∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g p = p) :
    projMap (H := H) f π U (SymmetricAlgebra.lift (coadjointValue s.1) p) =
      actMap f π α hα U (SymmetricAlgebra.lift (coadjointValue s.1) p) := by
  have h : constTwist f π (coadjointComodule k H) U s.1 =
      actTwist f π α hα (coadjointComodule k H) U s.1 := s.2
  rw [← lift_coadjointValue_rTensor (projMap (H := H) f π U) s.1 p]
  change SymmetricAlgebra.lift (coadjointValue (constTwist f π (coadjointComodule k H) U s.1)) p = _
  rw [h]
  let Φ := Algebra.TensorProduct.lift
    ((actMap f π α hα U).comp (SymmetricAlgebra.lift (coadjointValue s.1)))
    ((groupMap f π U).comp (HopfAlgebra.antipodeAlgHom k H)) fun _ _ => Commute.all _ _
  have hΦ : SymmetricAlgebra.lift
      (coadjointValue (actTwist f π α hα (coadjointComodule k H) U s.1)) =
        Φ.comp (adjointPolynomialCoact k H) :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ => by
      change SymmetricAlgebra.lift _ (SymmetricAlgebra.ι k _ ξ) =
        Φ (adjointPolynomialCoact k H (SymmetricAlgebra.ι k _ ξ))
      rw [SymmetricAlgebra.lift_ι_apply, adjointPolynomialCoact, SymmetricAlgebra.lift_ι_apply]
      refine (coadjointValue_actTwist f π α hα U s.1 ξ).trans ?_
      change _ = Φ ((SymmetricAlgebra.ι k (PointDerivation k H)).rTensor H
        (show PointDerivation k H ⊗[k] H from (adjointComodule k H).coact ξ))
      generalize (show PointDerivation k H ⊗[k] H from (adjointComodule k H).coact ξ) = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul η b => simp [Φ])
  rw [hΦ, AlgHom.comp_apply, adjointPolynomialCoact_eq_tmul_one hinv]
  simp [Φ]

variable (hfix : ∀ (U : Y.Opens) (a : totalSections f π U),
  projMap (H := H) f π U a = actMap f π α hα U a → ∃! r : Γ(Y, U), (π.app U).hom r = a)

include hfix in
/-- A section of the coadjoint bundle is nilpotent if it is so after pulling back along a map
through which the functions on the base are seen. -/
theorem isNilpotentCoadjoint_of_pullback [IsAlgClosed k] [CharZero k] (U : Y.Opens)
    (s : equivariantSections f π α hα (coadjointComodule k H) U) {A : Type v} [CommRing A]
    [Algebra k A] (ψ : totalSections f π U →ₐ[k] A)
    (hψ : ∀ r, ψ (SquareRoot.toTotal f π U r) = 0 → r = 0)
    (hs : IsNilpotentCoadjoint (ψ.toLinearMap.rTensor _ s.1)) :
    IsNilpotentCoadjoint s.1 := by
  intro n hn p hp hinv
  obtain ⟨r, hr, -⟩ := hfix U _
    (projMap_lift_coadjointValue f π α hα U s (adjointOnPolynomials_eq_self hinv))
  have h0 : r = 0 := hψ r (by
    rw [show SquareRoot.toTotal f π U r = SymmetricAlgebra.lift (coadjointValue s.1) p from hr]
    exact (lift_coadjointValue_rTensor ψ s.1 p).symm.trans (hs n hn p hp hinv))
  exact hr.symm.trans (h0 ▸ map_zero _)

include hfix in
/-- **A section of the coadjoint bundle that kills the Lie algebra of a parabolic on a reduction
to it is nilpotent.** -/
theorem isNilpotentCoadjoint_of_reduction [IsAlgClosed k] [CharZero k]
    [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {H' : Type u} [CommRing H']
    [HopfAlgebra k H'] {ρ : H →ₐc[k] H'} (hρ : IsParabolic ρ) (U : Y.Opens)
    (s : equivariantSections f π α hα (coadjointComodule k H) U) {A : Type v} [CommRing A]
    [Algebra k A] (ψ : totalSections f π U →ₐ[k] A)
    (hψ : ∀ r, ψ (SquareRoot.toTotal f π U r) = 0 → r = 0)
    (hs : ∀ η, ψ (coadjointValue s.1 (PointDerivation.map ρ η)) = 0) :
    IsNilpotentCoadjoint s.1 :=
  isNilpotentCoadjoint_of_pullback f π α hα hfix U s ψ hψ
    (hρ.isNilpotentCoadjoint hH fun η => (coadjointValue_rTensor ψ s.1 _).trans (hs η))

end ClassicalLanglands

namespace ClassicalLanglands.LocalSystemPoint

open HopfAlgebra AlgebraicGeometry.SchemeTorsor MonoidalCategory CartesianMonoidalCategory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))

/-- **A horizontal coadjoint section that kills `Lie P` on a reduction to a parabolic `P` is
nilpotent.** -/
theorem isNilpotentSection_of_reduction (hH : IsReductive k H) {H' : Type u} [CommRing H']
    [HopfAlgebra k H'] {ρ : H →ₐc[k] H'} (hρ : IsParabolic ρ)
    (Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
      (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)))
    (j : Q.tot ⟶ A.toBunPoint.torsor.tot) (hj : j ≫ A.toBunPoint.torsor.proj = Q.proj)
    (s : A.horizontalSections (coadjointComodule k H))
    (hs : ∀ η, totalPullback (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)).hom
      _ A.toBunPoint.torsor.proj.left Q.proj.left (𝟙 _) (Category.id_comp _) j.left
      ((congrArg CommaMorphism.left hj).trans (Category.comp_id _).symm) ⊤
      (coadjointValue (show equivariantSections _ A.toBunPoint.torsor.proj.left
        A.toBunPoint.torsor.schemeAct A.toBunPoint.torsor.schemeAct_proj
        (coadjointComodule k H) _ from s.1).1 (PointDerivation.map ρ η)) = 0) :
    A.IsNilpotentSection s := by
  refine isNilpotentCoadjoint_of_reduction _ _ _ A.toBunPoint.torsor.schemeAct_proj
    A.toBunPoint.torsor.isTorsorAction.existsUnique_toTotal hH hρ _ _ _ (fun r hr => ?_) hs
  refine SquareRoot.app_injective _ Q.proj.left Q.schemeAct Q.schemeAct_proj
    Q.isTorsorAction.existsUnique_toTotal ⊤ ?_
  refine Eq.trans ?_ (map_zero _).symm
  exact (totalPullback_app _ _ A.toBunPoint.torsor.proj.left Q.proj.left (𝟙 _) (Category.id_comp _)
    j.left ((congrArg CommaMorphism.left hj).trans (Category.comp_id _).symm) ⊤ r).symm.trans hr

end ClassicalLanglands.LocalSystemPoint

end
