/-
The ribbon structure and the representations of a semisimple quasitriangular Hopf algebra.
-/
import Canon.Hopf.FDRep.LeftDual
import Canon.Hopf.FDRep.RibbonCategory
import Canon.Lemmas.Hopf.DrinfeldGroupLikeIntegral
import Canon.Lemmas.Hopf.FDRepModular
import Canon.Lemmas.Hopf.FDRepPivotal
import Canon.Lemmas.Hopf.LarsonRadford
import Canon.TensorCat.SphericalFusion

/-!
# Representations of semisimple Hopf algebras in characteristic zero

Let `H` be a semisimple Hopf algebra of finite dimension over an algebraically closed field of
characteristic zero.

* `HandleCalculus.isRibbonElement_drinfeldElement_of_isSemisimpleRing`: the Drinfeld element of
  a universal R-matrix on `H` is a ribbon element.
* `HandleCalculus.isPremodular_ribbonTwist`: with this twist the representations form a
  premodular category.
* `HandleCalculus.isSphericalFusion_fdRep`: for the pivotal element `1` the representations form
  a spherical fusion category.
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace HandleCalculus

universe u

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H] [IsSemisimpleRing H]

omit [IsAlgClosed k] [IsSemisimpleRing H] in
variable (k H) in
/-- The dimension of a Hopf algebra is not zero in a field of characteristic zero. -/
theorem finrank_ne_zero : (Module.finrank k H : k) ≠ 0 := by
  have : Nontrivial H := nontrivial_of_ne 1 0 (Hopf.one_ne_zero_of_hopfAlgebra k H)
  exact Nat.cast_ne_zero.2 Module.finrank_pos.ne'

/-- The Drinfeld element of a universal R-matrix on a semisimple Hopf algebra is fixed by the
antipode: `H` is unimodular and has a two-sided integral on it. -/
theorem antipode_drinfeldElement_of_isSemisimpleRing {R : H ⊗[k] H}
    (hR : Hopf.IsUniversalRMatrix k R) :
    HopfAlgebra.antipode k (Hopf.drinfeldElement k R) = Hopf.drinfeldElement k R := by
  obtain ⟨Λ, hl, hr, hε⟩ :=
    Hopf.exists_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
  have hΛ0 : Λ ≠ 0 := by
    rintro rfl
    simp at hε
  obtain ⟨φ, hφl, hφ, h1⟩ := Hopf.exists_integralOn_of_isSemisimpleRing k H
  have hφ0 : φ ≠ 0 := by
    rintro rfl
    simp at h1
  have hg : Hopf.hitLeft k φ Λ = φ Λ • (1 : H) := hφl Λ
  have h := hR.drinfeldElement_mul_rid_lTensor_eq (χ := Bialgebra.counitAlgHom k H) hl
    (fun a => hr a) hφ (hφ.apply_isLeftIntegral_ne_zero hφ0 hl hΛ0) hg
  rw [Bialgebra.toLinearMap_counitAlgHom, hR.rid_counit_lTensor, mul_one, mul_one] at h
  exact h.symm

/-- The Drinfeld element of a universal R-matrix on a semisimple Hopf algebra is central, as the
square of the antipode is the identity. -/
theorem drinfeldElement_central_of_isSemisimpleRing {R : H ⊗[k] H}
    (hR : Hopf.IsUniversalRMatrix k R) (x : H) :
    Hopf.drinfeldElement k R * x = x * Hopf.drinfeldElement k R := by
  rw [← hR.antipode_antipode_mul_drinfeldElement x,
    Hopf.isInvolutory_of_isSemisimpleRing k H x]

/-- The Drinfeld element of a universal R-matrix on a semisimple Hopf algebra is a ribbon
element. -/
theorem isRibbonElement_drinfeldElement_of_isSemisimpleRing {R : H ⊗[k] H}
    (hR : Hopf.IsUniversalRMatrix k R) :
    Hopf.IsRibbonElement k R (Hopf.drinfeldElement k R) :=
  hR.isRibbonElement_drinfeldElement (drinfeldElement_central_of_isSemisimpleRing hR)
    (antipode_drinfeldElement_of_isSemisimpleRing hR)

omit [CharZero k] in
/-- The representations of a semisimple Hopf algebra with a ribbon element, with the braiding
and the twist of `Hopf.FDRep.ribbonCategory`, form a premodular category. -/
theorem isPremodular_ribbonTwist {R : H ⊗[k] H} {v : H} (hv : Hopf.IsRibbonElement k R v) :
    letI : BraidedCategory (Hopf.FDRep k H) := (Hopf.FDRep.ribbonCategory hv).1.1
    TensorCat.IsPremodular k (Hopf.FDRep.ribbonCategory hv).1.2 :=
  ⟨Hopf.FDRep.isFusion_of_isSemisimpleRing hv, (Hopf.FDRep.ribbonCategory hv).2⟩

omit [CharZero k] in
open Hopf.FDRep in
/-- The representations of a semisimple Hopf algebra over an algebraically closed field form a
fusion category. -/
theorem isFusion_fdRep : TensorCat.IsFusion k (Hopf.FDRep k H) := by
  obtain ⟨N, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k H
  refine SemisimpleAbelian.isFusion_of_split_family (C := Hopf.FDRep k H) k (block e)
    (block_end_eq_smul e) (fun _ _ h f => block_hom_eq_zero e h f)
    (exists_bicone_block e fun j => (hd j).pos) ⟨rigidCategory⟩
    inferInstance inferInstance ⟨fun a b h => ?_, fun f => ?_⟩
  · have h1 := congrArg (fun g : 𝟙_ (Hopf.FDRep k H) ⟶ 𝟙_ (Hopf.FDRep k H) => g.1 (1 : k))
      (show a • 𝟙 (𝟙_ (Hopf.FDRep k H)) = b • 𝟙 _ by
        simpa [Algebra.algebraMap_eq_smul_one] using h)
    simpa [smul_val, id_val] using h1
  · exact ⟨_, (Algebra.algebraMap_eq_smul_one _).trans (unit_end_val f).symm⟩

/-- The element `1` of a semisimple Hopf algebra is pivotal, as the square of the antipode is
the identity. -/
theorem isPivotalElem_one_of_isSemisimpleRing : Hopf.IsPivotalElem k (1 : H) :=
  Hopf.isPivotalElem_one_iff.2 (Hopf.isInvolutory_of_isSemisimpleRing k H)

/-- For the pivotal structure of `1`, the representations of a semisimple Hopf algebra form a
spherical fusion category. -/
theorem isSphericalFusion_fdRep (hg : Hopf.IsPivotalElem k (1 : H)) :
    letI : PivotalCategoryB (Hopf.FDRep k H) := Hopf.FDRep.pivotalCategory hg
    TensorCat.IsSphericalFusion k (Hopf.FDRep k H) :=
  letI : PivotalCategoryB (Hopf.FDRep k H) := Hopf.FDRep.pivotalCategory hg
  { toIsFusion := isFusion_fdRep
    toIsSpherical := Hopf.FDRep.isSpherical_of_isInvolutory
      (Hopf.isInvolutory_of_isSemisimpleRing k H) }

end HandleCalculus
