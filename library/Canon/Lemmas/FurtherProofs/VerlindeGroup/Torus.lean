/-
The torus of a Cartan subalgebra with given characters.
-/
import Canon.Lemmas.Algebra.Lie.Sl2Eigenvector
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.Torus
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.TorusAction
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.Reductive
import Canon.Lemmas.Lie.HighestWeightCharacter.WeylFormula
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The torus of a Cartan subalgebra

Let `L` be a complex semisimple Lie algebra, identified with the Lie algebra of an affine algebraic
group.  A Cartan subalgebra `H` is the Lie algebra of a torus whose characters take integral values
on the coroots.  If the fundamental weights are among the characters, they form a basis.

## Main results

* `FurtherProofs.VerlindeRow.exists_torus`: the torus with its coordinates.
-/

noncomputable section

open Coalgebra HopfAlgebra Module LieAlgebra LieAlgebra.IsKilling TensorProduct WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherProofs.VerlindeRow

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B] [Algebra.FiniteType ℂ B]
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
  (η : L ≃ₗ⁅ℂ⁆ PointDerivation ℂ B)

variable (H) in
/-- The image of the Cartan subalgebra in the Lie algebra of the group. -/
abbrev cartanImage : Submodule ℂ (PointDerivation ℂ B) :=
  H.toSubmodule.map η.toLinearEquiv.toLinearMap

/-- A Cartan subalgebra is toral. -/
theorem isToral_cartanImage : PointDerivation.IsToral (cartanImage H η) where
  lie_eq_zero := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h : ⁅x, y⁆ = 0 := congrArg (fun z : H => (z : L))
      (LieModule.IsTrivial.trivial (⟨x, hx⟩ : H) (⟨y, hy⟩ : H))
    exact (η.map_lie x y).symm.trans ((congrArg η h).trans (map_zero η))
  semisimplePart_eq := by
    rintro _ ⟨x, hx, rfl⟩
    have := η.isKilling
    have hfin : FiniteDimensional ℂ (PointDerivation ℂ B) := η.toLinearEquiv.finiteDimensional
    refine semisimplePart_eq_of_isSemisimple_ad ?_
    exact (LinearEquiv.isSemisimple_iff (ad ℂ L x) (ad ℂ (PointDerivation ℂ B) (η x))
      η.toLinearEquiv (LinearMap.ext fun y => η.map_lie x y)).1
      (isSemisimple_ad_of_mem_isCartanSubalgebra hx)

/-- The characters of the torus are integral at the coroots. -/
theorem exists_int_of_mem_toralCharacters {χ : Dual ℂ (cartanImage H η)}
    (hχ : χ ∈ toralCharacters (isToral_cartanImage (H := H) η)) (α : H.root) :
    ∃ z : ℤ, χ ⟨η ((rootSystem H).coroot α : H), _, ((rootSystem H).coroot α).2, rfl⟩ = z := by
  obtain ⟨f, hf, h0⟩ := (mem_toralCharacters _).1 hχ
  let P := RightComodule.self ℂ B
  obtain ⟨U, hfU, _, hU⟩ := P.exists_finite_stable f
  let A : PointDerivation ℂ B →ₗ⁅ℂ⁆ Module.End ℂ U :=
    { toFun := fun ξ => (P.lieAction ξ).restrict fun x hx => hU.convAction_mem _ hx
      map_add' := fun ξ ζ => LinearMap.ext fun u => Subtype.ext
        (LinearMap.congr_fun (map_add P.lieAction ξ ζ) (u : B))
      map_smul' := fun a ξ => LinearMap.ext fun u => Subtype.ext
        (LinearMap.congr_fun (map_smul P.lieAction a ξ) (u : B))
      map_lie' := fun {ξ ζ} => LinearMap.ext fun u => Subtype.ext
        (LinearMap.congr_fun (P.lieAction.map_lie ξ ζ) (u : B)) }
  have hα : (α : LieModule.Weight ℂ H L).IsNonZero := LieSubalgebra.isNonZero_coe_root α
  obtain ⟨h, e, f', t, he, hf'⟩ := exists_isSl2Triple_of_weight_isNonZero hα
  have hh : h = ((rootSystem H).coroot α : H) := t.h_eq_coroot hα he hf'
  set ξ : cartanImage H η := ⟨η ((rootSystem H).coroot α : H), _, ((rootSystem H).coroot α).2, rfl⟩
  have hfU' : A (η h) ⟨f, hfU⟩ = χ ξ • (⟨f, hfU⟩ : U) := Subtype.ext (by
    subst hh
    exact (P.mem_torusWeightSpace _).1 hf ξ)
  have hf0 : (⟨f, hfU⟩ : U) ≠ 0 := fun h =>
    h0 (by rw [show f = 0 from congrArg Subtype.val h, map_zero])
  by_cases hA : A (η h) = 0
  · refine ⟨0, ?_⟩
    rw [hA, LinearMap.zero_apply, eq_comm, smul_eq_zero] at hfU'
    simpa using hfU'.resolve_right hf0
  · have hA' : IsSl2Triple (A (η h)) (A (η e)) (A (η f')) :=
      { h_ne_zero := hA
        lie_e_f := by rw [← LieHom.map_lie, ← LieEquiv.map_lie, t.lie_e_f]
        lie_h_e_nsmul := by
          rw [← LieHom.map_lie, ← LieEquiv.map_lie, t.lie_h_e_nsmul, map_nsmul, map_nsmul]
        lie_h_f_nsmul := by
          rw [← LieHom.map_lie, ← LieEquiv.map_lie, t.lie_h_f_nsmul, map_neg, map_neg, map_nsmul,
            map_nsmul] }
    exact hA'.exists_int_of_lie_h hf0 hfU'

variable {b : (rootSystem H).Base} {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ ↥b.support)

/-- **The torus of a Cartan subalgebra.**  If for each simple coroot there is a function that does
not vanish at the unit and has the fundamental weight of the coroot, then the characters of the
torus are given by their values at the simple coroots. -/
theorem exists_torus (hf : ∀ i, ∃ f : B, counit (R := ℂ) f ≠ 0 ∧
    ∀ j, invariantDerivation ℂ B (η ((rootSystem H).coroot (e j : H.root) : H)) f =
      ((Pi.single i 1 : I → ℤ) j : ℂ) • f) :
    ∃ τ : B →ₐc[ℂ] AddMonoidAlgebra ℂ (I → ℤ), Function.Surjective τ ∧
      ∀ i, torusLie τ ((Int.castAddHom ℂ).comp (Pi.evalAddMonoidHom _ i)) =
        η ((rootSystem H).coroot (e i : H.root) : H) := by
  obtain ⟨ω, hω⟩ := exists_weightHom H e
  let κ : H.toSubmodule ≃ₗ[ℂ] cartanImage H η := η.toLinearEquiv.submoduleMap H.toSubmodule
  let ht := isToral_cartanImage (H := H) η
  let W : (I → ℤ) →+ Dual ℂ (cartanImage H η) :=
    AddMonoidHom.mk' (fun y => (show Dual ℂ H.toSubmodule from ω y) ∘ₗ κ.symm.toLinearMap)
      fun y z => by rw [map_add]; rfl
  have hW : ∀ y (x : H), W y (κ x) = ω y x := fun y x =>
    congrArg (ω y) (κ.symm_apply_apply x)
  have hmem : ∀ y, W y ∈ toralCharacters ht := fun y => by
    have h1 : ∀ i, W (Pi.single i 1) ∈ toralCharacters ht := fun i => by
      obtain ⟨f, h0, hfi⟩ := hf i
      let a : H →ₗ[ℂ] B := LinearMap.applyₗ f ∘ₗ
        (RightComodule.self ℂ B).lieAction.toLinearMap ∘ₗ η.toLinearEquiv.toLinearMap ∘ₗ
          H.toSubmodule.subtype
      have ha : a = (ω (Pi.single i 1)).smulRight f := b.toCoweightBasis.ext fun j => by
        rw [b.toCoweightBasis_apply, ← e.apply_symm_apply j, LinearMap.smulRight_apply, hω]
        exact hfi _
      refine (mem_toralCharacters ht).2 ⟨f, mem_functionWeightSpace.2 fun ξ => ?_, h0⟩
      obtain ⟨x, rfl⟩ := κ.surjective ξ
      rw [hW]
      exact LinearMap.congr_fun ha x
    rw [← Finset.univ_sum_single y, map_sum]
    refine sum_mem fun i _ => ?_
    rw [show Pi.single i (y i) = y i • Pi.single (M := fun _ => ℤ) i 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_zsmul]
    exact zsmul_mem (h1 i) _
  have hWinj : Function.Injective (W.codRestrict (toralCharacters ht) hmem) := fun y z h =>
    funext fun i => by
      have h1 := LinearMap.congr_fun (congrArg Subtype.val h) (κ ((rootSystem H).coroot (e i)))
      exact Int.cast_injective (α := ℂ) (by rw [← hω y, ← hω z, ← hW, ← hW]; exact h1)
  have hWsurj : Function.Surjective (W.codRestrict (toralCharacters ht) hmem) := fun χ => by
    choose y hy using fun i => exists_int_of_mem_toralCharacters η χ.2 (e i : H.root)
    refine ⟨y, Subtype.ext (LinearMap.ext fun ξ => ?_)⟩
    obtain ⟨x, rfl⟩ := κ.surjective ξ
    have h1 : ω y = (χ : Dual ℂ (cartanImage H η)) ∘ₗ κ.toLinearMap :=
      dual_ext_simpleCoroots e fun i => (hω y i).trans (hy i).symm
    exact (hW y x).trans (LinearMap.congr_fun h1 x)
  let E : (I → ℤ) ≃+ toralCharacters ht := AddEquiv.ofBijective _ ⟨hWinj, hWsurj⟩
  refine ⟨(AddMonoidAlgebra.mapDomainBialgHom ℂ E.symm.toAddMonoidHom).comp (toralTorusMap ht),
    ?_, fun i => ?_⟩
  · have h : Function.Surjective
        (AddMonoidAlgebra.mapDomainBialgHom ℂ E.symm.toAddMonoidHom) := fun x => by
      refine ⟨AddMonoidAlgebra.mapDomainBialgHom ℂ E.toAddMonoidHom x, ?_⟩
      have hE : E.symm.toAddMonoidHom.comp E.toAddMonoidHom = .id _ :=
        AddMonoidHom.ext fun y => E.symm_apply_apply y
      rw [← BialgHom.comp_apply, ← AddMonoidAlgebra.mapDomainBialgHom_comp, hE,
        AddMonoidAlgebra.mapDomainBialgHom_id, BialgHom.id_apply]
    exact h.comp (toralTorusMap_surjective ht)
  · refine PointDerivation.ext fun f => LinearMap.congr_fun (ext_functionWeightSpace ht
      (a := PointDerivation.toForm ℂ B (torusLie _ _)) fun χ u hu => ?_) f
    set ξ : cartanImage H η := κ ((rootSystem H).coroot (e i)) with hξ
    have h1 : PointDerivation.toForm ℂ B (η ((rootSystem H).coroot (e i : H.root) : H)) u =
        χ ξ * counit (R := ℂ) u := by
      rw [← smul_eq_mul, ← map_smul, ← mem_functionWeightSpace.1 hu ξ, invariantDerivation_apply,
        counit_formTranslate]
      rfl
    rw [h1, toForm_torusLie]
    by_cases h0 : counit (R := ℂ) u = 0
    · rw [h0, mul_zero]
      show characterForm _ (AddMonoidAlgebra.mapDomainBialgHom ℂ _ (toralTorusMap ht u)) = 0
      rw [toralTorusMap_of_counit_eq_zero ht hu h0, map_zero, map_zero]
    · let χ' : toralCharacters ht := ⟨χ, (mem_toralCharacters ht).2 ⟨u, hu, h0⟩⟩
      show characterForm _ (AddMonoidAlgebra.mapDomainBialgHom ℂ _ (toralTorusMap ht u)) = _
      have h2 : W (E.symm χ') = χ := congrArg Subtype.val (E.apply_symm_apply χ')
      have h3 : AddMonoidAlgebra.mapDomainBialgHom ℂ E.symm.toAddMonoidHom
          (AddMonoidAlgebra.single χ' (counit (R := ℂ) u)) =
            AddMonoidAlgebra.single (E.symm χ') (counit (R := ℂ) u) := by simp
      rw [toralTorusMap_of_mem ht χ' hu, h3, characterForm_single, mul_comm, ← h2, hW, hω]
      rfl

end FurtherProofs.VerlindeRow
