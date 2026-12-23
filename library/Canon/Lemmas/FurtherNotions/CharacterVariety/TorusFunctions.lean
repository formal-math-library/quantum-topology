/-
The functions on a torus.
-/
import Canon.Lemmas.QuantumGroup.ClassicalRepExamples
import Canon.Lemmas.ShortProofs.GoodLocus.CharacterVariety
import Canon.Lemmas.ShortProofs.GoodLocus.RegularRepresentation

/-!
# Functions on a torus

The characters of the weight lattice are a basis of the functions on a torus, and all functions
on its representations are invariant.

## Main definitions and results

* `FurtherNotions.TorusFunctions.charBasis`: the basis of the characters.
* `FurtherNotions.TorusFunctions.comul_char`: they are group-like.
* `FurtherNotions.TorusFunctions.mem_coordinateRing`: the invariance.
-/

open TensorProduct AffineGroup QuantumGroup QuantumGroup.ReductiveDatum
  QuantumGroup.ReductiveDatum.envelopingAlgebra ChainFactorization
  ChainFactorization.ClassicalCharacterVariety ShortProofs.GoodLocus

noncomputable section

-- the module structures of `O(G)` agree only after unfolding its ring structure
set_option backward.isDefEq.respectTransparency false

namespace FurtherNotions.TorusFunctions

variable {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

instance finite_torusChar (x : Λ) : Module.Finite ℂ (ClassicalRep.torusChar ℂ x).V :=
  inferInstanceAs (Module.Finite ℂ ℂ)

/-- The basis vector of a character. -/
abbrev unitVec (x : Λ) : (ClassicalRep.torusChar ℂ x).V := (1 : ℂ)

/-- The coordinate of a character. -/
abbrev unitForm (x : Λ) : Module.Dual ℂ (ClassicalRep.torusChar ℂ x).V :=
  (LinearMap.id : ℂ →ₗ[ℂ] ℂ)

/-- The character of weight `x` as a function on a torus. -/
abbrev char (x : Λ) : ClassicalFunctions (torus Λ) :=
  ClassicalFunctions.coeff (ClassicalRep.torusChar ℂ x) (unitVec x) (unitForm x)

/-- A character is multiplicative. -/
theorem functional_char_mul (x : Λ) (a b : (torus Λ).envelopingAlgebra ℂ) :
    functional (torus Λ) (char x) (a * b) =
      functional (torus Λ) (char x) a * functional (torus Λ) (char x) b := by
  let ρ : (torus Λ).envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ ℂ := (ClassicalRep.torusChar ℂ x).ρ
  have h : ρ (a * b) 1 = ρ a (ρ b 1 • 1) := by rw [map_mul, smul_eq_mul, mul_one]; rfl
  exact h.trans ((map_smul _ _ _).trans (mul_comm _ _))

theorem functional_char_one (x : Λ) : functional (torus Λ) (char x) 1 = 1 :=
  LinearMap.congr_fun (map_one (ClassicalRep.torusChar ℂ x).ρ) (unitVec x)

theorem functional_char_h (x : Λ) (μ : Λ →+ ℤ) :
    functional (torus Λ) (char x) (ι (torus Λ) ℂ (lieAlgebra.h (torus Λ) ℂ μ)) = μ x :=
  (torusRep_h ℂ _ μ 1).trans (mul_one _)

/-- The functions of weight `x` are the multiples of the character. -/
theorem eq_smul_char {x : Λ} {f : ClassicalFunctions (torus Λ)}
    (hf : f ∈ weightSpace (torus Λ) ℂ (translate (torus Λ)) x) :
    f = functional (torus Λ) f 1 • char x := by
  have h : Hopf.IsRepHom (torusRep ℂ ((Int.castAddHom ℂ).comp (AddMonoidHom.eval x)))
      (translate (torus Λ)) (LinearMap.toSpanSingleton ℂ (ClassicalFunctions (torus Λ)) f) :=
    isRepHom_of_generators _ (fun μ z => by
      rw [torusRep_h, LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, map_smul,
        mem_weightSpace.1 hf μ, smul_smul, mul_comm]
      rfl) (fun i => i.elim0) fun i => i.elim0
  refine functional_injective _ (LinearMap.ext fun a => ?_)
  have h1 := congrArg (fun f => functional (torus Λ) f 1) (LinearMap.congr_fun (h a) 1)
  simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul, map_smul,
    functional_translate, one_mul] at h1
  rw [← h1, map_smul]
  exact mul_comm _ _

/-- The characters are a basis of the functions on a torus. -/
def charBasis (Λ : Type*) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] :
    Module.Basis Λ ℂ (ClassicalFunctions (torus Λ)) :=
  .mk (v := char) ((iSupIndep_weightSpace (translate (torus Λ))).linearIndependent _ (fun x =>
    mem_weightSpace.2 fun μ => functional_injective _ (LinearMap.ext fun a => by
      rw [functional_translate, functional_char_mul, functional_char_h, map_smul, mul_comm]
      rfl)) fun x h => by
    have h1 : (1 : ℂ) = 0 := by
      simpa [functional_char_one] using congrArg (fun f => functional (torus Λ) f 1) h
    exact one_ne_zero h1) (by
    rw [← iSup_weightSpace_translate (torus Λ)]
    refine iSup_le fun x f hf => ?_
    rw [eq_smul_char hf]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩))

theorem charBasis_apply (x : Λ) : charBasis Λ x = char x :=
  Module.Basis.mk_apply _ _ x

/-- The characters are group-like. -/
theorem comul_char (x : Λ) : Coalgebra.comul (R := ℂ) (char x) = char x ⊗ₜ[ℂ] char x :=
  Hopf.DualSubalgebra.comul_eq (Hopf.FDRep.isClosed_coeffSubalgebra (isGroupRep_dual (torus Λ)))
    fun a b => (functional_char_mul x a b).symm

/-- The points of a torus commute. -/
theorem points_mul_comm {A : Type*} [CommRing A] [Algebra ℂ A]
    (a b : Points ℂ (ClassicalFunctions (torus Λ)) A) : a * b = b * a := by
  suffices h : (a * b).hom.toLinearMap = (b * a).hom.toLinearMap from
    Points.ext fun x => LinearMap.congr_fun h x
  refine (charBasis Λ).ext fun x => ?_
  simp [charBasis_apply, Points.mul_hom, comul_char, mul_comm]

/-- For a group with commuting points all functions on the representations are invariant. -/
theorem mem_coordinateRing {H : Type*} [CommRing H] [HopfAlgebra ℂ H] {g : ℕ}
    (hc : ∀ a b : Points ℂ H (RepRing H g ⊗[ℂ] H), a * b = b * a) (f : RepRing H g) :
    f ∈ CoordinateRing H g :=
  DFunLike.congr_fun (repRing_algHom_ext fun i => by
    refine (map_framedLift_universalPoint (conjugatePoint H g) i).trans ?_
    rw [conjugatePoint, MulAut.conj_apply, hc (conjugator H g), mul_inv_cancel_right]) f

end FurtherNotions.TorusFunctions

end
