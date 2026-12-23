import Canon.Lemmas.AlgebraicGeometry.ConstantPoint
import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.PointValues
import Canon.Lemmas.MatrixFactorization.WeightDecomposition
import Canon.Lemmas.FurtherNotions.HilbertAction.ChartGrading
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The torus of the plane

The torus `ℂˣ × ℂˣ` as a group scheme: the spectrum of the group algebra of its characters
`q ^ a * t ^ b`.

## Main definitions and results

* `Supplements.HilbertKTheory.torus`: the group scheme.
* `Supplements.HilbertKTheory.torusPoint`, `torusPoint_surjective`: its points.
* `Supplements.HilbertKTheory.torusFunctionEquiv`: its functions.
* `Supplements.HilbertKTheory.isInternal_weights`: its representations are sums of weight spaces.
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SpecAction
open ComplementaryLemmas MatrixFactorization TensorProduct
open ComplementaryLemmas.CameralPresentation (comorphism comorphism_injective scalars)
open scoped MonObj

namespace Supplements.HilbertKTheory

open Functions

/-! ### The characters -/

/-- The character `q ^ a * t ^ b` for `w = (a, b)`. -/
def weightHom (w : ℤ × ℤ) : ℂˣ × ℂˣ →* ℂ where
  toFun τ := character τ w
  map_one' := by rw [character_one, Units.val_one]
  map_mul' σ τ := by rw [character_mul, Units.val_mul]

theorem weightHom_apply (w : ℤ × ℤ) (τ : ℂˣ × ℂˣ) : weightHom w τ = character τ w :=
  rfl

theorem weightHom_injective : Function.Injective weightHom := fun _ _ h =>
  character_genericPoint_injective congr($h genericPoint)

/-! ### The group scheme -/

/-- The functions on the torus: the combinations of its characters. -/
abbrev TorusFunctions : Type := AddMonoidAlgebra ℂ (ℤ × ℤ)

/-- The torus. -/
def torus : Over (Spec (.of ℂ)) :=
  (Spec (.of TorusFunctions)).asOver (Spec (.of ℂ))

instance : GrpObj torus :=
  inferInstanceAs (GrpObj ((Spec (.of TorusFunctions)).asOver (Spec (.of ℂ))))

/-- The value of a function at a point. -/
def torusValue (τ : ℂˣ × ℂˣ) : TorusFunctions →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (ℤ × ℤ)
    { toFun := fun w => character τ w.toAdd
      map_one' := by rw [toAdd_one, character_zero, Units.val_one]
      map_mul' := fun v w => by rw [toAdd_mul, character_add, Units.val_mul] }

theorem torusValue_single (τ : ℂˣ × ℂˣ) (w : ℤ × ℤ) (c : ℂ) :
    torusValue τ (AddMonoidAlgebra.single w c) = c * character τ w :=
  AddMonoidAlgebra.lift_single _ _ _

/-- Maps from the functions agree if they agree on the characters. -/
theorem torusValue_eq {f : TorusFunctions →ₐ[ℂ] ℂ} {τ : ℂˣ × ℂˣ}
    (h : ∀ w, f (AddMonoidAlgebra.single w 1) = character τ w) : torusValue τ = f :=
  AddMonoidAlgebra.algHom_ext (fun w => by rw [torusValue_single, one_mul, h])
    (Subsingleton.elim _ _)

theorem torusValue_one : torusValue 1 = Bialgebra.counitAlgHom ℂ TorusFunctions :=
  torusValue_eq fun w => by
    rw [character_one, Units.val_one]
    exact AddMonoidAlgebra.counit_single _ _

theorem torusValue_mul (σ τ : ℂˣ × ℂˣ) :
    (Algebra.TensorProduct.productMap (torusValue σ) (torusValue τ)).comp
      (Bialgebra.comulAlgHom ℂ TorusFunctions) = torusValue (σ * τ) := by
  refine (torusValue_eq fun w => ?_).symm
  refine (congrArg (Algebra.TensorProduct.productMap (torusValue σ) (torusValue τ))
    (AddMonoidAlgebra.comul_single _ _)).trans ?_
  rw [CommSemiring.comul_apply, TensorProduct.map_tmul]
  refine (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans ?_
  rw [character_mul, Units.val_mul]
  exact congrArg₂ (· * ·) ((torusValue_single _ _ _).trans (one_mul _))
    ((torusValue_single _ _ _).trans (one_mul _))

variable (S : Over (Spec (.of ℂ)))

/-- The points of the torus. -/
def torusPoint : ℂˣ × ℂˣ →* (S ⟶ torus) where
  toFun τ := constantPoint S (torusValue τ)
  map_one' := (congrArg (constantPoint S) torusValue_one).trans constantPoint_counit
  map_mul' σ τ := constantPoint_mul fun x => congr($(torusValue_mul σ τ) x).symm

theorem character_eq (ψ : Multiplicative (ℤ × ℤ) →* ℂˣ) (w : ℤ × ℤ) :
    character (ψ (.ofAdd (1, 0)), ψ (.ofAdd (0, 1))) w = ψ (.ofAdd w) := by
  rw [character, ← map_zpow ψ, ← map_zpow ψ, ← map_mul, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
  congr 2
  ext <;> simp

/-- **Every point of the torus is a pair of numbers.** -/
theorem torusPoint_surjective : Function.Surjective (torusPoint (𝟙_ (Over (Spec (.of ℂ))))) :=
  fun y => by
  obtain ⟨χ, hχ⟩ := constantPoint_surjective (k := ℂ) (A := TorusFunctions) y
  let ψ := ((AddMonoidAlgebra.lift ℂ ℂ (ℤ × ℤ)).symm χ).toHomUnits
  have h : torusValue (ψ (.ofAdd (1, 0)), ψ (.ofAdd (0, 1))) = χ := torusValue_eq fun w => by
    rw [character_eq]
    rfl
  exact ⟨_, (congrArg (constantPoint (𝟙_ (Over (Spec (.of ℂ))))) h).trans hχ⟩

/-- The functions on the torus as functions of its points. -/
def pointFunctions : TorusFunctions →ₐ[ℂ] ℂˣ × ℂˣ → ℂ :=
  AlgHom.pi torusValue

theorem pointFunctions_injective : Function.Injective pointFunctions :=
  (injective_iff_map_eq_zero _).2 fun x hx => by
  have h := (linearIndependent_monoidHom (ℂˣ × ℂˣ) ℂ).comp weightHom weightHom_injective
  refine AddMonoidAlgebra.coeff_eq_zero.1 (linearIndependent_iff.1 h x.coeff (funext fun τ => ?_))
  refine Eq.trans ?_ (congrFun hx τ)
  refine Eq.trans ?_ (AddMonoidAlgebra.lift_apply _ _).symm
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
  rfl

instance : IsAffine torus.left :=
  inferInstanceAs (IsAffine (Spec _))

/-- The functions on the torus are the regular functions of its points. -/
def torusFunctionEquiv : Γ(torus.left, ⊤) ≃+* pointFunctions.range :=
  (Scheme.ΓSpecIso (.of TorusFunctions)).commRingCatIsoToRingEquiv.trans
    (AlgEquiv.ofInjective pointFunctions pointFunctions_injective).toRingEquiv

theorem torusFunctionEquiv_apply (h : Γ(torus.left, ⊤)) (τ : ℂˣ × ℂˣ) :
    (torusFunctionEquiv h).1 τ = Scheme.Modules.pointValue (torusPoint (𝟙_ _) τ) h := by
  let e := (Scheme.ΓSpecIso (.of TorusFunctions)).commRingCatIsoToRingEquiv
  obtain ⟨x, rfl⟩ := e.symm.surjective h
  refine Eq.trans ?_ ((ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℂ)).inv_hom_id
    (torusValue τ x)).symm.trans (congrArg (Scheme.ΓSpecIso (.of ℂ)).hom
      (comorphism_constantPoint (T := 𝟙_ (Over (Spec (.of ℂ)))) (torusValue τ) x).symm))
  exact congrArg (torusValue τ) (e.apply_symm_apply x)

/-! ### The representations -/

theorem weightHom_mem (w : ℤ × ℤ) : (weightHom w : ℂˣ × ℂˣ → ℂ) ∈ pointFunctions.range :=
  ⟨AddMonoidAlgebra.single w 1, funext fun τ => (torusValue_single τ w 1).trans (one_mul _)⟩

/-- The regular functions are the combinations of the characters. -/
theorem mem_span_of_mem_range {f : ℂˣ × ℂˣ → ℂ} (hf : f ∈ pointFunctions.range) :
    f ∈ Submodule.span ℂ (Set.range fun w => (weightHom w : ℂˣ × ℂˣ → ℂ)) := by
  obtain ⟨x, rfl⟩ := hf
  refine (Finsupp.mem_span_range_iff_exists_finsupp).2 ⟨x.coeff, funext fun τ => ?_⟩
  refine Eq.trans ?_ (AddMonoidAlgebra.lift_apply _ _).symm
  rw [Finsupp.sum, Finsupp.sum, Finset.sum_apply]
  rfl

/-- A character that is a regular function is a product of powers of the coordinates. -/
theorem exists_eq_weightHom {χ : ℂˣ × ℂˣ →* ℂ} (h : (χ : ℂˣ × ℂˣ → ℂ) ∈ pointFunctions.range) :
    ∃ w, χ = weightHom w := by
  by_contra hχ
  push Not at hχ
  refine (linearIndependent_monoidHom (ℂˣ × ℂˣ) ℂ).notMem_span_image (s := Set.range weightHom)
    (x := χ) (fun ⟨w, hw⟩ => hχ w hw.symm) ?_
  rw [← Set.range_comp]
  exact mem_span_of_mem_range h

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : ℂˣ × ℂˣ →* Module.End ℂ V}

/-- **The decomposition into weights.** -/
theorem isInternal_weights (hρ : ∀ v, (fun τ => ρ τ v) ∈ regularMaps pointFunctions.range V) :
    DirectSum.IsInternal fun w => weightVectors ρ (weightHom w) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((iSupIndep_weightVectors ρ).comp weightHom_injective) (eq_top_iff.2 fun v _ => ?_)
  have hR : pointFunctions.range ≤ characterRing ℂ (ℂˣ × ℂˣ) := fun _ hf =>
    (Submodule.span_le (p := Subalgebra.toSubmodule (characterRing ℂ (ℂˣ × ℂˣ)))).2
      (Set.range_subset_iff.2 fun w => character_mem_characterRing (weightHom w))
      (mem_span_of_mem_range hf)
  have hv : v ∈ ⨆ χ, weightVectors ρ χ := mem_iSup_weightVectors <|
    regularMaps_induction (P := fun f => f ∈ Submodule.span ℂ _) (hρ v)
      (fun _ ha w => smul_mem_span_characters (hR ha) w) fun _ _ => add_mem
  refine (iSup_le fun χ v hv => ?_ : _ ≤ ⨆ w, weightVectors ρ (weightHom w)) hv
  by_cases h0 : v = 0
  · exact h0 ▸ zero_mem _
  obtain ⟨ξ, hξ⟩ := Module.Projective.exists_dual_eq_one ℂ h0
  have hχ : (fun τ => ξ (ρ τ v)) = χ := funext fun τ => by
    rw [hv τ, map_smul, hξ, smul_eq_mul, mul_one]
  obtain ⟨w, rfl⟩ := exists_eq_weightHom
    (regularMaps_complex.1 (hχ ▸ linearMap_comp_mem_regularMaps ξ (hρ v)))
  exact Submodule.mem_iSup_of_mem w hv

end Supplements.HilbertKTheory

end
