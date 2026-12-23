/-
Closure of the skein algebra of braids into the skein of the annulus.
-/
import Canon.Homfly.AnnulusClosureMap

/-!
# The closure map of the skein algebra of braids

The closure of a product in the skein algebra of braids does not depend on the order of its
factors, and the closures of the skein algebra fill the span of the closed braids.

## Main results

* `Homfly.Annulus.closure_mk`: the closure of the class of a combination.
* `Homfly.Annulus.closure_mul_comm`, `Homfly.Annulus.range_closure`.
-/

noncomputable section

namespace Homfly.Annulus

open Braid

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R) {n : ℕ}

/-- Closures of products do not depend on the order of the factors. -/
theorem braidClosure_mul_comm (α β : BraidGroup n) :
    braidClosure x v z (α * β) = braidClosure x v z (β * α) := by
  simp only [braidClosure, closureClass_eq_braidClass, AnnulusLoop.braidClass_mul_comm]

/-- Closures of combinations of braids do not depend on the order of two factors. -/
theorem closureLin_mul_comm (a b : MonoidAlgebra R (BraidGroup n)) :
    closureLin x v z n (a * b) = closureLin x v z n (b * a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp only [add_mul, mul_add, map_add, ha, ha']
  | single g c =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b b' hb hb' => simp only [add_mul, mul_add, map_add, hb, hb']
    | single h d =>
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, closureLin_single,
        closureLin_single, braidClosure_mul_comm, mul_comm c d]

/-- The closure of the class of a combination. -/
theorem closure_mk (a : MonoidAlgebra R (BraidGroup n)) :
    closure x v z n (RingQuot.mkAlgHom R (skeinRel R (↑x⁻¹ : R) z n) a) =
      closureLin x v z n a := by
  let p : MonoidAlgebra R (BraidGroup n) →ₗ[R] SkeinAlgebra R (↑x⁻¹ : R) z n :=
    (RingQuot.mkAlgHom R (skeinRel R (↑x⁻¹ : R) z n)).toLinearMap
  have h : closure x v z n ∘ₗ p = closureLin x v z n :=
    (MonoidAlgebra.basis (BraidGroup n) R).ext fun g => by
      rw [LinearMap.comp_apply, MonoidAlgebra.basis_apply, closureLin_single, one_smul]
      exact closure_ofBraid x v z n g
  exact LinearMap.congr_fun h a

/-- The closure of a product does not depend on the order of the factors. -/
theorem closure_mul_comm (u w : SkeinAlgebra R (↑x⁻¹ : R) z n) :
    closure x v z n (u * w) = closure x v z n (w * u) := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R _ u
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective R _ w
  exact ((congrArg (closure x v z n) (map_mul _ a b).symm).trans (closure_mk x v z _)).trans
    ((closureLin_mul_comm x v z a b).trans
      ((closure_mk x v z _).symm.trans (congrArg (closure x v z n) (map_mul _ b a))))

/-- The closures of the skein algebra fill the span of the closed braids. -/
theorem range_closure : LinearMap.range (closure x v z n) = closureSpan x v z n := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨u, rfl⟩
    obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R _ u
    rw [closure_mk]
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | single g c =>
      rw [closureLin_single]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨g, rfl⟩)
  · rintro _ ⟨β, rfl⟩
    exact ⟨_, closure_ofBraid x v z n β⟩

end Homfly.Annulus
