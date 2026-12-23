/-
The product of lines classifies the tensor product of line bundles.
-/
import Canon.FurtherTheory.StolzTeichner.ProjectiveSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Products of lines and tensor products of line bundles

The map `ℂPᵐ × ℂPⁿ → ℂPᵐ⁺ⁿ` that multiplies lines of polynomials pulls the tautological line bundle
back to the exterior tensor product of the two tautological line bundles
(`FurtherTheory.ProjectiveSpace.exists_tensor_tautological`).
-/

open Bundle Polynomial Projectivization TensorProduct
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace FurtherTheory.ProjectiveSpace

/-- The product of two polynomials, given by their coefficients. -/
private def mulCoeff (m n : ℕ) : (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ]
    Fin (m + n + 1) → ℂ :=
  ((LinearMap.mul ℂ ℂ[X]).compl₁₂ (ofFn (m + 1)) (ofFn (n + 1))).compr₂ (toFn (m + n + 1))

/-- **The product of lines classifies the tensor product of line bundles.** There is a continuous
map of the total spaces of the tautological line bundles over the map `ℂPᵐ × ℂPⁿ → ℂPᵐ⁺ⁿ`. On the
fibres over `x` and `y` it is an isomorphism from the tensor product of the two lines to the line of
the product: the tautological bundle of `ℂPᵐ⁺ⁿ` pulls back to the exterior tensor product of those
of `ℂPᵐ` and `ℂPⁿ`. -/
theorem exists_tensor_tautological (m n : ℕ) :
    ∃ Φ : C(TotalSpace ℂ (Tautological ℂ (Fin (m + 1) → ℂ)) ×
        TotalSpace ℂ (Tautological ℂ (Fin (n + 1) → ℂ)),
        TotalSpace ℂ (Tautological ℂ (Fin (m + n + 1) → ℂ))),
      ∀ (x : ProjectiveSpace m) (y : ProjectiveSpace n),
        ∃ e : x.submodule ⊗[ℂ] y.submodule ≃ₗ[ℂ] (mul m n (x, y)).submodule,
          ∀ v w, Φ (⟨x, v⟩, ⟨y, w⟩) = ⟨mul m n (x, y), e (v ⊗ₜ w)⟩ := by
  have hs (x : ProjectiveSpace m) (y : ProjectiveSpace n) :
      (mul m n (x, y)).submodule = ℂ ∙ mulCoeff m n x.rep y.rep := Projectivization.submodule_mk _ _
  have hm {x : ProjectiveSpace m} {y : ProjectiveSpace n} (v : x.submodule) (w : y.submodule) :
      mulCoeff m n v w ∈ (mul m n (x, y)).submodule := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (x.submodule_eq.le v.2)
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (y.submodule_eq.le w.2)
    rw [hs, ← ha, ← hb, map_smul, map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hi (k : ℕ) : Continuous (Tautological.inclusion ℂ (Fin (k + 1) → ℂ)) :=
    continuous_induced_dom
  refine ⟨⟨fun p => ⟨mul m n (p.1.1, p.2.1), ⟨mulCoeff m n p.1.2 p.2.2, hm p.1.2 p.2.2⟩⟩,
    continuous_induced_rng.2 ?_⟩, fun x y => ?_⟩
  · have h := (hi m).prodMap (hi n)
    have h1 := (mul m n).continuous.comp (h.fst.fst.prodMk h.snd.fst)
    have h2 := (mulCoeff m n).toContinuousBilinearMap.continuous₂.comp (h.fst.snd.prodMk h.snd.snd)
    exact h1.prodMk h2
  · let B : x.submodule →ₗ[ℂ] y.submodule →ₗ[ℂ] (mul m n (x, y)).submodule :=
      LinearMap.mk₂ ℂ (fun v w => ⟨mulCoeff m n v w, hm v w⟩)
        (fun v v' w => Subtype.ext (LinearMap.map_add₂ _ _ _ _))
        (fun c v w => Subtype.ext (LinearMap.map_smul₂ _ _ _ _))
        (fun v w w' => Subtype.ext (map_add _ _ _)) fun c v w => Subtype.ext (map_smul _ _ _)
    have hB : Function.Surjective (lift B) := fun z => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((hs x y).le z.2)
      refine ⟨c • (⟨x.rep, x.submodule_eq.ge (Submodule.mem_span_singleton_self _)⟩ ⊗ₜ
        ⟨y.rep, y.submodule_eq.ge (Submodule.mem_span_singleton_self _)⟩), ?_⟩
      rw [map_smul, lift.tmul]
      exact Subtype.ext hc
    have hr : Module.finrank ℂ (x.submodule ⊗[ℂ] y.submodule) =
        Module.finrank ℂ (mul m n (x, y)).submodule := by
      rw [Module.finrank_tensorProduct, finrank_submodule, finrank_submodule, finrank_submodule]
    have hi : Function.Injective (lift B) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (V := x.submodule ⊗[ℂ] y.submodule) hr).2 hB
    exact ⟨.ofBijective (lift B) ⟨hi, hB⟩, fun v w => rfl⟩

end FurtherTheory.ProjectiveSpace
