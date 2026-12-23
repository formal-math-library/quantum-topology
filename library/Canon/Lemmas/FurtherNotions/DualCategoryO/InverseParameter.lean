/-
The prefundamental representations of O* and those of category O at the inverse parameter.
-/
import Canon.Lemmas.FurtherNotions.DualCategoryO.GradedDual

/-!
# The category `O*` at `q` and category `O` at `q⁻¹`

Let `q q' = 1` and let `ι` be the anti-isomorphism of the Borel algebras at `q` and `q'` that fixes
the generators.  The graded dual of `R^±_{i,a}`, with the action through `S ∘ ι`, is the module
`L^±_{i,a}` at `q'`, and `ι` is adjoint for the pairing.  So the traces of an element on the weight
spaces of the one are those of its image on the weight spaces of the other.

## Main statements

* `FurtherNotions.GradedDual.exists_inverse_parameter`.
-/

open Module MulOpposite QuantumGroup QuantumGroup.QuantumAffine GarsideBaxter.Borel
open scoped ModuleCat

namespace FurtherNotions.GradedDual

/-- Endomorphisms that are adjoint for a perfect pairing have the same trace. -/
theorem trace_eq_of_adjoint {V D : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup D]
    [Module ℂ D] [Module.Finite ℂ V] (e : D ≃ₗ[ℂ] Dual ℂ V) {f : End ℂ V} {g : End ℂ D}
    (h : ∀ u v, e (g u) v = e u (f v)) : LinearMap.trace ℂ D g = LinearMap.trace ℂ V f := by
  rw [← LinearMap.trace_conj' g e, ← LinearMap.trace_transpose' f]
  congr 1
  refine LinearMap.ext fun l => LinearMap.ext fun v => ?_
  simp [LinearEquiv.conj_apply, h]
  rfl

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q q' : ℂˣ}

omit [Fintype I] in
/-- The product of the ℓ-weights of the two signs is trivial. -/
theorem prefundamentalLWeight_mul_neg (i : I) (a : ℂˣ) (s : ℤˣ) :
    QuantumAffine.Borel.prefundamentalLWeight i a s *
      QuantumAffine.Borel.prefundamentalLWeight i a (-s) = 1 := by
  obtain rfl | rfl := Int.units_eq_one_or s
  · exact GarsideBaxter.Baxter.prefundamentalLWeight_mul_neg i a
  · rw [neg_neg, mul_comm]
    exact GarsideBaxter.Baxter.prefundamentalLWeight_mul_neg i a

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  (hqq : q * q' = 1) (hqq' : q' * q = 1) {i : I} {a : ℂˣ} {s : ℤˣ} {V : ModuleCat.{0} (borel C q)}
include hC hind hq

/-- **From `O*` to category `O` at the inverse parameter.** The module `R^±_{i,a}` at `q` is in
duality with the module `L^±_{i,a}` at `q⁻¹`, and the anti-isomorphism `ι` is adjoint. -/
theorem exists_inverse_pairing (hV : IsDualPrefundamental C q i a s V) :
    ∃ (L : ModuleCat.{0} (borel C q')) (β : L →ₗ[ℂ] Dual ℂ V),
      QuantumAffine.Borel.IsCategoryO C q' L ∧
      QuantumAffine.Borel.IsSimpleOfLWeight C q' L
        (QuantumAffine.Borel.prefundamentalLWeight i a s) ∧
      Function.Injective β ∧
      (∀ l : Dual ℂ V, l ∈ LinearMap.range β ↔
        {ω : I → ℂˣ | ∃ v ∈ QuantumAffine.Borel.weightSpace C q V ω, l v ≠ 0}.Finite) ∧
      (∀ (ω : I → ℂˣ) (l : L), l ∈ QuantumAffine.Borel.weightSpace C q' L ω ↔
        ∀ ω' ≠ ω, ∀ v ∈ QuantumAffine.Borel.weightSpace C q V ω', β l v = 0) ∧
      ∀ (b : borel C q) (l : L) (v : V),
        β (unop (invertBorel hqq hqq' b) • l) v = β l (b • v) := by
  obtain ⟨hO, D, hD, hs⟩ := hV
  have hq' : ¬ IsOfFinOrder q' := by
    rw [eq_inv_of_mul_eq_one_right hqq, isOfFinOrder_inv_iff]
    exact hq
  obtain ⟨Δ, hΔ⟩ := exists_coproduct hC hind hq'
  obtain ⟨S, hSk, hSe, hS0⟩ := exists_borelAntipode hC hind hq
  obtain ⟨L, e, Ψ, he, hL, hΨ, -, hLO⟩ :=
    GarsideBaxter.Prefundamental.exists_inverse_lWeight hSk hSe hS0 hC hind hq' hqq' hΔ D hs
  have h : Ψ = QuantumAffine.Borel.prefundamentalLWeight i a s :=
    left_inv_eq_right_inv (funext hΨ) ((mul_comm _ _).trans (prefundamentalLWeight_mul_neg i a s))
  obtain ⟨φ, hφ, hrange, hr, hadj⟩ := exists_pairing hD
  have hadj := hadj S hSk hSe hS0
  have hws := GarsideBaxter.Prefundamental.weightSpace_antipodeTwist hSk hqq' hqq e he
  have hβe : ∀ u, (φ ∘ₗ e.symm.toLinearMap) (e u) = φ u := fun u => by simp
  refine ⟨L, φ ∘ₗ e.symm.toLinearMap, hLO ((isCategoryODual_iff hD).1 hO), h ▸ hL,
    hφ.comp e.symm.injective, fun l => ?_, fun ω l => ?_, fun b l v => ?_⟩
  · rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e.symm), hrange]
  · obtain ⟨u, rfl⟩ := e.surjective l
    rw [hβe, ← hr, hws]
    simp
  · obtain ⟨u, rfl⟩ := e.surjective l
    rw [he, hβe, hβe, antipodeTwist_apply, show unop (invertBorel hqq' hqq (unop
      (invertBorel hqq hqq' b))) = b from Subtype.ext (invertLoop_invertLoop hqq hqq' _), hadj]

/-- For `R^±_{i,a}` at `q` there is the module `L^±_{i,a}` at `q⁻¹` with the same traces on the
weight spaces. -/
theorem exists_inverse_parameter (hV : IsDualPrefundamental C q i a s V) :
    ∃ L : ModuleCat.{0} (borel C q'), QuantumAffine.Borel.IsCategoryO C q' L ∧
      QuantumAffine.Borel.IsSimpleOfLWeight C q' L
        (QuantumAffine.Borel.prefundamentalLWeight i a s) ∧
      ∀ (y : I → ℤ) (x : borel C q),
        weightTrace C q V y x = weightTrace C q' L (-y) (unop (invertBorel hqq hqq' x)) := by
  obtain ⟨L, β, hLO, hL, hβinj, hβrange, hβr, hβadj⟩ :=
    exists_inverse_pairing hC hind hq hqq hqq' hV
  obtain ⟨hO, D, hD, -⟩ := hV
  have hfin := ((isCategoryO_iff hD).1 ((isCategoryODual_iff hD).1 hO)).1
  refine ⟨L, hLO, hL, fun y x => ?_⟩
  have hy : QuantumAffine.Borel.weightCharacter C q' (-y) =
      QuantumAffine.Borel.weightCharacter C q y := funext fun j => by
    simp [QuantumAffine.Borel.weightCharacter, qPow_eq_inv C hqq]
  change LinearMap.trace ℂ _ (_ ∘ₗ _ ∘ₗ _) = LinearMap.trace ℂ _ (_ ∘ₗ _ ∘ₗ _)
  rw [hy]
  set ω := QuantumAffine.Borel.weightCharacter C q y
  have := hfin ω
  refine (trace_eq_of_adjoint (LinearEquiv.ofBijective
    ((LinearMap.domRestrict' (QuantumAffine.Borel.weightSpace C q V ω)).comp
      (β.domRestrict (QuantumAffine.Borel.weightSpace C q' L ω)))
    (FiniteForms.restrict_bijective (iSupIndep_weightSpace C q V) hD.1 hβinj hβrange hβr ω))
    fun l v => ?_).symm
  have h1 : ∀ m : L, β (componentProjection (QuantumAffine.Borel.weightSpace C q' L) ω m) v =
      β m v := fun m => by
    refine LinearMap.congr_fun (FiniteForms.ext_of_iSup hLO.1 (f := β.flip v ∘ₗ
      Submodule.subtype _ ∘ₗ componentProjection (QuantumAffine.Borel.weightSpace C q' L) ω)
      (g := β.flip v) fun ω' m hm => ?_) m
    obtain rfl | hne := eq_or_ne ω' ω
    · simp [GarsideBaxter.Transfer.componentProjection_apply_of_mem
        (iSupIndep_weightSpace C q' L) hLO.1 hm]
    · simp [GarsideBaxter.Transfer.componentProjection_apply_of_ne
        (iSupIndep_weightSpace C q' L) hLO.1 hne hm, (hβr ω' m).1 hm ω hne.symm v v.2]
  have h2 : ∀ m : V, β l (componentProjection (QuantumAffine.Borel.weightSpace C q V) ω m) =
      β l m := fun m => by
    refine LinearMap.congr_fun (FiniteForms.ext_of_iSup hD.1 (f := β l ∘ₗ
      Submodule.subtype _ ∘ₗ componentProjection (QuantumAffine.Borel.weightSpace C q V) ω)
      (g := β l) fun ω' m hm => ?_) m
    obtain rfl | hne := eq_or_ne ω' ω
    · simp [GarsideBaxter.Transfer.componentProjection_apply_of_mem
        (iSupIndep_weightSpace C q V) hD.1 hm]
    · simp [GarsideBaxter.Transfer.componentProjection_apply_of_ne
        (iSupIndep_weightSpace C q V) hD.1 hne hm, (hβr ω l).1 l.2 ω' hne m hm]
  exact (h1 _).trans ((hβadj x l v).trans (h2 _).symm)

end FurtherNotions.GradedDual
