import Canon.Lemmas.KLR.DivClassSpan
import Canon.Lemmas.KLR.K0.Bar
import Canon.Lemmas.KLR.RescaleJuxtaposition
import Canon.Lemmas.KLR.Gamma.Bar

/-!
# Rescaling and the Grothendieck ring

A rescaling between two homogeneous matrices `Q`, `Q'` over a field induces an isomorphism of
the Grothendieck rings `K₀(R) = ⨁_ν K₀(R(ν))` over `ℤ[q, q⁻¹]`: it is the map induced by the
isomorphisms of the algebras `R(ν)`, it keeps the classes `[P_i]` of the divided power
sequences, and it is multiplicative because these classes span and multiply by concatenation.

## Main results

* `KLRAlgebra.IsRescaling.k0Map`: the induced map on `K₀(R)`.
* `KLRAlgebra.IsRescaling.exists_algEquiv_k0`: it is an isomorphism of algebras that keeps the
  classes `[P_i]` and commutes with the bar involutions.
-/

universe u v

open scoped DirectSum TensorProduct
open LaurentPolynomial

namespace KLRAlgebra

namespace IsRescaling

section Map

variable {I : Type u} {k : Type v} [CommRing k] {Q Q' : I → I → MvPolynomial (Fin 2) k}
  {ε : I → kˣ} {η : I → I → kˣ} (c : I → I → ℤ) [Fact (IsHomogeneous c Q)]
  [Fact (IsHomogeneous c Q')] (h : IsRescaling Q Q' ε η)

/-- The map of Grothendieck groups `K₀(R(ν))` induced by a rescaling. -/
noncomputable def k0Map (ν : Multiset I) : K₀ c Q ν →ₗ[ℤ[T;T⁻¹]] K₀ c Q' ν where
  toFun := KTheory.GradedK0.mapHom (ℬ := grading c Q ν) (𝒜 := grading c Q' ν) (h.hom ν).toLinearMap.toAddMonoidHom (map_mul (h.hom ν))
    (fun (_ : ℤ) (_ : KLRAlgebra Q ν) hx => h.hom_mem_grading c hx)
  map_add' := map_add _
  map_smul' r x := KTheory.GradedK0.mapHom_smul _ _ _ r x

/-- The map induced by rescaling back is a left inverse. -/
theorem k0Map_symm_k0Map (ν : Multiset I) (x : K₀ c Q ν) :
    h.symm.k0Map c ν (h.k0Map c ν x) = x :=
  KTheory.GradedK0.mapHom_mapHom_of_leftInverse _ _ _ _ _ _ h.symm_hom_hom x

/-- The map induced by rescaling back is a right inverse. -/
theorem k0Map_k0Map_symm (ν : Multiset I) (x : K₀ c Q' ν) :
    h.k0Map c ν (h.symm.k0Map c ν x) = x :=
  KTheory.GradedK0.mapHom_mapHom_of_leftInverse _ _ _ _ _ _ h.hom_symm_hom x

variable [Fact (∀ i j, c i j = c j i)] [Fact (∀ i, c i i = 2)] [DecidableEq I]

/-- The map induced on `K₀(R)` keeps the classes of the divided power sequences. -/
theorem lmap_k0Map_divClass (w : List (I × ℕ)) :
    DirectSum.lmap (fun ν => h.k0Map c ν) (K0.divClass c Q w) = K0.divClass c Q' w := by
  unfold K0.divClass
  rw [DirectSum.lmap_of]
  refine congrArg (DirectSum.of (K₀ c Q') (divContent w)) ?_
  refine (KTheory.GradedK0.mapHom_ofIdem _ _ _
    (IdemModule.Datum.mk _ _ (divMatrix_mul_self Q w) (divMatrix_isHomog c Q w _))).trans ?_
  rw [KTheory.GradedK0.ofIdem_eq_ofMatrix]
  exact KTheory.GradedK0.ofMatrix_congr rfl
    (Matrix.ext fun _ _ => h.hom_psi_divIdem w) _ _ _ _

end Map

variable {I : Type u} [DecidableEq I] {k : Type v} [Field k]
  {Q Q' : I → I → MvPolynomial (Fin 2) k}
  {ε : I → kˣ} {η : I → I → kˣ} (c : I → I → ℤ) [Fact (IsHomogeneous c Q)]
  [Fact (IsHomogeneous c Q')] [Fact (∀ i j, c i j = c j i)] [Fact (∀ i, c i i = 2)]

/-- A rescaling from `Q` to `Q'` gives an isomorphism of the algebras `K₀(R)` over `ℤ[q, q⁻¹]`
that keeps the classes of the divided power sequences and commutes with the bar involutions. -/
theorem exists_algEquiv_k0 (h : IsRescaling Q Q' ε η) :
    ∃ E : (⨁ ν, K₀ c Q ν) ≃ₐ[ℤ[T;T⁻¹]] ⨁ ν, K₀ c Q' ν,
      (∀ w, E (K0.divClass c Q w) = K0.divClass c Q' w) ∧
      ∀ x, E (K0.bar c Q x) = K0.bar c Q' (E x) := by
  set F := DirectSum.lmap (fun ν => h.k0Map c ν) with hF
  set G := DirectSum.lmap (fun ν => h.symm.k0Map c ν) with hG
  have hFG : F.comp G = LinearMap.id := by
    refine DirectSum.linearMap_ext _ fun ν => LinearMap.ext fun x => ?_
    simp only [hF, hG, LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lmap_lof,
      k0Map_k0Map_symm]
  have hGF : G.comp F = LinearMap.id := by
    refine DirectSum.linearMap_ext _ fun ν => LinearMap.ext fun x => ?_
    simp only [hF, hG, LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lmap_lof,
      k0Map_symm_k0Map]
  have hdiv : ∀ w, F (K0.divClass c Q w) = K0.divClass c Q' w := h.lmap_k0Map_divClass c
  have hone : F 1 = 1 := by
    rw [← K0.divClass_nil c Q, hdiv, K0.divClass_nil]
  have hspan := K0.span_divClass c Q
  have hmul : ∀ x y, F (x * y) = F x * F y := by
    have key : (LinearMap.mul ℤ[T;T⁻¹] (⨁ ν, K₀ c Q ν)).compr₂ F =
        ((LinearMap.mul ℤ[T;T⁻¹] (⨁ ν, K₀ c Q' ν)).compl₁₂ F F) := by
      refine LinearMap.ext_on_range hspan fun v => LinearMap.ext_on_range hspan fun w => ?_
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', hdiv,
        ← K0.divClass_append]
    exact fun x y => LinearMap.congr_fun (LinearMap.congr_fun key x) y
  refine ⟨AlgEquiv.ofLinearEquiv (LinearEquiv.ofLinearMap F G hFG hGF) hone hmul, hdiv, fun x => ?_⟩
  have hx : x ∈ Submodule.span ℤ[T;T⁻¹] (Set.range (K0.divClass c Q)) := by
    rw [hspan]
    exact Submodule.mem_top
  change F (K0.bar c Q x) = K0.bar c Q' (F x)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    rw [K0.bar_divClass, hdiv, K0.bar_divClass]
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx => rw [K0.bar_smul, map_smul, map_smul, hx, K0.bar_smul]

end IsRescaling

end KLRAlgebra
