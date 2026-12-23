import Canon.Lemmas.SharedLemmasB.Proofs.SubfactorModels
import Canon.Lemmas.Links.Proofs.Subfactor.StandardForm
import Canon.Lemmas.Subfactor.FiniteIndexExpectation

/-!
# Pimsner–Popa bases with and without a Hilbert space

For factors `N ≤ M` of type II₁ on a Hilbert space, `Subfactor.IsPimsnerPopaBasis N M τ E b` says
that a finite family `b` expands every element of `M` as `x = ∑ i, b i * E (star (b i) * x)`. For a
subfactor `P` of a II₁ factor `M'` without a Hilbert space, `Canon.Subfactor.IsPimsnerPopaBasis P B`
says that a finite subset `B` satisfies `∑ b ∈ B, b * e * star b = 1`, where `e` is the Jones
projection of `L²(M')`. The two agree for every inclusion and every model of it; every inclusion has
a model and every subfactor `P` is one, by `Published.Links.StandardForm`.

## Main results

* `Published.Links.PimsnerPopaBasis.isPimsnerPopaBasis_iff`: the two notions agree.
* `Published.Links.PimsnerPopaBasis.isPimsnerPopaBasis_iff_leftMul`: the case of a subfactor `P`
  that acts on `L²(M')`.
* `Published.Links.PimsnerPopaBasis.isPimsnerPopaBasis_iff_sum`: a family, in which elements may be
  repeated, is a basis exactly when it satisfies the relation with the Jones projection.
-/

namespace Published.Links.PimsnerPopaBasis

open Canon.FiniteVonNeumannAlgebra (leftMul toL2 toL2_injective leftMul_toL2 denseRange_toL2)
open StandardForm (IsModel leftAlgebra)
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
  {M' : Type*} [CStarAlgebra M'] [Canon.FiniteVonNeumannAlgebra M'] [Canon.IIOneFactor M']
  {P : Canon.Subfactor M'} {θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra}

/-- The conditional expectation of a model is that of the inclusion. -/
theorem coe_condExp (h : IsModel N M τ P θ) (hE : Subfactor.IsConditionalExpectation N M τ E)
    (y : M') : (θ (P.condExp y : M') : H →L[ℂ] H) = E (θ y) := by
  obtain ⟨-, ⟨-, hEN, -, -, -, hmul, -⟩, htr⟩ := hE
  rw [SharedLemmasB.SubfactorModels.coe_condExp h.le h.isTrace θ h.tr_eq h.mem_iff]
  refine h.isTrace.traceExpectation_eq h.le (θ y).2 (hEN _ (θ y).2) fun a ha => ?_
  have h1 := hmul 1 (one_mem N) _ (θ y).2 a ha
  rw [one_mul, one_mul] at h1
  rw [← h1, htr _ (mul_mem (θ y).2 (h.le ha))]

/-- A finite family of elements is a Pimsner–Popa basis `Subfactor.IsPimsnerPopaBasis` of an
inclusion exactly when the corresponding family `c` of a model satisfies
`∑ i, c i * e * star (c i) = 1` with the Jones projection `e`. -/
theorem isPimsnerPopaBasis_iff_sum (h : IsModel N M τ P θ)
    (hE : Subfactor.IsConditionalExpectation N M τ E) {ι : Type*} [Fintype ι] (c : ι → M') :
    Subfactor.IsPimsnerPopaBasis N M τ E (fun i => (θ (c i) : H →L[ℂ] H)) ↔
      ∑ i, leftMul (c i) * P.jonesProjection * leftMul (star (c i)) = 1 := by
  have key (x : M') : (θ (∑ i, c i * (P.condExp (star (c i) * x) : M')) : H →L[ℂ] H) =
      ∑ i, (θ (c i) : H →L[ℂ] H) * E (star (θ (c i) : H →L[ℂ] H) * θ x) := by
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, MulMemClass.coe_mul, coe_condExp h hE, map_mul, map_star, MulMemClass.coe_mul,
      StarMemClass.coe_star]
  have happly (x : M') : (∑ i, leftMul (c i) * P.jonesProjection * leftMul (star (c i)))
      (toL2 x) = toL2 (∑ i, c i * (P.condExp (star (c i) * x) : M')) := by
    simp [map_sum, P.jonesProjection_toL2]
  constructor
  · intro hb
    refine ContinuousLinearMap.ext fun ξ => congrFun (denseRange_toL2.equalizer
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun x => ?_)) ξ
    refine (happly x).trans (congrArg toL2 (θ.injective (Subtype.ext ?_)))
    exact (key x).trans (hb.2.2.2.2.2.2 _ (θ x).2)
  · intro hc
    refine Subfactor.IsQuasiBasis.isPimsnerPopaBasis_of_isIIOneFactor ⟨fun i => (θ (c i)).2,
      fun x hx => ?_⟩ h.isIIOneFactor_left h.isIIOneFactor_right hE
    obtain ⟨y, hy⟩ := θ.surjective ⟨x, hx⟩
    obtain rfl : (θ y : H →L[ℂ] H) = x := congrArg Subtype.val hy
    rw [← key, toL2_injective ((happly y).symm.trans (by rw [hc]; rfl))]

/-- The two notions of a Pimsner–Popa basis agree: a finite subset `B` of a II₁ factor is a basis
`Canon.Subfactor.IsPimsnerPopaBasis` over a subfactor `P` exactly when, for an inclusion of von
Neumann algebras of which `P` is a model, the corresponding operators form a basis
`Subfactor.IsPimsnerPopaBasis`. -/
theorem isPimsnerPopaBasis_iff (h : IsModel N M τ P θ)
    (hE : Subfactor.IsConditionalExpectation N M τ E) (B : Finset M') :
    P.IsPimsnerPopaBasis B ↔
      Subfactor.IsPimsnerPopaBasis N M τ E (fun b : B => (θ b : H →L[ℂ] H)) := by
  rw [isPimsnerPopaBasis_iff_sum h hE, Canon.Subfactor.IsPimsnerPopaBasis,
    Finset.sum_coe_sort B fun b => leftMul b * P.jonesProjection * leftMul (star b)]

/-- For every subfactor `P` of a II₁ factor `M'`, the bases `Canon.Subfactor.IsPimsnerPopaBasis` are
the finite subsets whose left multiplications on `L²(M')` form a basis
`Subfactor.IsPimsnerPopaBasis`. -/
theorem isPimsnerPopaBasis_iff_leftMul (P : Canon.Subfactor M') (B : Finset M') :
    P.IsPimsnerPopaBasis B ↔
      Subfactor.IsPimsnerPopaBasis (leftAlgebra P) (leftAlgebra (Canon.Subfactor.self M'))
        (fun T => ⟪toL2 1, T (toL2 (1 : M'))⟫_ℂ)
        (VonNeumannAlgebra.traceExpectation (leftAlgebra P) fun T => ⟪toL2 1, T (toL2 (1 : M'))⟫_ℂ)
        (fun b : B => leftMul (b : M')) :=
  have h := StandardForm.isModel_leftAlgebra P
  isPimsnerPopaBasis_iff h ⟨h.isTrace.isFaithfulTracialState,
    h.isTrace.isExpectation_traceExpectation h.le,
    fun _ hx => h.isTrace.traceExpectation_trace h.le hx⟩ B

end Published.Links.PimsnerPopaBasis
