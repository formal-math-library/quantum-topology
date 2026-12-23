/-
Functions on a group times a slice that are constant along the centralisers.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Covariants.Descent
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Regular.Semisimple

/-!
# Functions on `G × S` that come from the Lie algebra

Let `G = Spec H` be connected with semisimple Lie algebra and let `S` be a family of elements of
`Lie G` that meets the fibres of the invariants once, such as Kostant's section.  A function on
`G × S` killed by the derivations of the centralisers of the members of `S` is constant on the
fibres of the map `(g, s) ↦ Ad g s` over generic elements, so it is the pullback of a polynomial
function on `Lie G`.

## Main definitions

* `FurtherTheory.IsInvariantSection x`: the polynomial map `x` is a section of the invariants.
* `FurtherTheory.fibreEval c`: restriction of a function on `G` times an affine space to a fibre.

## Main results

* `FurtherTheory.IsInvariantSection.exists_polynomialFunction_eq`: the statement above.
-/

noncomputable section

open WithConv Module HopfAlgebra MvPolynomial

universe u

namespace FurtherTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The matrix of the adjoint action in a basis. -/
theorem exists_adjointMatrix [Algebra.FiniteType k H] {ι : Type*} [Fintype ι]
    (b : Basis ι k (PointDerivation k H)) :
    ∃ A : ι → ι → H, ∀ (g : H →ₐ[k] k) i j,
      b.repr (PointDerivation.adjoint g (b j)) i = g (A i j) := by
  obtain ⟨Φ, hΦ, -⟩ := PointDerivation.exists_adjointCoaction (k := k) (H := H)
  refine ⟨fun i j ↦ TensorProduct.lid k H ((b.coord i).rTensor H (Φ (b j))), fun g i j ↦ ?_⟩
  rw [← hΦ]
  beta_reduce
  induction Φ (b j) using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv]
  | tmul ξ f => simp [mul_comm]

variable {κ : Type*}

/-- The restriction of a polynomial with coefficients in the functions on the group to a point of
the affine space. -/
def fibreEval (c : κ → k) : MvPolynomial κ H →ₐ[k] H :=
  (aeval fun i ↦ algebraMap k H (c i)).restrictScalars k

/-- A function on the group does not depend on the affine space. -/
@[simp]
theorem fibreEval_C (c : κ → k) (f : H) : fibreEval c (C f) = f := by
  simp [fibreEval]

/-- A function on the affine space is constant on the fibres. -/
@[simp]
theorem fibreEval_map (c : κ → k) (p : MvPolynomial κ k) :
    fibreEval c (map (algebraMap k H) p) = algebraMap k H (eval c p) := by
  rw [fibreEval, AlgHom.restrictScalars_apply, aeval_map_algebraMap, ← aeval_eq_eval]
  exact aeval_algebraMap_apply H c p

/-- The points of `G` times an affine space. -/
theorem exists_eq_comp_fibreEval (x : MvPolynomial κ H →ₐ[k] k) :
    ∃ (g : H →ₐ[k] k) (c : κ → k), x = g.comp (fibreEval c) := by
  refine ⟨x.comp (IsScalarTower.toAlgHom k H (MvPolynomial κ H)), fun i ↦ x (X i), ?_⟩
  refine MvPolynomial.algHom_ext' (AlgHom.ext fun f ↦ ?_) fun i ↦ ?_
  · simp [fibreEval]
  · simpa [fibreEval] using (x.commutes (x (X i))).symm

/-- A polynomial map `x` from an affine space to the Lie algebra is a section of the invariants:
its values are pairwise not conjugate, take all values of the invariants, and their conjugates are
dense in the zeros of each nonzero invariant function. -/
structure IsInvariantSection (x : (κ → k) → PointDerivation k H) : Prop where
  exists_polynomial (l : Dual k (PointDerivation k H)) :
    ∃ p : MvPolynomial κ k, ∀ c, l (x c) = eval c p
  eq_of_conj (g : WithConv (H →ₐ[k] k)) {c c' : κ → k} :
    lieAdjointRepresentation k H g (x c) = x c' → c = c'
  exists_eq (y : PointDerivation k H) :
    ∃ c, ∀ f ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions, f y = f (x c)
  dense {δ a : PointDerivation k H → k} :
    δ ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions → δ ≠ 0 →
      a ∈ polynomialFunctions k (PointDerivation k H) →
        (∀ g c, δ (x c) = 0 → a (lieAdjointRepresentation k H g (x c)) = 0) →
          ∀ y, δ y = 0 → a y = 0

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [LieAlgebra.HasTrivialRadical k (PointDerivation k H)]

/-- The conjugates of the values of a section of the invariants are dense. -/
theorem IsInvariantSection.eq_zero_of_forall_conj {x : (κ → k) → PointDerivation k H}
    (hx : IsInvariantSection x) {a : PointDerivation k H → k}
    (ha : a ∈ polynomialFunctions k (PointDerivation k H))
    (h : ∀ g c, a (lieAdjointRepresentation k H g (x c)) = 0) : a = 0 := by
  obtain ⟨δ, hδ, hδ0, hgen⟩ := exists_invariant_generic_of_isSemisimple k H
  refine funext fun v ↦ ?_
  by_cases hv : δ v = 0
  · exact hx.dense hδ hδ0 ha (fun g c _ ↦ h g c) v hv
  · obtain ⟨c, hc⟩ := hx.exists_eq v
    obtain ⟨g, rfl⟩ := (hgen (x c) (by rwa [← hc _ hδ])).1 v fun f hf ↦ (hc f hf).symm
    exact h g c

variable [Finite κ]

/-- **Functions constant along the centralisers.**  Let `x` be a section of the invariants of a
connected semisimple group.  A function on the group times the affine space that the derivations of
the centraliser of `x c` kill over `c` is a polynomial function of the conjugate of `x c`. -/
theorem IsInvariantSection.exists_polynomialFunction_eq {x : (κ → k) → PointDerivation k H}
    (hx : IsInvariantSection x)
    {F : MvPolynomial κ H}
    (hF : ∀ c ξ, ⁅ξ, x c⁆ = 0 → invariantDerivation k H ξ (fibreEval c F) = 0) :
    ∃ a ∈ polynomialFunctions k (PointDerivation k H), ∀ (g : WithConv (H →ₐ[k] k)) c,
      g.ofConv (fibreEval c F) = a (lieAdjointRepresentation k H g (x c)) := by
  obtain ⟨δ, hδ, hδ0, hgen⟩ := exists_invariant_generic_of_isSemisimple k H
  have : IsDomain H := isDomain_of_connectedSpace k H
  let b := Module.finBasis k (PointDerivation k H)
  obtain ⟨A, hA⟩ := exists_adjointMatrix b
  choose σ hσ using fun i ↦ hx.exists_polynomial (b.coord i)
  let π : MvPolynomial (Fin _) k →ₐ[k] MvPolynomial κ H :=
    aeval fun i ↦ ∑ j, C (A i j) * map (algebraMap k H) (σ j)
  have hπ : ∀ (g : WithConv (H →ₐ[k] k)) c P, g.ofConv (fibreEval c (π P)) =
      b.polynomialFunctionHom P (lieAdjointRepresentation k H g (x c)) := by
    intro g c P
    have h : (g.ofConv.comp (fibreEval c)).comp π =
        (Pi.evalAlgHom k (fun _ ↦ k) (lieAdjointRepresentation k H g (x c))).comp
          b.polynomialFunctionHom := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      have h1 : b.equivFun (lieAdjointRepresentation k H g (x c)) i =
          ∑ j, eval c (σ j) * g.ofConv (A i j) := by
        conv_lhs => rw [← b.sum_repr (x c), map_sum, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, ← hA, ← hσ]
        rfl
      simp only [π, AlgHom.comp_apply, aeval_X, map_sum, map_mul, Basis.polynomialFunctionHom,
        Pi.evalAlgHom_apply, h1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fibreEval_C, fibreEval_map, AlgHom.commutes, mul_comm]
      rfl
    exact AlgHom.congr_fun h P
  obtain ⟨D, rfl⟩ := b.exists_polynomialFunctionHom_eq hδ.1
  have hpt : ∀ (g : WithConv (H →ₐ[k] k)) c, (g.ofConv.comp (fibreEval c)).comp π =
      aeval (b.equivFun (lieAdjointRepresentation k H g (x c))) := fun g c ↦ AlgHom.ext fun P ↦ by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hπ, b.polynomialFunctionHom_apply, aeval_eq_eval]
  have hy : ∀ y : MvPolynomial (Fin _) k →ₐ[k] k,
      ∃ v, y = aeval (b.equivFun v) := fun y ↦ ⟨b.equivFun.symm fun i ↦ y (X i), by
    rw [LinearEquiv.apply_symm_apply]
    exact aeval_unique y⟩
  have hconj : ∀ v, b.polynomialFunctionHom D v ≠ 0 →
      ∃ g c, lieAdjointRepresentation k H g (x c) = v := fun v hv ↦ by
    obtain ⟨c, hc⟩ := hx.exists_eq v
    obtain ⟨g, hg⟩ := (hgen (x c) (by rwa [← hc _ hδ])).1 v fun f hf ↦ (hc f hf).symm
    exact ⟨g, c, hg⟩
  have heval : ∀ v P, aeval (R := k) (b.equivFun v) P = b.polynomialFunctionHom P v := fun v P ↦ by
    rw [b.polynomialFunctionHom_apply, aeval_eq_eval]
  have key : F ∈ π.range := by
    refine mem_range_of_forall_eq (δ := D) ?_ (fun h ↦ hδ0 (by rw [h, map_zero])) ?_ ?_ ?_
    · refine (injective_iff_map_eq_zero π).2 fun P hP ↦ ?_
      have h0 : D * P = 0 := b.polynomialFunctionHom_injective <| funext fun v ↦ by
        rw [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply, mul_eq_zero, or_iff_not_imp_left]
        intro hv
        obtain ⟨g, c, rfl⟩ := hconj v hv
        rw [← hπ, hP, map_zero, map_zero]
      exact (mul_eq_zero.1 h0).resolve_left fun h ↦ hδ0 (by rw [h, map_zero])
    · intro y hyD
      obtain ⟨v, rfl⟩ := hy y
      obtain ⟨g, c, rfl⟩ := hconj v (by rwa [← heval])
      exact ⟨_, hpt g c⟩
    · intro a ha y hyD
      obtain ⟨v, rfl⟩ := hy y
      rw [heval] at hyD ⊢
      refine hx.dense hδ hδ0 (b.polynomialFunctionHom_mem a) (fun g c hc ↦ ?_) v hyD
      rw [← hπ]
      refine ha (g.ofConv.comp (fibreEval c)) ?_
      change g.ofConv (fibreEval c (π D)) = 0
      rw [hπ, hδ.2, hc]
    · intro y y' hyy' hyD
      obtain ⟨g, c, rfl⟩ := exists_eq_comp_fibreEval y
      obtain ⟨g', c', rfl⟩ := exists_eq_comp_fibreEval y'
      have h1 := (hpt (toConv g) c).symm.trans (hyy'.trans (hpt (toConv g') c'))
      have h2 : lieAdjointRepresentation k H (toConv g) (x c) =
          lieAdjointRepresentation k H (toConv g') (x c') :=
        b.equivFun.injective <| funext fun i ↦ by simpa using AlgHom.congr_fun h1 (X i)
      have h3 : lieAdjointRepresentation k H ((toConv g')⁻¹ * toConv g) (x c) = x c' := by
        rw [map_mul, Module.End.mul_apply, h2, Representation.inv_self_apply]
      obtain rfl := hx.eq_of_conj _ h3
      have h4 := (hgen (x c) ?_).2 (fibreEval c F) (hF c) (toConv g') _ h3
      · rw [mul_inv_cancel_left] at h4
        exact h4
      · rw [← hδ.2 (toConv g), ← hπ]
        exact hyD
  obtain ⟨P, hP⟩ := key
  exact ⟨b.polynomialFunctionHom P, b.polynomialFunctionHom_mem P, fun g c ↦ by
      rw [← hπ]; exact congrArg (fun Q ↦ g.ofConv (fibreEval c Q)) hP.symm⟩

end FurtherTheory

end
