import Canon.Lemmas.Checks.SymmetricCharacter
import Canon.Lemmas.RingTheory.FreeAlgebraWords
import Canon.LinearAlgebra.Matrix.TraceIdentity

/-!
# Trace monomials of permutations

For a function `t` on a monoid with `t (a * b) = t (b * a)` and a permutation `σ` with labelled
points, `InvariantTheory.permTrace` is the product over the cycles of `σ` of the value of `t` at the
product of the labels along the cycle, and `InvariantTheory.cycleTrace` is one factor. The monomial
`TraceAlgebra.permPhi` is an element of the free trace ring. Each determines the other:
`TraceAlgebra.permPhi` is the case of the universal trace, and every other case is a value of it.

## Main results

* `Published.Links.PermTrace.permPhi_eq_permTrace`: `TraceAlgebra.permPhi` is the trace monomial of
  the universal trace.
* `Published.Links.PermTrace.permTrace_eq_specialize`,
  `Published.Links.PermTrace.cycleTrace_eq_specialize`: the trace monomial of any `t`, and each of
  its factors, is the value of `TraceAlgebra.permPhi` when the trace of a word becomes the value of
  `t` at the product of its labels.
-/

noncomputable section

namespace Published.Links.PermTrace

open Equiv Function InvariantTheory TraceAlgebra

section Word

variable {M A : Type*} [Monoid M] {m : ℕ}

/-- The value of `t` once around the cycle through a point, along the word of the cycle. -/
theorem cycleTrace_eq (t : M → A) (σ : Perm (Fin m)) (s : Fin m → M) (a : Fin m) :
    cycleTrace t σ s a = t ((cycleWord σ a).map s).prod := by
  have h : cycleWord σ a = (List.range (minimalPeriod σ a)).map fun j => σ^[j] a := by
    rw [cycleWord]
    split_ifs with ha
    · rw [minimalPeriod_eq_one_iff_isFixedPt.2 ha]
      rfl
    · rw [Checks.SymmetricCharacter.minimalPeriod_eq_card_support_cycleOf ha, Perm.toList]
      refine List.ext_getElem (by simp) fun j h1 h2 => by simp
  rw [cycleTrace, orbitProd, h, List.map_map]
  rfl

variable [CommMonoid A]

/-- The trace monomial as a product over the least points of the cycles. -/
theorem permTrace_eq_prod (t : M → A) (ht : ∀ a b, t (a * b) = t (b * a)) (σ : Perm (Fin m))
    (s : Fin m → M) :
    permTrace t ht σ s = ∏ a ∈ cycleMins σ, t ((cycleWord σ a).map s).prod := by
  rw [permTrace]
  refine (Finset.prod_bij (fun a _ => (⟦a⟧ : Cycles σ)) (fun _ _ => Finset.mem_univ _)
    ?_ ?_ ?_).symm
  · intro a ha b hb hab
    have h : σ.SameCycle a b := Quotient.exact hab
    exact le_antisymm ((Finset.mem_filter.1 ha).2 b h) ((Finset.mem_filter.1 hb).2 a h.symm)
  · intro q _
    induction q using Quotient.inductionOn with
    | h c =>
      obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (σ.SameCycle c)) id
        ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, .refl _ _⟩⟩
      have hca : σ.SameCycle c a := (Finset.mem_filter.1 ha).2
      exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun b hb =>
        hmin b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hca.trans hb⟩)⟩, Quotient.sound hca.symm⟩
  · intro a _
    exact (cycleTrace_eq t σ s a).symm

end Word

section Universal

variable {R I : Type*} [CommRing R]

/-- The universal trace of a word in the letters. -/
theorem trace_prod_ι (w : List I) :
    TraceAlgebra.trace R I (w.map (FreeAlgebra.ι (TraceAlgebra R I))).prod = tr w := by
  have h := FreeAlgebra.basisFreeMonoid_apply (TraceAlgebra R I) I (FreeMonoid.ofList w)
  rw [FreeMonoid.lift_apply] at h
  exact (congrArg _ h.symm).trans (Module.Basis.constr_basis _ _ _ _)

/-- The universal trace of a product does not depend on the order of the two factors. -/
theorem trace_mul_comm (x y : FreeAlgebra (TraceAlgebra R I) I) :
    TraceAlgebra.trace R I (x * y) = TraceAlgebra.trace R I (y * x) := by
  let B := LinearMap.mul (TraceAlgebra R I) (FreeAlgebra (TraceAlgebra R I) I)
  have h : B.compr₂ (TraceAlgebra.trace R I) = B.flip.compr₂ (TraceAlgebra.trace R I) := by
    let b := FreeAlgebra.basisFreeMonoid (TraceAlgebra R I) I
    refine b.ext fun u => b.ext fun v => ?_
    change TraceAlgebra.trace R I (b u * b v) = TraceAlgebra.trace R I (b v * b u)
    rw [FreeAlgebra.basisFreeMonoid_mul, FreeAlgebra.basisFreeMonoid_mul, TraceAlgebra.trace,
      Module.Basis.constr_basis, Module.Basis.constr_basis]
    exact congrArg MvPolynomial.X (Cycle.coe_eq_coe.2 List.isRotated_append)
  exact LinearMap.congr_fun₂ h x y

/-- **The monomial of the universal trace**: for every permutation and all labels,
`TraceAlgebra.permPhi` is `InvariantTheory.permTrace` for the trace `TraceAlgebra.trace`. -/
theorem permPhi_eq_permTrace {m : ℕ} (σ : Perm (Fin m))
    (Y : Fin m → FreeAlgebra (TraceAlgebra R I) I) :
    permPhi σ Y = permTrace (TraceAlgebra.trace R I) trace_mul_comm σ Y :=
  (permTrace_eq_prod _ _ σ Y).symm

variable {M A : Type*} [Monoid M] [CommRing A] [Algebra R A]

variable (R) in
/-- The specialisation of the free trace ring at labels `x` and a trace function `t`: the trace of a
word becomes the value of `t` at the product of the labels of its letters. -/
def specialize (t : M → A) (ht : ∀ a b, t (a * b) = t (b * a)) (x : I → M) :
    TraceAlgebra R I →ₐ[R] A :=
  MvPolynomial.aeval <| cyclicLift (fun w => t (w.map x).prod) fun u v => by
    rw [List.map_append, List.map_append, List.prod_append, List.prod_append, ht]

/-- The value of the specialisation at the trace of a word. -/
theorem specialize_tr (t : M → A) (ht : ∀ a b, t (a * b) = t (b * a)) (x : I → M) (w : List I) :
    specialize R t ht x (tr w) = t (w.map x).prod :=
  MvPolynomial.aeval_X _ _

/-- **The factor of a cycle is a value of the universal one**: `InvariantTheory.cycleTrace` is the
specialisation of the factor that the cycle contributes to `TraceAlgebra.permPhi`, the universal
trace of the product of the letters along the cycle. -/
theorem cycleTrace_eq_specialize {m : ℕ} (t : M → A) (ht : ∀ a b, t (a * b) = t (b * a))
    (σ : Perm (Fin m)) (x : Fin m → M) (a : Fin m) :
    cycleTrace t σ x a = specialize R t ht x
      (TraceAlgebra.trace R (Fin m) ((cycleWord σ a).map (FreeAlgebra.ι _)).prod) := by
  rw [trace_prod_ι, specialize_tr, cycleTrace_eq]

variable [Fintype I] {m : ℕ} (e : I ≃ Fin m)

/-- **Every trace monomial is a value of the universal one**: `InvariantTheory.permTrace` is the
specialisation of `TraceAlgebra.permPhi` at the letters, for every function `t` with
`t (a * b) = t (b * a)` and every numbering of the points. -/
theorem permTrace_eq_specialize (t : M → A) (ht : ∀ a b, t (a * b) = t (b * a)) (σ : Perm I)
    (x : I → M) :
    permTrace t ht σ x = specialize R t ht x
      (permPhi (e.permCongr σ) fun i => FreeAlgebra.ι _ (e.symm i)) := by
  have h := permTrace_relabel t ht e σ (x ∘ e.symm)
  rw [comp_assoc, e.symm_comp_self, comp_id] at h
  rw [← h, permTrace_eq_prod, permPhi, map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  have h' := trace_prod_ι (R := R) ((cycleWord (e.permCongr σ) a).map e.symm)
  rw [List.map_map] at h'
  exact ((congrArg _ h').trans (by rw [specialize_tr, List.map_map])).symm

/-- The trace monomial with values in a commutative monoid `A`, seen in the ring `ℤ[A]`, is a value
of `TraceAlgebra.permPhi` as well. -/
theorem of_permTrace_eq_specialize {A : Type*} [CommMonoid A] (t : M → A)
    (ht : ∀ a b, t (a * b) = t (b * a)) (σ : Perm I) (x : I → M) :
    MonoidAlgebra.of ℤ A (permTrace t ht σ x) =
      specialize ℤ (fun a => MonoidAlgebra.of ℤ A (t a)) (fun a b => by rw [ht]) x
        (permPhi (e.permCongr σ) fun i => FreeAlgebra.ι _ (e.symm i)) := by
  rw [← permTrace_eq_specialize, permTrace, permTrace, map_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  induction q using Quotient.inductionOn with
  | h c => rfl

end Universal

end Published.Links.PermTrace
