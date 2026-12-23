import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.EulerClassModTwo

/-!
# From relative to absolute classes

The homomorphism `H^n(X, S; A) → H^n(X; A)` is the pull-back along `(X, ∅) ⊆ (X, S)` followed by
the identification of `H^n(X, ∅; A)` with `H^n(X; A)`.  The exact sequence of the pair says when
it is injective, when it is surjective, and what its image restricts to on `S`.

## Main results

* `FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology.forget_empty_bijective`: the
  identification.
* `FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology.forget_map_id`: the
  factorisation.
*
  `FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology.forget_bijective_of_subsingleton`:
  the map is bijective in degree `n + 1` if the cohomology of `S` vanishes in degrees `n` and `n +
  1`.
*
  `FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology.subsingleton_of_forget_injective`:
  if it is injective in degree `n + 1` and `H^n(X)` vanishes, so does `H^n(S)`. -/

universe u v w

open Set

namespace FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology

open _root_.AlgebraicTopology _root_.AlgebraicTopology.relativeCohomology

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
  {X : Type u} [TopologicalSpace X]

/-- Relative to the empty set the forgetful homomorphism is bijective. -/
theorem forget_empty_bijective {S : Set X} (hS : S = ∅) (n : ℕ) :
    Function.Bijective (forget R X A S n) := by
  refine ⟨forget_injective_of_eq_empty R A hS n, fun c => ?_⟩
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ⟨Submodule.Quotient.mk ⟨φ, ⟨mem_relativeCochains_iff_forall.2 fun σ hσ =>
    absurd (hσ (stdSimplex.vertex 0)) (by rw [hS]; exact notMem_empty _), hφ⟩⟩, rfl⟩

/-- The forgetful homomorphism of `(X, S)` is the pull-back to `(X, T)`, for `T ⊆ S`, followed by
the forgetful homomorphism of `(X, T)`. -/
theorem forget_map_id {S T : Set X} (n : ℕ) (h : MapsTo (ContinuousMap.id X) T S)
    (c : relativeCohomology R X A S n) :
    forget R X A T n (map R A n (ContinuousMap.id X) h c) = forget R X A S n c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

/-- If the cohomology of `S` vanishes in degrees `n` and `n + 1`, the forgetful homomorphism of
`(X, S)` is bijective in degree `n + 1`. -/
theorem forget_bijective_of_subsingleton {S : Set X} {n : ℕ}
    [Subsingleton (singularCohomologyB R ↥S A n)]
    [Subsingleton (singularCohomologyB R ↥S A (n + 1))] :
    Function.Bijective (forget R X A S (n + 1)) := by
  have hS : ∀ m, Subsingleton (singularCohomologyB R ↥S A m) →
      Subsingleton (relativeCohomology R ↥S A (Subtype.val ⁻¹' (∅ : Set X)) m) := fun m _ =>
    (forget_injective_of_eq_empty R A preimage_empty m).subsingleton
  have hid : MapsTo (ContinuousMap.id X) (∅ : Set X) S := mapsTo_empty _ _
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun a => ?_⟩
  · obtain ⟨c', rfl⟩ := exists_connecting_eq_of_map_id_eq_zero R A n hid c
      ((forget_empty_bijective R A rfl _).1 (by rw [forget_map_id, hc, map_zero]))
    rw [(hS n inferInstance).elim c' 0, map_zero]
  · obtain ⟨a', rfl⟩ := (forget_empty_bijective R A rfl _).2 a
    obtain ⟨c, rfl⟩ := exists_map_id_eq_of_map_restrict_eq_zero R A (n + 1) hid
      (fun _ hx => hx) a' ((hS (n + 1) inferInstance).elim _ _)
    exact ⟨c, (forget_map_id R A (n + 1) hid c).symm⟩

/-- If the forgetful homomorphism of `(X, S)` is injective in degree `n + 1` and the cohomology of
`X` vanishes in degree `n`, so does that of `S`. -/
theorem subsingleton_of_forget_injective {S : Set X} {n : ℕ}
    [Subsingleton (singularCohomologyB R X A n)]
    (h : Function.Injective (forget R X A S (n + 1))) :
    Subsingleton (singularCohomologyB R ↥S A n) := by
  have hid : MapsTo (ContinuousMap.id X) (∅ : Set X) S := mapsTo_empty _ _
  have : Subsingleton (relativeCohomology R X A (∅ : Set X) n) :=
    (forget_empty_bijective R A rfl n).1.subsingleton
  have hpre : (Subtype.val ⁻¹' (∅ : Set X) : Set ↥S) = ∅ := preimage_empty
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨c', rfl⟩ := (forget_empty_bijective R A hpre n).2 c
  have h0 : connecting R A S (Subtype.val ⁻¹' (∅ : Set X)) n c' = 0 := h (by
    rw [map_zero, ← forget_map_id R A (n + 1) hid, map_id_connecting, map_zero])
  obtain ⟨c'', rfl⟩ := exists_map_restrict_eq_of_connecting_eq_zero R A n (empty_subset S)
    (fun _ hx => hx) c' h0
  rw [Subsingleton.elim c'' 0, map_zero, map_zero]

end FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology
