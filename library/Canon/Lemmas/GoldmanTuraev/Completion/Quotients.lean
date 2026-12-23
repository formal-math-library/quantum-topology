/-
The span of the free loop classes as a quotient of the group algebra, and the quotient of its
square by the trivial loop.
-/
import Canon.Lemmas.GoldmanTuraev.Completion.Connected
import Canon.Lemmas.GoldmanTuraev.Completion.Filtration
import Canon.Lemmas.GoldmanTuraev.Completion.Induced
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The quotients `Kπ → K|π|` and `K|π| ⊗ K|π| → (K|π|/K1) ⊗ (K|π|/K1)`

The projection `Kπ → K|π|` is onto and its kernel is spanned by the commutators, so `K|π|` is
`Kπ/[Kπ, Kπ]`.  The pairs with a trivial loop are the kernel of the tensor square of the
projection `ϖ : K|π| → K|π|/K1`.

## Main results

* `GoldmanTuraev.loopClass_of`, `GoldmanTuraev.loopClass_surjective`
* `GoldmanTuraev.ker_loopClass`
* `GoldmanTuraev.exists_quotient_equiv_loopModule`
* `GoldmanTuraev.trivialPairs_eq_ker_map_mkQ`
-/

open scoped TensorProduct

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

variable (K : Type*) [Field K] {n : ℕ} (P : PlanarSurface n)

/-- The projection sends a loop to its free class. -/
theorem loopClass_of (g : P.Pi) :
    loopClass K P (MonoidAlgebra.of K P.Pi g) = Finsupp.single (P.classOf g) 1 := by
  simp [loopClass]

/-- The projection is onto: a planar surface is path connected. -/
theorem loopClass_surjective : Function.Surjective (loopClass K P) := fun x => by
  obtain ⟨a, ha⟩ := Finsupp.mapDomain_surjective P.classOf_surjective x
  exact ⟨MonoidAlgebra.ofCoeff a, ha⟩

/-- The kernel of the projection is the span of the commutators of the group algebra. -/
theorem ker_loopClass : LinearMap.ker (loopClass K P) =
    Submodule.span K {z | ∃ a b : MonoidAlgebra K P.Pi, z = a * b - b * a} := by
  let s : Goldman.FreeLoopClass P.carrier → P.Pi := Function.surjInv P.classOf_surjective
  let back : LoopModule K P →ₗ[K] MonoidAlgebra K P.Pi :=
    Finsupp.linearCombination K fun c => MonoidAlgebra.of K P.Pi (s c)
  refine le_antisymm (fun a ha => ?_) (Submodule.span_le.2 ?_)
  · suffices h : ∀ b, b - back (loopClass K P b) ∈
        Submodule.span K {z | ∃ a b : MonoidAlgebra K P.Pi, z = a * b - b * a} by
      have := h a
      rwa [LinearMap.mem_ker.1 ha, map_zero, sub_zero] at this
    intro b
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simpa [map_add, add_sub_add_comm] using Submodule.add_mem _ hx hy
    | single g r =>
      obtain ⟨k, hk⟩ := exists_eq_conj_of_classOf_eq
        (Function.surjInv_eq P.classOf_surjective (P.classOf g))
      rw [← MonoidAlgebra.smul_of, map_smul, map_smul, loopClass_of, ← smul_sub]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨MonoidAlgebra.of K P.Pi k,
        MonoidAlgebra.of K P.Pi (s (P.classOf g) * k⁻¹), ?_⟩)
      simp only [back, Finsupp.linearCombination_single, one_smul]
      rw [← map_mul, ← map_mul, ← mul_assoc, inv_mul_cancel_right]
      exact congrArg (fun x => MonoidAlgebra.of K P.Pi x - _) hk
  · rintro _ ⟨a, b, rfl⟩
    exact LinearMap.mem_ker.2 (by rw [map_sub]; exact sub_eq_zero.2 (mapDomain_mul_comm a b))

/-- The span of the free classes is the group algebra modulo its commutators. -/
theorem exists_quotient_equiv_loopModule :
    ∃ e : (MonoidAlgebra K P.Pi ⧸
        Submodule.span K {z | ∃ a b : MonoidAlgebra K P.Pi, z = a * b - b * a}) ≃ₗ[K]
          LoopModule K P,
      ∀ g, e (Submodule.Quotient.mk (MonoidAlgebra.of K P.Pi g)) =
        Finsupp.single (P.classOf g) 1 :=
  ⟨(Submodule.quotEquivOfEq _ _ (ker_loopClass K P).symm).trans
      ((loopClass K P).quotKerEquivOfSurjective (loopClass_surjective K P)),
    fun g => loopClass_of K P g⟩

/-- The pairs with a trivial loop are the kernel of `ϖ ⊗ ϖ`, for the projection `ϖ` of `K|π|`
onto its quotient by the trivial loop. -/
theorem trivialPairs_eq_ker_map_mkQ : trivialPairs K P = LinearMap.ker (TensorProduct.map
    (Submodule.span K {trivialLoop K P}).mkQ (Submodule.span K {trivialLoop K P}).mkQ) := by
  set L := Submodule.span K {trivialLoop K P}
  have hex : Function.Exact L.subtype L.mkQ := LinearMap.exact_subtype_mkQ L
  have hL : ∀ y : L, ∃ c : K, (y : LoopModule K P) = c • trivialLoop K P := fun y =>
    (Submodule.mem_span_singleton.1 y.2).imp fun _ h => h.symm
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩) <;>
    · simp [(Submodule.Quotient.mk_eq_zero L).2 (Submodule.mem_span_singleton_self _)]
  · rw [TensorProduct.map_ker hex (Submodule.mkQ_surjective L) hex (Submodule.mkQ_surjective L),
      sup_le_iff, LinearMap.range_eq_map, LinearMap.range_eq_map, ← TensorProduct.span_tmul_eq_top,
      ← TensorProduct.span_tmul_eq_top, Submodule.map_span_le, Submodule.map_span_le]
    constructor
    · rintro _ ⟨x, y, rfl⟩
      obtain ⟨c, hc⟩ := hL y
      rw [LinearMap.lTensor_tmul, L.subtype_apply, hc, TensorProduct.tmul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨x, rfl⟩))
    · rintro _ ⟨y, x, rfl⟩
      obtain ⟨c, hc⟩ := hL y
      rw [LinearMap.rTensor_tmul, L.subtype_apply, hc, ← TensorProduct.smul_tmul']
      exact Submodule.smul_mem _ _ (Submodule.subset_span (.inl ⟨x, rfl⟩))

end GoldmanTuraev

end
