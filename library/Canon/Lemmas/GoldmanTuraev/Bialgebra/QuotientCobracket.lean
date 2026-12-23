import Canon.Lemmas.GoldmanTuraev.Bialgebra.Surface
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Turaev's cobracket on the quotient by the constant loop

Turaev's cobracket is a map from `K|π|/K1` to its tensor square.  On the class of every generic
immersed closed curve it is the sum over the self-crossings, and this determines it.  The map
`GoldmanTuraev.turaevCobracket` on `K|π|` is this one.

## Main results

* `GoldmanTuraev.exists_quotientCobracket`
-/

open scoped TensorProduct Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

variable {K : Type*} [Field K] {n : ℕ} {P : PlanarSurface n}

/-- The pairs with a trivial loop are the kernel of the map to the square of the quotient. -/
theorem trivialPairs_eq_sup : trivialPairs K P =
    LinearMap.range (TensorProduct.map (Submodule.span K {trivialLoop K P}).subtype LinearMap.id) ⊔
      LinearMap.range
        (TensorProduct.map LinearMap.id (Submodule.span K {trivialLoop K P}).subtype) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (sup_le ?_ ?_)
  · rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact Submodule.mem_sup_left ⟨⟨_, Submodule.mem_span_singleton_self _⟩ ⊗ₜ x, rfl⟩
    · exact Submodule.mem_sup_right ⟨x ⊗ₜ ⟨_, Submodule.mem_span_singleton_self _⟩, rfl⟩
  · rintro _ ⟨t, rfl⟩
    induction t with
    | zero => simp
    | add s t hs ht => rw [map_add]; exact add_mem hs ht
    | tmul a x =>
      obtain ⟨a, ha⟩ := a
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [TensorProduct.map_tmul, Submodule.subtype_apply, TensorProduct.smul_tmul]
      exact Submodule.subset_span (Or.inl ⟨_, rfl⟩)
  · rintro _ ⟨t, rfl⟩
    induction t with
    | zero => simp
    | add s t hs ht => rw [map_add]; exact add_mem hs ht
    | tmul x a =>
      obtain ⟨a, ha⟩ := a
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [TensorProduct.map_tmul, Submodule.subtype_apply, ← TensorProduct.smul_tmul]
      exact Submodule.subset_span (Or.inr ⟨_, rfl⟩)

variable (K P) in
/-- The tensor square of `K|π|` modulo the pairs with a trivial loop is the square of `K|π|/K1`. -/
def pairsQuotientEquiv : ((LoopModule K P ⊗[K] LoopModule K P) ⧸ trivialPairs K P) ≃ₗ[K]
    (LoopModule K P ⧸ Submodule.span K {trivialLoop K P}) ⊗[K]
      (LoopModule K P ⧸ Submodule.span K {trivialLoop K P}) :=
  (Submodule.quotEquivOfEq _ _ trivialPairs_eq_sup).trans
    (TensorProduct.quotientTensorQuotientEquiv _ _).symm

theorem pairsQuotientEquiv_mkQ (z : LoopModule K P ⊗[K] LoopModule K P) :
    pairsQuotientEquiv K P ((trivialPairs K P).mkQ z) =
      TensorProduct.map (loopProjection K P) (loopProjection K P) z := by
  induction z with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  | tmul x y => rfl

variable [CharZero K]

/-- Turaev's cobracket of the constant loop is `0`. -/
theorem turaevCobracket_trivialLoop : turaevCobracket K P (trivialLoop K P) = 0 := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  rw [(operations_classMap K hγ).2.2.2, LinearMap.comp_apply, trivialLoop_operations.1, map_zero]

variable (K P) in
/-- **Turaev's cobracket is a map on `K|π|/K1`**: `GoldmanTuraev.turaevCobracket` is a linear map
from `K|π|/K1` to its tensor square, and this is the only linear map that is the sum over the
self-crossings on the class of every generic immersed closed curve. -/
theorem exists_quotientCobracket :
    ∃ δ : (LoopModule K P ⧸ Submodule.span K {trivialLoop K P}) →ₗ[K]
        (LoopModule K P ⧸ Submodule.span K {trivialLoop K P}) ⊗[K]
          (LoopModule K P ⧸ Submodule.span K {trivialLoop K P}),
      (∀ x, δ (loopProjection K P x) = pairsQuotientEquiv K P (turaevCobracket K P x)) ∧
      ∀ δ', δ' = δ ↔ ∀ α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯, IsGenericImmersion α →
        δ' (loopProjection K P (loopGen K P (interiorClass ⟨α, α.contMDiff.continuous⟩))) =
          TensorProduct.map (loopProjection K P) (loopProjection K P) (selfCobracket K α) := by
  have hδ := (existsUnique_isTuraevCobracket K P).exists.choose_spec
  refine ⟨(Submodule.span K {trivialLoop K P}).liftQ
    ((pairsQuotientEquiv K P).toLinearMap ∘ₗ turaevCobracket K P) ?_, fun x => rfl, fun δ' => ?_⟩
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.comp_apply,
      turaevCobracket_trivialLoop, map_zero]
  constructor
  · rintro rfl α hα
    rw [← pairsQuotientEquiv_mkQ, ← hδ α hα]
    rfl
  · intro h
    have h' : (pairsQuotientEquiv K P).symm.toLinearMap ∘ₗ δ' ∘ₗ loopProjection K P =
        turaevCobracket K P := by
      refine (existsUnique_isTuraevCobracket K P).unique (fun α hα => ?_) hδ
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h α hα, ← pairsQuotientEquiv_mkQ]
      exact (pairsQuotientEquiv K P).symm_apply_apply _
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    have := congrArg (pairsQuotientEquiv K P) (LinearMap.congr_fun h' x)
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    exact this

end GoldmanTuraev

end
