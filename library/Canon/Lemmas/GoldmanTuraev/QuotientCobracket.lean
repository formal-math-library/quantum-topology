/-
Turaev's cobracket on the quotient by the trivial loop.
-/
import Canon.GoldmanTuraev.SurfaceOperations
import Canon.Lemmas.GoldmanTuraev.Completion.Quotients

/-!
# Turaev's cobracket on `K|π|/K1`

Turaev's cobracket is a map `δ : K|π|/K1 → (K|π|/K1) ⊗ (K|π|/K1)` (Alekseev, Kawazumi, Kuno and
Naef, p. 23).  `GoldmanTuraev.IsTuraevCobracket` speaks of the map which it induces on `K|π|`, with
values in the quotient of `K|π| ⊗ K|π|` by the pairs with a trivial loop.

## Main results

* `GoldmanTuraev.existsUnique_isQuotientCobracket`: the cobracket on the quotient exists and is
  unique.
* `GoldmanTuraev.isTuraevCobracket_iff_exists`: the cobracket on `K|π|` is induced by it.
-/

open scoped Manifold ContDiff TensorProduct

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

variable (K : Type*) [Field K] {n : ℕ} (P : PlanarSurface n)

/-- The quotient `K|π|/K1` by the trivial loop. -/
abbrev QuotientModule : Type _ := LoopModule K P ⧸ Submodule.span K {trivialLoop K P}

/-- The projection of `K|π|` onto `K|π|/K1`. -/
abbrev toQuotient : LoopModule K P →ₗ[K] QuotientModule K P :=
  (Submodule.span K {trivialLoop K P}).mkQ

/-- The quotient of the square of `K|π|` by the pairs with a trivial loop is the square of
`K|π|/K1`. -/
def pairsEquiv : ((LoopModule K P ⊗[K] LoopModule K P) ⧸ trivialPairs K P) ≃ₗ[K]
    QuotientModule K P ⊗[K] QuotientModule K P :=
  (Submodule.quotEquivOfEq _ _ (trivialPairs_eq_ker_map_mkQ K P)).trans
    ((TensorProduct.map (toQuotient K P) (toQuotient K P)).quotKerEquivOfSurjective
      (TensorProduct.map_surjective (Submodule.mkQ_surjective _) (Submodule.mkQ_surjective _)))

theorem pairsEquiv_mkQ (z : LoopModule K P ⊗[K] LoopModule K P) :
    pairsEquiv K P ((trivialPairs K P).mkQ z) =
      TensorProduct.map (toQuotient K P) (toQuotient K P) z :=
  rfl

variable {P}

/-- **Turaev's cobracket on `K|π|/K1`**: on the class of a generic immersed closed curve it is the
sum over the self-crossings. -/
def IsQuotientCobracket
    (δ : QuotientModule K P →ₗ[K] QuotientModule K P ⊗[K] QuotientModule K P) : Prop :=
  ∀ α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯, IsGenericImmersion α →
    δ (toQuotient K P (loopGen K P (interiorClass ⟨α, α.contMDiff.continuous⟩))) =
      TensorProduct.map (toQuotient K P) (toQuotient K P) (selfCobracket K α)

variable {K}

/-- A map on `K|π|/K1` is Turaev's cobracket if the map which it induces on `K|π|` is. -/
theorem isQuotientCobracket_iff
    {δ : QuotientModule K P →ₗ[K] QuotientModule K P ⊗[K] QuotientModule K P} :
    IsQuotientCobracket K δ ↔
      IsTuraevCobracket K ((pairsEquiv K P).symm.toLinearMap ∘ₗ δ ∘ₗ toQuotient K P) :=
  forall₂_congr fun α _ => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq,
      pairsEquiv_mkQ]

variable [CharZero K]

variable (K P) in
/-- **Turaev's cobracket on `K|π|/K1`** exists and is unique. -/
theorem existsUnique_isQuotientCobracket :
    ∃! δ : QuotientModule K P →ₗ[K] QuotientModule K P ⊗[K] QuotientModule K P,
      IsQuotientCobracket K δ := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨-, δ, -, -, -, -, h0, hT, hU, -⟩ := exists_operations K hγ
  have hle : Submodule.span K {trivialLoop K P} ≤
      LinearMap.ker ((pairsEquiv K P).toLinearMap ∘ₗ (trivialPairs K P).mkQ ∘ₗ δ) := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearMap.comp_apply, h0, map_zero, map_zero]
  refine ⟨(Submodule.span K {trivialLoop K P}).liftQ _ hle, isQuotientCobracket_iff.2 ?_,
    fun δ' h => Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)⟩
  · convert hT
    exact LinearMap.ext fun x => (pairsEquiv K P).symm_apply_apply _
  · exact (LinearEquiv.symm_apply_eq _).1
      (LinearMap.congr_fun (hU _ (isQuotientCobracket_iff.1 h)) x)

/-- **The two forms of Turaev's cobracket**: the cobracket on `K|π|` is the map induced by the
cobracket on `K|π|/K1`. -/
theorem isTuraevCobracket_iff_exists
    {δ : LoopModule K P →ₗ[K] (LoopModule K P ⊗[K] LoopModule K P) ⧸ trivialPairs K P} :
    IsTuraevCobracket K δ ↔
      ∃ δ' : QuotientModule K P →ₗ[K] QuotientModule K P ⊗[K] QuotientModule K P,
        IsQuotientCobracket K δ' ∧ ∀ x, pairsEquiv K P (δ x) = δ' (toQuotient K P x) := by
  have key {δ' : QuotientModule K P →ₗ[K] QuotientModule K P ⊗[K] QuotientModule K P} :
      (∀ x, pairsEquiv K P (δ x) = δ' (toQuotient K P x)) ↔
        δ = (pairsEquiv K P).symm.toLinearMap ∘ₗ δ' ∘ₗ toQuotient K P :=
    ⟨fun h => LinearMap.ext fun x => (LinearEquiv.eq_symm_apply _).2 (h x),
      fun h x => (LinearEquiv.eq_symm_apply _).1 (LinearMap.congr_fun h x)⟩
  constructor
  · intro h
    obtain ⟨δ', h', -⟩ := existsUnique_isQuotientCobracket K P
    exact ⟨δ', h', key.2 ((existsUnique_isTuraevCobracket K P).unique h
      (isQuotientCobracket_iff.1 h'))⟩
  · rintro ⟨δ', h', h⟩
    rw [key.1 h]
    exact isQuotientCobracket_iff.1 h'

end GoldmanTuraev

end
