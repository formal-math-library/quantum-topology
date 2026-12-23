import Canon.Lemmas.CliffordAlgebra.Simple
import Canon.Lemmas.FurtherTheory.StolzTeichner.CliffordExample
import Canon.Lemmas.FurtherTheory.StolzTeichner.CollarClifford

/-!
# The Clifford algebra of a collar as a completion

## Main results

* `FurtherTheory.Collar.IsCliffordAlgebra.exists_injective_denseRange`: the Clifford algebra of the
  quadratic form `½ ∮ a a` is a dense subalgebra of the Clifford algebra of a collar.
* `FurtherTheory.Collar.IsCliffordAlgebra.induction`: so closed conditions on its elements are
  verified on products of spinors.
-/

open TopologicalSpace Set

noncomputable section

namespace FurtherTheory

open CSManifold ModuleSheaf

variable {S : CSManifold.{0}} {Y : Collar S} {V : ModuleSheaf S} {m : Bilinear V V V}
  {e : V.sections ⊤} {j : Y.core.oddFunctions ⊤ →ₗ[ℂ] V.sections ⊤}

/-- The Clifford algebra of the quadratic form `½ ∮ a a` is a dense subalgebra of the Clifford
algebra of a collar. -/
theorem Collar.IsCliffordAlgebra.exists_injective_denseRange (h : Y.IsCliffordAlgebra m e j)
    {Q : QuadraticForm ℂ (Y.core.oddFunctions ⊤)} (hQ : ∀ a, Y.IsPairing a a (2 * Q a)) :
    ∃ Φ : CliffordAlgebra Q →ₗ[ℂ] V.sections ⊤, Function.Injective Φ ∧ DenseRange Φ ∧ Φ 1 = e ∧
      (∀ x y, Φ (x * y) = m.app ⊤ (Φ x) (Φ y)) ∧ ∀ a, Φ (CliffordAlgebra.ι Q a) = j a := by
  let _ := (Y.core.functionsTopology ⊤).induced (Subtype.val : Y.core.oddFunctions ⊤ → _)
  obtain ⟨V', m', e', j', h', ⟨Φ, hΦ, hΦ₁, hΦm, hΦj⟩, huniv⟩ := exists_cliffordAlgebra Q h.1
  obtain ⟨L, ⟨hL₁, hLm, hLj⟩, -⟩ := huniv m e j ((isCliffordMap_iff h.1 hQ).1 h.2.1)
  obtain ⟨K, ⟨hK₁, hKm, hKj⟩, -⟩ := h.2.2 m' e' j' ((isCliffordMap_iff h.1 hQ).2 h')
  have hLK (x) : L.app ⊤ (K.app ⊤ x) = x :=
    congrArg (fun f => f.app ⊤ x) ((h.2.2 m e j h.2.1).unique (y₁ := L.comp K) (y₂ := .id V)
      ⟨(congrArg (L.app ⊤) hK₁).trans hL₁,
        fun x y => (congrArg (L.app ⊤) (hKm x y)).trans (hLm _ _),
        fun a => (congrArg (L.app ⊤) (hKj a)).trans (hLj a)⟩ ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩)
  let Ψ := (L.linearMap ⊤).restrictScalars ℂ ∘ₗ Φ
  have hΨ₁ : Ψ 1 = e := (congrArg (L.app ⊤) hΦ₁).trans hL₁
  have hΨm (x y) : Ψ (x * y) = m.app ⊤ (Ψ x) (Ψ y) :=
    (congrArg (L.app ⊤) (hΦm x y)).trans (hLm _ _)
  have hΨj (a) : Ψ (CliffordAlgebra.ι Q a) = j a := (congrArg (L.app ⊤) (hΦj a)).trans (hLj a)
  have hΨP (x) : Ψ (CliffordAlgebra.involute x) = V.parity ⊤ (Ψ x) := by
    induction x using CliffordAlgebra.induction with
    | algebraMap r =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hΨ₁,
        m.parity_one h.2.1.2.1]
    | ι a => rw [CliffordAlgebra.involute_ι, map_neg, hΨj, h.2.1.2.2.2.1]
    | mul x y hx hy => rw [map_mul, hΨm, hΨm, hx, hy, m.app_parity]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  let I : TwoSidedIdeal (CliffordAlgebra Q) := .mk' {x | Ψ x = 0} (map_zero Ψ)
    (fun {x y} hx hy => (map_add Ψ x y).trans ((congrArg₂ _ hx hy).trans (add_zero _)))
    (fun {x} hx => (map_neg Ψ x).trans ((congrArg _ hx).trans neg_zero))
    (fun {x y} hy => (hΨm x y).trans ((congrArg _ hy).trans (map_zero _)))
    (fun {x y} hx => (hΨm x y).trans ((congrArg (m.app ⊤ · _) hx).trans (LinearMap.map_zero₂ _ _)))
  have hI {x} : x ∈ I ↔ Ψ x = 0 := by simp [I]
  refine ⟨Ψ, (injective_iff_map_eq_zero Ψ).2 fun x hx => ?_, ?_, hΨ₁, hΨm, hΨj⟩
  · rcases CliffordAlgebra.eq_bot_or_eq_top (I := I) (isPairing_iff_polar h.1 hQ).1.2
      fun x hx => hI.2 ((hΨP x).trans ((congrArg _ (hI.1 hx)).trans (map_zero _))) with h₀ | h₀
    · exact (TwoSidedIdeal.mem_bot _).1 (h₀ ▸ hI.2 hx)
    · exact (h.one_ne_zero (hΨ₁.symm.trans (hI.1 (h₀ ▸ trivial)))).elim
  · exact (Function.Surjective.denseRange fun x => ⟨_, hLK x⟩).comp hΦ (L.continuous ⊤)

/-- Closed conditions on the elements of the Clifford algebra of a collar are verified on products
of spinors. -/
theorem Collar.IsCliffordAlgebra.induction (h : Y.IsCliffordAlgebra m e j) {p : V.sections ⊤ → Prop}
    (hp : IsClosed {x | p x}) (one : ∀ c : ℂ, p (c • e)) (spinor : ∀ a, p (j a))
    (mul : ∀ x y, p x → p y → p (m.app ⊤ x y)) (add : ∀ x y, p x → p y → p (x + y)) (x) : p x := by
  obtain ⟨Q, hQ⟩ := Y.exists_quadraticForm h.1
  obtain ⟨Φ, -, hΦ, hΦ₁, hΦm, hΦj⟩ := h.exists_injective_denseRange hQ
  refine hΦ.induction_on x hp fun y => ?_
  induction y using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hΦ₁]
    exact one r
  | ι a => exact hΦj a ▸ spinor a
  | mul x y hx hy => exact hΦm x y ▸ mul _ _ hx hy
  | add x y hx hy => exact map_add Φ x y ▸ add _ _ hx hy

end FurtherTheory

end
