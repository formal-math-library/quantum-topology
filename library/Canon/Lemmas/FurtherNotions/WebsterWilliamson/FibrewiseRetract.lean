import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Fibrewise retracts of open sets

A space over `X` can be a retract, over `X`, of an open subset of the product of `X` with a normed
space. Such maps can be given by representatives.
-/

open Topology

namespace FurtherNotions.WebsterWilliamson

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The space `Y` over `X` is a retract, over `X`, of an open subset of the product of `X` with a
normed space. -/
def IsFibrewiseRetract (h : C(Y, X)) : Prop :=
  ∃ (N : Type) (_ : NormedAddCommGroup N) (_ : NormedSpace ℝ N) (A : Set (X × N)) (r : X × N → Y)
    (i : C(Y, N)), IsOpen A ∧ ContinuousOn r A ∧ (∀ p ∈ A, h (r p) = p.1) ∧
      ∀ y, (h y, i y) ∈ A ∧ r (h y, i y) = y

namespace IsFibrewiseRetract

/-- A fibrewise retract over a Hausdorff space is a Hausdorff space. -/
theorem t2Space [T2Space X] {h : C(Y, X)} (hh : IsFibrewiseRetract h) : T2Space Y := by
  obtain ⟨N, _, _, A, r, i, -, -, -, h₂⟩ := hh
  exact .of_injective_continuous (f := fun y ↦ (h y, i y))
    (fun y z hyz ↦ (h₂ y).2.symm.trans ((congrArg r hyz).trans (h₂ z).2)) (by fun_prop)

/-- A fibrewise retract that is given by representatives of the points of both spaces. -/
theorem of_quotient {P Q N : Type} [TopologicalSpace P] [TopologicalSpace Q] [NormedAddCommGroup N]
    [NormedSpace ℝ N] {p : C(P, X)} {q : C(Q, Y)} (hp : IsOpenQuotientMap p) (hq : IsQuotientMap q)
    (h : C(Y, X)) {A : Set (P × N)} {r : P × N → Y} {i : C(Q, N)} (hA : IsOpen A)
    (hr : ContinuousOn r A) (hi : Function.FactorsThrough i q)
    (h₀ : ∀ x y n, p x = p y → (x, n) ∈ A → (y, n) ∈ A ∧ r (x, n) = r (y, n))
    (h₁ : ∀ z ∈ A, h (r z) = p z.1)
    (h₂ : ∀ y, ∃ x, p x = h (q y) ∧ (x, i y) ∈ A ∧ r (x, i y) = q y) : IsFibrewiseRetract h := by
  choose s hs using hp.surjective
  have hp' : IsQuotientMap (Prod.map p (id : N → N)) := (hp.prodMap .id).isQuotientMap
  have h₃ : Prod.map p id ⁻¹' {z : X × N | (s z.1, z.2) ∈ A} = A := Set.ext fun z ↦
    ⟨fun hz ↦ (h₀ _ _ _ (hs _) hz).1, fun hz ↦ (h₀ _ _ _ (hs _).symm hz).1⟩
  have hA' : IsOpen {z : X × N | (s z.1, z.2) ∈ A} := hp'.isOpen_preimage.1 (h₃.symm ▸ hA)
  refine ⟨N, inferInstance, inferInstance, _, fun z ↦ r (s z.1, z.2), hq.lift i hi, hA', ?_,
    fun z hz ↦ (h₁ _ hz).trans (hs _), fun y ↦ ?_⟩
  · rw [hp'.continuousOn_isOpen_iff hA', h₃]
    exact hr.congr fun z hz ↦ (h₀ _ _ _ (hs _).symm hz).2.symm
  · obtain ⟨y, rfl⟩ := hq.surjective y
    obtain ⟨x, hx, hx', hx''⟩ := h₂ y
    have h₄ : hq.lift i hi (q y) = i y := DFunLike.congr_fun (hq.lift_comp i hi) y
    have h₅ := h₀ x (s (h (q y))) (i y) (hx.trans (hs _).symm) hx'
    rw [h₄]
    exact ⟨h₅.1, h₅.2.symm.trans hx''⟩

end IsFibrewiseRetract

end FurtherNotions.WebsterWilliamson
