/-
Submodules of a lasagna algebra closed under the maps of diagrams.
-/
import Canon.Lemmas.Lasagna.DiagramReindex

/-!
# Submodules closed under diagrams

Let a submodule be chosen in every homogeneous part of a lasagna algebra.  The diagrams whose maps
keep these submodules are closed under insertion, renaming of the balls and change to a diagram
with the same values.

## Main definition

* `Lasagna.Theory.Keeps P G D`: the map of the diagram `D` keeps the submodules `G`.

## Main results

* `Lasagna.Theory.keeps_of_order`: one order of the balls suffices.
* `Lasagna.Theory.Keeps.of_isInsertion`: insertion.
* `Lasagna.Theory.Keeps.of_relabel`: renaming.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

variable {k : Type} [CommRing k] {N : ℕ}

/-- The map of the diagram `D`, for every order of its balls, keeps the submodules `G` of the
homogeneous parts of the algebra `P`. -/
def Theory.Keeps (P : Theory.{0} k N) (G : ∀ K p, Submodule k (P.space K p)) {ι : Type} [Fintype ι]
    {L : ι → SphereLink} {T : SphereLink} (D : Diagram L T) : Prop :=
  ∀ [LinearOrder ι] (d : ι → ℤ × ℤ) (v : ∀ i, P.space (L i) (d i)), (∀ i, v i ∈ G (L i) (d i)) →
    P.evaluate D d v ∈ G T (D.surface.degree N d)

namespace Theory

variable {P : Theory.{0} k N} {G : ∀ K p, Submodule k (P.space K p)}

/-- A member of a submodule in one bidegree whose class is a multiple of another. -/
theorem mem_of_of_eq_smul {T : SphereLink} {p q : ℤ × ℤ} {x : P.space T p} {y : P.space T q} (s : ℤ)
    (h : DirectSum.of (fun p => P.space T p) p x = s • DirectSum.of (fun p => P.space T p) q y)
    (hy : y ∈ G T q) : x ∈ G T p := by
  rw [← map_zsmul] at h
  by_cases hpq : p = q
  · subst hpq
    rw [DirectSum.of_injective _ h]
    exact zsmul_mem hy s
  · have h1 := congrArg (fun z : ⨁ p, P.space T p => z p) h
    simp only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hpq] at h1
    rw [h1]
    exact zero_mem _

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {L : ι → SphereLink} {L' : ι' → SphereLink}
  {T : SphereLink}

/-- One order of the balls suffices: another one changes the value by a sign. -/
theorem keeps_of_order {D : Diagram L T} (o : LinearOrder ι)
    (h : ∀ (d : ι → ℤ × ℤ) (v : ∀ i, P.space (L i) (d i)), (∀ i, v i ∈ G (L i) (d i)) →
      P.evaluate D d v ∈ G T (D.surface.degree N d)) : P.Keeps G D := by
  intro o' d v hv
  exact mem_of_of_eq_smul _
    (@of_evaluate_eq_reindex ι ι L T k _ N P _ _ o' o D (Equiv.refl ι) d v) (h d v hv)

/-- Renamed balls. -/
theorem Keeps.of_relabel {D : Diagram L T} {D' : Diagram L' T} (h : P.Keeps G D') (e : ι' ≃ ι)
    (hL : ∀ i, L' i = L (e i)) (hb : ∀ i, D'.ball i = D.ball (e i))
    (hs : D'.surface = D.surface) : P.Keeps G D := by
  obtain rfl : L' = fun i => L (e i) := funext hL
  obtain rfl : D' = D.reindex e := by
    cases D'
    obtain rfl := hs
    obtain rfl := funext hb
    rfl
  intro o d v hv
  let := LinearOrder.lift' e e.injective
  exact mem_of_of_eq_smul _ (P.of_evaluate_eq_reindex D e d v) (h _ _ fun i => hv (e i))

/-- Diagrams with the same values in one order of the balls. -/
theorem Keeps.of_values {D D' : Diagram L T} (h : P.Keeps G D') (o : LinearOrder ι)
    (hv : ∀ (d : ι → ℤ × ℤ) (v : ∀ i, P.space (L i) (d i)),
      DirectSum.of (fun p => P.space T p) (D'.surface.degree N d) (P.evaluate D' d v) =
        DirectSum.of (fun p => P.space T p) (D.surface.degree N d) (P.evaluate D d v)) :
    P.Keeps G D :=
  keeps_of_order o fun d v hG =>
    mem_of_of_eq_smul 1 ((hv d v).symm.trans (one_smul ℤ _).symm) (@h o d v hG)

/-- Isotopic diagrams. -/
theorem Keeps.of_isIsotopicRel {D D' : Diagram L T} (h : P.Keeps G D')
    (hD : D.IsIsotopicRel D') : P.Keeps G D := fun d v hG =>
  mem_of_of_eq_smul 1 ((P.evaluate_isotopic' D D' hD d v).symm.trans (one_smul ℤ _).symm) (h d v hG)

/-- **Insertion.** -/
theorem Keeps.of_isInsertion {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {L₁ : ι₁ → SphereLink}
    {L₂ : ι₂ → SphereLink} {K : SphereLink} {D₁ : Diagram L₁ K}
    {D₂ : Diagram (fun i : Option ι₂ => i.elim K L₂) T} {D : Diagram (Sum.elim L₁ L₂) T}
    (h₁ : P.Keeps G D₁) (h₂ : P.Keeps G D₂)
    (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) : P.Keeps G D := by
  let := LinearOrder.lift' (Fintype.equivFin ι₁) (Fintype.equivFin ι₁).injective
  let := LinearOrder.lift' (Fintype.equivFin ι₂) (Fintype.equivFin ι₂).injective
  let o := sumOrder ι₁ ι₂
  refine @keeps_of_order k _ N P G _ _ _ _ D o fun d v hv => ?_
  obtain ⟨d₁, d₂, rfl⟩ : ∃ d₁ d₂, d = Sum.elim d₁ d₂ :=
    ⟨d ∘ Sum.inl, d ∘ Sum.inr, (Sum.elim_comp_inl_inr d).symm⟩
  let := optionOrder ι₂
  have e := P.evaluate_comp' D₁ D₂ D h d₁ d₂ (fun j => v (.inl j)) fun j => v (.inr j)
  have hv' : v = fun i => match i with
      | .inl j => v (.inl j)
      | .inr j => v (.inr j) := funext fun i => by cases i <;> rfl
  rw [hv']
  refine mem_of_of_eq_smul 1 (e.trans (one_smul ℤ _).symm) (h₂ _ _ fun i => ?_)
  cases i with
  | none => exact h₁ _ _ fun j => hv (.inl j)
  | some j => exact hv (.inr j)

end Theory

end Lasagna

end
