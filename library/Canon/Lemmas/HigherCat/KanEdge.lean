import Canon.Lemmas.HigherCat.PathSpaceRetract
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Edges of a Kan complex

In a Kan complex edges can be composed, by filling an inner horn (`exists_comp_edge`), and
reversed (`exists_reverse_edge`). Hence two vertices in the same path component are joined by a
single edge (`nonempty_edge_of_π₀_mk_eq`).
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat

section Kan

variable (K : SSet.{u}) [SSet.KanComplex K]

/-- In a Kan complex two edges with a common end can be composed: for an edge `e₁` ending where
the edge `e₂` starts there is an edge from the start of `e₁` to the end of `e₂`. -/
theorem exists_comp_edge (e₁ e₂ : Δ[1] ⟶ K)
    (h : SSet.stdSimplex.δ 0 ≫ e₁ = SSet.stdSimplex.δ 1 ≫ e₂) :
    ∃ e₃ : Δ[1] ⟶ K, SSet.stdSimplex.δ 1 ≫ e₃ = SSet.stdSimplex.δ 1 ≫ e₁ ∧
      SSet.stdSimplex.δ 0 ≫ e₃ = SSet.stdSimplex.δ 0 ≫ e₂ := by
  let f : ∀ (j : Fin 3) (_ : j ≠ 1), Δ[1] ⟶ K := fun j _ => if j = 0 then e₂ else e₁
  have hf : SSet.horn.IsCompatible f := by
    rw [SSet.horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk
    exact h.symm
  obtain ⟨φ, hφ⟩ := hf.exists_lift_of_kanComplex
  have h0 : SSet.stdSimplex.δ 0 ≫ φ = e₂ := hφ 0 (by decide)
  have h2 : SSet.stdSimplex.δ 2 ≫ φ = e₁ := hφ 2 (by decide)
  refine ⟨SSet.stdSimplex.δ 1 ≫ φ, ?_, ?_⟩
  · rw [← h2]
    have := SSet.stdSimplex.{u}.δ_comp_δ (n := 0) (i := 1) (j := 1) (by decide)
    exact ((reassoc_of% this) φ).symm
  · rw [← h0]
    have := SSet.stdSimplex.{u}.δ_comp_δ (n := 0) (i := 0) (j := 0) (by decide)
    exact ((reassoc_of% this) φ)

/-- In a Kan complex two vertices in the same path component are joined by an edge. -/
theorem nonempty_edge_of_π₀_mk_eq {x y : K _⦋0⦌} (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    Nonempty (SSet.Edge x y) := by
  have key : ∀ a b : K _⦋0⦌, Nonempty (SSet.Edge a b) ↔
      ∃ e : Δ[1] ⟶ K, SSet.stdSimplex.δ 1 ≫ e = SSet.const a ∧
        SSet.stdSimplex.δ 0 ≫ e = SSet.const b := by
    intro a b
    constructor
    · rintro ⟨e⟩
      refine ⟨SSet.yonedaEquiv.symm e.edge, ?_, ?_⟩
      · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, SSet.yonedaEquiv_symm_zero]
      · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, SSet.yonedaEquiv_symm_zero]
    · rintro ⟨e, h₁, h₀⟩
      refine ⟨SSet.Edge.mk (SSet.yonedaEquiv e) ?_ ?_⟩
      · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, h₁, SSet.yonedaEquiv_const]
      · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, h₀, SSet.yonedaEquiv_const]
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b hab => exact hab
  | refl a => exact ⟨SSet.Edge.id a⟩
  | symm a b _ ih =>
    obtain ⟨e, h₁, h₀⟩ := (key a b).1 ih
    obtain ⟨e', h₁', h₀'⟩ := exists_reverse_edge K e
    exact (key b a).2 ⟨e', h₁'.trans h₀, h₀'.trans h₁⟩
  | trans a b c _ _ ih₁ ih₂ =>
    obtain ⟨e₁, h₁, h₀⟩ := (key a b).1 ih₁
    obtain ⟨e₂, h₁', h₀'⟩ := (key b c).1 ih₂
    obtain ⟨e₃, k₁, k₀⟩ := exists_comp_edge K e₁ e₂ (h₀.trans h₁'.symm)
    exact (key a c).2 ⟨e₃, k₁.trans h₁, k₀.trans h₀'⟩

end Kan

end HigherCat
