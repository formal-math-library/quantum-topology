/-
The grading of the diagrams of categorified gl_m is determined by the degrees of the generators.
-/
import Canon.FoamCategories.CategorifiedGl
import Canon.Lemmas.KacMoody.GradingUnique

/-!
# The degrees of the diagrams of categorified `gl_m`

The diagrams of the categorified quantum group of `gl_m` have exactly one grading with scalars in
degree zero in which dots, crossings, cups and caps have the degrees of Khovanov and Lauda.

## Main result

* `FoamCat.CategorifiedGl.eq_grading_iff`
-/

open CategoryTheory Bicategory KacMoody QuantumGroup

namespace FoamCat.CategorifiedGl

variable {k : Type*} [CommRing k] {m : ℕ}

/-- **The grading of the diagrams of `gl_m`** is the only one in which scalars have degree zero, a
dot has degree `2`, a crossing of `E_i` and `E_j` has degree `-a i j`, and the cups and caps at the
weight `λ` have the degrees `1 ± (λ_i - λ_{i+1})`. -/
theorem eq_grading_iff (Γ : Grading (Diagrams k m)) :
    Γ = grading k ↔
      (∀ (r : k) {a b : Diagrams k m} (x : a ⟶ b), r • 𝟙 x ∈ Γ.deg x x 0) ∧
      (∀ i lam, U.dot k _ _ (glQ k m) (glBubble k m) i lam ∈ Γ.deg _ _ 2) ∧
      (∀ i j lam, U.cross k _ _ (glQ k m) (glBubble k m) i j lam ∈
        Γ.deg _ _ (-(glCartan m).cartan i j)) ∧
      ∀ i lam,
        U.unit k _ _ (glQ k m) (glBubble k m) i lam ∈
          Γ.deg _ _ (1 + (ReductiveDatum.gl m).coroot i lam) ∧
        U.counit k _ _ (glQ k m) (glBubble k m) i lam ∈
          Γ.deg _ _ (1 - (ReductiveDatum.gl m).coroot i lam) ∧
        U.lunit k _ _ (glQ k m) (glBubble k m) i lam ∈
          Γ.deg _ _ (1 - (ReductiveDatum.gl m).coroot i lam) ∧
        U.lcounit k _ _ (glQ k m) (glBubble k m) i lam ∈
          Γ.deg _ _ (1 + (ReductiveDatum.gl m).coroot i lam) := by
  have h := U.eq_grading_iff (C := glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j)
    (fun i => by simp [glQ]) (glQ_isWeightedHomogeneous k) Γ
  have hd (i : Fin (m - 1)) : (glCartan m).d i = 1 := rfl
  simp only [CartanDatum.pairing, hd, CartanDatum.cartan_diag, Nat.cast_one, one_mul] at h
  exact h

end FoamCat.CategorifiedGl
