/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.EquivariantTensor.PointFactorizations
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.ProjectionFormula
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.PushForward

/-!
# Straight strands on the reduced space

The factorization `C_∥` on the reduced space is the push-forward of the trivial line from the points
with `g` in the Borel subgroup.  So it is a Koszul complex of functions, and so is its pullback from
a block of strands.

## Main definitions

* `FurtherTheory.reducedStrands`: the factorization `C_∥`.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open EquivariantFactorization (ofPotentialEqObj)
open scoped TensorProduct

namespace FurtherTheory

/-- The potential vanishes where `g` is upper triangular. -/
theorem reducedPotential_eq_zero {m : ℕ} {z : ReducedPoint m} (hz : z.g.val.BlockTriangular id) :
    reducedPotential m z = 0 :=
  (reducedPotential_blockPoint (a := 0) (r := 0) (Nat.zero_le m)
    ⟨z, blockTriangular_of_upper hz⟩).trans (Matrix.trace_fin_zero _)

/-- The trivial line on the points `(X, g, Y)` with `g` in the Borel subgroup. -/
def borelLine (m : ℕ) :
    MixedFactorization (parabolicSpace (Fin.val : Fin m → ℕ) Fin.val_strictMono.monotone)
      fun z => -reducedPotential m z.1 :=
  ofPotentialEqObj (fun z => (neg_eq_zero.2 (reducedPotential_eq_zero z.2)).symm)
    (EquivariantTensor.trivialLine _)

/-- The factorization `C_∥` of the straight strands: the push-forward of the trivial line from the
points with `g` in the Borel subgroup. -/
def reducedStrands (m : ℕ) : MixedFactorization (reducedSpace m) fun z => -reducedPotential m z :=
  (pushObj neg_reducedPotential_mem_span Fin.val_strictMono.monotone
    ((Quotient.functor _).obj (borelLine m))).as

/-- Its generators. -/
def strandGens (m : ℕ) : ExteriorAlgebra ℂ (outerRoots (Fin.val : Fin m → ℕ) → ℂ) ⊗[ℂ] ℂ ≃ₗ[ℂ]
    (reducedStrands m).carrier :=
  pushGens neg_reducedPotential_mem_span Fin.val_strictMono.monotone
    ((Quotient.functor _).obj (borelLine m))

theorem isKoszulComplex_strandGens (m : ℕ) :
    IsKoszulComplex (M := borelLine m) (K := reducedStrands m) (strandGens m) :=
  isKoszulComplex_pushGens _ _ _

section Line

variable {s m n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} (hs : s + m ≤ n)
  {S : BorelSpace G R₀ m ℓ} {T : BorelSpace G R₀ n ℓ} (p : Morphism T (inflateSpace hs S))
  {F : S.Point → ℂ} {L : MixedFactorization S F} {ι : Type} {χ : ι → EquivGroup G m ℓ →* ℂˣ}
  {g : ι → S.Point → ℂ} {gens : ExteriorAlgebra ℂ (ι → ℂ) ⊗[ℂ] ℂ ≃ₗ[ℂ] L.carrier}

/-- The pullback of a Koszul complex of functions for a block. -/
theorem IsKoszulLine.pullback_inflate (H : IsKoszulLine χ g gens)
    {χ' : ι → EquivGroup G n ℓ →* ℂˣ} (hχ : ∀ k u, χ' k u = χ k (blockHom G ℓ hs u)) :
    IsKoszulLine (L := p.pullbackObj (inflateObj hs L)) χ' (fun k z => g k (p.toFun z)) gens := by
  have h₁ (u : EquivGroup G n ℓ) (ω) (v : ℂ) :
      L.rep (blockHom G ℓ hs (restrictHom _ n p.copies u)) (gens (ω ⊗ₜ v)) =
        gens (ExteriorAlgebra.map (LinearMap.mulLeft ℂ fun k => (χ' k u : ℂ)) ω ⊗ₜ v) := by
    rw [restrictHom_copies]
    simp only [hχ]
    exact H.rep_gens (blockHom G ℓ hs u) ω v
  have h₃ (T z) (hz : ∀ k, g k (p.toFun z) = 0) (v : ℂ) :
      p.comap (inflateForm hs L.diff) T z (gens (1 ⊗ₜ v)) = 0 := by
    rw [comap_apply]
    exact inflateForm_cases hs (W := Module.End ℂ L.carrier)
      (P := fun _ f => f (p.toFun z) (gens (1 ⊗ₜ v)) = 0)
      (fun U => H.diff_gens_one U (p.toFun z) hz v) (fun _ _ => rfl) T
  have h₄ (T z k) (ω) (hω : ω ∈ ⋀[ℂ]^k (ι → ℂ)) (v : ℂ) :
      p.comap (inflateForm hs L.diff) T z (gens (ω ⊗ₜ v)) - (if T = ∅ then
        gens ((ExteriorAlgebra.ι ℂ (fun k => g k (p.toFun z)) * ω) ⊗ₜ v) else 0) ∈
          exteriorLT gens (k + 1) := by
    rw [comap_apply]
    refine inflateForm_cases hs (W := Module.End ℂ L.carrier)
      (P := fun T f => f (p.toFun z) (gens (ω ⊗ₜ v)) - (if T = ∅ then
        gens ((ExteriorAlgebra.ι ℂ (fun k => g k (p.toFun z)) * ω) ⊗ₜ v) else 0) ∈
          exteriorLT gens (k + 1)) (fun U => ?_) (fun T hT => ?_) T
    · simp only [Finset.map_eq_empty]
      exact H.diff_sub_mem U (p.toFun z) k ω hω v
    · rw [if_neg fun h => hT ∅ (h.trans (Finset.map_empty _).symm), sub_zero]
      exact Submodule.zero_mem _
  exact ⟨h₁, H.sign_gens, h₃, h₄⟩

end Line

/-- A Koszul complex with values in the trivial line on the points with `g` in the Borel
subgroup. -/
theorem IsKoszulComplex.isKoszulLine {m : ℕ} {F : (reducedSpace m).Point → ℂ}
    {K : MixedFactorization (reducedSpace m) F}
    {gens : ExteriorAlgebra ℂ (outerRoots (Fin.val : Fin m → ℕ) → ℂ) ⊗[ℂ] ℂ ≃ₗ[ℂ] K.carrier}
    (H : IsKoszulComplex (M := borelLine m) gens) :
    IsKoszulLine (fun k : outerRoots (Fin.val : Fin m → ℕ) => lowerTwist k.1)
      (fun k z => lowerG k.1 z) gens := by
  refine ⟨H.rep_gens, H.sign_gens, fun T z hz v => ?_, H.diff_sub_mem⟩
  refine (H.diff_gens_one T ⟨z, fun i j hij => hz ⟨⟨0, j, i, hij⟩,
    (Finset.mem_filter_univ _).2 hij⟩⟩ v).trans ?_
  exact (congrArg gens (TensorProduct.tmul_zero ℂ 1)).trans (map_zero gens)

end FurtherTheory
