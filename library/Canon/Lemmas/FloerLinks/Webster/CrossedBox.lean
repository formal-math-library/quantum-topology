/-
The crossing of the two ends of a box, as a property of a pair of shifts.
-/
import Canon.Lemmas.FloerLinks.Webster.Rigidity
import Canon.Lemmas.FloerLinks.Webster.Moves.CastBlocks
import Canon.Lemmas.FloerLinks.Webster.StandardStrata

/-!
# Crossing the ends of a box

For a weight `μ` the positive crossing of the two red strands `μ`, `μ*` sends the module of the
box to that of `μ*`, `μ`, shifted (Webster, Proposition 7.11). This file states that for given
shifts, on the block of the box alone; cups in longer rows reduce to it.

## Main definitions

* `FloerLinks.Webster.boxModule`: the module of the box of a pair of weights.
* `FloerLinks.Webster.IsKilledBy`, `FloerLinks.Webster.KillsMaps`: elements killing a module,
  or the maps into it from a bimodule.
* `FloerLinks.Webster.lastBlockIdems`: the idempotents of the triples with a black strand on
  the right of every red one.
* `FloerLinks.Webster.IsCrossedBox`: the crossing sends one box to the other, shifted.
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (D : ℕ) [NeZero D]
  (w : List I)

/-- The module of the box of the weights `μ`, `μ'`. -/
abbrev boxModule (μ μ' : I → ℕ) : Mod C Q D ![μ, μ'] (content C w μ) :=
  ⟨pairModule C Q D w μ μ', finite_pairModule C Q D w μ μ'⟩

/-- Derived tensoring with the crossing of `μ`, `μ*` sends the box of `(μ, μ*)` to that of
`(μ*, μ)`, shifted by `(a)[t]`. -/
abbrev IsCrossedBox (μ : I → ℕ) (a t : ℤ) : Prop :=
  ∀ (h : ![dualWeight C w μ, μ] = ![μ, dualWeight C w μ] ∘ ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹)
    (hg : content C w (dualWeight C w μ) = content C w μ) K,
    IsDerivedTensor (crossingBimodule C D Q ![μ, dualWeight C w μ] (0 : Fin (2 - 1))
      (content C w μ)) K →
    Nonempty (K.obj ((scaledQuasiIso C Q D _ _).Q.obj (moduleAt 0 (boxModule C Q D w μ
        (dualWeight C w μ)))) ≅
      (castBlock C Q D h hg).obj ((shift C Q D _ _ a t).obj
        ((scaledQuasiIso C Q D _ _).Q.obj (moduleAt 0 (boxModule C Q D w (dualWeight C w μ) μ)))))

variable {C Q D} in
/-- The module is killed by the elements of `S`. -/
def IsKilledBy {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}
    (S : Set (TensorProductAlgebra Q ls ν)) (M : Mod C Q D ls ν) : Prop :=
  ∀ c ∈ S, ∀ x : M.obj, c • x = 0

variable {C Q D} in
/-- The derived functor of `F` has no nonzero map to `L'` from what `S` cuts out of the shifts of
the regular module in any degree: composed with the multiplications by the elements of `S` all
maps become equal. -/
def KillsMaps {l l' : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I} {ls' : Fin l' → I → ℕ}
    {ν' : Multiset I} (S : Set (TensorProductAlgebra Q ls ν))
    (F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν') (L' : Mod C Q D ls' ν') : Prop :=
  ∀ c ∈ S, ∃ hc : c ∈ grading C Q D ls ν 0, ∀ (i n : ℤ)
    (f g : (scaledQuasiIso C Q D ls' ν').Q.obj (moduleAt i (F.obj (regularShift C Q D ls ν n))) ⟶
      (scaledQuasiIso C Q D ls' ν').Q.obj (moduleAt 0 L')),
    (scaledQuasiIso C Q D ls' ν').Q.map (moduleAtMap i (F.map (regularMul n c hc))) ≫ f =
      (scaledQuasiIso C Q D ls' ν').Q.map (moduleAtMap i (F.map (regularMul n c hc))) ≫ g

/-- The idempotents of the triples with a black strand on the right of every red one. -/
abbrev lastBlockIdems {l : ℕ} (ls : Fin (l + 1) → I → ℕ) (ν : Multiset I) :
    Set (TensorProductAlgebra Q ls ν) :=
  TensorProductAlgebra.idem Q ls '' {s | 0 < lastBlockCount ls s}

end FloerLinks.Webster

end
