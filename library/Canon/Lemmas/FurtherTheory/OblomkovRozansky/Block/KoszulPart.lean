/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.Pullback
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Adjoints
import Canon.Lemmas.FurtherNotions.KnorrerPush.Part

/-!
# Koszul forms for a block of strands

A factorization of Koszul form for a block of strands stays one when it is read on a space for all
strands, and a factorization of Koszul form is a Koszul extension of its part without generators.

## Main results

* `FurtherTheory.isKoszulPart_pullback_inflate`: the form on a space for all strands.
* `FurtherNotions.KnorrerPush.IsKoszulPart.isKoszulExtension`: the form as an extension.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open EquivariantFactorization (IsConstantMap)
open FurtherNotions.KnorrerPush (IsKoszulPart map_mem_generatorPart)

namespace FurtherTheory

variable {n : ℕ}

/-- The Koszul form for a block, pulled back to a space for all strands. -/
theorem isKoszulPart_pullback_inflate {m s : ℕ} (h : s + m ≤ n)
    {S : BorelSpace Unit unitFunctions m 2} {Z : BorelSpace Unit unitFunctions n 2}
    (f : Morphism Z (inflateSpace h S)) {F : S.Point → ℂ} {P : MixedFactorization S F} {W : Type*}
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (EquivGroup Unit m 2) W} {σ : W →ₗ[ℂ] W}
    {ι : Type*} [Fintype ι] {c : ι → S.Point → ℂ} {χ : ι → StrongGroup Unit m 2 → ℂˣ}
    {e i : ι → Module.End ℂ P.carrier} {q : P.carrier →ₗ[ℂ] W} {j : W →ₗ[ℂ] P.carrier}
    (hP : IsKoszulPart P ρ σ c χ e i q j) :
    IsKoszulPart (f.pullbackObj (inflateObj h P)) (ρ.comp (blockHom Unit 2 h)) σ
      (fun a z => c a (f.toFun z)) (fun a s => χ a (blockStrong Unit 2 h s)) e i q j := by
  have hdiff (z : Z.Point) : (f.pullbackObj (inflateObj h P)).diff ∅ z = P.diff ∅ (f.toFun z) := by
    have e := congrFun (Forms.comap_apply_map (e := blockRoot h) (π := id) P.diff ∅) (f.toFun z)
    rw [Finset.map_empty] at e
    exact (comap_apply f (inflateObj h P).diff ∅ z).trans e
  have hrep (s : StrongGroup Unit n 2) : (f.pullbackObj (inflateObj h P)).rep
      (strongIncl Unit n 2 s) = P.rep (strongIncl Unit m 2 (blockStrong Unit 2 h s)) := by
    rw [← blockHom_strongIncl]
    exact congrArg (fun g => P.rep (blockHom Unit 2 h g)) (restrictHom_copies f _)
  exact
    { toIsKoszulAction := hP.toIsKoszulAction
      ext_diff z a v := by
        rw [hdiff]
        exact hP.ext_diff (f.toFun z) a v
      sign_ext := hP.sign_ext
      sign_int := hP.sign_int
      rep_ext a s v := by
        rw [hrep]
        exact hP.rep_ext a (blockStrong Unit 2 h s) v
      int_ext_rep a s v := by
        rw [hrep]
        exact hP.int_ext_rep a (blockStrong Unit 2 h s) v
      project_ext := hP.project_ext
      eq_zero := hP.eq_zero
      project_incl := hP.project_incl
      sign_incl := hP.sign_incl
      rep_incl s w := by
        rw [hrep, MonoidHom.comp_apply, blockHom_strongIncl]
        exact hP.rep_incl (blockStrong Unit 2 h s) w }

/-- A factorization of Koszul form is a Koszul extension of the part without generators. -/
theorem _root_.FurtherNotions.KnorrerPush.IsKoszulPart.isKoszulExtension {ℓ : ℕ} {G : Type} [Group G]
    {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
    {V : SubMulAction (EquivGroup G n ℓ) S.Point} [Fact (S.IsClosedLocus V)] {F : S.Point → ℂ}
    {P : MixedFactorization S F}
    {M : MixedFactorization (S.restrictSpace V) fun z => F ((S.inclusion V).toFun z)} {ι : Type*}
    [Fintype ι] {c : ι → S.Point → ℂ} {χ : ι → StrongGroup G n ℓ → ℂˣ}
    {e i : ι → Module.End ℂ P.carrier} {q : P.carrier →ₗ[ℂ] M.carrier}
    {j : M.carrier →ₗ[ℂ] P.carrier} (h : IsKoszulPart P M.rep M.sign c χ e i q j)
    (hq : IsConstantMap ((S.inclusion V).pullbackObj P) M q) :
    FurtherNotions.KnorrerPush.IsKoszulExtension (V := V) c χ e i q j where
  toIsKoszulAction := h.toIsKoszulAction
  isConstant := hq
  diff_sub_mem z k v hv := by
    have e₁ := map_mem_generatorPart (L := P.diff ∅ z - ∑ a, c a z • i a) (e := e)
      (fun a v => by simpa using h.ext_diff z a v) hv
    simpa using e₁
  sign_ext := h.sign_ext
  sign_int := h.sign_int
  ext_rep := h.rep_ext
  int_ext_rep := h.int_ext_rep
  project_ext := h.project_ext
  eq_zero := h.eq_zero
  project_incl := h.project_incl
  sign_incl := h.sign_incl
  rep_incl := h.rep_incl

end FurtherTheory

end
