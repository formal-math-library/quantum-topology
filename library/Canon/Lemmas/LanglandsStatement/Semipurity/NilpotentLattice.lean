import Canon.Lemmas.LanglandsStatement.Semipurity.LatticeVanishing
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Stable lattices from a nilpotent Lie algebra

Let finitely many operators, each locally nilpotent, have the commutator of an earlier one with a
later one in the span of those after the earlier, as an ordered basis of a nilpotent Lie algebra
has. Then every vector lies in a finite-dimensional subspace stable under all. So a finitely
generated module on which such elements of `D` act locally nilpotently is a lattice module for all
combinations of them by functions.

## Main results

* `Semipurity.exists_fg_stable`: the finite-dimensional stable subspaces.
* `Semipurity.isLatticeModule_of_nilpotent`: the lattice module.
-/

universe t u

noncomputable section

namespace Semipurity

variable {k : Type t} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- A finitely generated subspace lies in one stable under a triangular family of locally nilpotent
operators. -/
theorem exists_fg_stable : ∀ {s : ℕ} (A : Fin s → Module.End k V),
    (∀ i, ∀ v : V, ∃ a : ℕ, (A i ^ a) v = 0) →
    (∀ i j, i < j → A j * A i - A i * A j ∈ Submodule.span k (A '' Set.Ioi i)) →
    ∀ W₀ : Submodule k V, W₀.FG → ∃ W : Submodule k V, W.FG ∧ W₀ ≤ W ∧ ∀ i, W ≤ W.comap (A i)
  | 0, _, _, _, W₀, hW₀ => ⟨W₀, hW₀, le_rfl, fun i => i.elim0⟩
  | s + 1, A, hnil, hbr, W₀, hW₀ => by
    classical
    obtain ⟨W, hW, hle, hstab⟩ := exists_fg_stable (A ∘ Fin.succ) (fun i => hnil i.succ)
      (fun i j hij => by
        have h := hbr i.succ j.succ (Fin.succ_lt_succ_iff.2 hij)
        rwa [show A '' Set.Ioi i.succ = (A ∘ Fin.succ) '' Set.Ioi i by
          rw [Set.image_comp, Fin.image_succ_Ioi]] at h) W₀ hW₀
    obtain ⟨g, hg⟩ := hW
    choose a ha using hnil 0
    let N := g.sup a + 1
    have hkill : ∀ b, N ≤ b → W.map (A 0 ^ b) = ⊥ := fun b hb => by
      rw [← hg, Submodule.map_span, Submodule.span_eq_bot]
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le'
        ((Nat.le_succ_of_le (Finset.le_sup (f := a) hv)).trans hb)
      rw [pow_add, Module.End.mul_apply, ha v, map_zero]
    let W' : Submodule k V := ⨆ b : Fin N, W.map (A 0 ^ (b : ℕ))
    have hmem : ∀ b, W.map (A 0 ^ b) ≤ W' := fun b => by
      rcases lt_or_ge b N with hb | hb
      · exact le_iSup (fun b : Fin N => W.map (A 0 ^ (b : ℕ))) ⟨b, hb⟩
      · rw [hkill b hb]; exact bot_le
    have h0 : W' ≤ W'.comap (A 0) := iSup_le fun b => by
      rintro _ ⟨v, hv, rfl⟩
      exact hmem (b + 1) ⟨v, hv, by rw [pow_succ', Module.End.mul_apply]⟩
    have hsucc : ∀ (b : ℕ) (j : Fin s) (v : V), v ∈ W → A j.succ ((A 0 ^ b) v) ∈ W' := by
      intro b
      induction b with
      | zero => exact fun j v hv => hmem 0 ⟨A j.succ v, hstab j hv, rfl⟩
      | succ b ih =>
        intro j v hv
        rw [pow_succ', Module.End.mul_apply, ← Module.End.mul_apply,
          ← sub_add_cancel (A j.succ * A 0) (A 0 * A j.succ), LinearMap.add_apply,
          Module.End.mul_apply (A 0)]
        refine add_mem ?_ (h0 (ih j v hv))
        have hspan := hbr 0 j.succ j.succ_pos
        revert hspan
        generalize A j.succ * A 0 - A 0 * A j.succ = B
        intro hspan
        induction hspan using Submodule.span_induction with
        | mem B hB =>
          obtain ⟨l, hl, rfl⟩ := hB
          obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 (ne_of_gt (Set.mem_Ioi.1 hl))
          exact ih l v hv
        | zero => exact zero_mem _
        | add B C _ _ hB hC => exact add_mem hB hC
        | smul c B _ hB => exact W'.smul_mem c hB
    refine ⟨W', Submodule.fg_iSup _ fun b => (Submodule.FG.map _ ⟨g, hg⟩),
      fun v hv => hmem 0 ⟨v, hle hv, rfl⟩, fun i => ?_⟩
    induction i using Fin.cases with
    | zero => exact h0
    | succ j =>
      refine iSup_le fun b => ?_
      rintro _ ⟨v, hv, rfl⟩
      exact hsucc b j v hv

variable {R D : Type*} [CommRing R] [Ring D] [Algebra k R] [Algebra k D] {ψ : R →+* D}
  (hk : ∀ c, ψ (algebraMap k R c) = algebraMap k D c) {N : Type*} [AddCommGroup N] [Module D N]

include hk in
/-- A finitely generated module on which a triangular family of elements acts locally nilpotently
is a lattice module for their combinations by functions. -/
theorem isLatticeModule_of_nilpotent [Module.Finite D N] {s e : ℕ} (ξ : Fin s → D)
    (hnil : ∀ i, ∀ m : N, ∃ a : ℕ, ξ i ^ a • m = 0)
    (hbr : ∀ i j, i < j → ξ j * ξ i - ξ i * ξ j ∈ Submodule.span k (ξ '' Set.Ioi i))
    (w : Fin e → D) (f : Fin e → Fin s → R) (hw : ∀ j, w j = ∑ i, ψ (f j i) * ξ i) :
    IsLatticeModule ψ w N := by
  classical
  let : Module k N := Module.compHom N (algebraMap k D)
  have : IsScalarTower k D N := ⟨fun c P m => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  let ρ : D →ₐ[k] Module.End k N := Algebra.lsmul k k N
  refine ⟨inferInstance, fun S => ?_⟩
  obtain ⟨W, hW, hle, hstab⟩ := exists_fg_stable (fun i => ρ (ξ i))
    (fun i m => by
      obtain ⟨a, ha⟩ := hnil i m
      exact ⟨a, by rw [← map_pow]; exact ha⟩)
    (fun i j hij => by
      have := Submodule.mem_map_of_mem (f := ρ.toLinearMap) (hbr i j hij)
      rw [Submodule.map_span, ← Set.image_comp] at this
      simpa using this)
    (Submodule.span k (S : Set N)) (Submodule.fg_span S.finite_toSet)
  obtain ⟨r, m, hm⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hW
  have hWc : ∀ x ∈ W, x ∈ (combination ψ m).range := fun x hx => by
    rw [← hm] at hx
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hx
    exact ⟨fun a => algebraMap k R (c a), by
      rw [combination_apply]
      exact Finset.sum_congr rfl fun a _ => by rw [hk, algebraMap_smul]⟩
  refine ⟨r, m, fun x hx => hWc x (hle (Submodule.subset_span hx)), fun j a => ?_⟩
  rw [hw, Finset.sum_smul]
  refine sum_mem fun i _ => ?_
  rw [mul_smul]
  exact smul_mem_range_combination ψ _ (hWc _ (hstab i (hm ▸ Submodule.subset_span ⟨a, rfl⟩)))

end Semipurity
