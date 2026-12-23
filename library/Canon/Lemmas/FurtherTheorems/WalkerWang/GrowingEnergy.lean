/-
Strings in Walker–Wang models whose energy grows with their length.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.ClosedLattice
import Canon.Lemmas.FurtherTheorems.WalkerWang.NotTransparent
import Canon.Lemmas.FurtherTheorems.WalkerWang.RimEnergy

/-!
# Strings whose energy grows with their length

If the label of the strings in the bulk is not transparent, then no function of the number of the
two-cells at their ends bounds their energy.

## Main results

* `FurtherTheorems.WalkerWang.isTransparent_of_inner_hamiltonian_le`
-/

open LatticeConjectures FurtherNotions.BoundaryStrings

namespace FurtherTheorems.WalkerWang

/-- The unit is transparent. -/
theorem isTransparent_one {M : Type*} [Fintype M] [DecidableEq M] {T : FusionTheory M}
    (B : T.Braiding) : IsTransparent B T.one := by
  intro a c
  rw [B.R_mul_R]
  cases isEmpty_or_nonempty (T.V T.one a c) with
  | inl _ => exact Subsingleton.elim _ _
  | inr h =>
    rw [← T.vacuum_left a c h.some, B.topologicalSpin_one, one_mul,
      div_self (B.topologicalSpin_ne_zero a), one_smul]

/-- **The energy of a string that is not transparent grows with its length.** If the energy of the
open strings with the label `s` in the bulk is bounded by a function of the number of the two-cells
at their ends, then `s` is transparent. Otherwise the energy of the strings round the rims of discs
is not bounded. -/
theorem isTransparent_of_inner_hamiltonian_le {M : Type} [Fintype M] [DecidableEq M]
    {T : FusionTheory M} {B : T.Braiding} {s : M} (c : ℕ → ℝ)
    (hc : ∀ {D V E F P Q X : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
      [Fintype E] [DecidableEq E] [Fintype P] [TopologicalSpace X] {Γ : CombinatorialMapB D V E F}
      {L : PlaquetteCurves Γ P} {K : PlaquetteCurves Γ Q} {i : P → Q} (_ : LatticeIn L X)
      (C : BulkPath L K i) (b : {dir : E → D // Γ.IsBranching dir}), C.stop ≠ C.start →
        C.source ≠ C.target → ∀ Ω ∈ L.groundSpace T B b,
          (inner ℂ (C.op T B b s Ω) (L.hamiltonian T B b (C.op T B b s Ω))).re ≤
            (c {p | C.source ∈ L.plaquetteVertices p ∨ C.target ∈ L.plaquetteVertices p}.ncard
              - (Fintype.card V + Fintype.card P)) * ‖C.op T B b s Ω‖ ^ 2) : IsTransparent B s := by
  by_contra hs'
  have hs : s ≠ T.one := fun hs => hs' (hs ▸ isTransparent_one B)
  have once l p (x) (hx : x ∈ (Rim.cells (l + 1)).loop p) y (hy : y ∈ (Rim.cells (l + 1)).loop p)
    (_ : x.2.1 = false) (_ : y.2.1 = false) := Rim.eq_of_edge_eq p hx hy
  obtain ⟨l, Ω, hΩ, hl⟩ := Rim.exists_lt_energy hs (B := B) (fun l Ω hΩ p hp =>
    (Rim.bulkPath l).plaquetteOp_op_eq_zero_of_not_isTransparent (once l) hs' hΩ hp)
    (∑ n ∈ Finset.range 7, |c n|)
  obtain ⟨S⟩ := nonempty_latticeIn Rim.isCellulation_cells (once l)
  refine (hc S (Rim.bulkPath l) (Rim.branching (l + 1)) (Rim.ends_path l).1 (Rim.ends_path l).2 Ω
    hΩ).not_gt (lt_of_le_of_lt ?_ hl)
  gcongr
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun n => |c n|)
    (fun n _ => abs_nonneg _) (Finset.mem_range_succ_iff.2 ((Set.ncard_union_le _ _).trans
      (add_le_add (Rim.ncard_cells_le _ _) (Rim.ncard_cells_le _ _)))))

end FurtherTheorems.WalkerWang
