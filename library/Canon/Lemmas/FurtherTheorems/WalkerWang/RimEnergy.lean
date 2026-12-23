/-
The energy of strings round the rim of a disc.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathEnergy
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathViolation
import Canon.Lemmas.FurtherTheorems.WalkerWang.RimGroundState
import Canon.Lemmas.FurtherTheorems.WalkerWang.RimPath

/-!
# The energy of strings round the rim

The string of `Canon.Lemmas.FurtherTheorems.WalkerWang.RimPath` threads as many squares as one likes,
while at most three two-cells pass each vertex. So if the string violates the squares that it
threads, then its energy grows with its length, and no constant bounds it.

## Main results

* `FurtherTheorems.WalkerWang.Rim.ncard_cells_le`: at most three two-cells pass a vertex.
* `FurtherTheorems.WalkerWang.Rim.le_ncard_threaded`: a long string threads many squares.
* `FurtherTheorems.WalkerWang.Rim.le_energy`: the energy of the string grows with its length.
* `FurtherTheorems.WalkerWang.Rim.exists_lt_energy`: no constant bounds it.
-/

namespace FurtherTheorems.WalkerWang.Rim

open CombinatorialMapB LatticeConjectures FurtherNotions.BoundaryStrings

/-- At most three two-cells pass a vertex: the squares of its row and of the row before, and the
polygon. -/
theorem ncard_cells_le (n : ℕ) (v : ZMod (n + 3) × Bool) :
    {p | v ∈ (cells n).plaquetteVertices p}.ncard ≤ 3 := by
  refine (Set.ncard_le_ncard (t := ({none, some v.1, some (v.1 - 1)} : Finset _)) fun p hp => ?_
    ).trans ((Set.ncard_coe_finset _).trans_le Finset.card_le_three)
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases p with
  | none => exact Or.inl rfl
  | some j => exact Or.inr ((fst_mem_of_mem_plaquetteVertices hp).imp
      (fun h => congrArg some h.symm) fun h => congrArg some (eq_sub_of_add_eq h.symm))

/-- A long string threads many squares. -/
theorem le_ncard_threaded (l : ℕ) : l ≤ (bulkPath l).threaded.ncard := by
  have h := Set.ncard_le_ncard (t := (bulkPath l).threaded)
    (s := (fun m : ℕ => some (m : ZMod (l + 1 + 3))) '' Finset.range l) (by
      rintro _ ⟨m, hm, rfl⟩
      exact some_mem_threaded (by simpa using hm))
  rwa [Set.InjOn.ncard_image fun m hm m' hm' h => natCast_injOn (by grind) (by grind)
    (Option.some.inj h), Set.ncard_coe_finset, Finset.card_range] at h

variable {M : Type} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding} {s : M}

/-- **The energy of the string grows with its length** if it violates the squares that it
threads. -/
theorem le_energy {l : ℕ}
    {b : {dir : ZMod (l + 1 + 3) × Fin 3 → Dart (l + 1) // (skeleton (l + 1)).IsBranching dir}}
    {x : EuclideanSpace ℂ ((x : ZMod (l + 1 + 3) × Fin 3 ⊕ ZMod (l + 1 + 3) × Bool) →
      T.SiteBasis (skeleton (l + 1)) x)}
    (h : ∀ p ∈ (bulkPath l).threaded, (cells (l + 1)).plaquetteOp T B b p x = 0) :
    (l - (Fintype.card (ZMod (l + 1 + 3) × Bool) + Fintype.card (Option (ZMod (l + 1 + 3)))) : ℝ) *
      ‖x‖ ^ 2 ≤ (inner ℂ x ((cells (l + 1)).hamiltonian T B b x)).re := by
  refine le_trans ?_ (ncard_mul_le_inner_hamiltonian _ B b h)
  gcongr
  exact_mod_cast le_ncard_threaded l

/-- **No constant bounds the energy of all these strings** if they violate the squares that they
thread and their label is not the unit. -/
theorem exists_lt_energy (hs : s ≠ T.one)
    (h : ∀ l, ∀ Ω ∈ (cells (l + 1)).groundSpace T B (branching (l + 1)),
      ∀ p ∈ (bulkPath l).threaded, (cells (l + 1)).plaquetteOp T B (branching (l + 1)) p
        ((bulkPath l).op T B (branching (l + 1)) s Ω) = 0) (c : ℝ) :
    ∃ l, ∃ Ω ∈ (cells (l + 1)).groundSpace T B (branching (l + 1)),
      let x := (bulkPath l).op T B (branching (l + 1)) s Ω
      (c - (Fintype.card (ZMod (l + 1 + 3) × Bool) + Fintype.card (Option (ZMod (l + 1 + 3))))) *
        ‖x‖ ^ 2 < (inner ℂ x ((cells (l + 1)).hamiltonian T B (branching (l + 1)) x)).re := by
  obtain ⟨l, hl⟩ := exists_nat_gt c
  obtain ⟨Ω, hΩ, h0⟩ := exists_mem_groundSpace_ne_zero (l + 1) T B (branching (l + 1))
  have hx : (bulkPath l).op T B (branching (l + 1)) s Ω ≠ 0 := fun hx =>
    ((bulkPath l).vertexProj_op_ne_of_ne (isCellulation_cells (n := l + 1)).1
      (fun p x hx y hy _ _ he => eq_of_edge_eq (n := l + 1) p (x := x) (y := y) hx hy he)
      (ends_path l).1 (ends_path l).2 hs hΩ h0).1 (by rw [hx, map_zero])
  refine ⟨l, Ω, hΩ, lt_of_lt_of_le ?_ (le_energy (h l Ω hΩ))⟩
  have := pow_pos (norm_pos_iff.2 hx) 2
  gcongr

end FurtherTheorems.WalkerWang.Rim
