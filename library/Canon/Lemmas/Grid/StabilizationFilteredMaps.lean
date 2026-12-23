/-
The filtered stabilization maps of a stabilization next to an `X`, as resolvents of counts of
empty rectangles, and their compatibility with the counts of all empty rectangles.
-/
import Canon.Lemmas.Grid.SignedStabilizationInstances
import Canon.Lemmas.Grid.StabilizationKindsAlgebra
import Canon.Lemmas.Grid.StabilizationReturn

/-!
# The filtered stabilization maps

Let `G'` arise from `G` by a stabilization next to an `X` (`Grid.Diagram.StabX`), with new column
`p` and the block of four cells around the new lattice point `(c.succ, j.succ)`, where
`c = G.X.symm j`.  With the counts `Grid.Diagram.stabOp` of the empty rectangles of `G'` by the
cells of the block that they contain, `P` for the cell of the `X` of `p` alone, `Bo` for the row
of the `O` of `p`, `Le` for the column `p` and `Ri` for the other column of the block:

* `Grid.Diagram.filteredStabProj` is the map `stabProj ∘ P ∘ ∑ (Ri ∘ Le) ^ i` from the generators
  of `G'` to those of `G`;
* `Grid.Diagram.filteredStabEmbed` is the map `(1 - Bo ∘ ∑ (Le ∘ Ri) ^ i ∘ P) ∘ stabEmbed` from
  the generators of `G` to those of `G'`.

For a block of the first pattern the first map anticommutes with the counts of all empty
rectangles of the two diagrams (`Grid.Diagram.StabX.filteredStabProj_rectOp`), and for a block
of the second pattern the second map commutes with them
(`Grid.Diagram.BlockTwo.rectOp_filteredStabEmbed`), when the sums contain all the non-zero powers
and the count of all empty rectangles of `G` is the count, on the image of `stabEmbed`, of the
empty rectangles of `G'` off the block minus the composite of the three counts of the
rectangles through the new lattice point.  Both maps carry the variables of the columns of `G`
to the variables of their images in `G'`.
-/

open Finset MonomialGenerators

namespace Grid

namespace Diagram

variable {n : ℕ} (G' : Diagram (n + 1)) (k : Type*) [CommRing k]

/-- The filtered destabilization map, from the generators of a stabilized diagram to those of
the original diagram: the composite of the first `m` terms of the geometric series of the count
of the pairs of rectangles of the column `p` and of the other column of the block, of the count
of the rectangles that contain only the cell of the `X` of `p`, and of the projection. -/
noncomputable def filteredStabProj (S' : EmptyRectB (n + 1) → ℤˣ) (p : Fin (n + 1))
    (c j q : Fin n) (m : ℕ) :
    ((Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  stabProj k p c j q ∘ₗ (G'.stabOp k S' p (p.succAbove c) (0, 1, 0, 0) *
    ∑ i ∈ range m, (G'.stabOp k S' p (p.succAbove c) (0, 0, 1, 1) *
      G'.stabOp k S' p (p.succAbove c) (1, 1, 0, 0)) ^ i :
    Module.End k ((Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k))

/-- The filtered stabilization map, from the generators of a diagram to those of a stabilized
diagram: the inclusion, corrected by the composite of the count of the rectangles that contain
only the cell of the `X` of `p`, of the first `m` terms of the geometric series of the count of
the pairs of rectangles of the other column of the block and of the column `p`, and of the
count of the rectangles of the row of the `O` of `p`. -/
noncomputable def filteredStabEmbed (S' : EmptyRectB (n + 1) → ℤˣ) (p : Fin (n + 1))
    (c j : Fin n) (m : ℕ) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k) :=
  (1 - G'.stabOp k S' p (p.succAbove c) (1, 0, 1, 0) *
    (∑ i ∈ range m, (G'.stabOp k S' p (p.succAbove c) (1, 1, 0, 0) *
      G'.stabOp k S' p (p.succAbove c) (0, 0, 1, 1)) ^ i) *
    G'.stabOp k S' p (p.succAbove c) (0, 1, 0, 0) :
    Module.End k ((Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k)) ∘ₗ stabEmbed k p c j

variable {G' k} {G : Diagram n} {j : Fin n} {p rO rX : Fin (n + 1)} {S : EmptyRectB n → ℤˣ}
  {S' : EmptyRectB (n + 1) → ℤˣ}

/-- The operators `stabOp` commute with multiplication by the variables, on a chain. -/
theorem stabOp_mulVar_apply (S' : EmptyRectB (n + 1) → ℤˣ) (p q : Fin (n + 1))
    (a : ℤ × ℤ × ℤ × ℤ) (l : Fin (n + 1))
    (u : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k) :
    G'.stabOp k S' p q a (mulVar k (Equiv.Perm (Fin (n + 1))) l u) =
      mulVar k (Equiv.Perm (Fin (n + 1))) l (G'.stabOp k S' p q a u) :=
  (LinearMap.congr_fun (G'.mulVar_comp_stabOp S' p q a l) u).symm

/-- The geometric sum of an operator that commutes with a variable commutes with it. -/
theorem geom_sum_mulVar_apply
    {K : Module.End k ((Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k)} {l : Fin (n + 1)}
    (hK : ∀ u, K (mulVar k (Equiv.Perm (Fin (n + 1))) l u) =
      mulVar k (Equiv.Perm (Fin (n + 1))) l (K u)) (m : ℕ)
    (u : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k) :
    (∑ i ∈ range m, K ^ i) (mulVar k (Equiv.Perm (Fin (n + 1))) l u) =
      mulVar k (Equiv.Perm (Fin (n + 1))) l ((∑ i ∈ range m, K ^ i) u) := by
  have h : Commute (mulVar k (Equiv.Perm (Fin (n + 1))) l) (∑ i ∈ range m, K ^ i) :=
    Commute.sum_right _ _ _ fun i _ => Commute.pow_right (LinearMap.ext fun u => (hK u).symm) i
  exact (LinearMap.congr_fun h u).symm

/-- The filtered destabilization map carries the variable of the image of a column of `G` to the
variable of that column. -/
theorem filteredStabProj_mulVar (p : Fin (n + 1)) (c j q i : Fin n) (m : ℕ)
    (z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k) :
    G'.filteredStabProj k S' p c j q m (mulVar k (Equiv.Perm (Fin (n + 1))) (p.succAbove i) z) =
      mulVar k (Equiv.Perm (Fin n)) i (G'.filteredStabProj k S' p c j q m z) := by
  have h1 := geom_sum_mulVar_apply
    (K := G'.stabOp k S' p (p.succAbove c) (0, 0, 1, 1) *
      G'.stabOp k S' p (p.succAbove c) (1, 1, 0, 0)) (l := p.succAbove i)
    (fun u => by
      rw [Module.End.mul_apply, Module.End.mul_apply, stabOp_mulVar_apply, stabOp_mulVar_apply])
    m z
  rw [filteredStabProj, LinearMap.comp_apply, LinearMap.comp_apply, Module.End.mul_apply,
    Module.End.mul_apply, h1, stabOp_mulVar_apply, stabProj_mulVar_succAbove]

/-- The filtered stabilization map carries the variable of a column of `G` to the variable of
its image. -/
theorem filteredStabEmbed_mulVar (p : Fin (n + 1)) (c j i : Fin n) (m : ℕ)
    (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    G'.filteredStabEmbed k S' p c j m (mulVar k (Equiv.Perm (Fin n)) i z) =
      mulVar k (Equiv.Perm (Fin (n + 1))) (p.succAbove i)
        (G'.filteredStabEmbed k S' p c j m z) := by
  have h1 := geom_sum_mulVar_apply
    (K := G'.stabOp k S' p (p.succAbove c) (1, 1, 0, 0) *
      G'.stabOp k S' p (p.succAbove c) (0, 0, 1, 1)) (l := p.succAbove i)
    (fun u => by
      rw [Module.End.mul_apply, Module.End.mul_apply, stabOp_mulVar_apply, stabOp_mulVar_apply])
    m
  rw [filteredStabEmbed, LinearMap.comp_apply, LinearMap.comp_apply, stabEmbed_mulVar,
    LinearMap.sub_apply, LinearMap.sub_apply, map_sub, Module.End.one_apply,
    Module.End.one_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
    Module.End.mul_apply, stabOp_mulVar_apply, h1, stabOp_mulVar_apply]

/-- The `O` in the row of the `X` of the new column is the old `O` of the split row. -/
theorem StabX.O_symm_X_new (h : G.StabX G' j p rO rX) :
    G'.O.symm (G'.X p) = p.succAbove (G.O.symm j) := by
  rw [Equiv.symm_apply_eq, h.O_succAbove_symm, h.X_new]

/-- **First pattern: the filtered destabilization map anticommutes with the counts of all empty
rectangles**, when its sum contains all the non-zero powers and the count of all empty
rectangles of `G` is, on the image of the inclusion, the count of the empty rectangles of `G'`
off the block minus the composite of the three counts of the rectangles through the new lattice
point. -/
theorem StabX.filteredStabProj_rectOp (h : G.StabX G' j p rO rX)
    (hB : G'.BlockOne p (G.X.symm j) j) (hS' : IsSignFunction k S') {m : ℕ}
    (hK : (G'.stabOp k S' p (p.succAbove (G.X.symm j)) (0, 0, 1, 1) ∘ₗ
      G'.stabOp k S' p (p.succAbove (G.X.symm j)) (1, 1, 0, 0)) ^ m = 0)
    (hX : (G'.stabOp k S' p (p.succAbove (G.X.symm j)) 0 -
        G'.stabOp k S' p (p.succAbove (G.X.symm j)) (0, 1, 0, 0) ∘ₗ
          G'.stabOp k S' p (p.succAbove (G.X.symm j)) (1, 0, 1, 0) ∘ₗ
            G'.stabOp k S' p (p.succAbove (G.X.symm j)) (0, 0, 0, 1)) ∘ₗ
        stabEmbed k p (G.X.symm j) j =
      stabEmbed k p (G.X.symm j) j ∘ₗ G.rectOp k S ∅)
    (z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k) :
    G'.filteredStabProj k S' p (G.X.symm j) j (G.O.symm j) m (G'.rectOp k S' ∅ z) =
      -G.rectOp k S ∅ (G'.filteredStabProj k S' p (G.X.symm j) j (G.O.symm j) m z) := by
  set c := G.X.symm j with hc
  have hb := hB.stabBlockOne hS'
  replace hK : (G'.stabOp k S' p (p.succAbove c) (0, 0, 1, 1) *
      G'.stabOp k S' p (p.succAbove c) (1, 1, 0, 0)) ^ m = 0 := hK
  refine hb.comp_differential (E := stabProj k p c j (G.O.symm j)) (d := G.rectOp k S ∅) hK
    (G'.rectOp_empty_eq_stabOp S' p (p.succAbove c)) (fun w => ?_) (fun w hw => ?_) z
  · rw [h.O_symm_X_new, stabProj_mulVar_new, stabProj_mulVar_succAbove]
  · -- the transfer, from the image of the inclusion to the generators through the point
    have hX2 := mul_geom_sum_mul_eq
      (a := G'.stabOp k S' p (p.succAbove c) (0, 1, 0, 0) *
        G'.stabOp k S' p (p.succAbove c) (1, 0, 1, 0))
      (b := G'.stabOp k S' p (p.succAbove c) (0, 0, 0, 1)) hK fun t => by
        have := G'.stabOp_return_of_blockOne (k := k) (S := S') hB t
        rw [mul_assoc, mul_assoc]
        exact this
    rw [hX2]
    have hwI : w ∈ pointSubmodule k c.succ j.succ := hw ▸ pointProj_mem c.succ j.succ w
    set T : ((Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k) →ₗ[k]
        ((Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k) :=
      G'.stabOp k S' p (p.succAbove c) (0, 0, 0, 0) -
        G'.stabOp k S' p (p.succAbove c) (0, 1, 0, 0) ∘ₗ
          G'.stabOp k S' p (p.succAbove c) (1, 0, 1, 0) ∘ₗ
            G'.stabOp k S' p (p.succAbove c) (0, 0, 0, 1) with hT
    have hTs : ∀ u, T (stabEmbed k p c j u) = stabEmbed k p c j (G.rectOp k S ∅ u) :=
      fun u => LinearMap.congr_fun hX u
    have hTV : ∀ l u, T (mulVar k (Equiv.Perm (Fin (n + 1))) l u) =
        mulVar k (Equiv.Perm (Fin (n + 1))) l (T u) := fun l u => by
      simp only [hT, LinearMap.sub_apply, LinearMap.comp_apply, stabOp_mulVar_apply, map_sub]
    obtain ⟨u, -, hu⟩ := exists_eq_mulVar_sub_of_stabProj_eq_zero p c j (G.O.symm j)
      (w - stabEmbed k p c j (stabProj k p c j (G.O.symm j) w))
      (Submodule.sub_mem _ hwI (stabEmbed_mem_pointSubmodule p c j _))
      (by rw [map_sub, stabProj_stabEmbed, sub_self])
    have hw' : w = stabEmbed k p c j (stabProj k p c j (G.O.symm j) w) +
        (mulVar k (Equiv.Perm (Fin (n + 1))) p u -
          mulVar k (Equiv.Perm (Fin (n + 1))) (p.succAbove (G.O.symm j)) u) := by
      rw [← hu]
      abel
    symm
    calc stabProj k p c j (G.O.symm j) (T w)
        = stabProj k p c j (G.O.symm j)
            (T (stabEmbed k p c j (stabProj k p c j (G.O.symm j) w) +
              (mulVar k (Equiv.Perm (Fin (n + 1))) p u -
                mulVar k (Equiv.Perm (Fin (n + 1))) (p.succAbove (G.O.symm j)) u))) :=
          congrArg (fun v => stabProj k p c j (G.O.symm j) (T v)) hw'
      _ = G.rectOp k S ∅ (stabProj k p c j (G.O.symm j) w) := by
          rw [map_add, map_sub, hTs, hTV, hTV, map_add, map_sub, stabProj_stabEmbed,
            stabProj_mulVar_new, stabProj_mulVar_succAbove, sub_self, add_zero]

/-- **Second pattern: the filtered stabilization map commutes with the counts of all empty
rectangles**, when its sum contains all the non-zero powers and the count of all empty
rectangles of `G` is, on the image of the inclusion, the count of the empty rectangles of `G'`
off the block minus the composite of the three counts of the rectangles through the new lattice
point. -/
theorem BlockTwo.rectOp_filteredStabEmbed (hB : G'.BlockTwo p (G.X.symm j) j)
    (hS' : IsSignFunction k S') {m : ℕ}
    (hK : (G'.stabOp k S' p (p.succAbove (G.X.symm j)) (1, 1, 0, 0) ∘ₗ
      G'.stabOp k S' p (p.succAbove (G.X.symm j)) (0, 0, 1, 1)) ^ m = 0)
    (hX : (G'.stabOp k S' p (p.succAbove (G.X.symm j)) 0 -
        G'.stabOp k S' p (p.succAbove (G.X.symm j)) (0, 0, 0, 1) ∘ₗ
          G'.stabOp k S' p (p.succAbove (G.X.symm j)) (1, 0, 1, 0) ∘ₗ
            G'.stabOp k S' p (p.succAbove (G.X.symm j)) (0, 1, 0, 0)) ∘ₗ
        stabEmbed k p (G.X.symm j) j =
      stabEmbed k p (G.X.symm j) j ∘ₗ G.rectOp k S ∅)
    (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    G'.rectOp k S' ∅ (G'.filteredStabEmbed k S' p (G.X.symm j) j m z) =
      G'.filteredStabEmbed k S' p (G.X.symm j) j m (G.rectOp k S ∅ z) := by
  set c := G.X.symm j with hc
  have hb := hB.stabBlockTwo hS'
  replace hK : (G'.stabOp k S' p (p.succAbove c) (1, 1, 0, 0) *
      G'.stabOp k S' p (p.succAbove c) (0, 0, 1, 1)) ^ m = 0 := hK
  have hX2 := mul_geom_sum_mul_eq
    (a := G'.stabOp k S' p (p.succAbove c) (0, 0, 0, 1) *
      G'.stabOp k S' p (p.succAbove c) (1, 0, 1, 0))
    (b := G'.stabOp k S' p (p.succAbove c) (0, 1, 0, 0)) hK fun t => by
      have := G'.stabOp_return_of_blockTwo (k := k) (S := S') hB t
      rw [mul_assoc, mul_assoc]
      exact this
  have key := hb.differential_comp (s := stabEmbed k p c j) (d := G.rectOp k S ∅) hK
    (G'.rectOp_empty_eq_stabOp S' p (p.succAbove c))
    (fun u => pointProj_of_mem_pointSubmodule _ _ (stabEmbed_mem_pointSubmodule p c j u))
    (fun u => by
      rw [hX2]
      have := LinearMap.congr_fun hX u
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at this
      rw [← this]
      rfl) z
  rw [filteredStabEmbed, LinearMap.comp_apply, LinearMap.comp_apply]
  exact key

end Diagram

end Grid
