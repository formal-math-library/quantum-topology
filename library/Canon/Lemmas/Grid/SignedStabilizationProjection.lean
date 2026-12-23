/-
The projection from the grid complex of a stabilized diagram and the signed counts of rectangles.
-/
import Canon.Lemmas.Grid.SignedStabilizationInsert
import Canon.Lemmas.Grid.StabilizationProjection

/-!
# Stabilization: the projection and the signed differentials

Let `G'` arise from `G` by a stabilization next to an `X` (`Grid.Diagram.StabX`), with new column
`p`; let `c` be the column of the `X` and `q` the column of the `O` of the split row `j`.  The
generators of `G'` whose state contains the lattice point `(c.succ, j.succ)` span
`Grid.pointSubmodule`; the projection `Grid.Diagram.stabProj` maps them onto the generators of
`G`, and `Grid.Diagram.stabEmbed` is a section.  The signs `S` of `G` are the restriction of the
signs `S'` of `G'` along the insertion of that point (`Grid.IsSignRestriction`).

A generator through the point is a power of the variable of `p` times the image of a generator of
`G` under the section; the counting operators commute with the variables, the projection turns
the variable of `p` into that of `q`, and on the image of the section the claim below is the
comparison of the rectangles of `G` and of `G'` (`Grid.Diagram.filter_signedCountOp_stabEmbed`),
because the projection kills the generators off the point.

## Main results

* `Grid.Diagram.StabX.stabProj_signedCountOp`: on the span of the generators through the centre
  of the block, the projection intertwines the signed count of the empty rectangles of `G'`
  without `X` and without the `O` of the new column with the differential of `G`.
-/

namespace Grid

namespace Diagram

open MonomialGenerators

variable {n : ℕ} {k : Type*} [CommRing k] {G : Diagram n} {G' : Diagram (n + 1)}
  {j : Fin n} {p rO rX : Fin (n + 1)} {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB (n + 1) → ℤˣ}

/-- On the image of the section, the projection turns the signed operator of the stabilized
diagram counting the empty rectangles without `X` and without the `O` of the new column into the
differential of the original diagram, when the signs of the original diagram are the restriction
of the signs of the stabilized one. -/
theorem StabX.stabProj_signedCountOp_stabEmbed (h : G.StabX G' j p rO rX)
    (hS : IsSignRestriction (G.X.symm j).succ j.succ S S')
    (u : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    stabProj k p (G.X.symm j) j (G.O.symm j)
        (G'.signedCountOp k S' {p} 0 (stabEmbed k p (G.X.symm j) j u)) =
      G.signedCountOp k S ∅ 0 u := by
  have hf := filter_signedCountOp_stabEmbed (k := k) h.rows (Equiv.apply_symm_apply G.X j)
    h.val_add_one_eq_or h.O_succAbove h.X_succAbove h.O_new h.X_new hS ∅ {p}
    (fun i => by
      rw [Finset.mem_singleton]
      exact iff_of_false (Fin.succAbove_ne p i) (Finset.notMem_empty i)) u
  have hN : Finsupp.filter (fun g : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ) =>
        ¬ g.1 (G.X.symm j).succ = j.succ)
        (G'.signedCountOp k S' {p} 0 (stabEmbed k p (G.X.symm j) j u)) ∈
      pointComplement k (G.X.symm j).succ j.succ := by
    rw [pointComplement, Finsupp.mem_supported]
    intro g hg
    rw [Finsupp.support_filter] at hg
    exact (Finset.mem_filter.1 hg).2
  rw [← Finsupp.filter_add_filter_not
      (G'.signedCountOp k S' {p} 0 (stabEmbed k p (G.X.symm j) j u))
      (fun g : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ) => g.1 (G.X.symm j).succ = j.succ),
    map_add, stabProj_eq_zero_of_mem_pointComplement _ _ _ _ _ hN, add_zero, hf,
    stabProj_stabEmbed]

/-- **The projection is a chain map on the states through the point, with signs.**  On the span
of the generators of the stabilized diagram whose state contains the new lattice point, the
projection intertwines the signed operator counting the empty rectangles without `X` and without
the `O` of the new column with the differential of the original diagram, when the signs of the
original diagram are the restriction of the signs of the stabilized one. -/
theorem StabX.stabProj_signedCountOp (h : G.StabX G' j p rO rX)
    (hS : IsSignRestriction (G.X.symm j).succ j.succ S S')
    (z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k)
    (hz : z ∈ pointSubmodule k (G.X.symm j).succ j.succ) :
    stabProj k p (G.X.symm j) j (G.O.symm j) (G'.signedCountOp k S' {p} 0 z) =
      G.signedCountOp k S ∅ 0 (stabProj k p (G.X.symm j) j (G.O.symm j) z) := by
  -- on a generator, by induction on the exponent of the variable of the new column
  have key : ∀ (a : ℕ) (x' : Equiv.Perm (Fin (n + 1))) (m : Fin (n + 1) → ℕ) (t : k),
      x' (G.X.symm j).succ = j.succ → m p = a →
      stabProj k p (G.X.symm j) j (G.O.symm j)
          (G'.signedCountOp k S' {p} 0 (Finsupp.single (x', m) t)) =
        G.signedCountOp k S ∅ 0
          (stabProj k p (G.X.symm j) j (G.O.symm j) (Finsupp.single (x', m) t)) := by
    intro a
    induction a with
    | zero =>
      intro x' m t hx' hm
      have h1 : Finsupp.single (x', m) t = stabEmbed k p (G.X.symm j) j (Finsupp.single
          (removePoint (G.X.symm j).succ j.succ x', fun i => m (p.succAbove i)) t) := by
        rw [stabEmbed_single, insertPoint_removePoint _ _ _ hx']
        congr 2
        funext i
        rcases eq_or_ne i p with rfl | hi
        · rw [Fin.insertNth_apply_same, hm]
        · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
          rw [Fin.insertNth_apply_succAbove]
      rw [h1, h.stabProj_signedCountOp_stabEmbed hS, stabProj_stabEmbed]
    | succ a ih =>
      intro x' m t hx' hm
      have h1 : Finsupp.single (x', m) t = mulVar k (Equiv.Perm (Fin (n + 1))) p
          (Finsupp.single (x', Function.update m p a) t) := by
        rw [mulVar_single]
        congr 2
        funext i
        change m i = Function.update m p a i + (Pi.single p 1 : Fin (n + 1) → ℕ) i
        rcases eq_or_ne i p with rfl | hi
        · rw [Function.update_self, Pi.single_eq_same, hm]
        · rw [Function.update_of_ne hi, Pi.single_eq_of_ne hi, add_zero]
      have h2 := ih x' (Function.update m p a) t hx' (Function.update_self p a m)
      have h3 := LinearMap.congr_fun (G'.mulVar_comp_signedCountOp (k := k) S' {p} 0 p)
        (Finsupp.single (x', Function.update m p a) t)
      have h4 := LinearMap.congr_fun (G.mulVar_comp_signedCountOp (k := k) S ∅ 0 (G.O.symm j))
        (stabProj k p (G.X.symm j) j (G.O.symm j)
          (Finsupp.single (x', Function.update m p a) t))
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at h3 h4
      rw [h1, ← h3, stabProj_mulVar_new, stabProj_mulVar_new, h2, h4]
  rw [pointSubmodule, Finsupp.mem_supported] at hz
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun g hg => key (g.2 p) g.1 g.2 (z g) (hz hg) rfl

end Diagram

end Grid
