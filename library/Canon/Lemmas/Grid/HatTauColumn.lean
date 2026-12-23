/-
The grid τ-invariant through the complex `Ĉ(G)` does not depend on the column, for a knot.
-/
import Canon.Lemmas.Grid.CountOpHomotopy
import Canon.Lemmas.Grid.HatTau
import Canon.Lemmas.Grid.MonomialModel

/-!
# The grid τ-invariant through the complex `Ĉ(G)`: the choice of the column

Let `G` be a grid diagram of a knot, `C⁻(G)` its grid complex over the field with two elements,
with the differential `∂` that counts all empty rectangles.  For two columns `i` and `j` the
operator `H` counting the empty rectangles through the `X`s met on the way from `j` to `i` along
the knot is a homotopy between the variables `U_i` and `U_j`, and it lowers the level of the
Alexander filtration by one.  So a chain `c` of the level `k` with `∂c = U_i f` that is not a
boundary modulo `U_i` gives the chain `c + H f` of the same level, whose differential is
`U_j f` and which is not a boundary modulo `U_j`.

* `Grid.Diagram.markedDifferential_mem_alexanderFiltration`: the operator counting the empty
  rectangles that contain the `X` of a column lowers the Alexander filtration by one, in the
  direction of the component of that column;
* `Grid.Diagram.hasHatCycle_iff_of_forall_comp_eq`: for a diagram of a knot the levels with a
  chain that is a cycle and not a boundary modulo `U_i` do not depend on the column `i`.

Like `Canon/Lemmas/Grid/HatTau.lean` this file does not import the definition of the grid
`τ`-invariant, so that its results can be used to test it.
-/

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The operator counting the empty rectangles that contain the `X` of the column `c` lowers
the level of the Alexander filtration by one, in the direction of the component of that
column. -/
theorem markedDifferential_mem_alexanderFiltration (G : Diagram n) (k : Type*) [CommRing k]
    (c : Fin n) {s : G.Component → ℚ} {z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k}
    (hz : z ∈ G.alexanderFiltration k s) :
    G.markedDifferential k c z ∈ G.alexanderFiltration k (s - Pi.single (G.comp c) 1) := by
  unfold alexanderFiltration at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, m, hm, rfl⟩ := hz
    rw [markedDifferential_single]
    refine Submodule.sum_mem _ fun r hr => ?_
    have hx : r.src = x := (Finset.mem_filter.1 hr).2
    by_cases hi : r.rect.chain (c, G.X c) = 0
    · rw [hi, zero_smul]
      exact zero_mem _
    · rw [chainMonomial_chain, MvPolynomial.monomial_mul, mul_one]
      exact zsmul_mem (G.single_tgt_mem_alexanderFiltration_sub k r m
        (fun comp => by rw [hx]; exact hm comp) c hi) _
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a z _ hz => rw [map_smul]; exact Submodule.smul_mem _ _ hz

/-- For a grid diagram of a knot, a level of the Alexander filtration with a chain that is a
cycle and not a boundary modulo the variable of one column has such a chain for the variable of
every other column: the homotopy between the two variables carries the one chain to the
other. -/
theorem HasHatCycle.of_forall_comp_eq {G : Diagram n} (hG : ∀ j j', G.comp j = G.comp j')
    {i : Fin n} (j : Fin n) {k : ℤ} (h : G.HasHatCycle i k) : G.HasHatCycle j k := by
  obtain ⟨c, hc, ⟨f, hf⟩, hce⟩ := h
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hM : ∀ z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2), z + z = 0 := by
    intro z
    have h2' : (2 : MvPolynomial (Fin n) (ZMod 2)) = 0 := by
      rw [← map_ofNat (MvPolynomial.C (σ := Fin n) (R := ZMod 2)) 2, h2, map_zero]
    rw [← two_smul (MvPolynomial (Fin n) (ZMod 2)) z, h2', zero_smul]
  have hdd : ∀ z, G.differential (ZMod 2) (fun _ => 1)
      (G.differential (ZMod 2) (fun _ => 1) z) = 0 :=
    fun z => LinearMap.congr_fun
      (G.differential_comp_differential_of_two_eq_zero (ZMod 2) h2 fun _ => 1) z
  obtain ⟨t, ht⟩ := (G.comp_eq_comp_iff.1 (hG j i)).exists_nat_pow_eq
  have hHd : ∀ z, G.differential (ZMod 2) (fun _ => 1)
        ((∑ s ∈ Finset.range t, G.markedDifferential (ZMod 2) ((G.next ^ (s + 1)) j)) z) +
      (∑ s ∈ Finset.range t, G.markedDifferential (ZMod 2) ((G.next ^ (s + 1)) j))
        (G.differential (ZMod 2) (fun _ => 1) z) =
      ((MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2)) + MvPolynomial.X i) • z := by
    intro z
    have h3 := LinearMap.congr_fun
      (G.differential_comp_sum_markedDifferential_add (ZMod 2) h2 j t) z
    rw [ht] at h3
    exact h3
  have hHF : ∀ (q : ℚ) (z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)),
      z ∈ G.alexanderFiltration (ZMod 2) (fun _ => q + 1) →
      (∑ s ∈ Finset.range t, G.markedDifferential (ZMod 2) ((G.next ^ (s + 1)) j)) z ∈
        G.alexanderFiltration (ZMod 2) (fun _ => q) := by
    intro q z hz
    rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun s _ => ?_
    refine G.alexanderFiltration_mono (ZMod 2) (fun comp => ?_)
      (G.markedDifferential_mem_alexanderFiltration (ZMod 2) _ hz)
    obtain ⟨l, rfl⟩ := G.comp_surjective comp
    rw [Pi.sub_apply, hG l ((G.next ^ (s + 1)) j), Pi.single_eq_same]
    linarith
  generalize (∑ s ∈ Finset.range t, G.markedDifferential (ZMod 2) ((G.next ^ (s + 1)) j)) = H
    at hHd hHF
  have hfF : f ∈ G.alexanderFiltration (ZMod 2) (fun _ => (k : ℚ) + 1) := by
    have h1 : (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • f ∈
        G.alexanderFiltration (ZMod 2) (fun _ => (k : ℚ)) := by
      rw [← hf]
      exact G.differential_mem_alexanderFiltration (ZMod 2) _ hc
    refine G.alexanderFiltration_mono (ZMod 2) (fun comp => ?_)
      (G.mem_alexanderFiltration_of_X_smul_mem (ZMod 2) i h1)
    have h3 : (Pi.single (G.comp i) (1 : ℚ) : G.Component → ℚ) comp ≤ 1 := by
      rw [Pi.single_apply]
      split_ifs <;> norm_num
    rw [Pi.add_apply]
    linarith
  have hdf : G.differential (ZMod 2) (fun _ => 1) f = 0 := by
    apply eq_zero_of_X_smul_eq_zero (ZMod 2) i
    rw [← map_smul, ← hf, hdd]
  have hdH : G.differential (ZMod 2) (fun _ => 1) (H f) =
      ((MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2)) + MvPolynomial.X i) • f := by
    have h3 := hHd f
    rwa [hdf, map_zero, add_zero] at h3
  have hdc' : G.differential (ZMod 2) (fun _ => 1) (c + H f) =
      (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2)) • f := by
    rw [map_add, hf, hdH, add_smul, add_comm (MvPolynomial.X j • f), ← add_assoc, hM, zero_add]
  refine ⟨c + H f, add_mem hc (hHF k f hfF), ⟨f, hdc'⟩, fun e g heg => ?_⟩
  have h4 : (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2)) •
      (f - G.differential (ZMod 2) (fun _ => 1) g) = 0 := by
    have h5 := congrArg (G.differential (ZMod 2) fun _ => 1) heg
    rw [map_sub, hdc', hdd, sub_zero, map_smul] at h5
    rw [smul_sub, h5, sub_self]
  have hfg : f = G.differential (ZMod 2) (fun _ => 1) g :=
    sub_eq_zero.1 (eq_zero_of_X_smul_eq_zero (ZMod 2) j h4)
  have h6 := hHd g
  rw [← hfg] at h6
  refine hce (e + H g) (-g) ?_
  rw [map_add, smul_neg]
  have h7 : H f = ((MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2)) + MvPolynomial.X i) • g -
      G.differential (ZMod 2) (fun _ => 1) (H g) := eq_sub_of_add_eq' h6
  have h8 : c = (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2)) • g - H f +
      G.differential (ZMod 2) (fun _ => 1) e := by
    rw [← heg]
    abel
  rw [h8, h7, add_smul]
  abel

/-- **The choice of the column, for a knot.**  For a grid diagram of a knot the levels of the
Alexander filtration with a chain that is a cycle and not a boundary modulo the variable `U_i`
are the same for every column `i`. -/
theorem hasHatCycle_iff_of_forall_comp_eq (G : Diagram n) (hG : ∀ j j', G.comp j = G.comp j')
    (i j : Fin n) (k : ℤ) : G.HasHatCycle i k ↔ G.HasHatCycle j k :=
  ⟨fun h => h.of_forall_comp_eq hG j, fun h => h.of_forall_comp_eq hG i⟩

end Diagram

end Grid
