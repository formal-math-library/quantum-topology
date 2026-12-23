import Canon.Lemmas.Checks.Scattering.Equivalence

/-!
# The crossings of an admissible path

An admissible path of a scattering diagram meets, to each order, the walls at finitely many times.
So its crossings can be listed in the order of time, and the coefficients of the path-ordered
product do not depend on the list.

## Main statements

* `Cluster.ScatteringDiagram.IsAdmissiblePath.exists_isCrossingList`: the crossings can be listed.
* `Cluster.ScatteringDiagram.IsAdmissiblePath.coeff_pathOrderedProduct_eq`: two lists give the same
  product.
-/

open Set Filter Topology

namespace Cluster.ScatteringDiagram

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]
variable {𝔇 : ScatteringDiagram B k} {γ : ℝ → ι → ℝ}

/-- An admissible path lies on a wall at finitely many times. -/
theorem IsAdmissiblePath.finite_times (hγ : 𝔇.IsAdmissiblePath γ) {W : Wall B k}
    (hW : W ∈ 𝔇.walls) : (Icc (0 : ℝ) 1 ∩ γ ⁻¹' W.support).Finite := by
  have hdiff : Differentiable ℝ γ := hγ.1.differentiable (by simp)
  refine (isCompact_Icc.inter_right (W.isClosed_support'.preimage hdiff.continuous)).finite ?_
  rw [isDiscrete_iff_nhdsNE]
  rintro t ⟨ht, hts⟩
  have hev : ∀ᶠ u in 𝓝[≠] t, intPairing (wallNormal W.normal) (γ u) ≠ 0 :=
    (hasDerivAt_intPairing_comp _ (hdiff t)).eventually_ne (hγ.2.2.2.2.2 t ht W hW hts)
  rw [inf_principal_eq_bot]
  filter_upwards [hev] with u hu hu'
  exact hu (W.intPairing_eq_zero hu'.2)

/-- The crossings of an admissible path with the walls that are non-trivial to the order `N` can be
listed in the order of time. -/
theorem IsAdmissiblePath.exists_isCrossingList (hγ : 𝔇.IsAdmissiblePath γ) (N : ℕ) :
    ∃ l, 𝔇.IsCrossingList γ N l := by
  classical
  have hfin : {x : ℝ × Wall B k | 0 < x.1 ∧ x.1 < 1 ∧ x.2 ∈ 𝔇.walls ∧ x.2.NontrivialAt N ∧
      x.1 ∈ γ ⁻¹' x.2.support}.Finite := by
    refine ((𝔇.finite_nontrivialAt N).biUnion fun W hW =>
      (hγ.finite_times hW.1).image fun t => (t, W)).subset ?_
    rintro ⟨t, W⟩ ⟨h0, h1, hW, hN, hs⟩
    exact mem_biUnion (show W ∈ {W | W ∈ 𝔇.walls ∧ W.NontrivialAt N} from ⟨hW, hN⟩)
      ⟨t, ⟨⟨h0.le, h1.le⟩, hs⟩, rfl⟩
  refine ⟨hfin.toFinset.toList.mergeSort fun x y => decide (x.1 ≤ y.1), ?_, ?_, fun x => ?_⟩
  · exact (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)
  · have h := List.pairwise_mergeSort (le := fun x y : ℝ × Wall B k => decide (x.1 ≤ y.1))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact hab.trans hbc)
      (fun a b => by simpa using le_total a.1 b.1) hfin.toFinset.toList
    exact h.imp fun hab => by simpa using hab
  · rw [List.mem_mergeSort, Finset.mem_toList, Finite.mem_toFinset]
    rfl

/-- When no two walls are crossed at the same time, there is only one list of the crossings. -/
theorem IsCrossingList.eq_of_pairwise_lt {N : ℕ} {l l' : List (ℝ × Wall B k)}
    (hl : 𝔇.IsCrossingList γ N l) (h : l.Pairwise fun x y => x.1 < y.1)
    (hl' : 𝔇.IsCrossingList γ N l') : l' = l := by
  have hperm : l'.Perm l :=
    (List.perm_ext_iff_of_nodup hl'.1 hl.1).2 fun x => (hl'.2.2 x).trans (hl.2.2 x).symm
  have hsymm : Std.Symm fun x y : ℝ × Wall B k => x.1 = y.1 → x = y :=
    ⟨fun _ _ h e => (h e.symm).symm⟩
  have hinj : ∀ x ∈ l, ∀ y ∈ l, x.1 = y.1 → x = y := fun x hx y hy =>
    List.Pairwise.forall_of_forall (R := fun x y : ℝ × Wall B k => x.1 = y.1 → x = y)
      (fun _ _ _ => rfl) (h.imp fun h e => absurd e h.ne) hx hy
  exact hperm.eq_of_pairwise (fun x y hx hy hxy hyx =>
    hinj x (hperm.mem_iff.1 hx) y hy (le_antisymm hxy hyx)) hl'.2.1 hl.2.1

/-- The coefficients of the path-ordered product of an admissible path do not depend on the order
in which the walls that are crossed at the same time are listed. -/
theorem IsAdmissiblePath.coeff_pathOrderedProduct_eq [DecidableEq ι] (hγ : 𝔇.IsAdmissiblePath γ)
    (q : kˣ) {ν : ex →₀ ℕ} {l l' : List (ℝ × Wall B k)} (hl : 𝔇.IsCrossingList γ ν.degree l)
    (hl' : 𝔇.IsCrossingList γ ν.degree l') (m : ι → ℤ) :
    MvPowerSeries.coeff ν (pathOrderedProduct q γ l m) =
      MvPowerSeries.coeff ν (pathOrderedProduct q γ l' m) := by
  rcases 𝔇.walls.eq_empty_or_nonempty with h | ⟨W, hW⟩
  · have hnil : ∀ L, 𝔇.IsCrossingList γ ν.degree L → L = [] := fun L hL =>
      List.eq_nil_iff_forall_not_mem.2 fun x hx => by simpa [h] using ((hL.2.2 x).1 hx).2.2.1
    rw [hnil l hl, hnil l' hl']
  · exact Checks.Scattering.agreeTo_pathOrderedProduct W.skew q (fun _ _ _ _ => rfl) hγ hγ hl hl'
      m ν le_rfl

end Cluster.ScatteringDiagram
