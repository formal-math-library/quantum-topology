/-
A Jordan curve with a free complementary domain among the components of a plane set.
-/
import Canon.Lemmas.Jordan.CirclePartition
import Canon.Lemmas.Topology.ComponentCount

/-!
# A Jordan curve with a free complementary domain

Let `X` be a subset of the plane with finitely many connected components, all of them Jordan
curves except for one connected component `A`.  If `X` is not `A` alone, one of the Jordan curves
has a complementary domain that does not meet `X`.  If the inside of some curve misses `A`, an
innermost one among the curves inside it will do: its inside is free.  Otherwise `A` lies inside
every curve, and the outside of a curve with the largest inside is free.

## Main statements

* `Jordan.IsJordanCurve.cell_subset_outside`: a Jordan curve lying outside a set that lies
  outside the curve has its closed cell outside that set.
* `PlaneCurve.exists_free_domain`: the selection of the curve.
-/

open Set

namespace Jordan

/-- If the Jordan curve `K` lies outside the set `S`, and `S` lies outside `K`, then the closed
cell of `K` lies outside `S`. -/
theorem IsJordanCurve.cell_subset_outside {K S : Set ℂ} (hK : IsJordanCurve K)
    (hKS : K ⊆ outside S) (hSK : S ⊆ outside K) : cell K ⊆ outside S := by
  obtain ⟨x, hx⟩ := hK.nonempty
  have hpre : IsPreconnected (cell K) := by
    rw [hK.cell_eq_closure]
    exact hK.isConnected_inside.isPreconnected.closure
  exact subset_outside_of_isPreconnected hpre ((disjoint_cell_outside K).mono_right hSK)
    (subset_cell K hx) (hKS hx)

end Jordan

namespace PlaneCurve

open Jordan

/-- Let the set `X` in the plane have finitely many connected components: a connected component
`A`, and others, at least one, that are all Jordan curves.  Then one of the Jordan curves has a
complementary domain, its inside or its outside, that does not meet `X`. -/
theorem exists_free_domain {X A : Set ℂ} [Finite (ConnectedComponents ↥X)] (hA : A ⊆ X)
    (hAc : IsConnected A) (hAcomp : ∀ x ∈ A, connectedComponentIn X x = A) (hne : A ≠ X)
    (hJ : ∀ x ∈ X \ A, ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
      range γ = connectedComponentIn X x) :
    ∃ x ∈ X \ A, Jordan.inside (connectedComponentIn X x) ∩ X = ∅ ∨
      Jordan.outside (connectedComponentIn X x) ∩ X = ∅ := by
  set K : ℂ → Set ℂ := fun x => connectedComponentIn X x with hK
  have hJc : ∀ x ∈ X \ A, IsJordanCurve (K x) := fun x hx => hJ x hx
  have hmem : ∀ x ∈ X, x ∈ K x := fun x hx => mem_connectedComponentIn hx
  -- a component other than `A` does not meet `A`
  have hKA : ∀ x ∈ X \ A, Disjoint A (K x) := by
    intro x hx
    rw [Set.disjoint_left]
    intro a haA haK
    have h1 : K x = K a := connectedComponentIn_eq haK
    have h2 : K a = A := hAcomp a haA
    exact hx.2 (h2 ▸ h1 ▸ hmem x hx.1)
  -- two components are equal or disjoint
  have hdisj : ∀ x y, y ∈ X → y ∉ K x → Disjoint (K y) (K x) := by
    intro x y hy hyx
    rw [Set.disjoint_left]
    intro w hwy hwx
    have h1 : K y = K w := connectedComponentIn_eq hwy
    have h2 : K x = K w := connectedComponentIn_eq hwx
    exact hyx (h2 ▸ h1 ▸ hmem y hy)
  -- the insides of the components form a finite family
  have hfin : ∀ s : Set ℂ, ((fun x => inside (K x)) '' s).Finite := fun s =>
    ((finite_range_connectedComponentIn X).image inside).subset (by
      rintro _ ⟨x, -, rfl⟩
      exact ⟨K x, ⟨x, rfl⟩, rfl⟩)
  obtain ⟨x₀, hx₀X, hx₀A⟩ : ∃ x ∈ X, x ∉ A := by
    by_contra hcon
    push Not at hcon
    exact hne (Subset.antisymm hA hcon)
  by_cases hex : ∃ z ∈ X \ A, Disjoint A (inside (K z))
  · -- an innermost curve among those inside a curve whose inside misses `A`
    obtain ⟨z, hz, hzA⟩ := hex
    obtain ⟨y, ⟨hyP, hyz⟩, hmin⟩ := Set.Finite.exists_minimalFor' (fun x => inside (K x))
      {y | y ∈ X \ A ∧ inside (K y) ⊆ inside (K z)} (hfin _) ⟨z, hz, Subset.rfl⟩
    refine ⟨y, hyP, Or.inl ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro w ⟨hwI, hwX⟩
    have hwP : w ∈ X \ A := ⟨hwX, fun h => hzA.le_bot ⟨h, hyz hwI⟩⟩
    have hwy : w ∉ K y := fun h => (disjoint_inside (K y)).le_bot ⟨hwI, h⟩
    have hcell : cell (K w) ⊆ inside (K y) :=
      (hJc y hyP).cell_subset_inside_of_mem (hJc w hwP) (hdisj y w hwX hwy) (hmem w hwX)
        (Or.inl hwI)
    have hle : inside (K w) ⊆ inside (K y) := (inside_subset_cell _).trans hcell
    have hge : inside (K y) ⊆ inside (K w) := hmin ⟨hwP, hle.trans hyz⟩ hle
    exact (disjoint_inside (K w)).le_bot ⟨hge (hcell (subset_cell _ (hmem w hwX))), hmem w hwX⟩
  · -- `A` lies inside every curve: a curve with the largest inside has a free outside
    push Not at hex
    have hAin : ∀ z ∈ X \ A, A ⊆ inside (K z) := by
      intro z hz
      obtain ⟨a, haA, haI⟩ := Set.not_disjoint_iff.1 (hex z hz)
      exact subset_inside_of_isPreconnected hAc.isPreconnected (hKA z hz) haA haI
    obtain ⟨y, hyP, hmax⟩ := Set.Finite.exists_maximalFor' (fun x => inside (K x)) (X \ A)
      (hfin _) ⟨x₀, hx₀X, hx₀A⟩
    refine ⟨y, hyP, Or.inr ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hzO, hzX⟩
    have hzP : z ∈ X \ A :=
      ⟨hzX, fun h => (disjoint_inside_outside (K y)).le_bot ⟨hAin y hyP h, hzO⟩⟩
    have hzy : z ∉ K y := fun h => (disjoint_outside (K y)).le_bot ⟨hzO, h⟩
    have hd : Disjoint (K z) (K y) := hdisj y z hzX hzy
    have hzout : K z ⊆ outside (K y) :=
      subset_outside_of_isPreconnected (hJc z hzP).isPreconnected hd (hmem z hzX) hzO
    have hyy : y ∈ K y := hmem y hyP.1
    rcases subset_inside_or_subset_outside (hJc y hyP).isPreconnected hd.symm with h | h
    · -- the curve of `y` inside the curve of `z`: against the choice of `y`
      have hcell : cell (K y) ⊆ inside (K z) :=
        (hJc z hzP).cell_subset_inside_of_mem (hJc y hyP) hd.symm hyy (Or.inl (h hyy))
      have hge : inside (K z) ⊆ inside (K y) := hmax hzP ((inside_subset_cell _).trans hcell)
      exact (disjoint_inside (K y)).le_bot ⟨hge (h hyy), hyy⟩
    · -- the two curves outside each other: `A` is inside both
      have hcell : cell (K y) ⊆ outside (K z) := (hJc y hyP).cell_subset_outside h hzout
      obtain ⟨a, haA, haI⟩ := Set.not_disjoint_iff.1 (hex z hzP)
      exact (disjoint_inside_outside (K z)).le_bot
        ⟨haI, hcell (inside_subset_cell _ (hAin y hyP haA))⟩

end PlaneCurve
