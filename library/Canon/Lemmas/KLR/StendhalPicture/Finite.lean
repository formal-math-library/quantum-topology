import Canon.Lemmas.KLR.StendhalPicture.Reading
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Data.List.Sort

/-!
# A drawn Stendhal diagram has finitely many crossings

The strands of a picture change sides where they meet, so they meet at isolated heights, and there
are finitely many of these.
-/

universe u

open scoped Topology

namespace KLR.StendhalPicture

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- Two strands meet finitely often. -/
theorem finite_meet (P : StendhalPicture lam ν) {s t : Strand l ν} (hst : s ≠ t) :
    {y | P.curve s y = P.curve t y}.Finite := by
  by_contra hinf
  obtain ⟨y, -, hy⟩ := (Set.not_finite.1 hinf : Set.Infinite _).exists_accPt_of_subset_isCompact
    isCompact_univ (Set.subset_univ _)
  have hy' : P.curve s y = P.curve t y :=
    (isClosed_eq (P.curve s).continuous (P.curve t).continuous).closure_subset
      hy.clusterPt.mem_closure
  have hne : ∀ᶠ z in 𝓝[≠] y, P.curve s z ≠ P.curve t z := by
    rw [← Set.Iio_union_Ioi, nhdsWithin_union, Filter.eventually_sup]
    rcases (P.crosses hst hy').2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.mono fun z hz => hz.ne, h2.mono fun z hz => hz.ne'⟩
    · exact ⟨h1.mono fun z hz => hz.ne', h2.mono fun z hz => hz.ne⟩
  obtain ⟨z, hz1, hz2⟩ := ((accPt_iff_frequently_nhdsNE.1 hy).and_eventually hne).exists
  exact hz2 hz1

/-- A picture has finitely many crossings and dots. -/
theorem exists_weaklyReads (P : StendhalPicture lam ν) : ∃ L, P.WeaklyReads L := by
  classical
  have hfin : {p : unitInterval × Sym2 (Strand l ν) | P.HasEvent p.1 p.2}.Finite := by
    refine ((Set.finite_iUnion fun s => Set.finite_iUnion fun t => Set.finite_iUnion
      fun hst : s ≠ t => (P.finite_meet hst).prod (Set.finite_singleton s(s, t))).union
      (Set.finite_iUnion fun a => (P.dots a).finite_toSet.prod
        (Set.finite_singleton s(Sum.inr a, Sum.inr a)))).subset ?_
    rintro ⟨y, e⟩ (⟨s, t, hst, hy, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact Or.inl (Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨t, Set.mem_iUnion.2 ⟨hst, hy, rfl⟩⟩⟩)
    · exact Or.inr (Set.mem_iUnion.2 ⟨a, ha, rfl⟩)
  have hp := List.perm_insertionSort
    (fun p q : unitInterval × Sym2 (Strand l ν) => p.1 ≤ q.1) hfin.toFinset.toList
  have : Std.Total fun p q : unitInterval × Sym2 (Strand l ν) => p.1 ≤ q.1 :=
    ⟨fun p q => le_total p.1 q.1⟩
  have : IsTrans (unitInterval × Sym2 (Strand l ν)) fun p q => p.1 ≤ q.1 :=
    ⟨fun _ _ _ => le_trans⟩
  refine ⟨_, hp.nodup_iff.2 (Finset.nodup_toList _), List.pairwise_insertionSort _ _, fun y e => ?_⟩
  rw [hp.mem_iff, Finset.mem_toList, Set.Finite.mem_toFinset]
  exact Iff.rfl

end KLR.StendhalPicture
