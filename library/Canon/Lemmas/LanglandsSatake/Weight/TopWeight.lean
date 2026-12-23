import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.SchubertVariety
import Canon.Lemmas.LanglandsSatake.Weight.Rank

/-!
# The highest weight space of intersection cohomology is a line

In the Schubert variety of a dominant `m` the orbit `S_m` meets the open cell alone, in a non-empty
open piece of the variety, so `S_m ∩ Gr^{≤m}` is irreducible and no smaller cell contributes: the
weight space `F_m(IC_m)` is a line.

## Main results

* `LanglandsSatake.nat_card_irreducibleComponents_self`: one component.
* `LanglandsSatake.finrank_weightFunctor_self`: the line.
* `LanglandsSatake.finrank_weightFunctor_eq_card_of_avoids_smaller`: counts away from smaller cells.
-/

noncomputable section

universe u

open CategoryTheory Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  Semipurity TopologicalSpace Topology

namespace LanglandsSatake

open MatrixRealisation

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

/-- The closed points of a locally closed irreducible subset of a Jacobson space are irreducible. -/
theorem isIrreducible_inter_closedPoints {T : Type*} [TopologicalSpace T] [JacobsonSpace T]
    {Z : Set T} (hZ : IsLocallyClosed Z) (h : IsIrreducible Z) :
    IsIrreducible (Z ∩ closedPoints T) := by
  refine ⟨nonempty_inter_closedPoints h.nonempty hZ, fun u v hu hv hu' hv' => ?_⟩
  obtain ⟨x, hx, hxu⟩ := hu'
  obtain ⟨y, hy, hyv⟩ := hv'
  obtain ⟨z, hz, hzuv⟩ := h.2 u v hu hv ⟨x, hx.1, hxu⟩ ⟨y, hy.1, hyv⟩
  obtain ⟨w, ⟨hw, hwuv⟩, hwc⟩ :=
    nonempty_inter_closedPoints (Z := Z ∩ (u ∩ v)) ⟨z, hz, hzuv⟩
      (hZ.inter (hu.inter hv).isLocallyClosed)
  exact ⟨w, ⟨hw, hwc⟩, hwuv⟩

/-- `t^l` lies on its semi-infinite orbit. -/
theorem grassmannianPoint_mem_semiInfiniteOrbit {k : Type u} [Field k] [IsAlgClosed k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X) (l : X →+ ℤ) :
    P.grassmannianPoint l ∈ P.semiInfiniteOrbit l :=
  ⟨1, fun a ha => by
      show algebraMap k (LaurentSeries k) (Coalgebra.counit (R := k) a) = 0
      rw [P.isUnipotentRadical.1.2.1.1.counit_eq_zero ha, map_zero],
    by simp [HopfAlgebra.BorelTorus.grassmannianPoint]⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {m : X →+ ℤ}
include hG

/-- The Schubert variety of a dominant `m` lies in the closure of the cell of `m`. -/
theorem schubertVariety_subset_semiInfiniteClosure (hm : P.IsDominant m)
    (hne : (ρ.schubertPoints P N m).Nonempty) :
    ρ.schubertVariety P N m ⊆ ρ.semiInfiniteClosure P N m := by
  rw [ρ.semiInfiniteClosure_eq_iUnion_cells hG P m]
  refine ρ.subset_iUnion_cells_of_closedPoints hG P isClosed_closure.isLocallyClosed _
    fun x hx => ?_
  obtain ⟨l, hl⟩ := Set.mem_iUnion.1 (ρ.schubertVariety_subset_iUnion_cells hG P m hx.1)
  obtain ⟨f, hf, hr⟩ := exists_isEmbedding_semiInfiniteOrbit_inter hG P ρ hne l
  obtain ⟨y, -⟩ := hr.superset ⟨⟨hl, hx.1⟩, hx.2⟩
  exact Set.mem_biUnion (P.dominanceLE_of_grassmannianPoint_mem hG hm
    ((P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm).1.1 ⟨y.1, y.2⟩)) hl

/-- `S_m ∩ Gr^{≤m}` has one irreducible component. -/
theorem nat_card_irreducibleComponents_self (hm : P.IsDominant m)
    (hb : ρ.IsBounded N (P.loopPoint m)) :
    Nat.card (irreducibleComponents ↥(P.semiInfiniteOrbit m ∩ closure (P.arcOrbit m))) = 1 := by
  have hne := (ρ.schubertPoints_nonempty_iff P).2 hb
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  obtain ⟨f, hf, hr⟩ := exists_isEmbedding_semiInfiniteOrbit_inter hG P ρ hne m
  have hmem : P.grassmannianPoint m ∈ P.semiInfiniteOrbit m ∩ closure (P.arcOrbit m) :=
    ⟨grassmannianPoint_mem_semiInfiniteOrbit P m,
      subset_closure (HopfAlgebra.BorelTorus.grassmannianPoint_mem_arcOrbit P m)⟩
  -- the cell cuts an open piece out of the irreducible Schubert variety
  have hcell : ρ.semiInfiniteCell P N m ∩ ρ.schubertVariety P N m =
      ρ.schubertVariety P N m ∩ (ρ.semiInfiniteBoundary P N m)ᶜ :=
    Set.ext fun x => ⟨fun h => ⟨h.2, h.1.2⟩,
      fun h => ⟨⟨schubertVariety_subset_semiInfiniteClosure hG P ρ hm hne h.1, h.2⟩, h.1⟩⟩
  have hC : IsIrreducible (ρ.schubertVariety P N m) :=
    ρ.closure_schubertCell hG P (N := N) hm ▸ (ρ.isIrreducible_schubertCell hG P hm hb).closure
  have hS : IsIrreducible (ρ.semiInfiniteCell P N m ∩ ρ.schubertVariety P N m) := by
    rw [hcell]
    refine ⟨?_, fun u v hu hv hu' hv' => ?_⟩
    · rw [← hcell]
      exact ⟨f ⟨_, hmem⟩, (hr.subset ⟨⟨_, hmem⟩, rfl⟩).1⟩
    · have hB : IsOpen (ρ.semiInfiniteBoundary P N m)ᶜ := isClosed_closure.isOpen_compl
      rw [Set.inter_assoc] at hu' hv' ⊢
      obtain ⟨z, hzC, ⟨hzB, hzu⟩, -, hzv⟩ := hC.2 _ _ (hB.inter hu) (hB.inter hv) hu' hv'
      exact ⟨z, hzC, hzB, hzu, hzv⟩
  have hLC : IsLocallyClosed (ρ.semiInfiniteCell P N m ∩ ρ.schubertVariety P N m) :=
    (ρ.isLocallyClosed_semiInfiniteCell P N m).inter isClosed_closure.isLocallyClosed
  have hpts := isIrreducible_inter_closedPoints hLC hS
  rw [← hr] at hpts
  have : IrreducibleSpace ↥(P.semiInfiniteOrbit m ∩ closure (P.arcOrbit m)) :=
    (irreducibleSpace_def _).2 ⟨⟨⟨_, hmem⟩, trivial⟩, fun u v hu hv hu' hv' => by
      obtain ⟨u', hu'o, rfl⟩ := hf.isInducing.isOpen_iff.1 hu
      obtain ⟨v', hv'o, rfl⟩ := hf.isInducing.isOpen_iff.1 hv
      obtain ⟨a, -, ha⟩ := hu'
      obtain ⟨b, -, hb⟩ := hv'
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hpts.2 u' v' hu'o hv'o ⟨f a, ⟨a, rfl⟩, ha⟩ ⟨f b, ⟨b, rfl⟩, hb⟩
      exact ⟨y, trivial, hy⟩⟩
  rw [irreducibleComponents_eq_singleton, Nat.card_unique]

/-- Where no smaller cell meets `S_l`, the weight space `F_l(IC_m)` counts components. -/
theorem finrank_weightFunctor_eq_card_of_avoids_smaller
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hm : P.IsDominant m) (hA : ρ.IsIntersectionCohomology P N m A) (l : X →+ ℤ)
    (h : ∀ ν, P.IsDominant ν → P.DominanceLE ν m → ν ≠ m →
      P.grassmannianPoint l ∉ closure (P.arcOrbit ν)) :
    Finite (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) ∧
      Module.Finite k ((ρ.weightFunctor P N l).obj A) ∧
      Module.finrank k ((ρ.weightFunctor P N l).obj A) =
        Nat.card (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) := by
  refine finite_and_finrank_weightFunctor_eq_card hG P ρ hm hA l
    fun ν hν hle hne n q _ Y _ hY => ?_
  obtain rfl : Y = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
    h ν hν hle hne (ρ.grassmannianPoint_mem_of_stratum_nonempty hG P hν ⟨x, (hY hx).2⟩)
  exact vanishBelow_empty.{u}

/-- **`F_m(IC_m)` is a line.** -/
theorem finrank_weightFunctor_self
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hm : P.IsDominant m) (hA : ρ.IsIntersectionCohomology P N m A) :
    Module.Finite k ((ρ.weightFunctor P N m).obj A) ∧
      Module.finrank k ((ρ.weightFunctor P N m).obj A) = 1 := by
  obtain ⟨-, hfin, hcard⟩ := finrank_weightFunctor_eq_card_of_avoids_smaller hG P ρ hm hA m
    fun ν hν hle hne h => hne (@le_antisymm _ (P.dominanceOrder hG) _ _ hle
      (P.dominanceLE_of_grassmannianPoint_mem hG hν h))
  exact ⟨hfin, hcard.trans (nat_card_irreducibleComponents_self hG P ρ hm hA.1)⟩

end LanglandsSatake

end
