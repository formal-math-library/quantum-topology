import Canon.LanglandsSatake.ConvolutionPairing
import Canon.Lemmas.LanglandsSatake.Graph.LocusBase
import Canon.Lemmas.LanglandsStatement.Satake.BoundaryBound
import Canon.Lemmas.LanglandsStatement.Satake.CellIntersectionCohomology
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInclusion
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInvariant

/-!
# The closure of the points of a level

In the window of a level `L ≥ N` the closure of the points of the loops of level `N` is the union
of the Schubert varieties of the dominant cocharacters of level `N`, finitely many. So it is
kept by the action of the jets, and a module that vanishes off it has level `N`.

## Main results

* `LanglandsSatake.closure_boundedPoints_eq_biUnion`
* `LanglandsSatake.preimage_ambientAction_closure_boundedPoints`
* `LanglandsSatake.vanishesOffLevel_of_isZeroOn`
* `LanglandsSatake.VanishesOffLevel.isZeroOn_boundedPoints_compl`: the converse.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Topology TopologicalSpace DerivedGeometry
  ClassicalLanglands LanglandsStatement
open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace LanglandsSatake

attribute [local instance] zariskiTopologyPoints

section Bounded

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H} {N : ℕ}

/-- A loop in the orbit of a cocharacter of level `N` has level `N`. -/
theorem isBounded_of_mem_arcOrbit {l : X →+ ℤ} (hl : ρ.IsBounded N (P.loopPoint l))
    {g : LoopGroup k H k} (hg : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l) :
    ρ.IsBounded N g := by
  obtain ⟨η, hη⟩ := hg
  obtain ⟨η', hη'⟩ := loopQuotientPoint_ground_eq_iff.1 hη
  have h := hl.arc_mul_mul_arc η η'
  rwa [hη', mul_inv_cancel_left] at h

/-- The Schubert variety of a cocharacter of level `N` lies in the closure of the points of the
loops of that level. -/
theorem schubertVariety_subset_closure_boundedPoints {L : ℕ} {l : X →+ ℤ}
    (hl : ρ.IsBounded N (P.loopPoint l)) :
    ρ.schubertVariety P L l ⊆ closure (ρ.loopClosedPoint L '' {g | ρ.IsBounded N g}) :=
  closure_mono (Set.image_mono fun _ hg => isBounded_of_mem_arcOrbit hl hg.2)

/-- **A module of level `N` vanishes off the closure of the points of that level.** -/
theorem VanishesOffLevel.isZeroOn_boundedPoints_compl [CharZero k] {L : ℕ}
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient L k))}
    (hA : VanishesOffLevel ρ P N L A) :
    IsZeroOn A ⟨(closure (ρ.loopClosedPoint L '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩ := by
  obtain ⟨S, hS, hA⟩ := hA
  exact hA _ (disjoint_compl_left.mono_right (Set.iUnion₂_subset fun l hl =>
    schubertVariety_subset_closure_boundedPoints (hS l hl)))

end Bounded

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) {N L : ℕ}

include hG

/-- **The closure of the points of level `N` is the union of their Schubert varieties.** -/
theorem closure_boundedPoints_eq_biUnion (hNL : N ≤ L) :
    ∃ S : Finset (X →+ ℤ),
      (∀ l ∈ S, P.IsDominant l ∧ ρ.IsBounded N (P.loopPoint l)) ∧
      closure (ρ.loopClosedPoint L '' {g | ρ.IsBounded N g}) =
        ⋃ l ∈ S, ρ.schubertVariety P L l := by
  classical
  let S := (ρ.finite_setOf_isBounded_loopPoint hG P (N := N)).toFinset.filter P.IsDominant
  have hS : ∀ l ∈ S, P.IsDominant l ∧ ρ.IsBounded N (P.loopPoint l) := fun l hl =>
    ⟨(Finset.mem_filter.1 hl).2, (Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 hl).1⟩
  refine ⟨S, hS, subset_antisymm (closure_minimal ?_ ?_) (Set.iUnion₂_subset fun l hl => ?_)⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨ν, ⟨hν, hgν⟩, -⟩ :=
      P.existsUnique_mem_arcOrbit hG (loopQuotientPoint k H (CommAlgCat.of k k) g)
    exact Set.mem_biUnion (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2
      ((ρ.schubertPoints_nonempty_iff P).1 ⟨_, g, ⟨hg, hgν⟩, rfl⟩), hν⟩)
      (subset_closure ⟨g, ⟨hg.mono hNL, hgν⟩, rfl⟩)
  · exact (Set.toFinite (S : Set (X →+ ℤ))).isClosed_biUnion fun _ _ => isClosed_closure
  · exact schubertVariety_subset_closure_boundedPoints (hS l hl).2

include P in
/-- **The jets keep the closure of the points of level `N`.** -/
theorem preimage_ambientAction_closure_boundedPoints (hNL : N ≤ L) :
    (ρ.ambientAction L).left ⁻¹' closure (ρ.loopClosedPoint L '' {g | ρ.IsBounded N g}) =
      (ρ.ambientProjection L (JetAlgebra k H (2 * L))).left ⁻¹'
        closure (ρ.loopClosedPoint L '' {g | ρ.IsBounded N g}) := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨S, hS, heq⟩ := closure_boundedPoints_eq_biUnion hG P ρ hNL
  have := ρ.smooth_ambientAction L
  have := ρ.smooth_ambientProjection L
  rw [heq]
  simp only [Set.preimage_iUnion]
  refine Set.iUnion₂_congr fun l hl => ?_
  rw [← ρ.closure_schubertCell hG P (hS l hl).1,
    (ρ.ambientAction L).left.isOpenMap.preimage_closure_eq_closure_preimage
      (ρ.ambientAction L).left.continuous,
    (ρ.ambientProjection L (JetAlgebra k H (2 * L))).left.isOpenMap
      |>.preimage_closure_eq_closure_preimage
        (ρ.ambientProjection L (JetAlgebra k H (2 * L))).left.continuous,
    ρ.preimage_ambientAction_schubertCell hG P (hS l hl).1]

include P in
/-- **A module vanishing off the closure of the points of level `N` has level `N`.** -/
theorem vanishesOffLevel_of_isZeroOn (hNL : N ≤ L)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient L k))}
    (hA : IsZeroOn A ⟨(closure (ρ.loopClosedPoint L '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩) :
    VanishesOffLevel ρ P N L A := by
  obtain ⟨S, hS, heq⟩ := closure_boundedPoints_eq_biUnion hG P ρ hNL
  refine ⟨S, fun l hl => (hS l hl).2, fun O hO V hV => hA V fun x hx h => ?_⟩
  exact Set.disjoint_left.1 hO (hV hx) (heq.subset h)

end LanglandsSatake

end
