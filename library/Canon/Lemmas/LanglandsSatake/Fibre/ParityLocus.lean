/-
The two parities of Schubert varieties in a lattice ambient.
-/
import Canon.LanglandsStatement.Satake.WeightFunctor
import Canon.Lemmas.LanglandsSatake.Exact.FibreDimension
import Canon.Lemmas.LanglandsStatement.Satake.BoundaryBound
import Canon.Lemmas.LanglandsStatement.Satake.CellOrder
import Canon.Lemmas.LanglandsStatement.Satake.CellStrata
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInclusion

/-!
# The parity of a Schubert variety

A dominant cocharacter below another differs from it by coroots, so pairs with `2ρ` to a number
of the same parity. So the union of the Schubert varieties of one parity at a level is closed and
misses the union for the other, and every Schubert variety lies in one of the two.

## Main results

* `LanglandsSatake.parityLocus`: the union for one parity.
* `LanglandsSatake.isClosed_parityLocus`, `LanglandsSatake.disjoint_parityLocus`.
* `LanglandsSatake.exists_schubertVariety_subset_parityLocus`: every variety lies in one.
* `LanglandsSatake.image_parityLocus_subset`: the inclusions of levels respect parity.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open LanglandsStatement (MatrixRealisation)

namespace LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

/-- The union of the Schubert varieties of level `N` of the dominant cocharacters `l` with
`⟨2ρ, l⟩` of parity `e`. -/
def parityLocus (N : ℕ) (e : ZMod 2) : Set (ρ.latticeAmbient N k).left :=
  ⋃ l ∈ {l : X →+ ℤ | P.IsDominant l ∧ ρ.IsBounded N (P.loopPoint l) ∧
    ((l P.twoRho : ℤ) : ZMod 2) = e}, ρ.schubertVariety P N l

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

include hG

/-- The union for one parity is closed. -/
theorem isClosed_parityLocus (N : ℕ) (e : ZMod 2) : IsClosed (parityLocus P ρ N e) :=
  ((ρ.finite_setOf_isBounded_loopPoint hG P (N := N)).subset fun _ h => h.2.1).isClosed_biUnion
    fun _ _ => isClosed_closure

/-- Cocharacters comparable in the dominance order have the same parity. -/
theorem cast_twoRho_eq_of_dominanceLE {l m : X →+ ℤ} (h : P.DominanceLE l m) :
    ((l P.twoRho : ℤ) : ZMod 2) = ((m P.twoRho : ℤ) : ZMod 2) := by
  obtain ⟨n, hn, -⟩ := P.exists_twoRho_eq_two_mul hG h
  rw [AddMonoidHom.sub_apply] at hn
  refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).2 ⟨n, ?_⟩
  push_cast
  exact hn

/-- The Schubert varieties of two parities do not meet. -/
theorem disjoint_parityLocus (N : ℕ) {e e' : ZMod 2} (hne : e ≠ e') :
    Disjoint (parityLocus P ρ N e) (parityLocus P ρ N e') := by
  refine Set.disjoint_left.2 fun x hx hx' => hne ?_
  obtain ⟨l, ⟨hl, hbl, rfl⟩, hxl⟩ := Set.mem_iUnion₂.1 hx
  obtain ⟨l', ⟨hl', hbl', rfl⟩, hxl'⟩ := Set.mem_iUnion₂.1 hx'
  obtain ⟨s, hs, hcov⟩ := ρ.exists_finset_schubertVariety_eq hG P hl
    ((ρ.schubertPoints_nonempty_iff P).2 hbl)
  obtain ⟨s', hs', hcov'⟩ := ρ.exists_finset_schubertVariety_eq hG P hl'
    ((ρ.schubertPoints_nonempty_iff P).2 hbl')
  obtain ⟨ν, hν, hxν⟩ := Set.mem_iUnion₂.1 (hcov.subset hxl)
  obtain ⟨ν', hν', hxν'⟩ := Set.mem_iUnion₂.1 (hcov'.subset hxl')
  obtain ⟨hνd, hνl⟩ := (hs ν).1 hν
  obtain ⟨hνd', hνl'⟩ := (hs' ν').1 hν'
  have he : ν = ν' := by
    by_contra h
    exact Set.disjoint_left.1 (ρ.disjoint_schubertCell hG P hνd hνd' h) hxν hxν'
  rw [← cast_twoRho_eq_of_dominanceLE P hG hνl, he, cast_twoRho_eq_of_dominanceLE P hG hνl']

/-- Every Schubert variety lies in the union for one of the parities. -/
theorem exists_schubertVariety_subset_parityLocus (N : ℕ) (l : X →+ ℤ) :
    ∃ e, ρ.schubertVariety P N l ⊆ parityLocus P ρ N e := by
  obtain ⟨m, ⟨hm, hlm⟩, -⟩ := P.existsUnique_mem_arcOrbit hG (P.grassmannianPoint l)
  have horb := arcOrbit_eq_of_mem P hlm
  have hp : ρ.schubertPoints P N l = ρ.schubertPoints P N m := by
    rw [MatrixRealisation.schubertPoints, horb, MatrixRealisation.schubertPoints]
  refine ⟨((m P.twoRho : ℤ) : ZMod 2), ?_⟩
  rcases (ρ.schubertPoints P N m).eq_empty_or_nonempty with h | h
  · rw [MatrixRealisation.schubertVariety, hp, h, closure_empty]
    exact Set.empty_subset _
  · rw [MatrixRealisation.schubertVariety, hp]
    exact Set.subset_biUnion_of_mem (u := fun l => ρ.schubertVariety P N l)
      ⟨hm, (ρ.schubertPoints_nonempty_iff P).1 h, rfl⟩

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] hG in
/-- The inclusion of one level in the next respects the parity. -/
theorem image_parityLocus_subset (N : ℕ) (e : ZMod 2) :
    (ρ.ambientInclusion N k).left '' parityLocus P ρ N e ⊆ parityLocus P ρ (N + 1) e := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨l, ⟨hl, hbl, he⟩, hxl⟩ := Set.mem_iUnion₂.1 hx
  refine Set.mem_iUnion₂.2 ⟨l, ⟨hl, hbl.mono (by omega), he⟩, ?_⟩
  refine map_mem_closure (ρ.ambientInclusion N k).left.continuous hxl ?_
  rintro _ ⟨g, ⟨hg, hgl⟩, rfl⟩
  exact ⟨g, ⟨hg.mono (by omega), hgl⟩, (ρ.ambientInclusion_loopClosedPoint N hg).symm⟩

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] hG in
/-- An open subset that misses the union for a parity has preimage in the level below missing
it. -/
theorem disjoint_preimage_parityLocus (N : ℕ) (e : ZMod 2)
    {V : (ρ.latticeAmbient (N + 1) k).left.Opens}
    (hV : Disjoint (V : Set (ρ.latticeAmbient (N + 1) k).left) (parityLocus P ρ (N + 1) e)) :
    Disjoint (((ρ.ambientInclusion N k).left ⁻¹ᵁ V : (ρ.latticeAmbient N k).left.Opens) :
      Set (ρ.latticeAmbient N k).left) (parityLocus P ρ N e) :=
  Set.disjoint_left.2 fun _ hx hx' =>
    Set.disjoint_left.1 hV hx (image_parityLocus_subset P ρ N e ⟨_, hx', rfl⟩)

end LanglandsSatake

end
