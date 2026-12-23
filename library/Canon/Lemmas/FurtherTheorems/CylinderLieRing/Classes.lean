/-
The classes of the elements of a filtered monoid in its graded Lie ring.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Graded

/-!
# The classes in the graded Lie ring of a filtered monoid

The graded Lie ring of a filtered monoid is the direct sum of the groups of the classes of one
degree, in which the classes add like the elements multiply.

## Main results

* `FurtherTheorems.pieceClass_add_eq_iff`: when a class is the sum of two.
* `FurtherTheorems.coe_range_of`, `FurtherTheorems.isInternal_range_of`: the direct sum.
-/

noncomputable section

namespace FurtherTheorems

open FiniteTypeFoundations.CylinderLie

/-- A direct sum is the internal direct sum of its summands. -/
theorem isInternal_range_of {ι : Type*} [DecidableEq ι] (β : ι → Type*) [∀ i, AddCommGroup (β i)] :
    DirectSum.IsInternal fun i => (DirectSum.of β i).range := by
  let f := DirectSum.map fun i => (DirectSum.of β i).rangeRestrict
  have h : (DirectSum.coeAddMonoidHom fun i => (DirectSum.of β i).range).comp f = .id _ := by
    ext i x : 2
    simp [f]
  have hf : Function.Surjective f :=
    (DirectSum.map_surjective _).2 fun i => AddMonoidHom.rangeRestrict_surjective _
  refine ⟨fun a b e => ?_, fun x => ⟨f x, DFunLike.congr_fun h x⟩⟩
  obtain ⟨a, rfl⟩ := hf a
  obtain ⟨b, rfl⟩ := hf b
  exact congrArg f ((DFunLike.congr_fun h a).symm.trans (e.trans (DFunLike.congr_fun h b)))

variable {M : Type*} [Monoid M] (T : CongruenceFiltration M) (k : ℕ+)

/-- The summand of degree `k` consists of the classes of degree `k`. -/
theorem coe_range_of :
    ((DirectSum.of (fun n => Additive (T.gradedPiece n)) k).range : Set T.AssociatedGraded) =
      Set.range fun x : {x // T.rel k x 1} => pieceClass T k x.1 x.2 := by
  ext a
  constructor
  · rintro ⟨⟨_, x, rfl, hx⟩, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩

/-- The classes of `x` and `y` add up to that of `z` exactly if `x y` and `z` are congruent of order
`k + 1`. -/
theorem pieceClass_add_eq_iff {x y z : M} (hx : T.rel k x 1) (hy : T.rel k y 1) (hz : T.rel k z 1) :
    pieceClass T k x hx + pieceClass T k y hy = pieceClass T k z hz ↔ T.rel (k + 1) (x * y) z := by
  simp only [pieceClass]
  rw [← map_add, (DirectSum.of_injective k).eq_iff, ← ofMul_mul, Additive.ofMul.injective.eq_iff,
    Subtype.ext_iff, ← CongruenceFiltration.Aux.unitsMk_eq_iff, map_mul]
  rfl

end FurtherTheorems

end
