/-
The empty foam between empty webs.
-/
import Canon.LinkPoly.FoamEvaluation.Slab
import Canon.LinkPoly.FoamEvaluation.Evaluation

/-!
# The empty foam

The foam without triangles from the empty web to itself, as an example, and its evaluation.

* `GlFoam.Witness.emptyBetween`: this foam.
* `GlFoam.Witness.eq_of_numTriangles_eq_zero`: there is at most one foam without triangles between
  two webs.
-/

namespace GlFoam.Witness

open Triangulation

/-- The foam without triangles from the empty web to itself. -/
noncomputable def emptyBetween : FoamBetween PlaneWeb.empty PlaneWeb.empty where
  numTriangles := 0
  vertex := fun t => t.elim0
  prev := id
  vertex_injective t := t.elim0
  triangle_injective t := t.elim0
  sides_le s := s.1.elim0
  regular_opposite s := s.1.elim0
  prev_of_not_binding s := s.1.elim0
  prev_of_binding s := s.1.elim0
  exists_thick s := s.1.elim0
  thickness _ := 1
  thickness_pos _ := Nat.one_pos
  flow s := s.1.elim0
  link v h := absurd h (by simp [points])
  compatible v h := absurd h (by simp [points])
  decoration _ := 1
  embedded := ⟨Function.injective_id.injOn, fun t => t.elim0, fun t => t.elim0, fun s => s.1.elim0⟩
  mem_slab v h := absurd h (by simp [points])
  lower_collar := ⟨1 / 2, by norm_num, fun x => x.1.elim0, fun e => e.elim0, fun t => t.elim0⟩
  upper_collar := ⟨1 / 2, by norm_num, fun x => x.1.elim0, fun e => e.elim0, fun t => t.elim0⟩
  boundary_mem_planes s := s.1.elim0

/-- A foam without triangles is evaluated to `1`. -/
theorem evaluation_of_numTriangles_eq_zero {α : Type} [DecidableEq α] (F : DecoratedFoam α)
    (hF : F.numTriangles = 0) (N : ℕ) : F.evaluation N = 1 := by
  haveI : IsEmpty (Fin F.numTriangles) := ⟨fun t => absurd t.isLt (by omega)⟩
  haveI : IsEmpty (Facet F.vertex) := ⟨by rintro ⟨t⟩; exact isEmptyElim t⟩
  haveI : Unique (Colouring N F.toFoam) :=
    { default := ⟨fun f => isEmptyElim f, fun f => isEmptyElim f, fun s => isEmptyElim s.1⟩
      uniq := fun c => Subtype.ext (funext fun f => isEmptyElim f) }
  rw [DecoratedFoam.evaluation, Fintype.sum_unique]
  have hm : ∀ A : Finset (Fin F.numTriangles), eulerChar F.vertex A = 0 := fun A => by
    have : A = ∅ := Finset.eq_empty_of_isEmpty A
    subst this
    simp [eulerChar]
  have hs : (default : Colouring N F.toFoam).sign = 0 := by
    have hc : ∀ i j : Fin N,
        (default : Colouring N F.toFoam).positiveCircleCount i j = 0 := by
      intro i j
      refine (congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.2 ?_)).trans (Set.ncard_empty _)
      rintro C ⟨⟨s, -⟩, -⟩
      exact isEmptyElim s.1
    simp [Colouring.sign, hc, hm]
  have hd : (default : Colouring N F.toFoam).denominator = 1 := by
    simp [Colouring.denominator, hm]
  have hn : F.numerator (default : Colouring N F.toFoam) = 1 := by
    unfold DecoratedFoam.numerator
    exact Finset.prod_eq_one fun f _ => isEmptyElim f
  simp [DecoratedFoam.colourValue, hs, hd, hn]

/-- Foams without triangles between the same webs are equal. -/
theorem eq_of_numTriangles_eq_zero {Γ Γ' : PlaneWeb} (A B : FoamBetween Γ Γ')
    (hA : A.numTriangles = 0) (hB : B.numTriangles = 0) : A = B := by
  rcases A with ⟨⟨⟨nA, vA, nxA⟩, dA⟩⟩
  rcases B with ⟨⟨⟨nB, vB, nxB⟩, dB⟩⟩
  obtain rfl : nA = 0 := hA
  obtain rfl : nB = 0 := hB
  obtain rfl : vA = vB := funext fun t => t.elim0
  obtain rfl : nxA = nxB := funext fun s => s.1.elim0
  have : IsEmpty (Facet vA) := ⟨by rintro ⟨t⟩; exact t.elim0⟩
  congr 1
  congr 1
  · congr 1
    exact funext fun f => isEmptyElim f
  · exact Function.hfunext rfl fun f _ _ => isEmptyElim f

end GlFoam.Witness
