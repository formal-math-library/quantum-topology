/-
Adjoints of functors between graded 2-vector spaces.
-/
import Canon.HigherFusion.FusionTwo.GradedTwoVect
import Canon.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.Splitting

/-!
# The transposed functor is adjoint on both sides

The transpose of a matrix of vector spaces, through the same basis, is a left and a right adjoint
of the functor.

## Main results

* `HigherFusion.GradedTwoVect.transpose`: the transposed functor.
* `HigherFusion.GradedTwoVect.hasAdjoints`: every functor has both adjoints.
-/

universe u v

open CategoryTheory Bicategory
open scoped Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v} {X Y Z : GradedTwoVect k G}

/-- The transposed functor: the same basis vectors, read backwards. -/
@[implicit_reducible]
def transpose (f : X ⟶ Y) : Y ⟶ X :=
  ⟨f.basis, f.tgt, f.src, fun b => (f.deg_tgt b).symm⟩

/-- The unit: each summand goes to the pairs of a basis vector with itself that start at it. -/
def transposeUnit (f : X ⟶ Y) : 𝟙 X ⟶ f ≫ transpose f :=
  ⟨fun x p => if p.fst = p.snd ∧ f.src p.fst = x then 1 else 0,
    fun _ _ h => if_neg fun e => h ⟨e.2.symm, e.2.symm.trans (congrArg f.src e.1)⟩⟩

/-- The counit: the pairs of a basis vector with itself go to the summand at which it ends. -/
def transposeCounit (f : X ⟶ Y) : transpose f ≫ f ⟶ 𝟙 Y :=
  ⟨fun p y => if p.fst = p.snd ∧ f.tgt p.fst = y then 1 else 0,
    fun _ _ h => if_neg fun e => h ⟨e.2, (congrArg f.tgt e.1).symm.trans e.2⟩⟩

theorem transpose_left_triangle (f : X ⟶ Y) :
    leftZigzag (transposeUnit f) (transposeCounit f) = (λ_ f).hom ≫ (ρ_ f).inv := by
  rw [FinSemisimpleLinCat.leftZigzag_eq, associator_eq, leftUnitor_eq, rightUnitor_eq,
    monoIso_hom, monoIso_hom, monoIso_inv]
  ext p q
  obtain ⟨⟨x, b⟩, hx⟩ := p
  obtain ⟨⟨b', y⟩, hy⟩ := q
  change x = f.src b at hx
  change f.tgt b' = y at hy
  subst hx hy
  refine (comp_mat _ _ _ _).trans (((Finset.sum_eq_single
    (Meet.mk (Meet.mk b b rfl) b rfl : ((f ≫ transpose f) ≫ f).basis) (fun c _ hc => ?_)
    (fun h => absurd (Finset.mem_univ _) h)).trans ?_).trans (monoHom_comp_mat _ _ _ _ _ _ _).symm)
  · rw [monoHom_comp_mat, whiskerLeft_mat, whiskerRight_mat]
    by_cases h : b = c.snd
    · by_cases h' : c.fst.fst = c.fst.snd
      · by_cases h'' : c.fst.snd = c.snd
        · exact absurd (Meet.ext (Meet.ext ((h'.trans h'').trans h.symm) (h''.trans h.symm))
            h.symm) hc
        · simp [transposeCounit, Hom₂.mat, assocEquiv, h'']
      · simp [transposeUnit, Hom₂.mat, h']
    · simp [Meet.fst, Meet.snd, h]
  · rw [monoHom_comp_mat, whiskerLeft_mat, whiskerRight_mat]
    simp [transposeUnit, transposeCounit, Hom₂.mat, assocEquiv, monoHom, idCompEquiv, compIdEquiv,
      Meet.fst, Meet.snd, Equiv.coe_fn_mk]
    by_cases h : b = b'
    · subst h
      simp
    · rw [if_neg h, if_neg]
      exact fun e => h (congrArg (fun p => p.1.1) e)

theorem transpose_right_triangle (f : X ⟶ Y) :
    rightZigzag (transposeUnit f) (transposeCounit f) =
      (ρ_ (transpose f)).hom ≫ (λ_ (transpose f)).inv := by
  rw [FinSemisimpleLinCat.rightZigzag_eq, associator_eq, leftUnitor_eq, rightUnitor_eq,
    monoIso_hom, monoIso_inv, monoIso_inv]
  ext p q
  obtain ⟨⟨b, x⟩, hx⟩ := p
  obtain ⟨⟨y, b'⟩, hy⟩ := q
  change f.src b = x at hx
  change y = f.tgt b' at hy
  subst hx hy
  refine (comp_mat _ _ _ _).trans (((Finset.sum_eq_single
    (Meet.mk b (Meet.mk b b rfl) rfl : (transpose f ≫ f ≫ transpose f).basis) (fun c _ hc => ?_)
    (fun h => absurd (Finset.mem_univ _) h)).trans ?_).trans (monoHom_comp_mat _ _ _ _ _ _ _).symm)
  · rw [monoHom_comp_mat, whiskerLeft_mat, whiskerRight_mat]
    by_cases h : b = c.fst
    · by_cases h' : c.snd.fst = c.snd.snd
      · by_cases h'' : c.fst = c.snd.fst
        · exact absurd (Meet.ext h.symm (Meet.ext (h.trans h'').symm ((h.trans h'').trans h').symm))
            hc
        · simp [transposeCounit, Hom₂.mat, assocEquiv, h'']
      · simp [transposeUnit, Hom₂.mat, h']
    · simp [Meet.fst, Meet.snd, h]
  · rw [monoHom_comp_mat, whiskerLeft_mat, whiskerRight_mat]
    simp [transposeUnit, transposeCounit, Hom₂.mat, assocEquiv, monoHom, idCompEquiv, compIdEquiv,
      Meet.fst, Meet.snd, Equiv.coe_fn_mk]
    by_cases h : b = b'
    · subst h
      simp only [if_true]
      exact (if_pos (Meet.ext rfl rfl)).symm
    · rw [if_neg h, if_neg]
      exact fun e => h (congrArg (fun p => p.1.2) e)

/-- A functor is left adjoint to its transpose. -/
def transposeAdj (f : X ⟶ Y) : f ⊣ transpose f where
  unit := transposeUnit f
  counit := transposeCounit f
  left_triangle := transpose_left_triangle f
  right_triangle := transpose_right_triangle f

/-- Every functor has adjoints on both sides. -/
theorem hasAdjoints (f : X ⟶ Y) : HasAdjoints f :=
  ⟨⟨transpose f, ⟨transposeAdj f⟩⟩, ⟨transpose f, ⟨transposeAdj (transpose f)⟩⟩⟩

end HigherFusion.GradedTwoVect

end
