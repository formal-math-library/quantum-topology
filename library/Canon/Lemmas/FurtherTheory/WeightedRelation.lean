/-
Multivalued maps with integral weights as matrices.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.RelationModel
import Mathlib.Algebra.Order.Ring.Int

/-!
# Multivalued maps with weights

A multivalued map of finite sets whose values carry integers has a complex matrix: the sums of the
weights.  Composites and tensor products are again such matrices, so an equation between composites
is left to computation.  With weights `1` these are the multivalued maps of `RelationModel`.

* `FurtherTheory.weighted`: the matrix of a multivalued map with weights.
* `FurtherTheory.eq_of_isWeighted`: composites of the same such map are equal.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory SLnSkein DefectTQFT DefectTQFT.RelationModel

variable {X Y Z X' Y' : HMat}

/-- The matrix of a multivalued map with weights. -/
def weighted (R : X.ι → Multiset (Y.ι × ℤ)) : X ⟶ Y :=
  fun a b => ((R a).map fun p => if p.1 = b then (p.2 : ℂ) else 0).sum

theorem weighted_apply (R : X.ι → Multiset (Y.ι × ℤ)) (a : X.ι) (b : Y.ι) :
    weighted R a b = ((R a).map fun p => if p.1 = b then (p.2 : ℂ) else 0).sum := rfl

theorem weighted_comp (R : X.ι → Multiset (Y.ι × ℤ)) (S : Y.ι → Multiset (Z.ι × ℤ)) :
    weighted R ≫ weighted S =
      weighted fun a => (R a).bind fun p => (S p.1).map fun q => (q.1, p.2 * q.2) := by
  ext a c
  rw [RMat.comp_apply]
  simp only [weighted]
  induction R a using Multiset.induction with
  | empty => simp
  | cons y s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, add_mul, Finset.sum_add_distrib, ih,
      Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Multiset.map_map, Function.comp_apply,
      Int.cast_mul, add_left_inj]
    rw [← Multiset.sum_map_mul_left]
    simp

theorem kron_weighted (R : X.ι → Multiset (Y.ι × ℤ)) (S : X'.ι → Multiset (Y'.ι × ℤ)) :
    RMat.kron (weighted R) (weighted S) =
      weighted (X := RMat.tensorObj X X') (Y := RMat.tensorObj Y Y') fun p =>
        (R p.1).bind fun q => (S p.2).map fun r => ((q.1, r.1), q.2 * r.2) := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  simp only [RMat.kron, weighted]
  induction R a using Multiset.induction with
  | empty => simp
  | cons y s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, add_mul, ih, Multiset.cons_bind,
      Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_apply, Int.cast_mul,
      add_left_inj, Prod.mk.injEq]
    rw [← Multiset.sum_map_mul_left]
    split_ifs with h <;> simp [h]

/-- `f` is the matrix of the multivalued map `R` with weights. -/
def IsWeighted (f : X ⟶ Y) (R : X.ι → Multiset (Y.ι × ℤ)) : Prop :=
  f = weighted R

/-- Without weights the matrix is that of the multiplicities. -/
theorem IsWeighted.of_isRel {f : X ⟶ Y} {R} (h : IsRel f R) :
    IsWeighted f fun a => (R a).map fun b => (b, 1) := by
  refine h.trans ?_
  ext a b
  simp only [rel, weighted, Multiset.map_map, Function.comp_apply, Int.cast_one]
  induction R a using Multiset.induction with
  | empty => simp
  | cons y s ih => simp [Multiset.count_cons, ih, add_comm, eq_comm]

theorem isWeighted_weighted (R : X.ι → Multiset (Y.ι × ℤ)) : IsWeighted (weighted R) R := rfl

theorem IsWeighted.comp {f : X ⟶ Y} {g : Y ⟶ Z} {R S} (hf : IsWeighted f R)
    (hg : IsWeighted g S) :
    IsWeighted (f ≫ g) fun a => (R a).bind fun p => (S p.1).map fun q => (q.1, p.2 * q.2) :=
  (congrArg₂ (· ≫ ·) hf hg).trans (weighted_comp R S)

theorem IsWeighted.tensor {f : X ⟶ Y} {g : X' ⟶ Y'} {R S} (hf : IsWeighted f R)
    (hg : IsWeighted g S) : IsWeighted (f ⊗ₘ g) fun p =>
      (R p.1).bind fun q => (S p.2).map fun r => ((q.1, r.1), q.2 * r.2) :=
  (congrArg₂ RMat.kron hf hg).trans (kron_weighted R S)

theorem IsWeighted.whiskerLeft (X : HMat) {g : X' ⟶ Y'} {S} (hg : IsWeighted g S) :
    IsWeighted (X ◁ g) fun p => (S p.2).map fun r => ((p.1, r.1), r.2) := by
  refine (IsWeighted.tensor (IsWeighted.of_isRel (isRel_id X)) hg).trans ?_
  congr 1
  funext p
  simp

theorem IsWeighted.whiskerRight {f : X ⟶ Y} {R} (hf : IsWeighted f R) (X' : HMat) :
    IsWeighted (f ▷ X') fun p => (R p.1).map fun r => ((r.1, p.2), r.2) := by
  refine (IsWeighted.tensor hf (IsWeighted.of_isRel (isRel_id X'))).trans ?_
  congr 1
  funext p
  simp [Multiset.bind_singleton]

theorem IsWeighted.nsmul {f : X ⟶ Y} {R} (c : ℂ) (n : ℕ) (hc : c = n) (hf : IsWeighted f R) :
    IsWeighted (c • f) fun a => n • R a := by
  refine (congrArg₂ (· • ·) hc hf).trans ?_
  ext a b
  simp [weighted, Multiset.map_nsmul, Multiset.sum_nsmul]

theorem IsWeighted.zsmul {f : X ⟶ Y} {R} (n : ℤ) (hf : IsWeighted f R) :
    IsWeighted ((n : ℂ) • f) fun a => (R a).map fun p => (p.1, n * p.2) := by
  refine (congrArg ((n : ℂ) • ·) hf).trans ?_
  ext a b
  simp only [weighted, RMat.smul_apply, Multiset.map_map, Function.comp_apply, Int.cast_mul]
  rw [← Multiset.sum_map_mul_left]
  simp

theorem eq_of_isWeighted {f g : X ⟶ Y} {R S} (hf : IsWeighted f R) (hg : IsWeighted g S)
    (h : ∀ a, R a = S a) : f = g :=
  hf.trans ((congrArg weighted (funext h)).trans hg.symm)

end FurtherTheory

end
