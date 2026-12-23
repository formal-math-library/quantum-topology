/-
The category of type DA bimodules over the algebras of slices and their morphisms.
-/
import Canon.FurtherTheory.BimoduleHomotopy
import Canon.Lemmas.BorderedKnot.Cancellation
import Canon.Lemmas.FurtherTheory.BorderedKnot.Convolution

/-!
# Morphisms of type DA bimodules

The maps of a morphism form a matrix over the convolution ring.  Composition is the product of
matrices, and the operations of a bimodule are a matrix whose square is its boundary.  So the
differential of morphisms is a derivation for composition, and homotopy equivalence is an
equivalence relation.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `FurtherTheory.DAMaps.matrix`: the matrix of a morphism.

## Main results

* `FurtherTheory.DAMaps.differential_comp`: the differential is a derivation.
* `FurtherTheory.DAHomotopyEquivalent.refl`, `FurtherTheory.DAHomotopyEquivalent.symm`,
  `FurtherTheory.DAHomotopyEquivalent.trans`: homotopy equivalence is an equivalence relation.
-/

namespace FurtherTheory

open BorderedKnot SliceAlgebra DAOperations Coefficients

attribute [local instance] Classical.propDecidable

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {X Y Z W : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

namespace DAMaps

/-- The maps of a morphism as a matrix over the convolution ring. -/
def matrix (f : DAMaps X Y) :
    Matrix X.Gen Y.Gen (Convolution (PureElement m₁ k₁ S₁) (SliceAlgebra m₂ k₂ S₂)) :=
  fun x y as => f x as y

/-- The matrix determines the maps. -/
theorem matrix_injective : Function.Injective (matrix : DAMaps X Y → _) := fun _ _ h =>
  funext fun x => funext fun as => funext fun y => congrFun (congrFun (congrFun h x) y) as

/-- The matrix of a sum. -/
theorem matrix_add (f g : DAMaps X Y) : matrix (f + g) = matrix f + matrix g := rfl

/-- The matrix of a composite. -/
theorem matrix_comp (f : DAMaps X Y) (g : DAMaps Y Z) :
    matrix (f.comp g) = matrix f * matrix g := by
  refine funext fun x => funext fun z => funext fun as => ?_
  have h : (matrix f * matrix g) x z as = ∑ y, (matrix f x y * matrix g y z) as := by
    rw [Matrix.mul_apply]
    exact Finset.sum_apply as _ _
  rw [h]
  show ∑ j ∈ Finset.range (as.length + 1), ∑ y : Y.Gen, f x (as.take j) y * g y (as.drop j) z = _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ =>
    (splitSum_eq_sum (fun u v => f x u y * g y v z) as).symm

/-- The entrywise boundary of a product of matrices. -/
theorem map_boundary_mul
    (M : Matrix X.Gen Y.Gen (Convolution (PureElement m₁ k₁ S₁) (SliceAlgebra m₂ k₂ S₂)))
    (N : Matrix Y.Gen Z.Gen (Convolution (PureElement m₁ k₁ S₁) (SliceAlgebra m₂ k₂ S₂))) :
    (M * N).map Convolution.boundary =
      M.map Convolution.boundary * N + M * N.map Convolution.boundary := by
  ext x z : 2
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Convolution.boundary_mul, Finset.sum_add_distrib]

/-- The matrix of the differential of a morphism. -/
theorem matrix_differential (f : DAMaps X Y) :
    matrix f.differential = (matrix f).map Convolution.boundary +
      (matrix (X := X) (Y := X) X.op * matrix f + matrix f * matrix (X := Y) (Y := Y) Y.op) := by
  rw [← matrix_comp, ← matrix_comp]
  refine funext fun x => funext fun y => funext fun as => ?_
  show SliceAlgebra.differential (f x as y) + _ + _ + _ =
    SliceAlgebra.differential (f x as y) + Coefficients.extend (fun l => f x l y) _ + _
  rw [extend_barD, ← add_assoc (SliceAlgebra.differential (f x as y))]
  rfl

/-- The structure equation in terms of matrices. -/
theorem matrix_op (hX : X.IsDABimodule) :
    (matrix (X := X) (Y := X) X.op).map Convolution.boundary +
      matrix (X := X) (Y := X) X.op * matrix (X := X) (Y := X) X.op = 0 := by
  rw [← matrix_comp]
  refine funext fun x => funext fun y => funext fun as => ?_
  refine Eq.trans ?_ (hX.structure_eq x as y)
  show SliceAlgebra.differential (X.op x as y) + Coefficients.extend (fun l => X.op x l y) _ + _ =
    SliceAlgebra.differential (X.op x as y) + _ + _ + _
  rw [extend_barD, ← add_assoc (SliceAlgebra.differential (X.op x as y))]
  rfl

/-- Every element over the field with two elements is its own negative. -/
theorem neg_eq_self (f : DAMaps X Y) : -f = f :=
  funext fun x => funext fun as => funext fun y => ZModModule.neg_eq_self (f x as y)

/-- Composition is associative. -/
theorem comp_assoc (f : DAMaps X Y) (g : DAMaps Y Z) (h : DAMaps Z W) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  matrix_injective (by simp only [matrix_comp, Matrix.mul_assoc])

/-- Composition is additive in the first morphism. -/
theorem add_comp (f f' : DAMaps X Y) (g : DAMaps Y Z) : (f + f').comp g = f.comp g + f'.comp g :=
  matrix_injective (by simp only [matrix_comp, matrix_add, Matrix.add_mul])

/-- Composition is additive in the second morphism. -/
theorem comp_add (f : DAMaps X Y) (g g' : DAMaps Y Z) : f.comp (g + g') = f.comp g + f.comp g' :=
  matrix_injective (by simp only [matrix_comp, matrix_add, Matrix.mul_add])

/-- The differential is additive. -/
theorem differential_add (f g : DAMaps X Y) :
    (f + g).differential = f.differential + g.differential :=
  matrix_injective (by
    simp only [matrix_differential, matrix_add, Matrix.mul_add, Matrix.add_mul, Matrix.map_add _
      (map_add Convolution.boundary)]
    abel)

/-- The differential of zero. -/
theorem differential_zero : (0 : DAMaps X Y).differential = 0 := by
  have h := differential_add (0 : DAMaps X Y) 0
  rw [add_zero] at h
  exact left_eq_add.1 h

/-- The differential is a derivation for composition. -/
theorem differential_comp (f : DAMaps X Y) (g : DAMaps Y Z) :
    (f.comp g).differential = f.differential.comp g + f.comp g.differential := by
  refine matrix_injective ?_
  simp only [matrix_differential, matrix_add, matrix_comp, map_boundary_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_assoc]
  have key : ∀ a b c d t : Matrix X.Gen Z.Gen (Convolution (PureElement m₁ k₁ S₁)
      (SliceAlgebra m₂ k₂ S₂)), t + t = 0 → a + c + (b + d) = a + (b + t) + (c + (t + d)) :=
    fun a b c d t h => by rw [show a + (b + t) + (c + (t + d)) = a + c + (b + d) + (t + t) by abel,
      h, add_zero]
  refine key _ _ _ _ _ ?_
  rw [← matrix_comp, ← matrix_comp, ← matrix_add]
  exact congrArg matrix (add_eq_zero_iff_eq_neg.2 (neg_eq_self _).symm)

/-- Morphisms of one degree add up. -/
theorem IsMorphism.add {d : ℤ} {f g : DAMaps X Y} (hf : f.IsMorphism d) (hg : g.IsMorphism d) :
    (f + g).IsMorphism d := fun x as y b hb => by
  have h : coeff (f x as y) b + coeff (g x as y) b ≠ 0 := hb
  by_cases h1 : coeff (f x as y) b = 0
  · exact hg x as y b fun h2 => h (by rw [h1, h2, add_zero])
  · exact hf x as y b h1

/-- Degrees add up in a composite. -/
theorem IsMorphism.comp {d e : ℤ} {f : DAMaps X Y} {g : DAMaps Y Z} (hf : f.IsMorphism d)
    (hg : g.IsMorphism e) : (f.comp g).IsMorphism (d + e) := fun x as z b hb => by
  have hb : coeff (∑ j ∈ Finset.range (as.length + 1), ∑ y : Y.Gen,
    f x (as.take j) y * g y (as.drop j) z) b ≠ 0 := hb
  rw [coeff_eq, map_sum, Finsupp.finsetSum_apply] at hb
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [map_sum, Finsupp.finsetSum_apply] at hj
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  obtain ⟨p, q, hp, hq, hm⟩ := exists_mul_of_coeff_ne_zero hy
  obtain ⟨h1, h2, h4, h5⟩ := hf x _ y p hp
  obtain ⟨h1', h2', h4', h5'⟩ := hg y _ z q hq
  have hs := List.take_append_drop j as
  refine ⟨⟨(PureElement.of_mul_eq_some hm).2.2.1.trans h1.1,
    (PureElement.of_mul_eq_some hm).2.2.2.1.trans h1'.2⟩, ?_, ?_, ?_⟩
  · rw [← hs]; exact composable_append h2 h2'
  · rw [PureElement.maslov_mul hm, ← hs]
    simp only [List.map_append, List.sum_append, List.length_append, Nat.cast_add]
    omega
  · rw [PureElement.alexander_mul hm, ← hs]
    simp only [List.map_append, List.sum_append]
    linarith

/-- The identity is a morphism. -/
theorem isMorphism_id (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) : (DAMaps.id X).IsMorphism 0 :=
  fun x as y b hb => by
    by_cases h : as = [] ∧ x = y
    · obtain ⟨rfl, rfl⟩ := h
      have hb' : coeff (basisElem (PureElement.idem (X.left x)) : SliceAlgebra m₂ k₂ S₂) b ≠ 0 :=
        fun h0 => hb ((congrArg (coeff · b) (if_pos ⟨rfl, rfl⟩)).trans h0)
      obtain rfl : b = PureElement.idem (X.left x) := by
        by_contra hne
        exact hb' (Finsupp.single_eq_of_ne hne)
      exact ⟨⟨rfl, rfl⟩, rfl, by simp [PureElement.idem_gradings],
        by simp [PureElement.idem_gradings]⟩
    · exact absurd (congrArg (coeff · b) (if_neg h)) hb

/-- The identity composed with maps whose outputs start at the states of the generators. -/
theorem id_comp {f : DAMaps X Y}
    (hf : ∀ x as y, ∀ b : PureElement m₂ k₂ S₂, coeff (f x as y) b ≠ 0 → b.left = X.left x) :
    (DAMaps.id X).comp f = f := by
  refine funext fun x => funext fun as => funext fun y => ?_
  show ∑ j ∈ Finset.range (as.length + 1), ∑ z : X.Gen,
    (if as.take j = [] ∧ x = z then basisElem (PureElement.idem (X.left x)) else 0) *
      f z (as.drop j) y = f x as y
  rw [Finset.sum_eq_single 0, Finset.sum_eq_single x]
  · simp only [List.take_zero, and_self, if_true, List.drop_zero]
    exact idem_mul_of_left (hf x as y)
  · exact fun z _ hz => by rw [if_neg fun h => hz h.2.symm, zero_mul]
  · exact fun h => absurd (Finset.mem_univ x) h
  · refine fun j hj hj0 => Finset.sum_eq_zero fun z _ => ?_
    rw [if_neg, zero_mul]
    rintro ⟨h, -⟩
    rcases List.take_eq_nil_iff.1 h with h | rfl
    · exact hj0 h
    · exact hj0 (by simpa using hj)
  · simp

/-- Maps whose outputs end at the states of the generators, composed with the identity. -/
theorem comp_id {f : DAMaps X Y}
    (hf : ∀ x as y, ∀ b : PureElement m₂ k₂ S₂, coeff (f x as y) b ≠ 0 → b.right = Y.left y) :
    f.comp (DAMaps.id Y) = f := by
  refine funext fun x => funext fun as => funext fun y => ?_
  show ∑ j ∈ Finset.range (as.length + 1), ∑ z : Y.Gen, f x (as.take j) z *
    (if as.drop j = [] ∧ z = y then basisElem (PureElement.idem (Y.left z)) else 0) = f x as y
  rw [Finset.sum_eq_single as.length, Finset.sum_eq_single y]
  · simp only [List.take_length, List.drop_length, and_self, if_true]
    exact mul_idem_of_right (hf x as y)
  · exact fun z _ hz => by rw [if_neg fun h => hz h.2, mul_zero]
  · exact fun h => absurd (Finset.mem_univ y) h
  · refine fun j hj hj0 => Finset.sum_eq_zero fun z _ => ?_
    rw [if_neg, mul_zero]
    rintro ⟨h, -⟩
    rw [List.drop_eq_nil_iff] at h
    have := Finset.mem_range.1 hj
    omega
  · simp

/-- The boundary of a function supported on the empty list, with closed value there. -/
theorem boundary_eq_zero {f : Convolution (PureElement m₁ k₁ S₁) (SliceAlgebra m₂ k₂ S₂)}
    (h0 : SliceAlgebra.differential (f []) = 0) (h : ∀ a r, f (a :: r) = 0) :
    Convolution.boundary f = 0 := funext fun as => by
  rw [Convolution.boundary_apply, extend_barD_congr mulCoef diffCoef f (fun _ => 0) h as]
  have hz : Coefficients.extend (fun _ => (0 : SliceAlgebra m₂ k₂ S₂))
      (barD mulCoef diffCoef as) = 0 := by
    simp [Coefficients.extend, Finsupp.linearCombination_apply]
  rw [hz, add_zero]
  cases as with
  | nil => exact h0
  | cons a r => rw [h]; exact map_zero _

/-- The values of the identity. -/
theorem id_apply (x : X.Gen) (as : List (PureElement m₁ k₁ S₁)) (y : X.Gen) :
    DAMaps.id X x as y =
      if as = [] ∧ x = y then basisElem (PureElement.idem (X.left x)) else 0 := rfl

/-- The identity is closed under the boundary of the convolution ring. -/
theorem map_boundary_id : (matrix (DAMaps.id X)).map Convolution.boundary = 0 := by
  refine funext fun x => funext fun y => ?_
  have h0 : SliceAlgebra.differential (DAMaps.id X x [] y) = 0 := by
    rw [id_apply]
    split_ifs
    · exact differential_idem _
    · exact map_zero _
  have h1 : ∀ a r, DAMaps.id X x (a :: r) y = 0 := fun a r => by
    rw [id_apply, if_neg fun h => List.cons_ne_nil a r h.1]
  exact boundary_eq_zero h0 h1

/-- The identity is a homomorphism. -/
theorem differential_id (hX : X.IsDABimodule) : (DAMaps.id X).differential = 0 := by
  refine matrix_injective ((matrix_differential _).trans ?_)
  rw [map_boundary_id, zero_add, ← matrix_comp, ← matrix_comp, ← matrix_add]
  refine congrArg matrix ?_
  rw [id_comp fun x as y b hb => (hX.outgoing x as y b hb).1,
    comp_id fun x as y b hb => (hX.outgoing x as y b hb).2]
  exact add_eq_zero_iff_eq_neg.2 (neg_eq_self _).symm

/-- The composite with zero. -/
theorem comp_zero (f : DAMaps X Y) : f.comp (0 : DAMaps Y Z) = 0 := by
  have h := comp_add f (0 : DAMaps Y Z) 0
  rw [add_zero] at h
  exact left_eq_add.1 h

/-- The composite of zero. -/
theorem zero_comp (g : DAMaps Y Z) : (0 : DAMaps X Y).comp g = 0 := by
  have h := add_comp (0 : DAMaps X Y) 0 g
  rw [add_zero] at h
  exact left_eq_add.1 h

/-- A difference is a sum. -/
theorem sub_eq_add (f g : DAMaps X Y) : f - g = f + g := by rw [sub_eq_add_neg, neg_eq_self]

/-- Homotopies compose: the case of one of the two composites. -/
theorem comp_homotopy {f : DAMaps X Y} {g : DAMaps Y X} {h : DAMaps X X} {f' : DAMaps Y Z}
    {g' : DAMaps Z Y} {k : DAMaps Y Y} (hf : f.IsMorphism 0) (hf0 : f.differential = 0)
    (hg0 : g.differential = 0) (hh : f.comp g - DAMaps.id X = h.differential)
    (hk : f'.comp g' - DAMaps.id Y = k.differential) :
    (f.comp f').comp (g'.comp g) - DAMaps.id X = (h + f.comp (k.comp g)).differential := by
  rw [sub_eq_add] at hh hk ⊢
  have hk' : f'.comp g' = k.differential + DAMaps.id Y := by
    rw [← hk, add_assoc, ← sub_eq_add (DAMaps.id Y), sub_self, add_zero]
  rw [differential_add, differential_comp, differential_comp, hf0, hg0, comp_zero, zero_comp,
    zero_add, add_zero, ← hh, comp_assoc, ← comp_assoc f', hk', add_comp, comp_add,
    ← comp_assoc f (DAMaps.id Y), comp_id fun x as y b hb => (hf x as y b hb).1.2]
  abel

end DAMaps

namespace DAHomotopyEquivalent

open DAMaps

/-- A type DA bimodule is homotopy equivalent to itself. -/
theorem refl (hX : X.IsDABimodule) : DAHomotopyEquivalent X X := by
  have h0 : (0 : DAMaps X X).IsMorphism 1 := fun _ _ _ _ hb => absurd rfl hb
  have h1 : (DAMaps.id X).comp (DAMaps.id X) - DAMaps.id X = (0 : DAMaps X X).differential := by
    rw [id_comp fun x as y b hb => (isMorphism_id X x as y b hb).1.1, sub_self, differential_zero]
  exact ⟨hX, hX, DAMaps.id X, DAMaps.id X, 0, 0, ⟨isMorphism_id X, differential_id hX⟩,
    ⟨isMorphism_id X, differential_id hX⟩, ⟨h0, h1⟩, h0, h1⟩

/-- A renaming of the generators is a homomorphism. -/
theorem differential_renaming (hY : Y.IsDABimodule) (e : X.Gen ≃ Y.Gen)
    (hop : ∀ g as h, Y.op (e g) as (e h) = X.op g as h) :
    DAMaps.differential (X := X) (Y := Y) (fun x as y => DAMaps.id Y (e x) as y) = 0 := by
  refine funext fun x => funext fun as => funext fun y => ?_
  refine Eq.trans ?_ (congrFun (congrFun (congrFun (differential_id hY) (e x)) as) y)
  refine congrArg (_ + ·) (congrArg (· + _) ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun x' _ => by rw [hop]

/-- Bimodules that differ in the names of their generators are homotopy equivalent. -/
theorem of_equiv (hX : X.IsDABimodule) (hY : Y.IsDABimodule) (e : X.Gen ≃ Y.Gen)
    (hleft : ∀ g, Y.left (e g) = X.left g) (hright : ∀ g, Y.right (e g) = X.right g)
    (hmas : ∀ g, Y.maslov (e g) = X.maslov g) (halex : ∀ g, Y.alexander (e g) = X.alexander g)
    (hop : ∀ g as h, Y.op (e g) as (e h) = X.op g as h) : DAHomotopyEquivalent X Y := by
  have hsymm : ∀ y, X.left (e.symm y) = Y.left y ∧ X.right (e.symm y) = Y.right y ∧
      X.maslov (e.symm y) = Y.maslov y ∧ X.alexander (e.symm y) = Y.alexander y := fun y => by
    rw [← hleft, ← hright, ← hmas, ← halex, e.apply_symm_apply]
    exact ⟨rfl, rfl, rfl, rfl⟩
  let f : DAMaps X Y := fun x as y => DAMaps.id Y (e x) as y
  let g : DAMaps Y X := fun y as x => DAMaps.id X (e.symm y) as x
  have hf : f.IsMorphism 0 := fun x as y b hb => by
    rw [← hleft, ← hright, ← hmas, ← halex]
    exact isMorphism_id Y (e x) as y b hb
  have hg : g.IsMorphism 0 := fun y as x b hb => by
    obtain ⟨h1, h2, h3, h4⟩ := hsymm y
    rw [← h1, ← h2, ← h3, ← h4]
    exact isMorphism_id X (e.symm y) as x b hb
  have h0 : f.comp g = DAMaps.id X := funext fun x => funext fun as => funext fun x' =>
    (congrFun (congrFun (congrFun (id_comp fun y as x b hb => (hg y as x b hb).1.1) (e x)) as)
      x').trans (congrArg (DAMaps.id X · as x') (e.symm_apply_apply x))
  have h1 : g.comp f = DAMaps.id Y := funext fun y => funext fun as => funext fun y' =>
    (congrFun (congrFun (congrFun (id_comp fun x as y b hb => (hf x as y b hb).1.1) (e.symm y)) as)
      y').trans (congrArg (DAMaps.id Y · as y') (e.apply_symm_apply y))
  exact ⟨hX, hY, f, g, 0, 0, ⟨hf, differential_renaming hY e hop⟩, ⟨hg,
    differential_renaming hX e.symm fun g as h => by
      rw [← hop, e.apply_symm_apply, e.apply_symm_apply]⟩,
    ⟨fun _ _ _ _ hb => absurd rfl hb, by rw [h0, sub_self, differential_zero]⟩,
    fun _ _ _ _ hb => absurd rfl hb, by rw [h1, sub_self, differential_zero]⟩

/-- Homotopy equivalence is symmetric. -/
theorem symm (h : DAHomotopyEquivalent X Y) : DAHomotopyEquivalent Y X := by
  obtain ⟨hX, hY, f, g, h, h', hf, hg, hh, hh'⟩ := h
  exact ⟨hY, hX, g, f, h', h, hg, hf, hh', hh⟩

/-- Homotopy equivalence is transitive. -/
theorem trans (hXY : DAHomotopyEquivalent X Y) (hYZ : DAHomotopyEquivalent Y Z) :
    DAHomotopyEquivalent X Z := by
  obtain ⟨hX, hY, f, g, h, h', ⟨hf, hf0⟩, ⟨hg, hg0⟩, ⟨hh, hhd⟩, hh', hhd'⟩ := hXY
  obtain ⟨-, hZ, p, q, k, k', ⟨hp, hp0⟩, ⟨hq, hq0⟩, ⟨hk, hkd⟩, hk', hkd'⟩ := hYZ
  refine ⟨hX, hZ, f.comp p, q.comp g, h + f.comp (k.comp g), k' + q.comp (h'.comp p),
    ⟨hf.comp hp, ?_⟩, ⟨hq.comp hg, ?_⟩, ⟨hh.add (hf.comp (hk.comp hg)), ?_⟩,
    hk'.add (hq.comp (hh'.comp hp)), ?_⟩
  · rw [differential_comp, hf0, hp0, zero_comp, comp_zero, add_zero]
  · rw [differential_comp, hg0, hq0, zero_comp, comp_zero, add_zero]
  · exact comp_homotopy hf hf0 hg0 hhd hkd
  · exact comp_homotopy hq hq0 hp0 hkd' hhd'

end DAHomotopyEquivalent

end FurtherTheory
