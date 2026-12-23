/-
A Pieri system from a tower of objects on which the Hecke algebras act.
-/
import Canon.Lemmas.Hecke.Seminormal.MatUnitTower
import Canon.Lemmas.KazhdanWenzl.PieriSystem
import Canon.Lemmas.Young.Reading
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# The Pieri system of a Hecke tower

Let `X` be an object of a `k`-linear monoidal category in which idempotents split. A *Hecke
tower* for `X` (`KazhdanWenzl.HeckeTower ht n X`) is a sequence of objects `obj m` with
`obj 0 ≅ 𝟙`, `obj (m + 1) ≅ obj m ⊗ X` and `obj m ⊗ X ≅ X ⊗ obj m`, with surjective
homomorphisms from the Hecke algebras on `m` strands, with an admissible parameter, onto the
endomorphism algebras of the `obj m`, compatible with the inclusions of the Hecke algebras and
with the isomorphisms `obj m ⊗ X ≅ X ⊗ obj m`, and whose kernels consist of the elements whose
seminormal matrices vanish on the tableaux with at most `n` rows. The example is the tower of
the tensor powers of the vector comodule of the quantum group of `SL_n`.

* `HeckeTower.T l`: the image of the diagonal matrix unit of a standard tableau of shape `l`,
  for a Young diagram `l` with at most `n` rows, with its inclusion `HeckeTower.ι l` and its
  projection `HeckeTower.p l`.
* `HeckeTower.pieri`: these objects form a Pieri system for `X`, with the Young diagrams with
  at most `n` rows as labels and inclusion of diagrams as the relation.
* `HeckeTower.sum_tabProj_comp_tabIncl`: `obj m` is the direct sum of the objects
  `T (shape of U)` over the standard tableaux `U` with `m` cells and at most `n` rows.
* `HeckeTower.exists_iso_T_of_retract`: a simple object that is a retract of `obj m` is
  isomorphic to some `T l`.
-/

namespace HeckeAlgebraB.ContentRep

open YoungDiagram

variable {R : Type*} [CommRing R] {m : ℕ} {t : Rˣ}

open Classical in
/-- The seminormal matrix of a matrix unit, entry by entry. -/
theorem seminormalRep_matUnit_apply (ht : Admissible t) (U V A B : Std m) :
    seminormalRep ht m (matUnit ht U V) A B =
      if U.shape = V.shape ∧ U = A ∧ V = B then 1 else 0 := by
  by_cases h : U.shape = V.shape
  · rw [seminormalRep_matUnit ht h, Matrix.single_apply]
    simp [h]
  · rw [matUnit_of_shape_ne ht h, map_zero, if_neg fun h' => h h'.1]
    rfl

/-- A matrix unit absorbs, on the left, the diagonal matrix unit of the truncation of its row
tableau. -/
theorem incl_matUnit_self_mul_matUnit (ht : Admissible t) (S A : Std (m + 1)) :
    incl ((t : R) - 1) (t : R) (Nat.le_succ m) (matUnit ht S.trunc S.trunc) * matUnit ht S A =
      matUnit ht S A := by
  classical
  by_cases h : S.shape = A.shape
  · rw [incl_matUnit_self, Finset.sum_mul, Finset.sum_eq_single S]
    · rw [matUnit_mul_matUnit ht rfl h, if_pos rfl]
    · intro S' _ hS'
      rw [matUnit_mul_matUnit ht rfl h, if_neg hS']
    · intro hS
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ S, (rfl : S.trunc = S.trunc)⟩) hS
  · rw [matUnit_of_shape_ne ht h, mul_zero]

end HeckeAlgebraB.ContentRep

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory YoungDiagram HeckeAlgebraB HeckeAlgebraB.ContentRep

universe v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A Hecke tower for an object `X` of a `k`-linear monoidal category: objects `obj m` with
`obj 0 ≅ 𝟙`, `obj (m + 1) ≅ obj m ⊗ X` and isomorphisms `obj m ⊗ X ≅ X ⊗ obj m`; homomorphisms
`π m` from the Hecke algebras with the admissible parameter `t` onto the endomorphism algebras
of the `obj m`, such that the inclusion of the Hecke algebra on `m` strands into the next one
corresponds to tensoring with `X` on the right, such that the isomorphisms
`obj m ⊗ X ≅ X ⊗ obj m` commute with the actions of the Hecke algebra on `m` strands, and such
that `π m` kills exactly the elements whose seminormal matrices vanish between the standard
tableaux with at most `n` rows. -/
structure HeckeTower {t : kˣ} (ht : Admissible t) (n : ℕ) (X : C) where
  /-- The objects of the tower. -/
  obj : ℕ → C
  /-- The object of level `0` is the unit object. -/
  zeroIso : obj 0 ≅ 𝟙_ C
  /-- The object of level `m + 1` is the object of level `m` tensored with `X`. -/
  succIso : ∀ m, obj (m + 1) ≅ obj m ⊗ X
  /-- `X` commutes with the objects of the tower up to isomorphism. -/
  swap : ∀ m, obj m ⊗ X ≅ X ⊗ obj m
  /-- The action of the Hecke algebra on `m` strands on the object of level `m`. -/
  π : ∀ m, HeckeAlgebraB k ((t : k) - 1) t m →ₐ[k] End (obj m)
  π_incl : ∀ m h, π (m + 1) (incl ((t : k) - 1) (t : k) (Nat.le_succ m) h) =
    (succIso m).hom ≫ (π m h : obj m ⟶ obj m) ▷ X ≫ (succIso m).inv
  π_swap : ∀ m h, (π m h : obj m ⟶ obj m) ▷ X ≫ (swap m).hom =
    (swap m).hom ≫ X ◁ (π m h : obj m ⟶ obj m)
  π_surjective : ∀ m, Function.Surjective (π m)
  π_eq_zero_iff : ∀ m x, π m x = 0 ↔
    ∀ U V : Std m, U.shape.colLen 0 ≤ n → seminormalRep ht m x U V = 0

namespace YDn

variable {n m : ℕ}

/-- A standard tableau of a given shape with at most `n` rows, chosen once and for all. -/
noncomputable def tab (l : YDn n m) : Std m :=
  (exists_std_rowReading l.1 l.2.1).choose

theorem shape_tab (l : YDn n m) : (tab l).shape = l.1 :=
  (exists_std_rowReading l.1 l.2.1).choose_spec.1

/-- The shape of a standard tableau with at most `n` rows, as a label. -/
def ofStd (U : Std m) (hU : U.shape.colLen 0 ≤ n) : YDn n m :=
  ⟨U.shape, U.card_shape, hU⟩

theorem shape_tab_ofStd (U : Std m) (hU : U.shape.colLen 0 ≤ n) :
    (tab (ofStd U hU)).shape = U.shape :=
  shape_tab _

/-- The empty diagram, the only label of level `0`. -/
def bot (n : ℕ) : YDn n 0 :=
  ⟨⊥, card_bot, by
    have h : ((n, 0) : ℕ × ℕ) ∉ (⊥ : YoungDiagram) := notMem_bot _
    rw [mem_iff_lt_colLen] at h
    omega⟩

theorem eq_bot (l : YDn n 0) : l = bot n :=
  Subtype.ext (eq_bot_of_card_eq_zero l.2.1)

theorem covBy_of_edge {l : YDn n m} {j : YDn n (m + 1)} (he : YDn.edge n m l j) :
    (tab l).shape ⋖ j.1 := by
  rw [shape_tab, covBy_iff]
  exact ⟨he, by rw [show j.1.card = m + 1 from j.2.1, show l.1.card = m from l.2.1]⟩

/-- The standard tableau of shape `j` that extends the chosen tableau of shape `l`, for an
edge from `l` to `j`. -/
noncomputable def succTab (l : YDn n m) (j : YDn n (m + 1)) (he : YDn.edge n m l j) :
    Std (m + 1) :=
  (tab l).snoc (covBy_of_edge he)

theorem trunc_succTab (l : YDn n m) (j : YDn n (m + 1)) (he : YDn.edge n m l j) :
    (succTab l j he).trunc = tab l :=
  Std.trunc_snoc _ _

theorem shape_succTab (l : YDn n m) (j : YDn n (m + 1)) (he : YDn.edge n m l j) :
    (succTab l j he).shape = j.1 :=
  Std.shape_snoc _ _

theorem succTab_eq {l : YDn n m} {S : Std (m + 1)} (hS : S.trunc = tab l)
    (hn : S.shape.colLen 0 ≤ n) (he : YDn.edge n m l (ofStd S hn)) :
    succTab l (ofStd S hn) he = S := by
  have key : ∀ (U : Std m) (hU : U = S.trunc) (h : U.shape ⋖ S.shape), U.snoc h = S := by
    rintro U rfl h
    exact Std.snoc_trunc S
  exact key _ hS.symm _

theorem edge_ofStd {l : YDn n m} {S : Std (m + 1)} (hS : S.trunc = tab l)
    (hn : S.shape.colLen 0 ≤ n) : YDn.edge n m l (ofStd S hn) := by
  change l.1 ≤ S.shape
  rw [← shape_tab l, ← hS]
  exact S.shape_trunc_covBy.le

end YDn

namespace HeckeTower

variable {t : kˣ} {ht : Admissible t} {n : ℕ} {X : C} (W : HeckeTower ht n X)

theorem π_mul (m : ℕ) (x y : HeckeAlgebraB k ((t : k) - 1) t m) :
    (W.π m (x * y) : W.obj m ⟶ W.obj m) = W.π m y ≫ W.π m x := by
  rw [map_mul]
  rfl

theorem π_one (m : ℕ) : (W.π m 1 : W.obj m ⟶ W.obj m) = 𝟙 (W.obj m) := by
  rw [map_one]
  rfl

/-- The morphism of the matrix unit from the tableau `U` to the tableau `V`. -/
noncomputable def mor {m : ℕ} (U V : Std m) : W.obj m ⟶ W.obj m :=
  W.π m (matUnit ht V U)

theorem mor_comp_mor {m : ℕ} {U V V' A : Std m} (h₁ : U.shape = V.shape)
    (h₂ : V'.shape = A.shape) [Decidable (V = V')] :
    W.mor U V ≫ W.mor V' A = if V = V' then W.mor U A else 0 := by
  rw [mor, mor, ← W.π_mul, matUnit_mul_matUnit ht h₂.symm h₁.symm]
  by_cases h : V = V'
  · rw [if_pos h, if_pos h.symm]
    rfl
  · rw [if_neg h, if_neg fun h' => h h'.symm, map_zero]

@[reassoc]
theorem mor_comp_mor_self {m : ℕ} {U V A : Std m} (h₁ : U.shape = V.shape)
    (h₂ : V.shape = A.shape) : W.mor U V ≫ W.mor V A = W.mor U A := by
  classical
  rw [W.mor_comp_mor h₁ h₂, if_pos rfl]

theorem mor_eq_zero_of_shape_ne {m : ℕ} {U V : Std m} (h : U.shape ≠ V.shape) :
    W.mor U V = 0 := by
  rw [mor, matUnit_of_shape_ne ht fun h' => h h'.symm, map_zero]

/-- The morphisms of the matrix units of the tableaux with more than `n` rows vanish. -/
theorem mor_eq_zero {m : ℕ} {U : Std m} (V : Std m) (hU : n < U.shape.colLen 0) :
    W.mor U V = 0 := by
  classical
  change W.π m (matUnit ht V U) = 0
  rw [W.π_eq_zero_iff]
  intro A B hA
  rw [seminormalRep_matUnit_apply, if_neg]
  rintro ⟨h1, rfl, rfl⟩
  rw [h1] at hA
  omega

/-- The idempotent of a tableau with at most `n` rows is not zero. -/
theorem mor_self_ne_zero {m : ℕ} {U : Std m} (hU : U.shape.colLen 0 ≤ n) : W.mor U U ≠ 0 := by
  classical
  intro h
  have h1 := (W.π_eq_zero_iff m (matUnit ht U U)).1 h U U hU
  rw [seminormalRep_matUnit_apply, if_pos ⟨rfl, rfl, rfl⟩] at h1
  exact one_ne_zero h1

/-- Cutting the morphism of an element of the Hecke algebra by two idempotents of tableaux
leaves a multiple of the morphism of a matrix unit. -/
theorem mor_comp_π_comp_mor {m : ℕ} (x : HeckeAlgebraB k ((t : k) - 1) t m) (U V : Std m) :
    W.mor U U ≫ (W.π m x : W.obj m ⟶ W.obj m) ≫ W.mor V V =
      seminormalRep ht m x V U • W.mor U V := by
  rw [mor, mor, ← W.π_mul, ← W.π_mul, matUnit_mul_mul_matUnit ht rfl rfl, map_smul]
  rfl

theorem sum_mor_self (m : ℕ) : ∑ U : Std m, W.mor U U = 𝟙 (W.obj m) := by
  have h := congrArg (W.π m) (sum_matUnit_self ht m)
  rw [map_sum] at h
  exact h.trans (W.π_one m)

/-- The idempotent of a tableau, tensored with `X`, is the sum of the idempotents of the
tableaux that extend it. -/
theorem succIso_mor_self {m : ℕ} (U : Std m) [DecidableEq (Std m)] :
    (W.succIso m).hom ≫ W.mor U U ▷ X ≫ (W.succIso m).inv =
      ∑ S : Std (m + 1), if S.trunc = U then W.mor S S else 0 := by
  rw [mor, ← W.π_incl, incl_matUnit_self, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1

theorem mor_comp_succIso {m : ℕ} (A S : Std (m + 1)) :
    W.mor A S ≫ (W.succIso m).hom ≫ W.mor S.trunc S.trunc ▷ X ≫ (W.succIso m).inv =
      W.mor A S := by
  rw [mor, mor, ← W.π_incl, ← W.π_mul, incl_matUnit_self_mul_matUnit]

section Split

variable [IsIdempotentComplete C] {m : ℕ}

omit [IsIdempotentComplete C] in
theorem mor_tab_comp_mor_tab (l : YDn n m) :
    W.mor (YDn.tab l) (YDn.tab l) ≫ W.mor (YDn.tab l) (YDn.tab l) =
      W.mor (YDn.tab l) (YDn.tab l) :=
  W.mor_comp_mor_self rfl rfl

/-- The object of a Young diagram `l` with at most `n` rows: the image of the idempotent of the
chosen standard tableau of shape `l`. -/
noncomputable def T (l : YDn n m) : C :=
  (IsIdempotentComplete.idempotents_split _ _ (W.mor_tab_comp_mor_tab l)).choose

/-- The inclusion of the object of a diagram into the object of its level. -/
noncomputable def ι (l : YDn n m) : W.T l ⟶ W.obj m :=
  (IsIdempotentComplete.idempotents_split _ _ (W.mor_tab_comp_mor_tab l)).choose_spec.choose

/-- The projection of the object of a level onto the object of a diagram. -/
noncomputable def p (l : YDn n m) : W.obj m ⟶ W.T l :=
  (IsIdempotentComplete.idempotents_split _ _
    (W.mor_tab_comp_mor_tab l)).choose_spec.choose_spec.choose

@[reassoc]
theorem ι_p (l : YDn n m) : W.ι l ≫ W.p l = 𝟙 (W.T l) :=
  (IsIdempotentComplete.idempotents_split _ _
    (W.mor_tab_comp_mor_tab l)).choose_spec.choose_spec.choose_spec.1

/-- The object of a diagram is the image of the idempotent of its chosen tableau. -/
@[reassoc]
theorem p_ι (l : YDn n m) : W.p l ≫ W.ι l = W.mor (YDn.tab l) (YDn.tab l) :=
  (IsIdempotentComplete.idempotents_split _ _
    (W.mor_tab_comp_mor_tab l)).choose_spec.choose_spec.choose_spec.2

/-- The same, in terms of the action of the Hecke algebra. -/
theorem p_ι_eq_π (l : YDn n m) :
    W.p l ≫ W.ι l = W.π m (matUnit ht (YDn.tab l) (YDn.tab l)) :=
  W.p_ι l

@[reassoc]
theorem ι_mor (l : YDn n m) : W.ι l ≫ W.mor (YDn.tab l) (YDn.tab l) = W.ι l := by
  rw [← W.p_ι, W.ι_p_assoc]

@[reassoc]
theorem mor_p (l : YDn n m) : W.mor (YDn.tab l) (YDn.tab l) ≫ W.p l = W.p l := by
  rw [← W.p_ι, Category.assoc, W.ι_p, Category.comp_id]

/-- A morphism between the objects of two diagrams of the same level is a multiple of the
morphism of a matrix unit. -/
theorem exists_eq_smul_mor (l l' : YDn n m) (f : W.T l ⟶ W.T l') :
    ∃ c : k, f = c • (W.ι l ≫ W.mor (YDn.tab l) (YDn.tab l') ≫ W.p l') := by
  obtain ⟨h, hh⟩ := W.π_surjective m (W.p l ≫ f ≫ W.ι l')
  refine ⟨seminormalRep ht m h (YDn.tab l') (YDn.tab l), ?_⟩
  have h1 : W.p l ≫ f ≫ W.ι l' =
      seminormalRep ht m h (YDn.tab l') (YDn.tab l) • W.mor (YDn.tab l) (YDn.tab l') := by
    rw [← W.mor_comp_π_comp_mor, hh, Category.assoc, Category.assoc, W.ι_mor, W.mor_p_assoc]
  calc f = W.ι l ≫ (W.p l ≫ f ≫ W.ι l') ≫ W.p l' := by
        rw [Category.assoc, Category.assoc, W.ι_p, Category.comp_id, W.ι_p_assoc]
    _ = _ := by
        rw [h1, Linear.smul_comp, Linear.comp_smul]

/-- There are no nonzero morphisms between the objects of two different diagrams of the same
level. -/
theorem eq_zero_of_ne {l l' : YDn n m} (hll' : l ≠ l') (f : W.T l ⟶ W.T l') : f = 0 := by
  obtain ⟨c, rfl⟩ := W.exists_eq_smul_mor l l' f
  rw [W.mor_eq_zero_of_shape_ne, Limits.zero_comp, Limits.comp_zero, smul_zero]
  rw [YDn.shape_tab, YDn.shape_tab]
  exact fun h => hll' (Subtype.ext h)

/-- The endomorphisms of the object of a diagram are scalars. -/
theorem exists_eq_smul_id (l : YDn n m) (f : W.T l ⟶ W.T l) : ∃ c : k, f = c • 𝟙 (W.T l) := by
  obtain ⟨c, rfl⟩ := W.exists_eq_smul_mor l l f
  exact ⟨c, by rw [W.mor_p, W.ι_p]⟩

/-- The object of a diagram with at most `n` rows is not zero. -/
theorem id_T_ne_zero (l : YDn n m) : 𝟙 (W.T l) ≠ 0 := by
  intro h
  apply W.mor_self_ne_zero (U := YDn.tab l) (by rw [YDn.shape_tab]; exact l.2.2)
  rw [← W.p_ι, ← Category.comp_id (W.p l), h, Limits.comp_zero, Limits.zero_comp]

/-- `X` commutes with the object of a diagram up to isomorphism. -/
noncomputable def swapT (l : YDn n m) : X ⊗ W.T l ≅ W.T l ⊗ X where
  hom := X ◁ W.ι l ≫ (W.swap m).inv ≫ W.p l ▷ X
  inv := W.ι l ▷ X ≫ (W.swap m).hom ≫ X ◁ W.p l
  hom_inv_id := by
    have h : W.p l ▷ X ≫ W.ι l ▷ X ≫ (W.swap m).hom =
        (W.swap m).hom ≫ X ◁ (W.p l ≫ W.ι l) := by
      rw [← comp_whiskerRight_assoc, W.p_ι_eq_π, W.π_swap, ← W.p_ι_eq_π]
    simp only [Category.assoc]
    rw [reassoc_of% h, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
      Category.assoc, W.ι_p, Category.comp_id, W.ι_p, whiskerLeft_id]
  inv_hom_id := by
    have h : (W.swap m).hom ≫ X ◁ W.p l ≫ X ◁ W.ι l ≫ (W.swap m).inv =
        (W.p l ≫ W.ι l) ▷ X := by
      rw [← whiskerLeft_comp_assoc, W.p_ι_eq_π, ← Category.assoc, ← W.π_swap, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    simp only [Category.assoc]
    rw [reassoc_of% h, ← comp_whiskerRight, ← comp_whiskerRight, Category.assoc, W.ι_p,
      Category.comp_id, W.ι_p, id_whiskerRight]

/-- The object of the empty diagram is the unit object. -/
noncomputable def unitIso : W.T (YDn.bot n) ≅ 𝟙_ C :=
  { hom := W.ι (YDn.bot n)
    inv := W.p (YDn.bot n)
    hom_inv_id := W.ι_p _
    inv_hom_id := by
      rw [W.p_ι, ← W.sum_mor_self 0, Fintype.sum_unique]
      exact congrArg (fun U => W.mor U U) (Subsingleton.elim _ _) } ≪≫ W.zeroIso

open Classical in
/-- The inclusion of the object of `j` into the object of `l` tensored with `X`, for an edge
from `l` to `j`; zero otherwise. -/
noncomputable def inclR (l : YDn n m) (j : YDn n (m + 1)) : W.T j ⟶ W.T l ⊗ X :=
  if he : YDn.edge n m l j then
    W.ι j ≫ W.mor (YDn.tab j) (YDn.succTab l j he) ≫ (W.succIso m).hom ≫ W.p l ▷ X
  else 0

open Classical in
/-- The projection of the object of `l` tensored with `X` onto the object of `j`, for an edge
from `l` to `j`; zero otherwise. -/
noncomputable def projR (l : YDn n m) (j : YDn n (m + 1)) : W.T l ⊗ X ⟶ W.T j :=
  if he : YDn.edge n m l j then
    W.ι l ▷ X ≫ (W.succIso m).inv ≫ W.mor (YDn.succTab l j he) (YDn.tab j) ≫ W.p j
  else 0

theorem inclR_projR (l : YDn n m) (j : YDn n (m + 1)) (he : YDn.edge n m l j) :
    W.inclR l j ≫ W.projR l j = 𝟙 (W.T j) := by
  rw [inclR, projR, dif_pos he, dif_pos he]
  have h1 : W.p l ▷ X ≫ W.ι l ▷ X =
      W.mor (YDn.succTab l j he).trunc (YDn.succTab l j he).trunc ▷ X := by
    rw [← comp_whiskerRight, W.p_ι, YDn.trunc_succTab]
  have h2 := W.mor_comp_succIso (YDn.tab j) (YDn.succTab l j he)
  have h3 : W.mor (YDn.tab j) (YDn.succTab l j he) ≫ W.mor (YDn.succTab l j he) (YDn.tab j) =
      W.mor (YDn.tab j) (YDn.tab j) :=
    W.mor_comp_mor_self (by rw [YDn.shape_tab, YDn.shape_succTab])
      (by rw [YDn.shape_tab, YDn.shape_succTab])
  calc (W.ι j ≫ W.mor (YDn.tab j) (YDn.succTab l j he) ≫ (W.succIso m).hom ≫ W.p l ▷ X) ≫
        W.ι l ▷ X ≫ (W.succIso m).inv ≫ W.mor (YDn.succTab l j he) (YDn.tab j) ≫ W.p j
      = W.ι j ≫ (W.mor (YDn.tab j) (YDn.succTab l j he) ≫ (W.succIso m).hom ≫
          (W.p l ▷ X ≫ W.ι l ▷ X) ≫ (W.succIso m).inv) ≫
          W.mor (YDn.succTab l j he) (YDn.tab j) ≫ W.p j := by
        simp only [Category.assoc]
    _ = W.ι j ≫ (W.mor (YDn.tab j) (YDn.succTab l j he) ≫
          W.mor (YDn.succTab l j he) (YDn.tab j)) ≫ W.p j := by
        rw [h1, h2, Category.assoc]
    _ = 𝟙 _ := by
        rw [h3, W.ι_mor_assoc, W.ι_p]

theorem inclR_eq_zero (l : YDn n m) (j : YDn n (m + 1)) (he : ¬ YDn.edge n m l j) :
    W.inclR l j = 0 :=
  dif_neg he

theorem projR_eq_zero (l : YDn n m) (j : YDn n (m + 1)) (he : ¬ YDn.edge n m l j) :
    W.projR l j = 0 :=
  dif_neg he

omit [IsIdempotentComplete C] in
open Classical in
/-- The idempotents of the extensions of the chosen tableau of `l` with at most `n` rows add
up to the idempotent of `l` tensored with `X`. -/
theorem sum_mor_succTab (l : YDn n m) :
    (∑ j : YDn n (m + 1), if he : YDn.edge n m l j then
        W.mor (YDn.succTab l j he) (YDn.succTab l j he) else 0) =
      (W.succIso m).hom ≫ W.mor (YDn.tab l) (YDn.tab l) ▷ X ≫ (W.succIso m).inv := by
  rw [W.succIso_mor_self]
  have hL : (∑ j : YDn n (m + 1), if he : YDn.edge n m l j then
        W.mor (YDn.succTab l j he) (YDn.succTab l j he) else 0) =
      ∑ j ∈ Finset.univ.filter fun j : YDn n (m + 1) => YDn.edge n m l j,
        if he : YDn.edge n m l j then
          W.mor (YDn.succTab l j he) (YDn.succTab l j he) else 0 :=
    (Finset.sum_filter_of_ne fun j _ hj => by
      by_contra he
      exact hj (dif_neg he)).symm
  have hR : (∑ S : Std (m + 1), if S.trunc = YDn.tab l then W.mor S S else 0) =
      ∑ S ∈ Finset.univ.filter fun S : Std (m + 1) =>
        S.trunc = YDn.tab l ∧ S.shape.colLen 0 ≤ n, W.mor S S := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases h1 : S.trunc = YDn.tab l
    · by_cases h2 : S.shape.colLen 0 ≤ n
      · rw [if_pos h1, if_pos ⟨h1, h2⟩]
      · rw [if_pos h1, if_neg fun h => h2 h.2, W.mor_eq_zero S (by omega)]
    · rw [if_neg h1, if_neg fun h => h1 h.1]
  rw [hL, hR]
  refine Finset.sum_bij (fun j hj => YDn.succTab l j (Finset.mem_filter.1 hj).2) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, YDn.trunc_succTab l j _, by
      rw [YDn.shape_succTab]
      exact j.2.2⟩
  · intro j hj j' hj' h
    apply Subtype.ext
    rw [← YDn.shape_succTab l j (Finset.mem_filter.1 hj).2,
      ← YDn.shape_succTab l j' (Finset.mem_filter.1 hj').2, h]
  · intro S hS
    obtain ⟨-, hS1, hS2⟩ := Finset.mem_filter.1 hS
    exact ⟨YDn.ofStd S hS2, Finset.mem_filter.2 ⟨Finset.mem_univ _, YDn.edge_ofStd hS1 hS2⟩,
      YDn.succTab_eq hS1 hS2 _⟩
  · intro j hj
    exact dif_pos (Finset.mem_filter.1 hj).2

theorem sum_projR_inclR [MonoidalPreadditive C] (l : YDn n m) :
    ∑ j, W.projR l j ≫ W.inclR l j = 𝟙 (W.T l ⊗ X) := by
  classical
  have hterm : ∀ j : YDn n (m + 1), W.projR l j ≫ W.inclR l j =
      W.ι l ▷ X ≫ (W.succIso m).inv ≫ (if he : YDn.edge n m l j then
        W.mor (YDn.succTab l j he) (YDn.succTab l j he) else 0) ≫
          (W.succIso m).hom ≫ W.p l ▷ X := by
    intro j
    by_cases he : YDn.edge n m l j
    · rw [projR, inclR, dif_pos he, dif_pos he, dif_pos he]
      have h3 : W.mor (YDn.succTab l j he) (YDn.tab j) ≫ W.mor (YDn.tab j) (YDn.tab j) ≫
          W.mor (YDn.tab j) (YDn.succTab l j he) =
            W.mor (YDn.succTab l j he) (YDn.succTab l j he) := by
        rw [W.mor_comp_mor_self rfl (by rw [YDn.shape_tab, YDn.shape_succTab]),
          W.mor_comp_mor_self (by rw [YDn.shape_tab, YDn.shape_succTab])
            (by rw [YDn.shape_tab, YDn.shape_succTab])]
      simp only [Category.assoc]
      rw [W.p_ι_assoc, reassoc_of% h3]
    · rw [W.projR_eq_zero l j he, dif_neg he]
      simp
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Preadditive.comp_sum, ← Preadditive.comp_sum,
    ← Preadditive.sum_comp, W.sum_mor_succTab]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← comp_whiskerRight, ← comp_whiskerRight, W.mor_p, W.ι_p, id_whiskerRight]

/-- **The Pieri system of a Hecke tower.** The images `T l` of the idempotents of the standard
tableaux, for the Young diagrams `l` with at most `n` rows, form a Pieri system for `X`:
`T l ⊗ X` and `X ⊗ T l` are the direct sums of the `T j` over the diagrams `j` with at most `n`
rows obtained from `l` by adding a box. -/
noncomputable def pieri [MonoidalPreadditive C] : PieriSystem k X (YDn n) (YDn.edge n) where
  T := fun _ l => W.T l
  orth := fun _ _ _ hll' => ⟨fun f g => by rw [W.eq_zero_of_ne hll' f, W.eq_zero_of_ne hll' g]⟩
  scalar := fun _ l f => W.exists_eq_smul_id l f
  ne_zero := fun _ l => W.id_T_ne_zero l
  root := YDn.bot n
  root_unique := YDn.eq_bot
  unitIso := W.unitIso
  inclR := fun l j => W.inclR l j
  projR := fun l j => W.projR l j
  inclR_projR := fun l j he => W.inclR_projR l j he
  inclR_eq_zero := fun l j he => W.inclR_eq_zero l j he
  projR_eq_zero := fun l j he => W.projR_eq_zero l j he
  sum_projR_inclR := fun l => W.sum_projR_inclR l
  inclL := fun l j => W.inclR l j ≫ (W.swapT l).inv
  projL := fun l j => (W.swapT l).hom ≫ W.projR l j
  inclL_projL := fun l j he => by
    rw [Category.assoc, Iso.inv_hom_id_assoc, W.inclR_projR l j he]
  inclL_eq_zero := fun l j he => by rw [W.inclR_eq_zero l j he, Limits.zero_comp]
  projL_eq_zero := fun l j he => by rw [W.projR_eq_zero l j he, Limits.comp_zero]
  sum_projL_inclL := fun l => by
    have h : ∀ j : YDn n _, ((W.swapT l).hom ≫ W.projR l j) ≫ W.inclR l j ≫ (W.swapT l).inv =
        (W.swapT l).hom ≫ (W.projR l j ≫ W.inclR l j) ≫ (W.swapT l).inv := by
      intro j
      simp only [Category.assoc]
    rw [Finset.sum_congr rfl fun j _ => h j, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      W.sum_projR_inclR, Category.id_comp, Iso.hom_inv_id]

/-- The inclusion into `obj m` of the summand of a standard tableau `U` with at most `n` rows,
a copy of the object of the shape of `U`. -/
noncomputable def tabIncl (U : Std m) (hU : U.shape.colLen 0 ≤ n) :
    W.T (YDn.ofStd U hU) ⟶ W.obj m :=
  W.ι (YDn.ofStd U hU) ≫ W.mor (YDn.tab (YDn.ofStd U hU)) U

/-- The projection of `obj m` onto the summand of a standard tableau `U` with at most `n`
rows. -/
noncomputable def tabProj (U : Std m) (hU : U.shape.colLen 0 ≤ n) :
    W.obj m ⟶ W.T (YDn.ofStd U hU) :=
  W.mor U (YDn.tab (YDn.ofStd U hU)) ≫ W.p (YDn.ofStd U hU)

theorem tabIncl_comp_tabProj (U : Std m) (hU : U.shape.colLen 0 ≤ n) :
    W.tabIncl U hU ≫ W.tabProj U hU = 𝟙 _ := by
  rw [tabIncl, tabProj, Category.assoc,
    W.mor_comp_mor_self_assoc (YDn.shape_tab_ofStd U hU) (YDn.shape_tab_ofStd U hU).symm,
    W.mor_p, W.ι_p]

/-- The summand of a tableau is the image of its idempotent. -/
theorem tabProj_comp_tabIncl (U : Std m) (hU : U.shape.colLen 0 ≤ n) :
    W.tabProj U hU ≫ W.tabIncl U hU = W.mor U U := by
  rw [tabIncl, tabProj, Category.assoc, W.p_ι_assoc,
    W.mor_comp_mor_self rfl (YDn.shape_tab_ofStd U hU),
    W.mor_comp_mor_self (YDn.shape_tab_ofStd U hU).symm (YDn.shape_tab_ofStd U hU)]

/-- **The object of a level is the direct sum of the summands of the standard tableaux with at
most `n` rows.** -/
theorem sum_tabProj_comp_tabIncl (m : ℕ) :
    ∑ U : {U : Std m // U.shape.colLen 0 ≤ n}, W.tabProj U.1 U.2 ≫ W.tabIncl U.1 U.2 =
      𝟙 (W.obj m) := by
  classical
  rw [Finset.sum_congr rfl fun U _ => W.tabProj_comp_tabIncl U.1 U.2, ← W.sum_mor_self m,
    ← Finset.sum_subtype (Finset.univ.filter fun U : Std m => U.shape.colLen 0 ≤ n)
      (fun U => by simp) fun U => W.mor U U]
  exact Finset.sum_filter_of_ne fun U _ hU => by
    by_contra hn
    exact hU (W.mor_eq_zero U (by omega))

/-- A simple object that is a retract of `obj m` is isomorphic to the object of a diagram with
`m` boxes and at most `n` rows. -/
theorem exists_iso_T_of_retract [Limits.HasKernels C] {Y : C} [Simple Y] (s : Y ⟶ W.obj m)
    (r : W.obj m ⟶ Y) (hsr : s ≫ r = 𝟙 Y) : ∃ l : YDn n m, Nonempty (Y ≅ W.T l) := by
  classical
  have h1 : 𝟙 Y = ∑ U : {U : Std m // U.shape.colLen 0 ≤ n},
      (s ≫ W.tabProj U.1 U.2) ≫ W.tabIncl U.1 U.2 ≫ r := by
    rw [← hsr]
    conv_lhs => rw [← Category.id_comp r, ← W.sum_tabProj_comp_tabIncl m]
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    simp only [Category.assoc]
  obtain ⟨U, hU⟩ : ∃ U : {U : Std m // U.shape.colLen 0 ≤ n},
      (s ≫ W.tabProj U.1 U.2) ≫ W.tabIncl U.1 U.2 ≫ r ≠ 0 := by
    by_contra hcon
    exact id_nonzero Y (h1.trans (Finset.sum_eq_zero fun U _ => by
      by_contra h
      exact hcon ⟨U, h⟩))
  set a := s ≫ W.tabProj U.1 U.2 with ha
  set b := W.tabIncl U.1 U.2 ≫ r with hb
  have := isIso_of_hom_simple hU
  -- the idempotent `b ≫ inv (a ≫ b) ≫ a` of the object of the diagram is the identity
  obtain ⟨c, hc⟩ := W.exists_eq_smul_id (YDn.ofStd U.1 U.2) (b ≫ inv (a ≫ b) ≫ a)
  have hidem : (b ≫ inv (a ≫ b) ≫ a) ≫ b ≫ inv (a ≫ b) ≫ a = b ≫ inv (a ≫ b) ≫ a := by
    have : inv (a ≫ b) ≫ a ≫ b = 𝟙 Y := IsIso.inv_hom_id (a ≫ b)
    simp only [Category.assoc]
    rw [reassoc_of% this]
  have hne : b ≫ inv (a ≫ b) ≫ a ≠ 0 := by
    intro h0
    apply hU
    have : a ≫ b = a ≫ (b ≫ inv (a ≫ b) ≫ a) ≫ b := by
      have h2 : (a ≫ b) ≫ inv (a ≫ b) = 𝟙 Y := IsIso.hom_inv_id (a ≫ b)
      simp only [Category.assoc]
      rw [reassoc_of% h2]
    rw [this, h0, Limits.zero_comp, Limits.comp_zero]
  have hc1 : c = 1 := by
    have h3 : (c * c) • 𝟙 (W.T (YDn.ofStd U.1 U.2)) = c • 𝟙 _ := by
      rw [hc] at hidem
      simpa [smul_smul] using hidem
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hne (by rw [hc, zero_smul])
    have h4 : (c * c - c) • 𝟙 (W.T (YDn.ofStd U.1 U.2)) = 0 := by
      rw [sub_smul, h3, sub_self]
    have h5 : c * c - c = 0 := by
      by_contra h6
      apply W.id_T_ne_zero (YDn.ofStd U.1 U.2)
      have := congrArg (fun f => (c * c - c)⁻¹ • f) h4
      simpa [smul_smul, inv_mul_cancel₀ h6] using this
    have h7 : c * (c - 1) = 0 := by rw [mul_sub, mul_one, h5]
    rcases mul_eq_zero.1 h7 with h8 | h8
    · exact absurd h8 hc0
    · exact sub_eq_zero.1 h8
  refine ⟨YDn.ofStd U.1 U.2, ⟨⟨a, b ≫ inv (a ≫ b), ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, IsIso.hom_inv_id]
  · rw [Category.assoc, hc, hc1, one_smul]

end Split

end HeckeTower

end KazhdanWenzl
