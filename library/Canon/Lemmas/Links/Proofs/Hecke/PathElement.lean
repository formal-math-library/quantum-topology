import Canon.Lemmas.Hecke.Seminormal.Bridge
import Canon.Lemmas.Hecke.Seminormal.PathElementMatrix
import Canon.Lemmas.Hecke.Seminormal.SignIdem
import Canon.Lemmas.Hecke.Seminormal.SkewSymmetric
import Canon.Lemmas.Links.Hecke.SeminormalQInt
import Canon.Lemmas.Links.Proofs.Hecke.JucysMurphy
import Canon.Lemmas.Links.Proofs.Young.TableauOfSize
import Canon.Published.Hecke.SeminormalIdempotent

/-!
# Path elements and seminormal idempotents of the Hecke algebra

The Hecke algebra of type `A` at a generic parameter `t` has an idempotent for every standard Young
tableau. Two constructions multiply Lagrange polynomials in the Jucys–Murphy elements, one for each
cell of the tableau:

* `Published.Hecke.seminormalIdempotent` uses `Published.Hecke.contentProjection`, whose nodes are
  the quantum integers of all contents that the cell can have in any tableau;
* `HeckeAlgebraB.ContentRep.stdElt` uses `HeckeAlgebraB.ContentRep.lagElt`, whose nodes are only the
  quantum integers of the contents of the cells in the first `n` rows that can be added to the shape
  of the cells before.

The results agree for all tableaux with at most `n` cells. With more cells they agree in the
seminormal representations of the shapes with at most `n` rows, which is where the second
construction is used, and they can differ in the others. The second construction is also used at
roots of unity, for the tableaux whose denominators do not vanish. There the first one has no
counterpart.

## Main results

* `Published.Links.PathElement.tableauEquiv`: the standard Young tableaux with `m` cells in both
  versions.
* `Published.Links.PathElement.lagElt_eq`: the factors `lagElt` as Lagrange polynomials.
* `Published.Links.PathElement.lagElt_mul_seminormalIdempotent`: the factors of the two
  constructions agree on the tableaux with at most `n` rows.
* `Published.Links.PathElement.stdElt_eq_seminormalIdempotent`: the elements are equal for `m ≤ n`.
* `Published.Links.PathElement.stdElt_mul_seminormalIdempotent`: for all `m` they agree on the
  tableaux with at most `n` rows.
* `Published.Links.PathElement.lagElt_row_ne`, `Published.Links.PathElement.stdElt_row_ne`: they
  differ for a single row and `n = 1`.
-/

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram
open Published.Hecke Published.Young

namespace Published.Links.PathElement

/-- The standard Young tableaux with `m` cells `Published.Young.TableauOfSize m`, which number the
cells of a Young diagram, are the tableaux `YoungDiagram.Std m`, which list the cells by their
numbers. -/
noncomputable def tableauEquiv (m : ℕ) : TableauOfSize m ≃ Std m :=
  (show TableauOfSize m ≃ Σ μ : YoungDiagram, Young.StandardTableau μ.cells m from
    ⟨fun S => ⟨S.shape, S.filling⟩, fun S => ⟨S.1, S.2⟩, fun _ => rfl, fun _ => rfl⟩).trans <|
  (Equiv.sigmaCongrRight fun μ => (StandardTableau.stdEquiv μ.isLowerSet.ordConnected).trans
    (Seminormal.stdEquiv μ m)).trans (Equiv.sigmaFiberEquiv Std.shape)

variable {m n : ℕ}

/-- The equivalence `tableauEquiv` keeps the cell with a given number. -/
theorem tableauEquiv_box (S : TableauOfSize m) (i : Fin m) :
    (tableauEquiv m S).box i = S.filling.1.symm i :=
  rfl

/-- The equivalence `tableauEquiv` keeps the shape of a tableau. -/
theorem tableauEquiv_shape (S : TableauOfSize m) : (tableauEquiv m S).shape = S.shape :=
  (Seminormal.stdEquiv S.shape m
    (StandardTableau.stdEquiv S.shape.isLowerSet.ordConnected S.filling)).2

variable {K : Type*} [Field K] {t : Kˣ}

/-- The quantum integers `HeckeAlgebraB.ContentRep.qnum` at a unit of a field are the quantum
integers `Published.Hecke.quantumInteger`. -/
theorem quantumInteger_eq_qnum (t : Kˣ) (d : ℤ) : quantumInteger (t : K) d = qnum t d := by
  rw [← SeminormalQInt.qInt_eq_quantumInteger, Seminormal.qInt_eq_qnum]

/-- A unit of a field is generic, `Published.Hecke.IsGeneric`, exactly when it is admissible,
`HeckeAlgebraB.ContentRep.Admissible`. -/
theorem isGeneric_iff (t : Kˣ) : IsGeneric (t : K) ↔ Admissible t :=
  (SeminormalQInt.isGeneric_iff _).symm.trans (Seminormal.isGeneric_iff_admissible t)

/-- The Jucys–Murphy elements `HeckeAlgebraB.ContentRep.jm` over a field are the elements
`Published.Hecke.jucysMurphy`. -/
theorem jucysMurphy_eq_jm (t : Kˣ) (j : Fin m) :
    jucysMurphy ((t : K) - 1) (t : K) j = ContentRep.jm t m j := by
  rw [← JucysMurphy.jm_eq_jucysMurphy, Seminormal.jm_eq_contentRep_jm]

/-- The seminormal matrix of the projection `Published.Hecke.contentProjection` is the diagonal
matrix with the entry `1` at the tableaux whose cell with the number `j` has the content `c`, and
`0` at the others. -/
theorem seminormalRep_contentProjection (ht : Admissible t) (j : Fin m) (c : ℤ) :
    seminormalRep ht m (contentProjection (t : K) j c) =
      Matrix.diagonal fun V : Std m => if V.content j = c then 1 else 0 := by
  have hmem : ∀ V : Std m, V.content j ∈ Finset.Icc (-j : ℤ) j := fun V => by
    have h1 := V.isStdSeq.fst_le j
    have h2 := V.isStdSeq.snd_le j
    rw [Finset.mem_Icc, Std.content]
    omega
  rw [contentProjection, ← Polynomial.aeval_algHom_apply, jucysMurphy_eq_jm, seminormalRep_jm,
    aeval_diagonal]
  congr 1
  ext V
  rw [← quantumInteger_eq_qnum]
  split_ifs with h
  · subst h
    refine Lagrange.eval_basis_self (fun a _ b _ hab => ?_) (hmem V)
    simp only [← SeminormalQInt.qInt_eq_quantumInteger] at hab
    exact ((Seminormal.isGeneric_iff_admissible t).2 ht).qInt_injective hab
  · exact Lagrange.eval_basis_of_ne (Ne.symm h) (hmem V)

/-- The seminormal idempotent `Published.Hecke.seminormalIdempotent` of a tableau is its diagonal
matrix unit `HeckeAlgebraB.ContentRep.matUnit`. -/
theorem seminormalIdempotent_eq_matUnit (ht : Admissible t) (S : TableauOfSize m) :
    seminormalIdempotent (t : K) S = matUnit ht (tableauEquiv m S) (tableauEquiv m S) := by
  apply seminormalRep_injective ht m
  have h : ∀ d : Fin m → Std m → K, (List.ofFn fun j => Matrix.diagonal (d j)).prod =
      Matrix.diagonal fun V => ∏ j, d j V := fun d => by
    rw [← Finset.prod_fn, ← List.prod_ofFn, ← Matrix.diagonalAlgHom_apply K, map_list_prod,
      List.map_ofFn]
    rfl
  rw [seminormalRep_matUnit ht rfl, seminormalIdempotent, map_list_prod, List.map_ofFn,
    ← Matrix.diagonal_single]
  simp only [Function.comp_def, seminormalRep_contentProjection, h]
  congr 1
  ext V
  obtain rfl | hV := eq_or_ne V (tableauEquiv m S)
  · rw [Pi.single_eq_same]
    exact Finset.prod_eq_one fun j _ => if_pos rfl
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 (Std.content_injective.ne hV)
    rw [Pi.single_eq_of_ne hV]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

/-- Two elements whose seminormal matrices have the same column at a tableau have the same product
with its seminormal idempotent. -/
theorem mul_seminormalIdempotent_congr (ht : Admissible t)
    {x y : HeckeAlgebraB K ((t : K) - 1) t m} {V : TableauOfSize m}
    (h : ∀ U, seminormalRep ht m x U (tableauEquiv m V) =
      seminormalRep ht m y U (tableauEquiv m V)) :
    x * seminormalIdempotent (t : K) V = y * seminormalIdempotent (t : K) V := by
  apply seminormalRep_injective ht m
  rw [seminormalIdempotent_eq_matUnit ht, map_mul, map_mul, seminormalRep_matUnit ht rfl]
  ext U W
  obtain rfl | hW := eq_or_ne W (tableauEquiv m V)
  · rw [Matrix.mul_single_apply_same, Matrix.mul_single_apply_same, h]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hW, Matrix.mul_single_apply_of_ne _ _ _ _ _ hW]

/-! ### The factors -/

/-- The element `HeckeAlgebraB.ContentRep.lagElt` is defined as the projection
`Published.Hecke.contentProjection` of the last strand, with other nodes: the contents of the cells
in the first `n` rows that can be added to the Young diagram `μ`. -/
theorem lagElt_eq (t : Kˣ) (n : ℕ) (μ : YoungDiagram) (c : ℤ) (m : ℕ) :
    lagElt t n μ c m = Polynomial.aeval (jucysMurphy ((t : K) - 1) (t : K) (Fin.last m))
      (Lagrange.basis (addContents n μ) (quantumInteger (t : K)) c) := by
  simp only [lagElt, lagPoly, Lagrange.basis, Lagrange.basisDivisor, jucysMurphy_eq_jm,
    quantumInteger_eq_qnum, Ring.inverse_eq_inv', Fin.val_last]

/-- **The factors agree on tableaux with at most `n` rows.** Let `V` be a standard tableau with
`m + 1` cells in at most `n` rows, and `μ` the shape of its first `m` cells. For a generic `t` and
every content `c` the element `HeckeAlgebraB.ContentRep.lagElt t n μ c m` and the projection
`Published.Hecke.contentProjection` of the last strand have the same product with the seminormal
idempotent of `V`. -/
theorem lagElt_mul_seminormalIdempotent (ht : IsGeneric (t : K)) (V : TableauOfSize (m + 1))
    (hV : V.shape.colLen 0 ≤ n) (c : ℤ) :
    lagElt t n (tableauEquiv (m + 1) V).trunc.shape c m * seminormalIdempotent (t : K) V =
      contentProjection (t : K) (Fin.last m) c * seminormalIdempotent (t : K) V := by
  rw [isGeneric_iff] at ht
  refine mul_seminormalIdempotent_congr ht fun U => ?_
  rw [seminormalRep_lagElt, seminormalRep_contentProjection]
  obtain rfl | hU := eq_or_ne U (tableauEquiv (m + 1) V)
  · rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    split_ifs with h
    · rw [h]
      exact eval_lagPoly_self t n _ _ fun _ hc =>
        ht.isUnit_qnum_sub (Finset.ne_of_mem_erase hc).symm
    · exact eval_lagPoly_of_mem t n _ _ (Finset.mem_erase.2
        ⟨h, Std.content_last_mem_addContents_of_le _ (tableauEquiv_shape V ▸ hV)⟩)
  · rw [Matrix.diagonal_apply_ne _ hU, Matrix.diagonal_apply_ne _ hU]

/-! ### The elements of the tableaux -/

/-- The seminormal matrices of the path element and of the seminormal idempotent of a tableau agree
at the tableaux with at most `n` rows. -/
theorem seminormalRep_stdElt (ht : Admissible t) (S V : TableauOfSize m)
    (hV : (tableauEquiv m V).shape.colLen 0 ≤ n) (U : Std m) :
    seminormalRep ht m (stdElt t n m (tableauEquiv m S)) U (tableauEquiv m V) =
      seminormalRep ht m (seminormalIdempotent (t : K) S) U (tableauEquiv m V) := by
  rw [seminormalIdempotent_eq_matUnit ht, seminormalRep_matUnit ht rfl, ← Matrix.diagonal_single]
  obtain rfl | hU := eq_or_ne U (tableauEquiv m V)
  · rw [seminormalRep_stdElt_apply_self ht n m _ _ hV, Matrix.diagonal_apply_eq, Pi.single_apply]
  · rw [seminormalRep_stdElt_apply_of_ne ht n m _ _ _ hU, Matrix.diagonal_apply_ne _ hU]

/-- **The elements agree on tableaux with at most `n` rows.** For a generic `t` the path element
`HeckeAlgebraB.ContentRep.stdElt` and the seminormal idempotent
`Published.Hecke.seminormalIdempotent` of a standard tableau `S` have the same product with the
seminormal idempotent of every standard tableau `V` with at most `n` rows. -/
theorem stdElt_mul_seminormalIdempotent (ht : IsGeneric (t : K)) (S V : TableauOfSize m)
    (hV : V.shape.colLen 0 ≤ n) :
    stdElt t n m (tableauEquiv m S) * seminormalIdempotent (t : K) V =
      seminormalIdempotent (t : K) S * seminormalIdempotent (t : K) V :=
  mul_seminormalIdempotent_congr ((isGeneric_iff t).1 ht)
    (seminormalRep_stdElt _ S V (tableauEquiv_shape V ▸ hV))

/-- **The elements are equal for `m ≤ n`.** For a generic `t` and a standard tableau with `m ≤ n`
cells the path element `HeckeAlgebraB.ContentRep.stdElt` is the seminormal idempotent
`Published.Hecke.seminormalIdempotent`. -/
theorem stdElt_eq_seminormalIdempotent (ht : IsGeneric (t : K)) (h : m ≤ n)
    (S : TableauOfSize m) :
    stdElt t n m (tableauEquiv m S) = seminormalIdempotent (t : K) S := by
  rw [isGeneric_iff] at ht
  refine seminormalRep_injective ht m (Matrix.ext fun U V => ?_)
  obtain ⟨V, rfl⟩ := (tableauEquiv m).surjective V
  refine seminormalRep_stdElt ht S V ?_ U
  by_contra! hV
  obtain ⟨j, hj⟩ := Std.mem_shape.1 (mem_iff_lt_colLen.2 (h.trans_lt hV))
  have := (tableauEquiv m V).isStdSeq.fst_le j
  rw [hj] at this
  omega

/-! ### A single row -/

/-- For `n = 1` and the diagram with one row of `m` cells, the factor for the next cell of this row
is `1`. -/
theorem lagElt_row (t : Kˣ) (m : ℕ) : lagElt t 1 (Std.row m).shape m m = 1 := by
  simp [lagElt, lagPoly, addContents, Finset.filter_singleton, Std.rowLen_shape_row]

/-- For `n = 1` the path element of the tableau with one row is `1`. -/
theorem stdElt_row (t : Kˣ) : ∀ m : ℕ, stdElt t 1 m (Std.row m) = 1
  | 0 => rfl
  | m + 1 => by
    have h : (Std.row (m + 1)).trunc = Std.row m := rfl
    rw [stdElt_succ, h, stdElt_row t m, Std.row_content, Fin.val_last, lagElt_row, map_one,
      one_mul]

/-- For `n = 1` and the diagram with one row of `m ≥ 1` cells, `HeckeAlgebraB.ContentRep.lagElt` is
not the projection `Published.Hecke.contentProjection`. -/
theorem lagElt_row_ne (ht : IsGeneric (t : K)) (hm : 1 ≤ m) :
    lagElt t 1 (Std.row m).shape m m ≠ contentProjection (t : K) (Fin.last m) m := by
  rw [isGeneric_iff] at ht
  intro h
  have h := congrArg (fun x => seminormalRep ht (m + 1) x (Std.column _) (Std.column _)) h
  simp only [lagElt_row, map_one, Matrix.one_apply_eq, seminormalRep_contentProjection,
    Matrix.diagonal_apply_eq, Std.column_content, Fin.val_last] at h
  rw [if_neg (by omega)] at h
  exact one_ne_zero h

/-- For `n = 1` and the tableau with one row of `m ≥ 2` cells, `HeckeAlgebraB.ContentRep.stdElt` is
not the seminormal idempotent `Published.Hecke.seminormalIdempotent`. -/
theorem stdElt_row_ne (ht : IsGeneric (t : K)) (hm : 2 ≤ m) :
    stdElt t 1 m (Std.row m) ≠
      seminormalIdempotent (t : K) ((tableauEquiv m).symm (Std.row m)) := by
  rw [isGeneric_iff] at ht
  intro h
  have hne : Std.row m ≠ Std.column m := fun e => by
    have := congrArg (fun V : Std m => (V.box ⟨1, hm⟩).1) e
    simp [Std.row] at this
  have h := congrArg (fun x => seminormalRep ht m x (Std.column _) (Std.column _)) h
  simp only [stdElt_row, map_one, Matrix.one_apply_eq, seminormalIdempotent_eq_matUnit ht,
    Equiv.apply_symm_apply, seminormalRep_matUnit ht] at h
  rw [Matrix.single_apply_of_ne _ _ _ _ _ fun e => hne e.1] at h
  exact one_ne_zero h

end Published.Links.PathElement
