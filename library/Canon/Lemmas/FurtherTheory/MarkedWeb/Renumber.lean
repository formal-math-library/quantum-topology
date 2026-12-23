import Canon.FoamCategories.MarkedWeb
import Canon.Lemmas.FurtherTheory.MarkedWeb.KoszulReindex
import Canon.Lemmas.FoamCategories.ColouredKR.UnionPolynomial
import Mathlib.Data.List.FinRange
import Mathlib.GroupTheory.Perm.List

/-!
# Renumbered and reordered marked webs

Numbering the vertices of a web in another way and listing the segments at each vertex in another
order gives an isomorphic factorization: the rows at a vertex stay, and the Koszul factorization
of rows in another order is the same up to signs.

## Main definitions

* `FurtherTheory.MarkedWeb.renumber`: the renumbered web.

## Main results

* `FurtherTheory.MarkedWeb.exists_equiv_renumber`: the isomorphism of factorizations.
-/

open MvPolynomial

noncomputable section

namespace FurtherTheory.MarkedWeb

open FoamCat FoamCat.MarkedWeb

variable {B : Type} {col : B → ℕ} (W : FoamCat.MarkedWeb B col)
  (σ : Equiv.Perm (Fin W.numVertices)) (o i : Fin W.numVertices → List (B ⊕ W.Inner))
  (ho : ∀ v, (o v).Perm (W.outs (σ v))) (hi : ∀ v, (i v).Perm (W.ins (σ v)))

/-- Lists listed in another order, each rearranged, have rearranged concatenations. -/
theorem flatten_perm {α : Type*} {n : ℕ} (π : Equiv.Perm (Fin n)) {f g : Fin n → List α}
    (h : ∀ v, (f v).Perm (g (π v))) : (List.ofFn f).flatten.Perm (List.ofFn g).flatten := by
  have e : (List.ofFn f).flatten.Perm (List.ofFn fun v => g (π v)).flatten :=
    List.Perm.flatten_congr (List.forall₂_iff_get.2 ⟨by simp, fun j h₁ h₂ => by simpa using h _⟩)
  exact e.trans (Equiv.Perm.ofFn_comp_perm π g).flatten

/-- The web with the vertices numbered by `σ` and the lists at them rearranged to `o` and `i`. -/
@[reducible] def renumber : FoamCat.MarkedWeb B col where
  Inner := W.Inner
  fintypeInner := W.fintypeInner
  colInner := W.colInner
  numVertices := W.numVertices
  outs := o
  ins := i
  outs_ne_nil v e := W.outs_ne_nil (σ v) (List.nil_perm.1 (e ▸ ho v))
  ins_ne_nil v e := W.ins_ne_nil (σ v) (List.nil_perm.1 (e ▸ hi v))
  balanced v := by
    rw [((ho v).map _).sum_eq, ((hi v).map _).sum_eq]
    exact W.balanced _
  outs_nodup := (flatten_perm σ ho).nodup_iff.2 W.outs_nodup
  ins_nodup := (flatten_perm σ hi).nodup_iff.2 W.ins_nodup
  inner_mem s := by
    rw [(flatten_perm σ ho).mem_iff, (flatten_perm σ hi).mem_iff]
    exact W.inner_mem s
  boundary_mem b := by
    rw [(flatten_perm σ ho).mem_iff, (flatten_perm σ hi).mem_iff]
    exact W.boundary_mem b

/-- The sum of the products of pairs does not depend on the order. -/
theorem pairProductSum_perm {l l' : List ℕ} (h : l.Perm l') :
    pairProductSum l = pairProductSum l' := by
  induction h with
  | nil => rfl
  | cons c hl ih => simp [pairProductSum, ih, hl.sum_eq]
  | swap c d l => simp [pairProductSum]; ring
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- The first entry at a position does not depend on how the number of rows is written. -/
theorem telescopingQuotient_cast {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (N : ℕ)
    (o₁ o₂ i₁ i₂ : ℕ → A) (ho : o₁ = o₂) (hi : i₁ = i₂) {a b : ℕ} (h : a = b) (p : Fin a) :
    telescopingQuotient k (powerSumInElementary k a N) (fun j => o₁ ((j : ℕ) + 1))
        (fun j => i₁ ((j : ℕ) + 1)) p =
      telescopingQuotient k (powerSumInElementary k b N) (fun j => o₂ ((j : ℕ) + 1))
        (fun j => i₂ ((j : ℕ) + 1)) (Fin.cast h p) := by
  subst h ho hi
  rfl

/-- A vertex keeps its number of rows. -/
theorem size_renumber (v : Fin W.numVertices) :
    (renumber W σ o i ho hi).size v = W.size (σ v) :=
  ((ho v).map _).sum_eq

/-- The row of the renumbered web as a row of the web. -/
def rowEquiv : Fin (renumber W σ o i ho hi).numRows ≃ Fin W.numRows :=
  finSigmaFinEquiv.symm.trans
    ((Equiv.sigmaCongr σ fun v => finCongr (size_renumber W σ o i ho hi v)).trans finSigmaFinEquiv)

/-- The vertex and position of a renamed row. -/
theorem row_rowEquiv (r : Fin (renumber W σ o i ho hi).numRows) :
    W.row (rowEquiv W σ o i ho hi r) =
      ⟨σ ((renumber W σ o i ho hi).row r).1,
        Fin.cast (size_renumber W σ o i ho hi _) ((renumber W σ o i ho hi).row r).2⟩ :=
  finSigmaFinEquiv.symm_apply_apply _

/-- **The numbering of the vertices and the orders at them do not matter**: the factorization of
the renumbered web is isomorphic, linearly over the ring of all segments, by a map that keeps
parity and degree. -/
theorem exists_equiv_renumber (k : Type) [CommRing k] (N : ℕ) :
    ∃ φ : (Finset (Fin (renumber W σ o i ho hi).numRows) →₀ MvPolynomial W.Var k)
        ≃ₗ[MvPolynomial W.Var k] W.Space k,
      (∀ x, φ ((renumber W σ o i ho hi).differential k N
        (A := MvPolynomial (renumber W σ o i ho hi).Var k) x) = W.differential k N (φ x)) ∧
        ∀ x ε j, x ∈ (renumber W σ o i ho hi).piece k N ε j ↔ φ x ∈ W.piece k N ε j := by
  set W' := renumber W σ o i ho hi
  let π := rowEquiv W σ o i ho hi
  have hp : ∀ {l l' : List (B ⊕ W.Inner)}, l.Perm l' →
      W'.esymmUnion k l = W.esymmUnion k l' := fun hl => funext fun j => by
    unfold esymmUnion
    exact congrArg (fun p => Polynomial.coeff p j) (hl.map _).prod_eq
  have hb : ∀ r, W.rowRight k (π r) = W'.rowRight k r := fun r => by
    simp only [rowRight]
    rw [row_rowEquiv W σ o i ho hi r]
    exact congrArg₂ (· - ·) (congrFun (hp (ho _)) _).symm (congrFun (hp (hi _)) _).symm
  have ha : ∀ r, W.rowLeft k N (π r) = W'.rowLeft k N r := fun r => by
    simp only [rowLeft]
    rw [row_rowEquiv W σ o i ho hi r]
    exact (telescopingQuotient_cast N _ _ _ _ (hp (ho _)) (hp (hi _))
      (size_renumber W σ o i ho hi _) _).symm
  have hdeg : ∀ S, W.genDegree N (Koszul.setEquiv π S) = W'.genDegree N S := fun S => by
    simp only [genDegree, Koszul.setEquiv, Equiv.finsetCongr_apply, Finset.sum_map]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun r _ => ?_)
    · simp only [shift, neg_inj]
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun v _ => congrArg Nat.cast ?_
      exact pairProductSum_perm ((ho v).map _).symm
    · simp only [rowDegree, Equiv.coe_toEmbedding]
      rw [row_rowEquiv W σ o i ho hi r]
      rfl
  refine ⟨Koszul.reindex π, fun x => Koszul.reindex_differential π ha hb x,
    fun x ε j => ?_⟩
  have hcard : ∀ S, (Koszul.setEquiv π S).card = S.card := fun S => by
    simp [Koszul.setEquiv, Equiv.finsetCongr_apply]
  refine (forall_congr' fun S => ?_).trans (Koszul.setEquiv π).forall_congr_right
  have key : ∀ (u v : MvPolynomial W.Var k) (d d' : ℤ) (c c' : ℕ),
      (v = u ∨ v = -u) → d = d' → c = c' →
        (((c : ZMod 2) ≠ ε → u = 0) ∧ IsWeightedHomogeneous varDegree u (j - d) ↔
          ((c' : ZMod 2) ≠ ε → v = 0) ∧ IsWeightedHomogeneous varDegree v (j - d')) := by
    rintro u v d d' c c' (rfl | rfl) rfl rfl
    · rfl
    · exact and_congr ⟨fun h e => by rw [h e, neg_zero], fun h e => neg_eq_zero.1 (h e)⟩
        ⟨fun h => h.neg, fun h => neg_neg u ▸ h.neg⟩
  refine key _ _ _ _ _ _ ?_ (hdeg S).symm (hcard S).symm
  have e := Koszul.reindex_apply (R := MvPolynomial W.Var k) π x S
  rcases Koszul.sortSign_eq_or (R := MvPolynomial W.Var k) π S with h | h <;> rw [h] at e
  · exact Or.inl (e.trans (mul_one _))
  · exact Or.inr (e.trans (mul_neg_one _))

end FurtherTheory.MarkedWeb

end
