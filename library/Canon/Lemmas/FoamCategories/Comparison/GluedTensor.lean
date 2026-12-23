/-
The tensor product of the factorizations of glued webs.
-/
import Canon.Lemmas.FoamCategories.Comparison.FactorMorphic
import Canon.Lemmas.FoamCategories.Comparison.GluedWebs
import Canon.Lemmas.FoamCategories.Comparison.KoszulHead

/-!
# The factorization of a glued web as a tensor product

Elements of the factorizations of the pieces have a product in that of the glued web, and the
differential takes a product to the sum of the products with the differential at one piece, signed
by the parities before it.  So the tensor product of the factors of the pieces over the ring of
the marks is the factorization of the glued web.

## Main definitions

* `FoamCat.IsGluing.tensor`: the product.
* `FoamCat.IsGluing.glue`: the equivalence with the tensor product of the factors.

## Main results

* `FoamCat.IsGluing.differential_tensor`: the differential of a product.
* `FoamCat.IsGluing.glue_totalD`: the equivalence commutes with the differentials.
* `FoamCat.IsGluing.glue_mem_piece`, `FoamCat.IsGluing.glue_symm_mem_totalPiece`: it keeps
  parities and degrees.
-/

open MvPolynomial

noncomputable section

namespace FoamCat

namespace IsGluing

variable {E I : Type} {colE : E → ℕ} {colI : I → ℕ} {m : ℕ} {B : Fin m → Type}
  {col : ∀ i, B i → ℕ} {W : ∀ i, MarkedWeb (B i) (col i)} {φ : ∀ i, B i → E ⊕ I}
  (h : IsGluing colE colI W φ) [Fintype I]

/-- The set of rows of the glued web made of sets of rows of the pieces. -/
def rowsSet (S : ∀ i, Finset (Fin (W i).numRows)) : Finset (Fin h.web.numRows) :=
  (Finset.univ.sigma S).map h.rowEquiv.toEmbedding

/-- The members of the set of rows. -/
theorem mem_rowsSet {S : ∀ i, Finset (Fin (W i).numRows)} {i : Fin m} {r : Fin (W i).numRows} :
    h.rowEquiv ⟨i, r⟩ ∈ h.rowsSet S ↔ r ∈ S i := by
  simp [rowsSet]

/-- The size of the set of rows. -/
theorem card_rowsSet (S : ∀ i, Finset (Fin (W i).numRows)) :
    (h.rowsSet S).card = ∑ i, (S i).card := by
  rw [rowsSet, Finset.card_map, Finset.card_sigma]

/-- Toggling a row of a piece toggles its row in the glued web. -/
theorem rowsSet_update (S : ∀ i, Finset (Fin (W i).numRows)) (i : Fin m)
    (r : Fin (W i).numRows) :
    h.rowsSet (Function.update S i (symmDiff (S i) {r})) =
      symmDiff (h.rowsSet S) {h.rowEquiv ⟨i, r⟩} := by
  ext x
  obtain ⟨⟨j, t⟩, rfl⟩ := h.rowEquiv.surjective x
  simp only [mem_rowsSet, Finset.mem_symmDiff, Finset.mem_singleton, EmbeddingLike.apply_eq_iff_eq]
  rcases eq_or_ne j i with rfl | hj
  · simp [Finset.mem_symmDiff]
  · simp [hj]

/-- The rows before a row: all of the pieces before, and those before it in its piece. -/
theorem card_filter_rowsSet (S : ∀ i, Finset (Fin (W i).numRows)) (i : Fin m)
    (r : Fin (W i).numRows) :
    ((h.rowsSet S).filter (· < h.rowEquiv ⟨i, r⟩)).card =
      (∑ l ∈ Finset.univ.filter (· < i), (S l).card) + ((S i).filter (· < r)).card := by
  let S' : ∀ l, Finset (Fin (W l).numRows) := fun l =>
    (S l).filter fun t => h.rowEquiv ⟨l, t⟩ < h.rowEquiv ⟨i, r⟩
  have e : (h.rowsSet S).filter (· < h.rowEquiv ⟨i, r⟩) = h.rowsSet S' := by
    ext x
    obtain ⟨⟨j, t⟩, rfl⟩ := h.rowEquiv.surjective x
    simp [S', mem_rowsSet]
  rw [e, card_rowsSet, Finset.sum_filter]
  have hS' : ∀ l, (S' l).card =
      (if l < i then (S l).card else 0) + if l = i then ((S i).filter (· < r)).card else 0 := by
    intro l
    rcases lt_trichotomy l i with hl | rfl | hl
    · simp [S', h.rowEquiv_lt_iff, hl, hl.ne]
    · simp [S', h.rowEquiv_lt_iff]
    · simp [S', h.rowEquiv_lt_iff, hl.not_gt, hl.ne']
  simp only [hS', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The sets of rows of the pieces are the sets of rows of the glued web. -/
def rowsSetEquiv : (∀ i, Finset (Fin (W i).numRows)) ≃ Finset (Fin h.web.numRows) where
  toFun := h.rowsSet
  invFun T i := Finset.univ.filter fun r => h.rowEquiv ⟨i, r⟩ ∈ T
  left_inv S := funext fun i => Finset.ext fun r => by simp [mem_rowsSet]
  right_inv T := Finset.ext fun x => by
    obtain ⟨⟨j, t⟩, rfl⟩ := h.rowEquiv.surjective x
    simp [mem_rowsSet]

/-- The variable of an inner segment of a piece in the glued web. -/
def innerVar (i : Fin m) (v : (W i).InnerVar) : h.web.Var :=
  ⟨Sum.inr (Sum.inr ⟨i, v.1⟩), v.2⟩

/-- The variables of the glued web are those of the marks and of the insides of the pieces. -/
def varEquiv : ((Σ p, Fin (Sum.elim colE colI p)) ⊕ Σ i, (W i).InnerVar) ≃ h.web.Var where
  toFun := Sum.elim h.markVar fun x => h.innerVar x.1 x.2
  invFun := fun
    | ⟨Sum.inl e, j⟩ => Sum.inl ⟨Sum.inl e, j⟩
    | ⟨Sum.inr (Sum.inl s), j⟩ => Sum.inl ⟨Sum.inr s, j⟩
    | ⟨Sum.inr (Sum.inr ⟨i, t⟩), j⟩ => Sum.inr ⟨i, t, j⟩
  left_inv := by rintro (⟨e | s, j⟩ | ⟨i, t, j⟩) <;> rfl
  right_inv := by rintro ⟨e | s | ⟨i, t⟩, j⟩ <;> rfl

/-- The bases of the tensor product and of the factorization of the glued web. -/
def genEquiv :
    ((Σ _ : ∀ i, Finset (Fin (W i).numRows) × ((W i).InnerVar →₀ ℕ),
        (Σ p, Fin (Sum.elim colE colI p)) →₀ ℕ)) ≃
      Σ _ : Finset (Fin h.web.numRows), h.web.Var →₀ ℕ :=
  (Equiv.sigmaEquivProd _ _).trans <|
    ((Equiv.arrowProdEquivProdArrow _ _ _).prodCongr (Equiv.refl _)).trans <|
      (Equiv.prodAssoc _ _ _).trans <|
        (Equiv.prodCongr h.rowsSetEquiv
          ((Equiv.prodComm _ _).trans <|
            ((Equiv.refl _).prodCongr Finsupp.sigmaFinsuppEquivPiFinsupp.symm).trans <|
              Finsupp.sumFinsuppEquivProdFinsupp.symm.trans (Finsupp.domCongr h.varEquiv).toEquiv))
          |>.trans (Equiv.sigmaEquivProd _ _).symm

/-- The rows and the exponents of a member of the basis. -/
theorem genEquiv_apply (g : ∀ i, Finset (Fin (W i).numRows) × ((W i).InnerVar →₀ ℕ))
    (ν : (Σ p, Fin (Sum.elim colE colI p)) →₀ ℕ) :
    h.genEquiv ⟨g, ν⟩ = ⟨h.rowsSet fun i => (g i).1,
      Finsupp.mapDomain h.markVar ν + ∑ i, Finsupp.mapDomain (h.innerVar i) (g i).2⟩ := by
  refine Sigma.ext rfl (heq_of_eq (Finsupp.ext fun v => ?_))
  obtain ⟨v, rfl⟩ := h.varEquiv.surjective v
  have hl : ∀ x, h.markVar x = h.varEquiv (Sum.inl x) := fun _ => rfl
  have hr : ∀ i x, h.innerVar i x = h.varEquiv (Sum.inr ⟨i, x⟩) := fun _ _ => rfl
  rw [Finsupp.add_apply, Finsupp.finsetSum_apply]
  rcases v with p | ⟨i, x⟩
  · rw [← hl, Finsupp.mapDomain_apply (fun a b e => Sum.inl_injective (h.varEquiv.injective
      ((hl a).symm.trans (e.trans (hl b))))), Finset.sum_eq_zero, add_zero]
    · simp [genEquiv, hl]
    · exact fun j _ => Finsupp.mapDomain_of_notMem_range _ _ fun ⟨y, hy⟩ =>
        Sum.inr_ne_inl (h.varEquiv.injective ((hr j y).symm.trans (hy.trans (hl p))))
  · rw [← hr, Finsupp.mapDomain_of_notMem_range _ _ fun ⟨y, hy⟩ =>
      Sum.inl_ne_inr (h.varEquiv.injective ((hl y).symm.trans (hy.trans (hr i x)))), zero_add,
      Finset.sum_eq_single i (fun j _ hj => Finsupp.mapDomain_of_notMem_range _ _ fun ⟨y, hy⟩ =>
        hj (congrArg Sigma.fst (Sum.inr_injective (h.varEquiv.injective
          ((hr j y).symm.trans (hy.trans (hr i x))))))) (fun hi => absurd (Finset.mem_univ i) hi),
      Finsupp.mapDomain_apply fun a b e => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inr_injective
        (h.varEquiv.injective ((hr i a).symm.trans (e.trans (hr i b)))))).2]
    simp [genEquiv, hr]
    rfl

variable {k : Type} [CommRing k]

variable (k) in
/-- The product of elements of the factorizations of the pieces. -/
def tensor : MultilinearMap k (fun i => (W i).Space k) (h.web.Space k) where
  toFun y := ∑ S : ∀ i, Finset (Fin (W i).numRows),
    Finsupp.single (h.rowsSet S) (∏ i, h.pieceHom k i (y i (S i)))
  map_update_add' y i a b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finsupp.single_add]
    congr 1
    simp only [Function.apply_update (fun l (z : (W l).Space k) => h.pieceHom k l (z (S l))),
      Finset.prod_update_of_mem (Finset.mem_univ i), Finsupp.add_apply, map_add, add_mul]
  map_update_smul' y i c a := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finsupp.smul_single]
    congr 1
    simp only [Function.apply_update (fun l (z : (W l).Space k) => h.pieceHom k l (z (S l))),
      Finset.prod_update_of_mem (Finset.mem_univ i), Finsupp.smul_apply, map_smul, smul_mul_assoc]

/-- The value of a product at a set of rows. -/
theorem tensor_apply_rowsSet (y : ∀ i, (W i).Space k) (S : ∀ i, Finset (Fin (W i).numRows)) :
    h.tensor k y (h.rowsSet S) = ∏ i, h.pieceHom k i (y i (S i)) := by
  classical
  show (∑ T : ∀ i, Finset (Fin (W i).numRows),
    Finsupp.single (h.rowsSet T) (∏ i, h.pieceHom k i (y i (T i)))) (h.rowsSet S) = _
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single S, Finsupp.single_eq_same]
  · exact fun T _ hT => Finsupp.single_eq_of_ne' fun e => hT (h.rowsSetEquiv.injective e)
  · simp

/-- The product of basis elements with coefficients. -/
theorem tensor_single (S : ∀ i, Finset (Fin (W i).numRows)) (p : ∀ i, MvPolynomial (W i).Var k) :
    h.tensor k (fun i => Finsupp.single (S i) (p i)) =
      Finsupp.single (h.rowsSet S) (∏ i, h.pieceHom k i (p i)) := by
  classical
  refine Finsupp.ext fun T => ?_
  obtain ⟨T, rfl⟩ := h.rowsSetEquiv.surjective T
  rw [show h.rowsSetEquiv T = h.rowsSet T from rfl, tensor_apply_rowsSet]
  rcases eq_or_ne S T with rfl | hne
  · simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have e : h.rowsSet S ≠ h.rowsSet T := fun e => hne (h.rowsSetEquiv.injective e)
    rw [Finsupp.single_eq_of_ne' e,
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Finsupp.single_eq_of_ne' hi, map_zero])]

/-- A multiple at one piece is a multiple. -/
theorem tensor_update_smul (y : ∀ i, (W i).Space k) (i : Fin m) (q : MvPolynomial (W i).Var k)
    (z : (W i).Space k) :
    h.tensor k (Function.update y i (q • z)) =
      h.pieceHom k i q • h.tensor k (Function.update y i z) := by
  refine Finsupp.ext fun T => ?_
  obtain ⟨T, rfl⟩ := h.rowsSetEquiv.surjective T
  rw [Finsupp.smul_apply, show h.rowsSetEquiv T = h.rowsSet T from rfl, tensor_apply_rowsSet,
    tensor_apply_rowsSet, smul_eq_mul]
  simp only [Function.apply_update (fun l (z : (W l).Space k) => h.pieceHom k l (z (T l))),
    Finset.prod_update_of_mem (Finset.mem_univ i), Finsupp.smul_apply, smul_eq_mul, map_mul,
    mul_assoc]

/-- The differential of a product of basis elements with coefficients. -/
theorem differential_tensor_single (N : ℕ) (S : ∀ i, Finset (Fin (W i).numRows))
    (p : ∀ i, MvPolynomial (W i).Var k) :
    h.web.differential k N (h.tensor k fun i => Finsupp.single (S i) (p i)) =
      ∑ i, ((-1 : MvPolynomial h.web.Var k) ^ ∑ l ∈ Finset.univ.filter (· < i), (S l).card) •
        h.tensor k (Function.update (fun i => Finsupp.single (S i) (p i)) i
          ((W i).differential k N (Finsupp.single (S i) (p i)))) := by
  classical
  rw [tensor_single, MarkedWeb.differential, Finsupp.linearCombination_single, Finset.smul_sum,
    ← h.rowEquiv.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MarkedWeb.differential, Finsupp.linearCombination_single, Finset.smul_sum,
    (h.tensor k).map_update_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e : Function.update (fun l => Finsupp.single (S l) (p l)) i
      (p i • Finsupp.single (symmDiff (S i) {r})
        ((-1) ^ ((S i).filter (· < r)).card *
          if r ∈ S i then (W i).rowRight k r else (W i).rowLeft k N r)) =
      fun l => Finsupp.single (Function.update S i (symmDiff (S i) {r}) l)
        (Function.update p i (((-1) ^ ((S i).filter (· < r)).card *
          if r ∈ S i then (W i).rowRight k r else (W i).rowLeft k N r) * p i) l) := by
    funext l
    rcases eq_or_ne l i with rfl | hl
    · simp [mul_comm]
    · simp [hl]
  rw [e, tensor_single, h.rowsSet_update, Finsupp.smul_single, Finsupp.smul_single,
    card_filter_rowsSet, pow_add]
  congr 1
  simp only [Function.apply_update (fun l (z : MvPolynomial (W l).Var k) => h.pieceHom k l z),
    Finset.prod_update_of_mem (Finset.mem_univ i), mem_rowsSet, h.rowRight_rowEquiv,
    h.rowLeft_rowEquiv, ← apply_ite (h.pieceHom k i), map_mul, map_pow, map_neg, map_one,
    smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ (fun l => h.pieceHom k l (p l)) (Finset.mem_univ i),
    Finset.sdiff_singleton_eq_erase]
  ring

/-- **The differential of a product**: the differential at each piece, signed by the parities of
the pieces before it. -/
theorem differential_tensor (N : ℕ) (y : ∀ i, (W i).Space k) (c : Fin m → ℕ)
    (hy : ∀ i S, y i S ≠ 0 → (S.card : ZMod 2) = c i) :
    h.web.differential k N (h.tensor k y) =
      ∑ i, ((-1 : MvPolynomial h.web.Var k) ^ ∑ l ∈ Finset.univ.filter (· < i), c l) •
        h.tensor k (Function.update y i ((W i).differential k N (y i))) := by
  classical
  have hsum : y = fun i => ∑ S, Finsupp.single S (y i S) :=
    funext fun i => (Finsupp.univ_sum_single _).symm
  have hupd : ∀ i, Function.update y i ((W i).differential k N (y i)) = fun l =>
      ∑ S, Function.update (fun l S => Finsupp.single S (y l S)) i
        (fun S => (W i).differential k N (Finsupp.single S (y i S))) l S := by
    intro i
    funext l
    rcases eq_or_ne l i with rfl | hl
    · simp only [Function.update_self, ← map_sum, Finsupp.univ_sum_single]
    · simp only [Function.update_of_ne hl, Finsupp.univ_sum_single]
  have hsign : ∀ {a b : ℕ}, (a : ZMod 2) = b → (-1 : MvPolynomial h.web.Var k) ^ a = (-1) ^ b := by
    intro a b e
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two b,
      (ZMod.natCast_eq_natCast_iff' a b 2).1 e]
  conv_lhs => rw [hsum, MultilinearMap.map_sum, map_sum]
  simp only [differential_tensor_single]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hupd, MultilinearMap.map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have e : (fun l => Function.update (fun l S => Finsupp.single S (y l S)) i
      (fun S => (W i).differential k N (Finsupp.single S (y i S))) l (S l)) =
      Function.update (fun l => Finsupp.single (S l) (y l (S l))) i
        ((W i).differential k N (Finsupp.single (S i) (y i (S i)))) :=
    funext fun l => by
      rcases eq_or_ne l i with rfl | hl
      · simp only [Function.update_self]
      · simp only [Function.update_of_ne hl]
  rw [e]
  by_cases hp : ∀ l ∈ Finset.univ.filter (· < i), y l (S l) ≠ 0
  · rw [hsign]
    rw [Nat.cast_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun l hl => hy l _ (hp l hl)
  · push Not at hp
    obtain ⟨l, hl, hl0⟩ := hp
    have hli : l ≠ i := ((Finset.mem_filter.1 hl).2).ne
    rw [(h.tensor k).map_coord_zero l (by simp [Function.update_of_ne hli, hl0]), smul_zero,
      smul_zero]

/-- **Products keep parities and degrees.** -/
theorem tensor_mem_piece (N : ℕ) {ε : Fin m → ZMod 2} {j : Fin m → ℤ} {y : ∀ i, (W i).Space k}
    (hy : ∀ i, y i ∈ (W i).piece k N (ε i) (j i)) :
    h.tensor k y ∈ h.web.piece k N (∑ i, ε i) (∑ i, j i) := by
  intro T
  obtain ⟨S, rfl⟩ := h.rowsSetEquiv.surjective T
  rw [show h.rowsSetEquiv S = h.rowsSet S from rfl, tensor_apply_rowsSet]
  refine ⟨fun hne => ?_, ?_⟩
  · by_contra h0
    refine hne ?_
    rw [card_rowsSet, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_contra hi
    exact h0 (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [(hy i (S i)).1 hi, map_zero]))
  · have hdeg : h.web.genDegree N (h.rowsSet S) = ∑ i, (W i).genDegree N (S i) := by
      simp only [MarkedWeb.genDegree, rowsSet, Finset.sum_map, Equiv.coe_toEmbedding,
        Finset.sum_sigma, h.rowDegree_rowEquiv, h.shift_web, Finset.sum_add_distrib]
    rw [hdeg, ← Finset.sum_sub_distrib]
    exact IsWeightedHomogeneous.prod _ _ _ fun i _ =>
      MarkedWeb.isWeightedHomogeneous_renameHom (h.colour_glueSegment i) ((hy i (S i)).2)

/-- A tuple of members of the bases of the factors of the pieces. -/
abbrev Gens (W : ∀ i, MarkedWeb (B i) (col i)) : Type :=
  ∀ i, Finset (Fin (W i).numRows) × ((W i).InnerVar →₀ ℕ)

/-- The tensor product of the factors of the pieces over the ring of the marks. -/
abbrev Tensors (k : Type) [CommRing k] (colE : E → ℕ) (colI : I → ℕ)
    (W : ∀ i, MarkedWeb (B i) (col i)) : Type :=
  Gens W →₀ MvPolynomial (Σ p, Fin (Sum.elim colE colI p)) k

/-- The factors of the pieces. -/
abbrev pieceFactors (k : Type) [CommRing k] (N : ℕ) (i : Fin m) :
    ColouredKR.Factor k (Σ p, Fin (Sum.elim colE colI p)) :=
  ColouredKR.Factor.ofWeb k N (W i) (φ i) (h.colour_eq i)

variable (k)

/-- **The tensor product of the factors of the pieces over the ring of the marks is the
factorization of the glued web.** -/
def glue : Tensors k colE colI W ≃ₗ[k] h.web.Space k :=
  (Finsupp.basis fun _ : Gens W =>
      MvPolynomial.basisMonomials (Σ p, Fin (Sum.elim colE colI p)) k).equiv
    (Finsupp.basis fun _ => MvPolynomial.basisMonomials h.web.Var k) h.genEquiv

variable {k}

/-- The equivalence on a member of the basis with a coefficient. -/
theorem glue_single (g : Gens W)
    (p : MvPolynomial (Σ p, Fin (Sum.elim colE colI p)) k) :
    h.glue k (Finsupp.single g p) =
      h.markHom k p • h.tensor k fun i => ColouredKR.basisElement k (W i) (g i) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [Finsupp.single_add, map_add, hp, hq, map_add, add_smul]
  | monomial ν c =>
    have e : (Finsupp.single g (monomial ν c) : Tensors k colE colI W) =
        c • (Finsupp.basis fun _ => MvPolynomial.basisMonomials
          (Σ p, Fin (Sum.elim colE colI p)) k) ⟨g, ν⟩ := by
      rw [Finsupp.coe_basis, coe_basisMonomials, Finsupp.smul_single, smul_monomial, smul_eq_mul,
        mul_one]
    have hg : ∀ i, h.pieceHom k i ((W i).innerMonomial k (g i).2) =
        monomial (Finsupp.mapDomain (h.innerVar i) (g i).2) 1 := fun i => by
      rw [MarkedWeb.innerMonomial]
      show rename _ (rename _ _) = _
      rw [rename_rename, rename_monomial]
      rfl
    rw [e, map_smul, glue, Module.Basis.equiv_apply, genEquiv_apply, Finsupp.coe_basis,
      coe_basisMonomials,
      show (fun i => ColouredKR.basisElement k (W i) (g i)) =
        fun i => Finsupp.single (g i).1 ((W i).innerMonomial k (g i).2) from rfl,
      tensor_single, markHom, rename_monomial, Finsupp.smul_single, Finsupp.smul_single,
      Finset.prod_congr rfl fun i _ => hg i, ← monomial_sum_one, smul_monomial, smul_eq_mul]
    rw [smul_eq_mul, monomial_mul, mul_one]

/-- The equivalence is semilinear along the ring of the marks. -/
theorem glue_smul (q : MvPolynomial (Σ p, Fin (Sum.elim colE colI p)) k)
    (x : Tensors k colE colI W) :
    h.glue k (q • x) = h.markHom k q • h.glue k x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | single g p => rw [Finsupp.smul_single, glue_single, glue_single, smul_eq_mul, map_mul, mul_smul]

/-- An element of one piece put into a member of the basis. -/
theorem glue_mapDomain_expand (g : Gens W) (i : Fin m)
    (y : (W i).Space k) :
    h.glue k ((ColouredKR.expand (W i) (φ i) (h.colour_eq i) y).mapDomain
        (Function.update g i)) =
      h.tensor k (Function.update (fun l => ColouredKR.basisElement k (W l) (g l)) i y) := by
  induction y using ColouredKR.boundary_induction with
  | zero => simp [ColouredKR.expand, MultilinearMap.map_update_zero]
  | add x y hx hy =>
    rw [ColouredKR.expand_add, Finsupp.mapDomain_add, map_add, hx, hy,
      MultilinearMap.map_update_add]
  | basis νb c u =>
    rw [ColouredKR.expand_smul_basisElement, Finsupp.mapDomain_single, glue_single,
      tensor_update_smul, h.pieceHom_boundaryInclusion]
    congr 2
    funext l
    rcases eq_or_ne l i with rfl | hl
    · simp only [Function.update_self]
    · simp only [Function.update_of_ne hl]

/-- **The equivalence commutes with the differentials.** -/
theorem glue_totalD (N : ℕ) (x : Tensors k colE colI W) :
    h.glue k (ColouredKR.totalD (h.pieceFactors k N) x) = h.web.differential k N (h.glue k x) := by
  refine Finsupp.induction_linear (motive := fun x : Tensors k colE colI W =>
    h.glue k (ColouredKR.totalD (h.pieceFactors k N) x) = h.web.differential k N (h.glue k x)) x
    ?_ (fun x y hx hy => ?_) fun g p => ?_
  · exact (congrArg (h.glue k) (map_zero _)).trans
      ((map_zero _).trans (by rw [map_zero, map_zero]))
  · refine (congrArg (h.glue k) (map_add _ x y)).trans ((map_add _ _ _).trans ?_)
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) hx hy
  · refine (congrArg (h.glue k) (Finsupp.linearCombination_single _ _ _)).trans ?_
    refine (h.glue_smul p _).trans ?_
    rw [glue_single, map_smul, h.differential_tensor N _ (fun i => (g i).1.card) fun i S hS => ?_]
    · refine congrArg (_ • ·) ((map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
      refine (map_zsmul _ _ _).trans ?_
      refine Eq.trans (congrArg (_ • ·) (h.glue_mapDomain_expand g i _)) ?_
      rw [← Int.cast_smul_eq_zsmul (MvPolynomial h.web.Var k)]
      refine congrArg (· • _) ?_
      have e : ∀ s : Finset (Fin m), ((((∑ l ∈ s, (((g l).1.card : ZMod 2).val : ℤ))).negOnePow :
          ℤ) : MvPolynomial h.web.Var k) = (-1) ^ ∑ l ∈ s, (g l).1.card := fun s => by
        induction s using Finset.induction with
        | empty => simp
        | insert l s hl ih =>
          rw [Finset.sum_insert hl, Finset.sum_insert hl, Int.negOnePow_add, Units.val_mul,
            ColouredKR.negOnePow_val, Int.cast_mul, ih, pow_add]
          simp
      exact e _
    · rw [ColouredKR.basisElement] at hS
      by_cases hSg : (g i).1 = S
      · rw [hSg]
      · exact absurd (Finsupp.single_eq_of_ne' hSg) hS

/-- The equivalence keeps parities and degrees. -/
theorem glue_mem_piece {N : ℕ} {ε : ZMod 2} {i j : ℤ}
    {x : Tensors k colE colI W}
    (hx : x ∈ ColouredKR.totalPiece (h.pieceFactors k N) MarkedWeb.varDegree ε i j) :
    h.glue k x ∈ h.web.piece k N ε j := by
  rw [← x.sum_single, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun g hg => ?_
  rw [glue_single]
  have hpar := fun hne => Finsupp.mem_support_iff.1 hg ((hx g).1 hne)
  have hε : ∑ l, ((g l).1.card : ZMod 2) = ε := (not_not.1 hpar).1
  have h₁ := MarkedWeb.isHomogeneous_smul (W := h.web) (N := N)
    (h.isWeightedHomogeneous_markHom k ((hx g).2)) _ _ _
    (h.tensor_mem_piece N fun l => ColouredKR.basisElement_mem_piece N (g l))
  convert h₁ using 2
  · rw [hε, add_zero]
  · exact (add_sub_cancel _ j).symm
  · rfl

/-- The inverse keeps parities and degrees. -/
theorem glue_symm_mem_totalPiece {N : ℕ} {ε : ZMod 2} {j : ℤ} {x : h.web.Space k}
    (hx : x ∈ h.web.piece k N ε j) :
    (h.glue k).symm x ∈ ColouredKR.totalPiece (h.pieceFactors k N) MarkedWeb.varDegree ε 0 j := by
  classical
  refine MarkedWeb.piece_induction (P := fun x => (h.glue k).symm x ∈
    ColouredKR.totalPiece (h.pieceFactors k N) MarkedWeb.varDegree ε 0 j)
    (by rw [map_zero]; exact zero_mem _)
    (fun x y hx hy => by rw [map_add]; exact add_mem hx hy) (fun T p hT hp => ?_) hx
  rw [p.as_sum, Finsupp.single_finsetSum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨⟨g, ν⟩, hgν⟩ := h.genEquiv.surjective ⟨T, d⟩
  rw [genEquiv_apply, Sigma.mk.inj_iff, heq_eq_eq] at hgν
  obtain ⟨rfl, rfl⟩ := hgν
  have e : ∀ c : k, (h.glue k).symm (Finsupp.single (h.rowsSet fun i => (g i).1)
      (monomial (Finsupp.mapDomain h.markVar ν + ∑ i, Finsupp.mapDomain (h.innerVar i) (g i).2)
        c)) = Finsupp.single g (monomial ν c) := fun c => by
    rw [LinearEquiv.symm_apply_eq, glue_single,
      show (fun i => ColouredKR.basisElement k (W i) (g i)) =
        fun i => Finsupp.single (g i).1 ((W i).innerMonomial k (g i).2) from rfl, tensor_single,
      Finsupp.smul_single, markHom, rename_monomial, smul_eq_mul]
    congr 1
    rw [Finset.prod_congr rfl fun i _ => (show h.pieceHom k i ((W i).innerMonomial k (g i).2) =
        monomial (Finsupp.mapDomain (h.innerVar i) (g i).2) 1 by
      rw [MarkedWeb.innerMonomial]
      show rename _ (rename _ _) = _
      rw [rename_rename, rename_monomial]
      rfl), ← monomial_sum_one, monomial_mul, mul_one]
  rw [e, ColouredKR.totalPiece_eq]
  have hl : ColouredKR.totalLabel (h.pieceFactors k N) g = (ε, 0) := by
    refine Prod.ext ?_ (Finset.sum_eq_zero fun _ _ => rfl :
      ∑ l, (h.pieceFactors k N l).homDegree (g l) = 0)
    show ∑ l, ((g l).1.card : ZMod 2) = ε
    rw [← hT, card_rowsSet, Nat.cast_sum]
  have hw := hp (mem_support_iff.1 hd)
  have hmap : ∀ {σ : Type} {c : σ → ℤ} (f : σ → h.web.Var)
      (_ : ∀ v, MarkedWeb.varDegree (f v) = c v) (μ : σ →₀ ℕ),
      Finsupp.weight MarkedWeb.varDegree (Finsupp.mapDomain f μ) = Finsupp.weight c μ :=
    fun f hf μ => by
      rw [Finsupp.weight_apply, Finsupp.weight_apply,
        Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
      exact Finsupp.sum_congr fun v _ => by rw [hf]
  rw [map_add, map_sum, hmap (c := MarkedWeb.varDegree) h.markVar fun v => rfl,
    Finset.sum_congr rfl fun i _ =>
      hmap (c := MarkedWeb.varDegree) (h.innerVar i) (fun v => rfl) (g i).2] at hw
  simp only [MarkedWeb.genDegree, rowsSet, Finset.sum_map, Equiv.coe_toEmbedding,
    Finset.sum_sigma, h.rowDegree_rowEquiv, h.shift_web] at hw
  have hq : Finsupp.weight MarkedWeb.varDegree ν +
      ColouredKR.totalDegree (h.pieceFactors k N) g = j := by
    show _ + ∑ l, ((W l).shift + ∑ r ∈ (g l).1, (W l).rowDegree N r +
      Finsupp.weight MarkedWeb.varDegree (g l).2) = j
    simp only [Finset.sum_add_distrib]
    linarith
  have h₁ := smul_mem_gradedPiece
    (isWeightedHomogeneous_monomial MarkedWeb.varDegree ν (p.coeff (Finsupp.mapDomain h.markVar ν +
      ∑ i, Finsupp.mapDomain (h.innerVar i) (g i).2)) rfl)
    (single_one_mem_gradedPiece (w := MarkedWeb.varDegree)
      (lbl := ColouredKR.totalLabel (h.pieceFactors k N))
      (deg := ColouredKR.totalDegree (h.pieceFactors k N)) g)
  rw [hl, hq] at h₁
  exact Eq.mp (congrArg (· ∈ gradedPiece MarkedWeb.varDegree _ _ (ε, 0) j)
    (Finsupp.smul_single_one g _)) h₁

end IsGluing

end FoamCat

end
