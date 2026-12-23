/-
The quantum determinants of the moment matrices of a quiver are products over the arrows.
-/
import Canon.Lemmas.ChainFactorization.QuiverMomentReflection
import Canon.Lemmas.ChainFactorization.ReflectionQDet.Units
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.MomentEquation
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.CentralCharacter.MomentQDet
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.CentralCharacter.TriangularQDet

/-!
# The quantum determinants of the moment matrices of a quiver

The quantum determinant of a product of two matrices is the product of their quantum determinants if
the entries of one pass those of the other through the braiding.  So the quantum determinant of a
moment matrix is the product of those of the moment matrices of the arrows, and the product over all
vertices is known if it is for one arrow.

* `FurtherProofs.QuiverAzumaya.reflectionQDet_mul`: the quantum determinant is multiplicative.
* `FurtherProofs.QuiverAzumaya.reflectionQDet_momentProduct`: the product over the arrows.
* `FurtherProofs.QuiverAzumaya.hasMomentQDet_of_arrows`: the product over the vertices.
-/

noncomputable section

universe u v

namespace FurtherProofs.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius QuantumGroup.BraidedCopies SourceTargetQuiver
open scoped Kronecker

section Mul

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B]

/-- The braided copies of a product are the products of the braided copies. -/
theorem braidedCopy_mul {N m : ℕ} (A C : Matrix (Fin N) (Fin N) B) (p : ℕ) (hp : p < m) :
    braidedCopy q (A * C) p hp = braidedCopy q A p hp * braidedCopy q C p hp := by
  induction p with
  | zero => exact (onLeg_mul _ A C).symm
  | succ p ih =>
    simp only [braidedCopy_succ, ih, mul_assoc, Units.inv_mul_cancel_left]

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {v : V} {m : ℕ}
  {A C : Matrix (Fin (d v)) (Fin (d v)) B}

omit [DecidableEq V] in
/-- The identity on two factors. -/
theorem onLegPair_one {i j : Fin m} (hij : i ≠ j) :
    onLegPair i j (1 : Matrix (Fin (d v) × Fin (d v)) (Fin (d v) × Fin (d v)) B) = 1 := by
  rw [← onLeg_one i, ← onLegPair_legOne hij, legOne_one]

/-- The second braided copy of a matrix as a matrix on two factors. -/
theorem braidedCopy_one (hm : 1 < m) : braidedCopy (m := m) q A 1 hm =
    onLegPair ⟨0, by omega⟩ ⟨1, hm⟩ ((stdBraiding B q d).conj v A) := by
  have hij : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, hm⟩ := by simp
  have h₁ : (braiding q ⟨0, by omega⟩ ⟨1, hm⟩ : Operator B (d v) m) =
      onLegPair ⟨0, by omega⟩ ⟨1, hm⟩ ((stdBraiding B q d).hom v v) := by
    rw [stdBraiding_hom_self, braiding]
    congr 1
    ext x y
    simp [Matrix.mul_apply, flipMat, Fintype.sum_prod_type, ite_and]
    rfl
  have h₂ : (braiding q ⟨0, by omega⟩ ⟨1, hm⟩ - ((q : k) - ↑q⁻¹) • 1 : Operator B (d v) m) =
      onLegPair ⟨0, by omega⟩ ⟨1, hm⟩ ((stdBraiding B q d).inv v v) := by
    refine left_inv_eq_right_inv (braiding_inv_mul q hij) ?_
    rw [h₁, onLegPair_mul hij, (stdBraiding B q d).hom_inv, onLegPair_one hij]
  rw [Braiding.conj, ← onLegPair_mul hij, ← onLegPair_mul hij, ← h₁, ← h₂, onLegPair_legOne hij]
  rfl

/-- A braided copy of a matrix commutes with the later copies of a matrix that it passes. -/
theorem commute_braidedCopy (h : IsBraidPair q d C A) {p r : ℕ} (hp : p < r) (hr : r < m) :
    Commute (braidedCopy q A r hr) (braidedCopy q C p (hp.trans hr)) := by
  induction p generalizing r with
  | zero =>
    induction r with
    | zero => exact absurd hp (lt_irrefl 0)
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hr₀
      · rw [isBraidPair_iff_passes] at h
        have hij : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, hr⟩ := by simp
        rw [braidedCopy_one]
        change _ * onLeg _ C = onLeg _ C * _
        rw [← onLegPair_legOne hij, onLegPair_mul hij, onLegPair_mul hij, h]
      · have h₁ := commute_adjBraiding_braidedCopy (q := q) C 0 (by omega) r hr (by omega)
          (by omega)
        rw [braidedCopy_succ]
        exact ((h₁.mul_left (ih hr₀ (by omega))).mul_left
          (Commute.units_inv_left h₁))
  | succ p ih =>
    have h₁ := commute_adjBraiding_braidedCopy (q := q) A r hr p (by omega) (by omega) (by omega)
    rw [braidedCopy_succ]
    exact ((h₁.symm.mul_right (ih (by omega) hr)).mul_right (Commute.units_inv_right h₁.symm))

/-- The product of the braided copies of a product of matrices one of which passes the other. -/
theorem braidedProduct_mul (h : IsBraidPair q d C A) :
    braidedProduct q (A * C) = braidedProduct q A * braidedProduct q C := by
  simp only [braidedProduct_eq]
  suffices ∀ (m) (hm : m ≤ d v), partialProduct q (A * C) m hm =
      partialProduct q A m hm * partialProduct q C m hm ∧ ∀ r (hr : r < d v), m ≤ r →
        Commute (braidedCopy q A r hr) (partialProduct q C m hm) from (this _ le_rfl).1
  intro m
  induction m with
  | zero => exact fun _ => ⟨(mul_one _).symm, fun _ _ _ => Commute.one_right _⟩
  | succ m ih =>
    intro hm
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    refine ⟨?_, fun r hr hmr => (h₂ r hr (by omega)).mul_right (commute_braidedCopy h hmr hr)⟩
    simp only [partialProduct, h₁, braidedCopy_mul]
    rw [mul_assoc, mul_assoc, ← mul_assoc (partialProduct q C m _), ← (h₂ m hm le_rfl).eq,
      mul_assoc]

/-- **The quantum determinant is multiplicative** for matrices one of which passes the other. -/
theorem reflectionQDet_mul (hA : IsReflection q A) (h : IsBraidPair q d C A) :
    reflectionQDet q (A * C) = reflectionQDet q A * reflectionQDet q C := by
  have key (M : Matrix (Fin (d v)) (Fin (d v)) B) : reflectionQDet q M =
      (signRow q B (d v) * braidedProduct q M) () id := by
    rw [reflectionQDet, ← sum_qSign_smul fun z => braidedProduct q M z id, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun z _ => Algebra.smul_def _ _
  have hr : signRow q B (d v) * braidedProduct q A = reflectionQDet q A • signRow q B (d v) := by
    ext ⟨⟩ x
    rw [signRow_mul_braidedProduct hA, Matrix.smul_apply, signRow, Matrix.of_apply, smul_eq_mul,
      Algebra.smul_def, Algebra.commutes]
  rw [key, key C, braidedProduct_mul h, ← Matrix.mul_assoc, hr, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul]

/-- What commutes with the entries of a matrix commutes with its quantum determinant. -/
theorem commute_reflectionQDet {N : ℕ} {A : Matrix (Fin N) (Fin N) B} {z : B}
    (h : ∀ i j, Commute z (A i j)) : Commute z (reflectionQDet q A) := by
  let S := Subalgebra.centralizer k {z}
  have hS (b : B) : b ∈ S ↔ Commute z b := by
    simp only [S, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    exact Iff.rfl
  let A' : Matrix (Fin N) (Fin N) S := Matrix.of fun i j => ⟨A i j, (hS _).2 (h i j)⟩
  have e := map_reflectionQDet (q := q) S.val A'
  exact (hS _).1 (e ▸ (reflectionQDet q A').2)

end Mul

section Product

variable {M α β : Type*} [Monoid M]

/-- Two products over lists can be exchanged if the elements in different rows and columns
commute. -/
theorem prod_map_prod_map_comm {a : α → β → M} {l : List α} (hl : l.Nodup) {L : List β}
    (hL : L.Nodup) (h : ∀ v w e f, v ≠ w → e ≠ f → Commute (a v e) (a w f)) :
    (l.map fun v => (L.map (a v)).prod).prod =
      (L.map fun e => (l.map fun v => a v e).prod).prod := by
  induction l with
  | nil => simp
  | cons v l ih =>
    obtain ⟨hv, hl⟩ := List.nodup_cons.1 hl
    simp only [List.map_cons, List.prod_cons, ih hl]
    refine (prod_map_mul_of_commute hL fun e f hef => ?_).symm
    refine Commute.list_prod_left _ _ fun z hz => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    exact h w v e f (fun e' => hv (e' ▸ hw)) hef

end Product

section Quiver

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B]
  {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}
  {G : Q.MatrixFamily d B} {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
  {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B} (h : IsLocalizedFamily q G Gs Gt)
include h

/-- The moment matrices of two arrows exchange, also at different vertices. -/
theorem isBraidPair_arrowMoment' {e f : Q.I₁} (hef : e < f) (v w : Q.I₀) :
    IsBraidPair q d (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v e)
      (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt w f) := by
  have hr (x : Q.I₁ ⊕ Q.I₁) (hx : Sum.elim id id x < f) :
      IsBraidPair q d (G x) (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt w f) :=
    (isBraidPair_iff_passes _ _).2 (moves_momentMatrices h x hx w)
  obtain ⟨hS, hT⟩ := isBraidPair_factors_left _ (hr (.inl e) hef) (hr (.inr e) hef)
  exact isBraidPair_arrowMoment_left hS hT (hS.inv_left (h.source_mul e) (h.mul_source e))
    (hT.inv_left (h.target_mul e) (h.mul_target e)) v

/-- The quantum determinant of a moment matrix is the product of those of the arrows. -/
theorem reflectionQDet_momentProduct [Fintype Q.I₁] (v : Q.I₀) :
    reflectionQDet q (momentProduct ((q : k) - ↑q⁻¹) G Gs Gt v) =
      ((Finset.univ : Finset Q.I₁).sort.reverse.map fun e =>
        reflectionQDet q (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v e)).prod := by
  have hl : ((Finset.univ : Finset Q.I₁).sort.reverse).Pairwise (fun a b => b < a) :=
    List.pairwise_reverse.2 (Finset.sortedLT_sort _).pairwise
  unfold momentProduct
  revert hl
  generalize (Finset.univ : Finset Q.I₁).sort.reverse = l
  intro hl
  induction l with
  | nil => exact reflectionQDet_one
  | cons e l ih =>
    obtain ⟨he, hl⟩ := List.pairwise_cons.1 hl
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← ih hl]
    refine reflectionQDet_mul (isReflection_arrowMoment h v e).1 ((isBraidPair_iff_passes _ _).2
      (Braiding.passes_list_prod _ _ _ fun M hM => ?_))
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hM
    exact (isBraidPair_iff_passes _ _).1 (isBraidPair_arrowMoment h (he f hf) v)

/-- The quantum determinants of the moment matrices of two arrows at two vertices commute. -/
theorem commute_reflectionQDet_arrowMoment {e f : Q.I₁} (hef : e ≠ f) {v w : Q.I₀} (hvw : v ≠ w) :
    Commute (reflectionQDet q (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v e))
      (reflectionQDet q (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt w f)) := by
  wlog hlt : e < f generalizing e f v w
  · exact (this hef.symm hvw.symm (lt_of_le_of_ne (not_lt.1 hlt) hef.symm)).symm
  have hb := isBraidPair_arrowMoment' h hlt v w
  simp only [IsBraidPair, vertexRMatrix_ne _ _ hvw, Matrix.one_mul, Matrix.mul_one] at hb
  have hc (i j a b) : Commute (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v e i j)
      (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt w f a b) := by
    have e := congrFun (congrFun hb (i, a)) (j, b)
    rw [legTwo_mul_legOne_apply, legOne_mul_legTwo_apply] at e
    exact e.symm
  exact commute_reflectionQDet fun a b => (commute_reflectionQDet fun i j => (hc i j a b).symm).symm

end Quiver

section Arrows

variable {q : ℂˣ} {B : Type} [Ring B] [Algebra ℂ B] {Q : SourceTargetQuiver.{0, 0}}
  [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {G : Q.MatrixFamily d B}
  {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
  {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B}

/-- The product over the vertices of the quantum determinants of the moment matrices of an arrow. -/
theorem prod_reflectionQDet_arrowMoment (h : IsLocalizedFamily q G Gs Gt) (e : Q.I₁)
    (he : Q.s e ≠ Q.t e → HasEdgeQDet q (d (Q.s e)) (d (Q.t e)))
    (hl : Q.s e = Q.t e → HasLoopQDet q (d (Q.s e))) {l : List Q.I₀} (hn : l.Nodup)
    (hv : ∀ v, v ∈ l) :
    (l.map fun v => reflectionQDet q (arrowMoment ((q : ℂ) - ↑q⁻¹) G Gs Gt v e)).prod =
      algebraMap ℂ B ((q : ℂ) ^ (2 * (d (Q.s e) * d (Q.t e)))) := by
  have hone {v : Q.I₀} (hs : Q.s e ≠ v) (ht : Q.t e ≠ v) :
      reflectionQDet q (arrowMoment ((q : ℂ) - ↑q⁻¹) G Gs Gt v e) = 1 := by
    rw [arrowMoment, dif_neg hs, dif_neg ht]
    exact reflectionQDet_one
  by_cases hst : Q.s e = Q.t e
  · rw [List.prod_map_eq_pow_single (Q.s e) _ fun v hv _ => hone hv.symm (hst ▸ hv.symm),
      List.count_eq_one_of_mem hn (hv _), pow_one]
    have e₁ := h.source_mul e
    have e₂ := h.mul_source e
    have hm : ∀ {x w : Q.I₀} (h : x = w) {M N : Matrix (Fin (d x)) (Fin (d x)) B},
        M * N = 1 → atVertexMatrix h M * atVertexMatrix h N = 1 := by
      rintro x _ rfl M N h
      exact h
    have e₃ := hm hst.symm (h.target_mul e)
    have e₄ := hm hst.symm (h.mul_target e)
    rw [sourceFactor, dif_pos hst] at e₁ e₂
    rw [targetFactor, dif_pos hst] at e₃ e₄
    rw [arrowMoment, dif_pos rfl, dif_pos hst.symm, sourceFactor, dif_pos hst, targetFactor,
      dif_pos hst]
    exact (hl hst B _ _ (Gs e) (atVertexMatrix hst.symm (Gt e)) (h.loop e hst) e₁ e₂ e₃ e₄).trans
      (congrArg (fun n => algebraMap ℂ B ((q : ℂ) ^ (2 * (d (Q.s e) * n)))) (congrArg d hst))
  · have h₁ : arrowMoment ((q : ℂ) - ↑q⁻¹) G Gs Gt (Q.s e) e = Gs e := by
      rw [arrowMoment, dif_pos rfl, dif_neg (Ne.symm hst)]
      rfl
    have h₂ : arrowMoment ((q : ℂ) - ↑q⁻¹) G Gs Gt (Q.t e) e =
        targetFactor ((q : ℂ) - ↑q⁻¹) G e := by
      rw [arrowMoment, dif_neg hst, dif_pos rfl]
      rfl
    have e₁ := h.source_mul e
    have e₂ := h.mul_source e
    rw [sourceFactor, dif_neg hst] at e₁ e₂
    have hE : reflectionQDet q (Gs e) * reflectionQDet q (targetFactor ((q : ℂ) - ↑q⁻¹) G e) =
        algebraMap ℂ B ((q : ℂ) ^ (2 * (d (Q.s e) * d (Q.t e)))) := by
      rw [targetFactor, dif_neg hst]
      exact he hst B _ _ (Gs e) (h.edge e hst) e₁ e₂
    have hT := isReflection_arrowMoment h (Q.t e) e
    rw [h₂] at hT
    obtain ⟨u, hu⟩ := isUnit_reflectionQDet_of_isUnit hT.1 hT.2
    have hc : Commute (reflectionQDet q (targetFactor ((q : ℂ) - ↑q⁻¹) G e))
        (reflectionQDet q (Gs e)) := by
      rw [← hu] at hE ⊢
      rw [(Units.eq_mul_inv_iff_mul_eq u).2 hE]
      exact (Algebra.commute_algebraMap_right _ _).mul_right (Commute.units_inv_right (.refl _))
    have hg (v : Q.I₀) : reflectionQDet q (arrowMoment ((q : ℂ) - ↑q⁻¹) G Gs Gt v e) =
        (if v = Q.s e then reflectionQDet q (Gs e) else 1) *
          if v = Q.t e then reflectionQDet q (targetFactor ((q : ℂ) - ↑q⁻¹) G e) else 1 := by
      rcases eq_or_ne v (Q.s e) with rfl | hs
      · rw [if_pos rfl, if_neg hst, mul_one, h₁]
      rcases eq_or_ne v (Q.t e) with rfl | ht
      · rw [if_neg hs, if_pos rfl, one_mul, h₂]
      · rw [if_neg hs, if_neg ht, one_mul, hone hs.symm ht.symm]
    simp only [hg]
    rw [prod_map_mul_of_commute hn fun v w _ => ?_, ← hE,
      List.prod_map_eq_pow_single (Q.s e) _ fun v hv _ => if_neg hv,
      List.prod_map_eq_pow_single (Q.t e) _ fun v hv _ => if_neg hv,
      List.count_eq_one_of_mem hn (hv _), List.count_eq_one_of_mem hn (hv _), pow_one, pow_one,
      if_pos rfl, if_pos rfl]
    split_ifs
    exacts [hc, .one_right _, .one_left _, .one_left _]

/-- **The product of the quantum determinants of the moment matrices** of a quiver is known if it is
for every arrow. -/
theorem hasMomentQDet_of_arrows [Fintype Q.I₁]
    (he : ∀ e, Q.s e ≠ Q.t e → HasEdgeQDet q (d (Q.s e)) (d (Q.t e)))
    (hl : ∀ e, Q.s e = Q.t e → HasLoopQDet q (d (Q.s e))) : HasMomentQDet q Q d := by
  intro B _ _ G Gs Gt h l hn hv
  have hL : ((Finset.univ : Finset Q.I₁).sort.reverse).Nodup :=
    List.nodup_reverse.2 (Finset.sort_nodup _ _)
  simp only [reflectionQDet_momentProduct h]
  rw [prod_map_prod_map_comm hn hL fun v w e f hvw hef =>
    commute_reflectionQDet_arrowMoment h hef hvw]
  simp only [prod_reflectionQDet_arrowMoment h _ (he _) (hl _) hn hv]
  refine ((map_list_prod (algebraMap ℂ B) _).trans (by rw [List.map_map]; rfl)).symm.trans
    (congrArg (algebraMap ℂ B) ((List.prod_toFinset _ hL).symm.trans ?_))
  rw [List.toFinset_reverse, Finset.sort_toFinset, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

end Arrows

end FurtherProofs.QuiverAzumaya
