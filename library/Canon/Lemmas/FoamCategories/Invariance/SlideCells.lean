/-
The operators of the half slide as 2-morphisms between products of divided powers.
-/
import Canon.Lemmas.FoamCategories.Invariance.CellOperator
import Canon.Lemmas.FoamCategories.Invariance.SlideDegrees
import Canon.Lemmas.FoamCategories.Invariance.SlideDiagrams

/-!
# The operators of the half slide as 2-morphisms

The idempotent of the divided powers of a term of a column has the operator
`FoamCat.SlideData.idem` (`FoamCat.SlideData.opOf_divIdem`).  The maps and the differentials of
the column are the operators of homogeneous 2-morphisms between the products of divided powers,
fixed by their idempotents (`FoamCat.SlideData.exists_mapCell`,
`FoamCat.SlideData.exists_diffCell`).

## Main results

* `FoamCat.SlideData.opOf_divIdem`, `FoamCat.SlideData.exists_mapCell`,
  `FoamCat.SlideData.exists_diffCell`.
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra MulOpposite

namespace FoamCat

noncomputable section

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k} [HasCoreRel α Q R]

namespace SlideData

attribute [local instance] fintypeWordOf

variable (D : SlideData α R Q) (hl : D.left = []) (hr : D.right = []) {mu : X}
  (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ}

/-- The product of divided powers of a term of a column, as a 1-morphism. -/
abbrev word (t : SlideTerm) (p s : ℕ)
    (hw : D.base + QuantumGroup.Udot.wtDiv α (slideWord t D.i D.j p s) = mu) :
    (PresentedBicategory.mk D.base : PresentedBicategory k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk mu :=
  divHom (slideWord t D.i D.j p s) D.base mu hw

include hl hr in
/-- **The operator of the idempotent of the divided powers of a term.** -/
theorem opOf_divIdem (t : SlideTerm) (p s : ℕ)
    (hw : D.base + QuantumGroup.Udot.wtDiv α (slideWord t D.i D.j p s) = mu) :
    opOf (KacMoody.divIdem _ D.base mu hw : D.word t p s hw ⟶ D.word t p s hw) = D.idem t p s := by
  rw [KacMoody.divIdem, opOf_cell]
  exact D.P_mul_diagOp_seqIdem_slide hl hr t p s

include hl hr in
/-- A homogeneous span of diagrams cut by the idempotents of two terms is a 2-morphism fixed by
them, with the operator of the product. -/
theorem exists_cutCell (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    {t t' : SlideTerm} {p s p' s' : ℕ}
    (hw : D.base + QuantumGroup.Udot.wtDiv α (slideWord t D.i D.j p s) = mu)
    (hw' : D.base + QuantumGroup.Udot.wtDiv α (slideWord t' D.i D.j p' s') = mu)
    {m : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) D.base
      (plainWord (slideWord t D.i D.j p s)) (plainWord (slideWord t' D.i D.j p' s')))
    {n : ℤ} (hmn : m ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) n) :
    ∃ θ : D.word t p s hw ⟶ D.word t' p' s' hw',
      θ ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) R D.base _ _ n ∧
      KacMoody.divIdem _ _ _ hw ≫ θ ≫ KacMoody.divIdem _ _ _ hw' = θ ∧
      opOf θ = D.idem t p s *
        (P D.base [] (plainWord (slideWord t D.i D.j p s)) * diagOp α R D.base m) *
          D.idem t' p' s' := by
  have he := fun (t : SlideTerm) (p s : ℕ)
      (hw : D.base + QuantumGroup.Udot.wtDiv α (slideWord t D.i D.j p s) = mu) =>
    KacMoody.divIdem_comp_self (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) (R := R)
      Q (HasCoreRel.sub (α := α)) hQ0 (slideWord t D.i D.j p s) D.base mu hw
  refine ⟨KacMoody.divIdem _ _ _ hw ≫
    (cell (D.word t p s hw) (D.word t' p' s' hw') m hm) ≫ KacMoody.divIdem _ _ _ hw', ?_,
    idem_sandwich_idem _ (he t p s hw) (he t' p' s' hw'), ?_⟩
  · have h0 := fun (t : SlideTerm) (p s : ℕ)
        (hw : D.base + QuantumGroup.Udot.wtDiv α (slideWord t D.i D.j p s) = mu) =>
      Hom₂.mk_mem_degree (R := R) (x := plainWord (slideWord t D.i D.j p s))
        (y := plainWord (slideWord t D.i D.j p s))
        (seqIdem_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
          (codEx := leftCod) D.base (slideWord t D.i D.j p s) [])
        (seqIdem_mem_homogeneousPart C (h := h) (leftDeg C h) hα D.base _ [])
    have h1 := Hom₂.comp_mem_degree (h0 t p s hw)
      (Hom₂.comp_mem_degree (Hom₂.mk_mem_degree (R := R) hm hmn) (h0 t' p' s' hw'))
    rw [add_zero, zero_add] at h1
    exact h1
  · have e : opOf (cell (D.word t p s hw) (D.word t' p' s' hw') m hm) =
        P D.base [] (plainWord (slideWord t D.i D.j p s)) * diagOp α R D.base m :=
      opOf_cell (f := D.word t p s hw) (g := D.word t' p' s' hw') hm
    rw [opOf_comp, opOf_comp, D.opOf_divIdem hl hr, D.opOf_divIdem hl hr, e, ← mul_assoc]

include hl hr in
/-- The idempotent of a term only sees its word. -/
theorem idem_mul_P (t : SlideTerm) (p s : ℕ) :
    D.idem t p s * P D.base [] (plainWord (slideWord t D.i D.j p s)) = D.idem t p s := by
  have hw : D.base + QuantumGroup.Udot.wtDiv α (slideWord t D.i D.j p s) = _ := rfl
  have e := congrArg opOf (Category.comp_id
    (KacMoody.divIdem _ D.base _ hw : D.word t p s hw ⟶ D.word t p s hw))
  rw [opOf_comp, opOf_id, D.opOf_divIdem hl hr] at e
  exact e

include hl hr in
/-- **A differential of a column is the operator of a 2-morphism.** -/
theorem exists_diffCell (hα : ∀ i j, h i (α j) = C.cartan i j) (t : SlideTerm) {p s : ℕ}
    (hw : D.base + QuantumGroup.Udot.wtDiv α (slideWord t D.i D.j p s) = mu)
    (hw' : D.base + QuantumGroup.Udot.wtDiv α (slideWord t D.i D.j (p + 1) (s + 1)) = mu) :
    ∃ θ : D.word t p s hw ⟶ D.word t (p + 1) (s + 1) hw',
      θ ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) R D.base _ _
        ((C.d D.i : ℤ) * (1 - h D.i D.base + 2 * s) +
          t.onLowW (-((C.d D.j : ℤ) * C.cartan D.j D.i))) ∧
      KacMoody.divIdem _ _ _ hw ≫ θ ≫ KacMoody.divIdem _ _ _ hw' = θ ∧
      opOf θ = D.diff t p s := by
  obtain ⟨θ, hdeg, hfix, hop⟩ := D.exists_cutCell hl hr C hα D.hQ0 hw hw'
    (slideDiffDiagram_mem_cells D.scalar D.base D.i D.j t p s)
    (slideDiffDiagram_mem_homogeneousPart C hα D.scalar D.base D.i D.j t p s)
  refine ⟨θ, hdeg, hfix, hop.trans ?_⟩
  rw [D.P_mul_diagOp_diffDiagram hl hr, ← mul_assoc (D.idem t p s), D.idem_mul_P hl hr, diff]
  simp only [mul_assoc]

include hl hr in
/-- **A map of a column is the operator of a 2-morphism.** -/
theorem exists_mapCell [Fact (IsHomogeneous C.pairing Q)]
    (hα : ∀ i j, h i (α j) = C.cartan i j) {t t' : SlideTerm} {p s : ℕ}
    (hw : D.base + QuantumGroup.Udot.wtDiv α (slideWord t D.i D.j p s) = mu)
    (hw' : D.base + QuantumGroup.Udot.wtDiv α (slideWord t' D.i D.j p s) = mu)
    {x : Module.End k (UFam k α R D.base)} {z : (KLRAlgebra Q (markedLetters D.i D.j (p + 1)))ᵐᵒᵖ}
    {n : ℤ} (hz : D.window (p + 1) s z = x)
    (hends : IsBetween (D.winIdem (p + 1) (D.tail s) (t.place p) t.start (t.size p))
      (D.winIdem (p + 1) (D.tail s) (t'.place p) t'.start (t'.size p)) x)
    (hzends : IsBetween
      (kIdem (markedP Q D.i D.j (p + 1)) (markedX Q D.i D.j (p + 1)) (markedT Q D.i D.j (p + 1))
        (t.place p) t.start (t.size p))
      (kIdem (markedP Q D.i D.j (p + 1)) (markedX Q D.i D.j (p + 1)) (markedT Q D.i D.j (p + 1))
        (t'.place p) t'.start (t'.size p)) z)
    (hzn : unop z ∈ grading C.pairing Q (markedLetters D.i D.j (p + 1)) n) :
    ∃ θ : D.word t p s hw ⟶ D.word t' p s hw',
      θ ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) R D.base _ _ n ∧
      KacMoody.divIdem _ _ _ hw ≫ θ ≫ KacMoody.divIdem _ _ _ hw' = θ ∧
      opOf θ = x * D.down (p + 1) s := by
  have hM := isLinearMarked_markedLetters (Q := Q) (p + 1) D.hij D.hQ (D.hQs _ _)
  have h1 : markedP Q D.i D.j (p + 1) (t.place p) * z = z := by
    conv_lhs => rw [← hzends.1, ← mul_assoc]
    conv_rhs => rw [← hzends.1]
    rw [kIdem, ← mul_assoc (markedP Q D.i D.j (p + 1) _), hM.idem _ (by
      have := t.place_le p
      omega)]
  have h2 : z * markedP Q D.i D.j (p + 1) (t'.place p) = z := by
    have hp := t'.place_le p
    have hb := hM.isNilHeckeAt (j := t'.place p) (lo := t'.start) (N := t'.size p) (by omega)
      (t'.start_add_size_le p) (t'.place_outside p)
    have hc : Commute (markedP Q D.i D.j (p + 1) (t'.place p)) _ :=
      Commute.mul_right (hb.nilLong_comm le_rfl) (hb.isCut_nilStair le_rfl).comm
    have e : kIdem (markedP Q D.i D.j (p + 1)) (markedX Q D.i D.j (p + 1))
        (markedT Q D.i D.j (p + 1)) (t'.place p) t'.start (t'.size p) *
          markedP Q D.i D.j (p + 1) (t'.place p) =
        kIdem (markedP Q D.i D.j (p + 1)) (markedX Q D.i D.j (p + 1)) (markedT Q D.i D.j (p + 1))
          (t'.place p) t'.start (t'.size p) := by
      rw [kIdem, mul_assoc, ← hc.eq, ← mul_assoc, hb.idem]
    conv_lhs => rw [← hzends.2, mul_assoc, e]
    exact hzends.2
  obtain ⟨m, hm, hmn, hop⟩ := exists_windowDiagram (α := α) (R := R) D.hQ0 D.hQs C h D.base
    (List.replicate s (-1, D.i))
    (x := ⟨_, coe_markedWord D.i D.j (p + 1) (t.place_le p)⟩)
    (y := ⟨_, coe_markedWord D.i D.j (p + 1) (t'.place_le p)⟩) h1 h2 hzn
  obtain ⟨θ, hdeg, hfix, hθ⟩ := D.exists_cutCell hl hr C hα D.hQ0 hw hw'
    (m := m) (by rw [plainWord_slideWord, plainWord_slideWord]; exact hm) hmn
  refine ⟨θ, hdeg, hfix, hθ.trans ?_⟩
  have hwin : P D.base [] (plainWord (slideWord t D.i D.j p s)) * diagOp α R D.base m = x := by
    rw [plainWord_slideWord, hop, ← hz, window, markedWindow, hl, tail, hr, List.append_nil]
  rw [hwin, mul_assoc, idem, idem, ← mul_assoc x, hends.2,
    D.mul_down_mul _ hz, hends.1]

end SlideData

end

end FoamCat
