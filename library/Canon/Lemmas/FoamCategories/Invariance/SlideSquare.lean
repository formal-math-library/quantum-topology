/-
Two differentials of a column compose to zero.
-/
import Canon.Lemmas.FoamCategories.Invariance.SlideCells
import Canon.Lemmas.FoamCategories.Rickard.Terms

/-!
# The square of the differentials of a column

On `E_j E_i E_i^(p) F_i^(s)`, `E_i E_j E_i^(p) F_i^(s)` and `E_j E_i^(p+1) F_i^(s)` the
differential is a cup between two thick strands with strands on the left, so two of them compose to
zero as two cups do; on `E_i^(p+1) E_j F_i^(s)` the same follows through the projection
(`FoamCat.SlideData.diff_mul_diff`).

## Main results

* `FoamCat.wtDiv_slideWord`, `FoamCat.SlideData.diff_mul_diff`.
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra MulOpposite

namespace FoamCat

/-- The weight of a term of a column. -/
theorem wtDiv_slideWord {I : Type u} {X : Type v} [AddCommGroup X] (α : I → X) (t : SlideTerm)
    (i j : I) (p s : ℕ) :
    QuantumGroup.Udot.wtDiv α (slideWord t i j p s) = α j + ((p : ℤ) + 1 - s) • α i := by
  cases t <;>
    simp [slideWord, SlideTerm.letters, QuantumGroup.Udot.wtDiv, add_smul, sub_smul] <;> abel

noncomputable section

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k} [HasCoreRel α Q R]

namespace SlideData

variable (D : SlideData α R Q) (hl : D.left = []) (hr : D.right = [])

include hl hr in
/-- The idempotent of a term is an idempotent. -/
theorem idem_mul_self (t : SlideTerm) (p s : ℕ) :
    D.idem t p s * D.idem t p s = D.idem t p s := by
  have hw : D.base + QuantumGroup.Udot.wtDiv α (slideWord t D.i D.j p s) = _ := rfl
  have e := congrArg opOf (KacMoody.divIdem_comp_self (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) (R := R) Q (HasCoreRel.sub (α := α)) D.hQ0 _ D.base _ hw)
  rw [opOf_comp, D.opOf_divIdem hl hr] at e
  exact e

include hl hr in
/-- Two differentials of a term with strands of the left only beside the two blocks compose to
zero. -/
theorem diff_mul_diff_of_ne {h : I → X →+ ℤ} {c : X → I → kˣ} [HasLeftRel α h Q c R]
    {t : SlideTerm} (ht : t ≠ .lowW) (p s : ℕ) :
    D.diff t p s * D.diff t (p + 1) (s + 1) = 0 := by
  obtain ⟨u, hu⟩ : ∃ u : List I, ∀ p' s',
      (∀ x : List (ℤˣ × I × ℕ), x = twoBlock 1 D.i (t.size p') s' →
        plainWord (slideWord t D.i D.j p' s') = upWord u ++ plainWord x ∧
        (seqIdem k α D.base (slideWord t D.i D.j p' s') [] :
            PreCell k (Letter I) (Gen I X (LeftGen I X))) =
          whisk k (upWord u) [] (seqIdem k α D.base x [])) ∧
      upWord (markedWord D.i D.j (p' + 1) (t.place p')) =
        upWord u ++ List.replicate (t.size p') (1, D.i) := by
    cases t
    case lowW => exact absurd rfl ht
    case srcA =>
      refine ⟨[D.j, D.i], fun p' s' => ⟨?_, by
        simp [markedWord, SlideTerm.place, SlideTerm.size, List.replicate_succ]⟩⟩
      rintro x rfl
      rw [whisk_seqIdem]
      constructor <;> simp [slideWord, SlideTerm.letters, SlideTerm.size, twoBlock, plainWord,
        seqIdem, blockIdem_one]
    case srcB =>
      refine ⟨[D.i, D.j], fun p' s' => ⟨?_, by
        simp [markedWord, SlideTerm.place, SlideTerm.size]⟩⟩
      rintro x rfl
      rw [whisk_seqIdem]
      constructor <;> simp [slideWord, SlideTerm.letters, SlideTerm.size, twoBlock, plainWord,
        seqIdem, blockIdem_one]
    case lowL =>
      refine ⟨[D.j], fun p' s' => ⟨?_, by
        simp [markedWord, SlideTerm.place, SlideTerm.size]⟩⟩
      rintro x rfl
      rw [whisk_seqIdem]
      constructor <;> simp [slideWord, SlideTerm.letters, SlideTerm.size, twoBlock, plainWord,
        seqIdem, blockIdem_one]
  have hsize : t.size (p + 1) = t.size p + 1 ∧ t.size (p + 2) = t.size p + 2 := by
    cases t <;> simp [SlideTerm.size]
  set m := t.size p
  have hwi : ∀ d : ℕ, D.base + QuantumGroup.Udot.wtDiv α (twoBlock 1 D.i (m + d) (s + d)) =
      D.base + ((m : ℤ) - s) • α D.i := fun d => by
    simp [twoBlock, QuantumGroup.Udot.wtDiv, sub_smul, add_smul]
    abel
  have key := cupCell_divIdem_cupCell (h := h) (c := c) (R := R) (k := k) (D.hQ0 D.i) (hwi 0)
    (hwi 1) (hwi 2)
  unfold KacMoody.divIdem cupCell at key
  simp only [cell_comp_cell] at key
  have hid : cupDiagram k α D.base 1 D.i m s *
      (seqIdem k α D.base (twoBlock 1 D.i (m + 1) (s + 1)) [] *
        (cupDiagram k α D.base 1 D.i (m + 1) (s + 1) *
          seqIdem k α D.base (twoBlock 1 D.i (m + 2) (s + 2)) [])) ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R D.base
        (plainWord (twoBlock 1 D.i m s)) (plainWord (twoBlock 1 D.i (m + 2) (s + 2))) :=
    Hom₂.mk_eq_zero_iff.1 key
  have hdd : ∀ p' s', slideDiffDiagram k α D.scalar D.base D.i D.j t p' s' =
      (((D.scalar (wordAct (act α) (List.replicate s' (-1, D.i)) D.base) D.i)⁻¹ : kˣ) : k) •
        whisk k (upWord u) [] (cupDiagram k α D.base 1 D.i (t.size p') s') := fun p' s' => by
    have e : whisk k (upWord u) [] (gen k α D.base (List.replicate (t.size p') (1, D.i))
        (Gen.lunit D.i) (List.replicate s' (-1, D.i))) =
        gen k α D.base (upWord (markedWord D.i D.j (p' + 1) (t.place p'))) (Gen.lunit D.i)
          (List.replicate s' (-1, D.i)) := by
      rw [whisk_gen_of_eq (lam := D.base) (mu := D.base) _ _ _ _ _ rfl, List.append_nil,
        (hu p' s').2]
    simp only [cupDiagram, cupGen, if_true]
    rw [e]
    cases t
    case lowW => exact absurd rfl ht
    all_goals simp [slideDiffDiagram]
  set mu := D.base + (α D.j + ((p : ℤ) + 1 - s) • α D.i)
  have hw : ∀ d : ℕ,
      D.base + QuantumGroup.Udot.wtDiv α (slideWord t D.i D.j (p + d) (s + d)) = mu := fun d => by
    rw [wtDiv_slideWord, show ((p + d : ℕ) : ℤ) + 1 - (s + d : ℕ) = (p : ℤ) + 1 - s by
      push_cast; ring]
  have hw₀ : D.base + QuantumGroup.Udot.wtDiv α (slideWord t D.i D.j p s) = mu := hw 0
  let e₀ : D.word t p s hw₀ ⟶ D.word t p s hw₀ := KacMoody.divIdem _ _ _ hw₀
  let e₁ : D.word t (p + 1) (s + 1) (hw 1) ⟶ D.word t (p + 1) (s + 1) (hw 1) :=
    KacMoody.divIdem _ _ _ (hw 1)
  let e₂ : D.word t (p + 2) (s + 2) (hw 2) ⟶ D.word t (p + 2) (s + 2) (hw 2) :=
    KacMoody.divIdem _ _ _ (hw 2)
  let c₀ := cell (D.word t p s hw₀) (D.word t (p + 1) (s + 1) (hw 1))
    (slideDiffDiagram k α D.scalar D.base D.i D.j t p s)
    (slideDiffDiagram_mem_cells D.scalar D.base D.i D.j t p s)
  let c₁ := cell (D.word t (p + 1) (s + 1) (hw 1)) (D.word t (p + 2) (s + 2) (hw 2))
    (slideDiffDiagram k α D.scalar D.base D.i D.j t (p + 1) (s + 1))
    (slideDiffDiagram_mem_cells D.scalar D.base D.i D.j t (p + 1) (s + 1))
  have e₀' : plainWord (slideWord t D.i D.j p s) =
      upWord u ++ plainWord (twoBlock 1 D.i m s) := ((hu p s).1 _ rfl).1
  have e₂' : plainWord (slideWord t D.i D.j (p + 2) (s + 2)) =
      upWord u ++ plainWord (twoBlock 1 D.i (m + 2) (s + 2)) := by
    rw [← hsize.2]
    exact ((hu (p + 2) (s + 2)).1 _ rfl).1
  have hmem : slideDiffDiagram k α D.scalar D.base D.i D.j t p s *
      (seqIdem k α D.base (slideWord t D.i D.j (p + 1) (s + 1)) [] *
        (slideDiffDiagram k α D.scalar D.base D.i D.j t (p + 1) (s + 1) *
          seqIdem k α D.base (slideWord t D.i D.j (p + 2) (s + 2)) [])) ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R D.base
        (plainWord (slideWord t D.i D.j p s))
        (plainWord (slideWord t D.i D.j (p + 2) (s + 2))) := by
    rw [hdd, hdd, ((hu (p + 1) (s + 1)).1 _ rfl).2, ((hu (p + 2) (s + 2)).1 _ rfl).2, hsize.1,
      hsize.2, e₀', e₂']
    simp only [smul_mul_assoc, mul_smul_comm, ← map_mul]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    have hI := whisk_mem_ideal (a := D.base) (upWord u) [] hid
    simp only [List.append_nil] at hI
    exact hI
  have hzero : c₀ ≫ e₁ ≫ c₁ ≫ e₂ = 0 := by
    simp only [c₀, c₁, e₁, e₂, KacMoody.divIdem]
    exact Hom₂.mk_eq_zero_iff.2 hmem
  have h1 : D.diff t p s = opOf (e₀ ≫ c₀ ≫ e₁) := by
    have e : opOf c₀ = P D.base [] (plainWord (slideWord t D.i D.j p s)) *
        diagOp α R D.base (slideDiffDiagram k α D.scalar D.base D.i D.j t p s) :=
      opOf_cell (f := D.word t p s hw₀) (g := D.word t (p + 1) (s + 1) (hw 1)) _
    rw [opOf_comp, opOf_comp, D.opOf_divIdem hl hr, D.opOf_divIdem hl hr, e,
      D.P_mul_diagOp_diffDiagram hl hr, ← mul_assoc, ← mul_assoc (D.idem t p s),
      D.idem_mul_P hl hr, diff]
    simp only [mul_assoc]
  have h2 : D.diff t (p + 1) (s + 1) = opOf (e₁ ≫ c₁ ≫ e₂) := by
    have e : opOf c₁ = P D.base [] (plainWord (slideWord t D.i D.j (p + 1) (s + 1))) *
        diagOp α R D.base (slideDiffDiagram k α D.scalar D.base D.i D.j t (p + 1) (s + 1)) :=
      opOf_cell (f := D.word t (p + 1) (s + 1) (hw 1)) (g := D.word t (p + 2) (s + 2) (hw 2)) _
    rw [opOf_comp, opOf_comp, D.opOf_divIdem hl hr, D.opOf_divIdem hl hr, e,
      D.P_mul_diagOp_diffDiagram hl hr, ← mul_assoc, ← mul_assoc (D.idem t (p + 1) (s + 1)),
      D.idem_mul_P hl hr, diff]
    simp only [mul_assoc]
  have hidem : e₁ ≫ e₁ = e₁ :=
    KacMoody.divIdem_comp_self Q (HasCoreRel.sub (α := α)) D.hQ0 _ _ _ _
  rw [h1, h2, ← opOf_comp]
  simp only [Category.assoc, reassoc_of% hidem]
  rw [hzero, Limits.comp_zero, opOf_zero]

include hl hr in
/-- **Two differentials compose to zero.** -/
theorem diff_mul_diff {h : I → X →+ ℤ} {c : X → I → kˣ} [HasLeftRel α h Q c R] (t : SlideTerm)
    (p s : ℕ) : D.diff t p s * D.diff t (p + 1) (s + 1) = 0 := by
  by_cases ht : t = .lowW
  · subst ht
    have e : ∀ p s, D.diff .lowW p s = D.mapOp MergedColumn.inclB p s *
        (D.diff .srcB p s * D.mapOp MergedColumn.projB (p + 1) (s + 1)) := fun p s => by
      rw [← D.projB_comm, ← mul_assoc, D.inclB_projB, diff]
      simp only [← mul_assoc, D.idem_mul_self hl hr]
    calc D.diff .lowW p s * D.diff .lowW (p + 1) (s + 1)
        = D.mapOp MergedColumn.inclB p s * (D.diff .srcB p s *
            (D.mapOp MergedColumn.projB (p + 1) (s + 1) * D.diff .lowW (p + 1) (s + 1))) := by
          rw [e p s]
          simp only [mul_assoc]
      _ = 0 := by
          rw [D.projB_comm, ← mul_assoc (D.diff .srcB p s),
            D.diff_mul_diff_of_ne hl hr (h := h) (c := c) (by simp), zero_mul, mul_zero]
  · exact D.diff_mul_diff_of_ne hl hr (h := h) (c := c) ht p s

end SlideData

end

end FoamCat
