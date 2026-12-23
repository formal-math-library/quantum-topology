/-
The maps and differentials of the half slide as spans of diagrams.
-/
import Canon.Lemmas.FoamCategories.Invariance.SlideOperators
import Canon.Lemmas.FoamCategories.Rickard.Diagrams

/-!
# Diagrams of the maps and differentials of the half slide

Between the words of a column the operators of `FoamCat.SlideData` are projected operators of
homogeneous spans of diagrams: an element of a corner of the quiver Hecke algebra acting on the
window (`FoamCat.exists_windowDiagram`), and the cup between the window and the downward block,
followed on `E_i^(p+1) E_j` by a crossing (`FoamCat.SlideData.P_mul_diagOp_diffDiagram`).

## Main results

* `FoamCat.exists_windowDiagram`.
* `FoamCat.slideDiffDiagram`, `FoamCat.SlideData.P_mul_diagOp_diffDiagram`,
  `FoamCat.slideDiffDiagram_mem_homogeneousPart`.
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra MulOpposite

namespace FoamCat

noncomputable section

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- A homogeneous element of a corner acts on a window as the operator of a homogeneous span of
diagrams between the two words. -/
theorem exists_windowDiagram [HasCoreRel α Q R] (hQ0 : ∀ i, Q i i = 0)
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    {ν : Multiset I} [Fintype (WordOf ν)] (C : QuantumGroup.CartanDatum I) (h : I → X →+ ℤ)
    [Fact (IsHomogeneous C.pairing Q)] (a : X) (v : List (Letter I)) {x y : WordOf ν}
    {r : (KLRAlgebra Q ν)ᵐᵒᵖ} {n : ℤ} (h1 : op (wordIdem Q ν x.1) * r = r)
    (h2 : r * op (wordIdem Q ν y.1) = r) (hr : unop r ∈ grading C.pairing Q ν n) :
    ∃ m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a
        (upWord x.1 ++ v) (upWord y.1 ++ v),
      m ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) n ∧
        P a [] (upWord x.1 ++ v) * diagOp α R a m =
          (windowOp hQ0 hQs a [] v r : Module.End k (UFam k α R a)) := by
  obtain ⟨m, hm, hmn, e⟩ := Hom₂.mem_degree_iff.1
    (homArrow_mem_halfDegree (c := C.pairing) C.symm x y hr)
  refine ⟨whisk k [] v (halfUp k α (wordAct (act α) v a) m), ?_,
    whisk_mem_homogeneousPart [] v (halfUp_mem_homogeneousPart C h _ _ hmn), ?_⟩
  · simpa using whisk_mem_cells (a := a) [] v (halfUp_mem_cells (α := α) (regEx := leftReg)
      (domEx := leftDom) (codEx := leftCod) (wordAct (act α) v a) hm)
  · rw [windowOp_of_mem hQ0 hQs a [] v h1 h2, ← e, upOp_mk]
    rfl

/-- A number on `E_i^(p+1) E_j` and zero on the other terms of a column: the share of the
crossing in the degree of a differential. -/
def SlideTerm.onLowW : SlideTerm → ℤ → ℤ
  | .lowW, e => e
  | _, _ => 0

variable (k α) in
/-- What a differential of a column adds between the idempotents: a scaled cup, followed on
`E_i^(p+1) E_j` by the crossing of the new strand with the marked one. -/
def slideDiffDiagram (c : X → I → kˣ) (a : X) (i j : I) (t : SlideTerm) (p s : ℕ) :
    PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  (((c (wordAct (act α) (List.replicate s (-1, i)) a) i)⁻¹ : kˣ) : k) •
      gen k α a (upWord (markedWord i j (p + 1) (t.place p))) (Gen.lunit i)
        (List.replicate s (-1, i)) *
    match t with
    | .lowW => gen k α a (upWord (List.replicate (p + 1) i)) (Gen.cross j i)
        (List.replicate (s + 1) (-1, i))
    | _ => 1

/-- The differential leads from the word of a term to that of the next one. -/
theorem slideDiffDiagram_mem_cells (c : X → I → kˣ) (a : X) (i j : I) (t : SlideTerm) (p s : ℕ) :
    slideDiffDiagram k α c a i j t p s ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a
        (plainWord (slideWord t i j p s)) (plainWord (slideWord t i j (p + 1) (s + 1))) := by
  unfold slideDiffDiagram
  rw [plainWord_slideWord, plainWord_slideWord, smul_mul_assoc]
  refine Submodule.smul_mem _ _ (mul_mem_cells (y := upWord (markedWord i j (p + 2) (t.place p)) ++
    List.replicate (s + 1) (-1, i)) ?_ ?_)
  · convert gen_lunit_mem_cells (k := k) (α := α) a
      (upWord (markedWord i j (p + 1) (t.place p))) i (List.replicate s (-1, i)) using 2
    simp [markedWord_succ i j (t.place_le p), List.replicate_succ]
  · cases t
    case lowW =>
      convert gen_cross_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
        (codEx := leftCod) a (upWord (List.replicate (p + 1) i)) j i
        (List.replicate (s + 1) (-1, i)) using 2
      · simp [markedWord, SlideTerm.place, List.replicate_succ]
      · simp [markedWord, SlideTerm.place, List.replicate_succ']
    all_goals exact one_mem_cells_of_eq _ rfl

/-- The degree of the middle of a differential. -/
theorem slideDiffDiagram_mem_homogeneousPart {h : I → X →+ ℤ} (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (c : X → I → kˣ) (a : X) (i j : I) (t : SlideTerm)
    (p s : ℕ) :
    slideDiffDiagram k α c a i j t p s ∈
      PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h))
        ((C.d i : ℤ) * (1 - h i a + 2 * s) +
          t.onLowW (-((C.d j : ℤ) * C.cartan j i))) := by
  refine mul_mem_homogeneousPart (Submodule.smul_mem _ _
    (mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) ?_)) ?_
  · have hw := coroot_wordAct_replicate (α := α) C hα (-1) i s a
    simp only [Gen.lunit, Gen.extra, Gen.deg, leftDeg]
    rw [hw]
    push_cast
    ring
  · cases t
    case lowW => exact mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) (by rfl)
    all_goals exact one_mem_homogeneousPart

namespace SlideData

variable [HasCoreRel α Q R] (D : SlideData α R Q)

attribute [local instance] fintypeWordOf

/-- **The middle of a differential, as operators**: the cup of the column and its middle
element. -/
theorem P_mul_diagOp_diffDiagram (hl : D.left = []) (hr : D.right = []) (t : SlideTerm)
    (p s : ℕ) :
    P D.base [] (plainWord (slideWord t D.i D.j p s)) *
        diagOp α R D.base (slideDiffDiagram k α D.scalar D.base D.i D.j t p s) =
      P D.base [] (plainWord (slideWord t D.i D.j p s)) * (D.cup (p + 1) s * D.middle t p s) := by
  have hy : ((markedWord D.i D.j (p + 1) (t.place p) : List I) : Multiset I) =
      markedLetters D.i D.j (p + 1) := coe_markedWord _ _ _ (t.place_le p)
  have hc := isSpanOp_scaledCupOp (α := α) (R := R) D.scalar D.base D.i
  have h := P_mul_besideOp hc [] (List.replicate s (-1, D.i)) ⟨_, hy⟩
  simp only [List.append_nil, List.nil_append] at h
  have hop : P D.base [] (upWord (markedWord D.i D.j (p + 1) (t.place p)) ++
        List.replicate s (-1, D.i)) * diagOp α R D.base
          ((((D.scalar (wordAct (act α) (List.replicate s (-1, D.i)) D.base) D.i)⁻¹ : kˣ) : k) •
            gen k α D.base (upWord (markedWord D.i D.j (p + 1) (t.place p))) (Gen.lunit D.i)
              (List.replicate s (-1, D.i))) =
      scaledCupOp α R D.scalar D.base D.i
        (upWord (markedWord D.i D.j (p + 1) (t.place p))).reverse
        (List.replicate s (-1, D.i)) := by
    rw [scaledCupOp, spanOp, List.reverse_reverse, ← Units.smul_def]
    simp only [Units.smul_def, map_smul, List.nil_append]
    rw [whisk_gen_of_eq (lam := D.base) _ _ _ _ _ rfl, List.append_nil, List.nil_append]
    simp only [P, List.reverse_reverse, List.reverse_nil, List.nil_append, diagOp, map_smul]
  unfold slideDiffDiagram
  rw [plainWord_slideWord, diagOp, map_mul, ← mul_assoc, ← mul_assoc]
  simp only [diagOp] at hop
  rw [hop, cup, slideCup, hl, hr, List.append_nil, h]
  cases t
  case lowW =>
    have hsee : scaledCupOp α R D.scalar D.base D.i
        (upWord (markedWord D.i D.j (p + 1) (p + 1))).reverse (List.replicate s (-1, D.i)) *
          P D.base [] (upWord (markedWord D.i D.j (p + 2) (p + 1)) ++
            List.replicate (s + 1) (-1, D.i)) =
        scaledCupOp α R D.scalar D.base D.i
          (upWord (markedWord D.i D.j (p + 1) (p + 1))).reverse
          (List.replicate s (-1, D.i)) := by
      ext f : 1
      rw [Module.End.mul_apply]
      have := hc.sees (upWord (markedWord D.i D.j (p + 1) (p + 1))).reverse
        (List.replicate s (-1, D.i)) f
      simp only [P, markedWord_succ D.i D.j (le_refl (p + 1)), List.reverse_reverse,
        List.reverse_nil, List.append_assoc, upWord_append, upWord_cons, upWord_nil,
        List.cons_append, List.nil_append, List.replicate_succ] at this ⊢
      exact this
    have hT := windowP_mul_windowT (α := α) (R := R) D.hQ0 D.hQs D.base []
      (List.replicate (s + 1) (-1, D.i)) D.i D.j (p + 2) (j := p + 1) (c := p + 1)
      (x₁ := List.replicate (p + 1) D.i) (x₂ := []) (r := D.j) (r' := D.i) (by omega)
      (by simp [markedWord]) (by simp)
    rw [windowP_eq D.hQ0 D.hQs D.base [] _ D.i D.j (p + 2) (by omega)] at hT
    simp only [upWord_nil, List.nil_append, List.append_nil] at hT
    simp only [SlideTerm.place, middle, tail, hl, hr, List.append_nil]
    conv_rhs => rw [← hsee, mul_assoc, hT]
    congr 1
    have e := rep_whisk_gen (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) (R := R) D.base D.base [] [] (upWord (List.replicate (p + 1) D.i))
      (List.replicate (s + 1) (-1, D.i)) (Gen.cross D.j D.i) rfl
    simp only [whisk_nil, List.reverse_nil, List.append_nil, Zgen_cross] at e
    exact e
  all_goals simp [middle, SlideTerm.place]

end SlideData

end

end FoamCat
