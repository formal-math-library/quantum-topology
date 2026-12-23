/-
A strand taken across the downward block of a string of divided powers.
-/
import Canon.Lemmas.FoamCategories.Invariance.SidewaysRow
import Canon.Lemmas.FoamCategories.Invariance.SlideContraction

/-!
# A strand across the downward block of a string

For `i ≠ j` the product `E_i^(m) F_i^(b) E_j` is isomorphic to every product of divided powers
with the plain word `E_i^m E_j F_i^b` and the same two blocks: by the row of sideways crossings
(`FoamCat.exists_sidewaysDivIso`).  The isomorphisms carry the cup between the blocks to the cup
on the right of `E_j` followed by the crossing (`FoamCat.sidewaysDiv_comp`).

## Main results

* `FoamCat.sidewaysIdem_mul_row`, `FoamCat.leftCup_mul_row`.
* `FoamCat.exists_sidewaysDivIso`, `FoamCat.sidewaysDiv_comp`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody KacMoody.Spanning

noncomputable section

namespace FoamCat

section Ops

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ} (a : X) (i j : I)

/-- Two projected operators of spans of diagrams at one word compose to that of the product. -/
theorem P_mul_diagOp_mul {w w' : List (Letter I)}
    {A : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hA : A ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a w w')
    (B : PreCell k (Letter I) (Gen I X (LeftGen I X))) :
    P a [] w * diagOp α R a A * (P a [] w' * diagOp α R a B) = P a [] w * diagOp α R a (A * B) := by
  ext f : 1
  simp only [diagOp, map_mul, Module.End.mul_apply]
  have e := P_rep_whisk_P (R := R) [] ([] : List (Letter I)) (a := a) (d := w) (c := w')
    (m := A) (by simpa using hA) (rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) R a B f)
  simpa using e

/-- The operators of the idempotent of a block inside a word. -/
theorem spanOp_blockIdem (ε : ℤˣ) (l : I) (m : ℕ) (ur v : List (Letter I)) :
    spanOp α R a (fun μ => blockIdem k α μ ε l m [] []) (List.replicate m (ε, l)) ur v =
      (P a ur (List.replicate m (ε, l) ++ v) *
        diagOp α R a (blockIdem k α a ε l m ur.reverse v) : Module.End k (UFam k α R a)) := by
  rw [spanOp, whisk_blockIdem ε l m ur.reverse v [] [] rfl]
  simp [diagOp]

variable (k α R) in
/-- The idempotent of the two blocks on the word `E_i^m F_i^b E_j`. -/
def sidewaysIdem (m b : ℕ) : Module.End k (UFam k α R a) :=
  spanOp α R a (fun μ => blockIdem k α μ 1 i m [] []) (List.replicate m (1, i)) []
      (List.replicate b (-1, i) ++ [(1, j)]) *
    spanOp α R a (fun μ => blockIdem k α μ (-1) i b [] []) (List.replicate b (-1, i))
      (List.replicate m (1, i)) [(1, j)]

variable (k α R) in
/-- The idempotent of the two blocks on the word `E_i^m E_j F_i^b`. -/
def sidewaysIdem' (m b : ℕ) : Module.End k (UFam k α R a) :=
  spanOp α R a (fun μ => blockIdem k α μ 1 i m [] []) (List.replicate m (1, i)) []
      ((1, j) :: List.replicate b (-1, i)) *
    spanOp α R a (fun μ => blockIdem k α μ (-1) i b [] []) (List.replicate b (-1, i))
      ((1, j) :: List.replicate m (1, i)) []

variable (k α R) in
/-- The new pair `E_i F_i` between the blocks, left of `E_j`. -/
abbrev leftCup (m b : ℕ) : Module.End k (UFam k α R a) :=
  Zlunit a (List.replicate m (1, i)) i (List.replicate b (-1, i) ++ [(1, j)])

variable (k α R) in
/-- The new pair `E_i F_i` on the right of `E_j`, and the crossing. -/
abbrev rightCup (m b : ℕ) : Module.End k (UFam k α R a) :=
  Zlunit a ((1, j) :: List.replicate m (1, i)) i (List.replicate b (-1, i)) *
    Zcross a (List.replicate m (1, i)) j i ((-1, i) :: List.replicate b (-1, i))

/-- The operator of the diagram of the pair left of `E_j`. -/
theorem P_mul_diagOp_leftCup (m b : ℕ) :
    P a [] (List.replicate m (1, i) ++ (List.replicate b (-1, i) ++ [(1, j)])) *
        diagOp α R a (gen k α a (List.replicate m (1, i)) (Gen.lunit i)
          (List.replicate b (-1, i) ++ [(1, j)])) = leftCup k α R a i j m b := by
  have e := rep_whisk_gen (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) (R := R) a a [] [] (List.replicate m (1, i))
    (List.replicate b (-1, i) ++ [(1, j)]) (Gen.lunit i) rfl
  simp only [whisk_nil, List.reverse_nil, List.append_nil, List.reverse_replicate] at e
  rw [diagOp, e, leftCup, ← Zgen_lunit]
  ext f : 1
  have := (isCellOp_lunit (α := α) (R := R) a i).isSpanOp.proj (List.replicate m (1, i))
    (List.replicate b (-1, i) ++ [(1, j)]) f
  simp only [Zgen_lunit, Module.End.mul_apply] at this ⊢
  simpa [P] using this

/-- The operator of the diagram of the pair right of `E_j` with the crossing. -/
theorem P_mul_diagOp_rightCup (m b : ℕ) :
    P a [] (List.replicate m (1, i) ++ (1, j) :: List.replicate b (-1, i)) *
        diagOp α R a (gen k α a (List.replicate m (1, i) ++ [(1, j)]) (Gen.lunit i)
            (List.replicate b (-1, i)) *
          gen k α a (List.replicate m (1, i)) (Gen.cross j i) (List.replicate (b + 1) (-1, i))) =
      rightCup k α R a i j m b := by
  have e₁ := rep_whisk_gen (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) (R := R) a a [] [] (List.replicate m (1, i) ++ [(1, j)])
    (List.replicate b (-1, i)) (Gen.lunit i) rfl
  have e₂ := rep_whisk_gen (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) (R := R) a a [] [] (List.replicate m (1, i))
    (List.replicate (b + 1) (-1, i)) (Gen.cross j i) rfl
  simp only [whisk_nil, List.reverse_nil, List.append_nil, List.reverse_replicate,
    List.reverse_append, List.reverse_cons, List.nil_append, List.singleton_append] at e₁ e₂
  rw [diagOp, map_mul, e₁, e₂, Zgen_cross, Zgen_lunit, ← mul_assoc, rightCup,
    ← List.replicate_succ]
  refine congrArg (· * _) ?_
  ext f : 1
  have := (isCellOp_lunit (α := α) (R := R) a i).isSpanOp.proj
    ((1, j) :: List.replicate m (1, i)) (List.replicate b (-1, i)) f
  simp only [Module.End.mul_apply] at this ⊢
  simpa [P] using this

/-- The two blocks on `E_i^m F_i^b E_j`, as the projected operator of their diagram. -/
theorem P_mul_diagOp_sidewaysIdem (m b : ℕ) :
    P a [] (List.replicate m (1, i) ++ (List.replicate b (-1, i) ++ [(1, j)])) *
        diagOp α R a (seqIdem k α a (twoBlock 1 i m b ++ [((1 : ℤˣ), j, 1)]) []) =
      sidewaysIdem k α R a i j m b := by
  rw [sidewaysIdem, spanOp_blockIdem, spanOp_blockIdem]
  have e : (seqIdem k α a (twoBlock 1 i m b ++ [((1 : ℤˣ), j, 1)]) [] :
      PreCell k (Letter I) (Gen I X (LeftGen I X))) =
      blockIdem k α a 1 i m [] (List.replicate b (-1, i) ++ [(1, j)]) *
        blockIdem k α a (-1) i b (List.replicate m (1, i)) [(1, j)] := by
    simp [twoBlock, seqIdem, plainWord, blockIdem_one]
  rw [e, ← P_mul_diagOp_mul (w := List.replicate m (1, i) ++
    (List.replicate b (-1, i) ++ [(1, j)])) (w' := List.replicate m (1, i) ++
      (List.replicate b (-1, i) ++ [(1, j)]))]
  · simp [P]
  · simpa using blockIdem_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) a 1 i m [] (List.replicate b (-1, i) ++ [(1, j)])

/-- The two blocks on `E_i^m E_j F_i^b`, as the projected operator of their diagram. -/
theorem P_mul_diagOp_sidewaysIdem' (m b : ℕ) :
    P a [] (List.replicate m (1, i) ++ (1, j) :: List.replicate b (-1, i)) *
        diagOp α R a (blockIdem k α a 1 i m [] ((1, j) :: List.replicate b (-1, i)) *
          blockIdem k α a (-1) i b (List.replicate m (1, i) ++ [(1, j)]) []) =
      sidewaysIdem' k α R a i j m b := by
  rw [sidewaysIdem', spanOp_blockIdem, spanOp_blockIdem, ← P_mul_diagOp_mul
    (w := List.replicate m (1, i) ++ (1, j) :: List.replicate b (-1, i))
    (w' := List.replicate m (1, i) ++ (1, j) :: List.replicate b (-1, i))]
  · simp [P]
  · simpa using blockIdem_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) a 1 i m [] ((1, j) :: List.replicate b (-1, i))

variable {a i j} [hcore : HasCoreRel α Q R] [hleft : HasLeftRel α h Q c R] (hij : i ≠ j)

include hleft hij

/-- **The blocks pass the row.** -/
theorem sidewaysIdem_mul_row (m b : ℕ) :
    sidewaysIdem k α R a i j m b * sidewaysRow a i j b (List.replicate m (1, i)) [] =
      sidewaysRow a i j b (List.replicate m (1, i)) [] * sidewaysIdem' k α R a i j m b := by
  have hF := cellPasses_blockIdem (α := α) (R := R) (a := a) (h := h) (c := c) (i := i)
    (l := ((1 : ℤˣ), j)) hij (Or.inl rfl) (-1) b [] []
  simp only [List.nil_append, List.append_nil] at hF
  have hE : IsSpanOp (α := α) (R := R) a
      (spanOp α R a (fun μ => blockIdem k α μ 1 i m [] []) (List.replicate m (1, i)))
      (List.replicate m (1, i)) (List.replicate m (1, i)) :=
    ⟨fun _ => rfl, ⟨_, fun μ => by
      simpa using blockIdem_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
        (codEx := leftCod) μ 1 i m [] [], fun _ _ => rfl⟩⟩
  have e₁ := hF.passes (List.replicate m (1, i)) []
  have e₂ := fun f => hE.exch (isSpanOp_passRow (α := α) (R := R) a (1, j)
    (List.replicate b (-1, i))) [] [] [] f
  simp only [List.reverse_replicate, List.reverse_nil, List.nil_append, List.append_nil] at e₂
  ext f : 1
  rw [sidewaysIdem, sidewaysIdem', mul_assoc, sidewaysRow, e₁]
  simp only [Module.End.mul_apply]
  exact e₂ _

omit hij hcore in
/-- The pair left of the strand, then the row, is the row, then the pair right of the strand
and the crossing. -/
theorem leftCup_mul_row (m b : ℕ) :
    leftCup k α R a i j m b * sidewaysRow a i j (b + 1) (List.replicate (m + 1) (1, i)) [] =
      sidewaysRow a i j b (List.replicate m (1, i)) [] * rightCup k α R a i j m b := by
  have e := Zlunit_mul_sidewaysRow (α := α) (R := R) (h := h) (c := c) (Q := Q) (a := a) (i := i)
    (j := j) b (List.replicate m (1, i)) []
  simpa [leftCup, rightCup, List.replicate_succ] using e

end Ops

/-- Two operators between pairs of idempotents that intertwine them and are inverse up to the
projections are inverse. -/
theorem sandwich_mul_sandwich {A : Type*} [Monoid A] {e e' r r' p : A} (he : e * e = e)
    (he' : e' * e' = e') (hr : e * r = r * e') (hrr : r * r' = p) (hp : e * p = e) :
    e * r * e' * (e' * r' * e) = e := by
  calc e * r * e' * (e' * r' * e) = e * (r * (e' * e')) * r' * e := by simp only [mul_assoc]
    _ = e * e * (r * r') * e := by rw [he', ← hr]; simp only [mul_assoc]
    _ = e := by rw [hrr, he, hp, he]

/-- Cut maps between the idempotents pass intertwining operators. -/
theorem cut_mul_sandwich {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {s₁ s₂ x x' : k}
    {e f r e₁ f₁ r₁ d d' : A} (he : e * e = e) (hf : f * f = f) (he₁ : e₁ * e₁ = e₁)
    (hf₁ : f₁ * f₁ = f₁) (hr : e * r = r * f) (hr₁ : e₁ * r₁ = r₁ * f₁)
    (hd : d * r₁ = r * d') (hs : s₁ * x' = x * s₂) :
    e * (s₁ • d) * e₁ * (e₁ * (x' • r₁) * f₁) = e * (x • r) * f * (f * (s₂ • d') * f₁) := by
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
  rw [mul_comm x', hs, mul_comm x]
  refine congrArg ((s₂ * x) • ·) ?_
  calc e * d * e₁ * (e₁ * r₁ * f₁) = e * d * (e₁ * e₁ * r₁) * f₁ := by simp only [mul_assoc]
    _ = e * (d * r₁) * (f₁ * f₁) := by rw [he₁, hr₁]; simp only [mul_assoc]
    _ = e * e * r * d' * f₁ := by rw [hd, hf₁, he]; simp only [mul_assoc]
    _ = e * (e * r) * d' * f₁ := by simp only [mul_assoc]
    _ = e * (r * f) * d' * f₁ := by rw [← hr]
    _ = e * r * (f * f) * d' * f₁ := by rw [hf]; simp only [mul_assoc]
    _ = e * r * f * (f * d' * f₁) := by simp only [mul_assoc]

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]
  {C : QuantumGroup.CartanDatum I} (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

section Idem

variable {w w' : List (ℤˣ × I × ℕ)} {lam mu : X}

omit [Fact (IsBubbleCompatible α h Q c)] in
/-- The operator of the idempotent of a product of divided powers. -/
theorem opOf_uIdem (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    opOf (uIdem k α h Q c w lam mu hw) =
      P lam [] (plainWord w) * diagOp α _ lam (seqIdem k α lam w []) := by
  rw [uIdem, KacMoody.divIdem, opOf_cell]
  rfl

include hQ0 in
/-- The operator of the idempotent is an idempotent. -/
theorem opOf_uIdem_mul_self (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    opOf (uIdem k α h Q c w lam mu hw) * opOf (uIdem k α h Q c w lam mu hw) =
      opOf (uIdem k α h Q c w lam mu hw) := by
  rw [← opOf_comp, uIdem_comp_self hQ0]

omit [Fact (IsBubbleCompatible α h Q c)] in
/-- The operator of the idempotent only sees its word. -/
theorem opOf_uIdem_mul_P (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    opOf (uIdem k α h Q c w lam mu hw) * P lam [] (plainWord w) =
      opOf (uIdem k α h Q c w lam mu hw) := by
  conv_rhs => rw [← Category.comp_id (uIdem k α h Q c w lam mu hw), opOf_comp, opOf_id]
  rfl

omit [Fact (IsBubbleCompatible α h Q c)] in
/-- The operator of a span of diagrams between two idempotents. -/
theorem opOf_cut (hw : lam + QuantumGroup.Udot.wtDiv α w = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu)
    {m : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      (plainWord w) (plainWord w')) (r : k) :
    opOf (uIdem k α h Q c w lam mu hw ≫
        (r • cell (divHom w lam mu hw) (divHom w' lam mu hw') m hm) ≫
          uIdem k α h Q c w' lam mu hw') =
      opOf (uIdem k α h Q c w lam mu hw) * (r • (P lam [] (plainWord w) * diagOp α _ lam m)) *
        opOf (uIdem k α h Q c w' lam mu hw') := by
  rw [opOf_comp, opOf_comp, opOf_smul,
    opOf_cell (f := divHom w lam mu hw) (g := divHom w' lam mu hw') hm, mul_assoc]
  rfl

end Idem

variable {i j : I} (hij : i ≠ j) {m b : ℕ} {base mu : X} {L : List (ℤˣ × I × ℕ)}
  (hplain : plainWord L = List.replicate m (1, i) ++ (1, j) :: List.replicate b (-1, i))
  (hseq : (seqIdem k α base L [] : PreCell k (Letter I) (Gen I X (LeftGen I X))) =
    blockIdem k α base 1 i m [] ((1, j) :: List.replicate b (-1, i)) *
      blockIdem k α base (-1) i b (List.replicate m (1, i) ++ [(1, j)]) [])
  (hw : base + QuantumGroup.Udot.wtDiv α (twoBlock 1 i m b ++ [((1 : ℤˣ), j, 1)]) = mu)
  (hw' : base + QuantumGroup.Udot.wtDiv α L = mu)

/-- The plain word of `E_i^(m) F_i^(b) E_j`. -/
theorem plainWord_twoBlock_strand :
    plainWord (twoBlock 1 i m b ++ [((1 : ℤˣ), j, 1)]) =
      List.replicate m (1, i) ++ (List.replicate b (-1, i) ++ [(1, j)]) := by
  simp [plainWord, twoBlock]

include hplain hseq in
omit [Fact (IsBubbleCompatible α h Q c)] in
/-- The operators of the two idempotents. -/
theorem opOf_uIdem_sideways :
    opOf (uIdem k α h Q c _ base mu hw) = sidewaysIdem k α _ base i j m b ∧
      opOf (uIdem k α h Q c L base mu hw') = sidewaysIdem' k α _ base i j m b := by
  rw [opOf_uIdem, opOf_uIdem, plainWord_twoBlock_strand, hplain, hseq]
  exact ⟨P_mul_diagOp_sidewaysIdem base i j m b, P_mul_diagOp_sidewaysIdem' base i j m b⟩

include hij hplain hseq in
/-- **The strand across the block**: an isomorphism with the row, scaled by a unit. -/
theorem exists_sidewaysDivIso {t t' : ℤ}
    (ht : divShift C (twoBlock 1 i m b ++ [((1 : ℤˣ), j, 1)]) + t = divShift C L + t') (x : kˣ) :
    ∃ e : U.divPowObj k α h Q c C hα hQ0 hQ (twoBlock 1 i m b ++ [((1 : ℤˣ), j, 1)])
          base mu hw t ≅ U.divPowObj k α h Q c C hα hQ0 hQ L base mu hw' t',
      divOp e.hom = opOf (uIdem k α h Q c _ base mu hw) *
        ((x : k) • sidewaysRow base i j b (List.replicate m (1, i)) []) *
          opOf (uIdem k α h Q c L base mu hw') := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  obtain ⟨hI, hI'⟩ := opOf_uIdem_sideways (h := h) (Q := Q) (c := c) hplain hseq hw hw'
  obtain ⟨D, hD, hDd, hDop⟩ := ((isGradedOp_sidewaysRow (α := α)
    (R := fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y ∪ extendedRel k α h c lam x y)
    (a := base) i j hα b).whisk (List.replicate m (1, i)) []).exists_cell_nil
  obtain ⟨D', hD', hDd', hDop'⟩ := ((isGradedOp_sidewaysBack (α := α)
    (R := fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y ∪ extendedRel k α h c lam x y)
    (a := base) i j hα b).whisk (List.replicate m (1, i)) []).exists_cell_nil
  simp only [List.reverse_replicate, List.append_nil] at hD hD' hDop hDop'
  obtain ⟨φ, hφ⟩ := exists_cutDivMap (c := c) hα hQ0 hQ hw hw'
    (by rw [plainWord_twoBlock_strand, hplain]; exact hD) hDd (t := t) (t' := t') (by omega) (x : k)
  obtain ⟨ψ, hψ⟩ := exists_cutDivMap (c := c) hα hQ0 hQ hw' hw
    (by rw [plainWord_twoBlock_strand, hplain]; exact hD') hDd' (t := t') (t' := t) (by omega)
    ((x⁻¹ : kˣ) : k)
  rw [opOf_cut, plainWord_twoBlock_strand] at hφ
  rw [opOf_cut, hplain] at hψ
  simp only [diagOp] at hφ hψ
  rw [← hDop] at hφ
  rw [← hDop'] at hψ
  have hr := sidewaysIdem_mul_row (α := α) (h := h) (c := c) (Q := Q) (a := base) (i := i)
    (j := j) (R := fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y ∪
      extendedRel k α h c lam x y) hij m b
  rw [← hI, ← hI'] at hr
  have hRB := sidewaysRow_mul_sidewaysBack (α := α) (h := h) (c := c) (Q := Q) (a := base)
    (R := fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y ∪ extendedRel k α h c lam x y)
    hij b (List.replicate m (1, i)) []
  have hBR := sidewaysBack_mul_sidewaysRow (α := α) (h := h) (c := c) (Q := Q) (a := base)
    (R := fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y ∪ extendedRel k α h c lam x y)
    hij b (List.replicate m (1, i)) []
  have hP := opOf_uIdem_mul_P (h := h) (Q := Q) (c := c) hw
  have hP' := opOf_uIdem_mul_P (h := h) (Q := Q) (c := c) hw'
  rw [plainWord_twoBlock_strand] at hP
  rw [hplain] at hP'
  have hu := opOf_uIdem_mul_self (h := h) (c := c) hQ0 hw
  have hu' := opOf_uIdem_mul_self (h := h) (c := c) hQ0 hw'
  refine ⟨⟨φ, ψ, divOp_injective ((divOp_comp _ _).trans (Eq.trans ?_ divOp_id.symm)),
    divOp_injective ((divOp_comp _ _).trans (Eq.trans ?_ divOp_id.symm))⟩, hφ⟩
  · rw [hφ, hψ]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Units.inv_mul, one_smul]
    refine (sandwich_mul_sandwich hu hu' hr hRB ?_).trans rfl
    simpa [P] using hP
  · rw [hφ, hψ]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Units.mul_inv, one_smul]
    refine (sandwich_mul_sandwich hu' hu ?_ hBR ?_).trans rfl
    · -- the blocks pass the row back as well
      have hP₁ : opOf (uIdem k α h Q c L base mu hw') =
          opOf (uIdem k α h Q c L base mu hw') * (sidewaysBack base i j b
            (List.replicate m (1, i)) [] * sidewaysRow base i j b (List.replicate m (1, i)) [])
          := by
        rw [hBR]
        simpa [P] using hP'.symm
      have hP₂ : sidewaysBack base i j b (List.replicate m (1, i)) [] *
          sidewaysRow base i j b (List.replicate m (1, i)) [] *
          opOf (uIdem k α h Q c L base mu hw') = opOf (uIdem k α h Q c L base mu hw') := by
        rw [hBR]
        conv_rhs => rw [hI', sidewaysIdem']
        rw [hI', sidewaysIdem', ← mul_assoc]
        refine congrArg (· * _) ?_
        ext f : 1
        simp [spanOp, P]
      calc opOf (uIdem k α h Q c L base mu hw') * sidewaysBack base i j b
            (List.replicate m (1, i)) []
          = sidewaysBack base i j b (List.replicate m (1, i)) [] *
              (sidewaysRow base i j b (List.replicate m (1, i)) [] *
                opOf (uIdem k α h Q c L base mu hw')) *
              sidewaysBack base i j b (List.replicate m (1, i)) [] := by
            rw [← mul_assoc (sidewaysBack base i j b _ _), hP₂]
        _ = sidewaysBack base i j b (List.replicate m (1, i)) [] *
              (opOf (uIdem k α h Q c _ base mu hw) *
                (sidewaysRow base i j b (List.replicate m (1, i)) [] *
                  sidewaysBack base i j b (List.replicate m (1, i)) [])) := by
            rw [← hr]
            simp only [mul_assoc]
        _ = sidewaysBack base i j b (List.replicate m (1, i)) [] *
              opOf (uIdem k α h Q c _ base mu hw) := by
            rw [hRB]
            congr 1
            simpa [P] using hP
    · simpa [P] using hP'

variable {m' b' : ℕ} {L' : List (ℤˣ × I × ℕ)}
  (hplain' : plainWord L' = List.replicate m' (1, i) ++ (1, j) :: List.replicate b' (-1, i))
  (hseq' : (seqIdem k α base L' [] : PreCell k (Letter I) (Gen I X (LeftGen I X))) =
    blockIdem k α base 1 i m' [] ((1, j) :: List.replicate b' (-1, i)) *
      blockIdem k α base (-1) i b' (List.replicate m' (1, i) ++ [(1, j)]) [])

include hij hplain hseq hplain' hseq' in
/-- **Naturality**: the cup between the blocks, then the row, is the row, then the cup on the
right of the strand and the crossing, with the scalars. -/
theorem sidewaysDiv_comp (hm : m' = m + 1) (hb : b' = b + 1)
    {hw₁ : base + QuantumGroup.Udot.wtDiv α (twoBlock 1 i m' b' ++ [((1 : ℤˣ), j, 1)]) = mu}
    {hw₁' : base + QuantumGroup.Udot.wtDiv α L' = mu} {t t' t₁ t₁' : ℤ} {s₁ s₂ x x' : k}
    (hs : s₁ * x' = x * s₂)
    {d : U.divPowObj k α h Q c C hα hQ0 hQ _ base mu hw t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ _ base mu hw₁ t₁}
    {d' : U.divPowObj k α h Q c C hα hQ0 hQ L base mu hw' t' ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ L' base mu hw₁' t₁'}
    {φ : U.divPowObj k α h Q c C hα hQ0 hQ _ base mu hw t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ L base mu hw' t'}
    {φ' : U.divPowObj k α h Q c C hα hQ0 hQ _ base mu hw₁ t₁ ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ L' base mu hw₁' t₁'}
    (hd : divOp d = opOf (uIdem k α h Q c _ base mu hw) * (s₁ • leftCup k α _ base i j m b) *
      opOf (uIdem k α h Q c _ base mu hw₁))
    (hd' : divOp d' = opOf (uIdem k α h Q c L base mu hw') * (s₂ • rightCup k α _ base i j m b) *
      opOf (uIdem k α h Q c L' base mu hw₁'))
    (hφ : divOp φ = opOf (uIdem k α h Q c _ base mu hw) *
      (x • sidewaysRow base i j b (List.replicate m (1, i)) []) *
        opOf (uIdem k α h Q c L base mu hw'))
    (hφ' : divOp φ' = opOf (uIdem k α h Q c _ base mu hw₁) *
      (x' • sidewaysRow base i j b' (List.replicate m' (1, i)) []) *
        opOf (uIdem k α h Q c L' base mu hw₁')) :
    d ≫ φ' = φ ≫ d' := by
  subst hm hb
  obtain ⟨hI, hI'⟩ := opOf_uIdem_sideways (h := h) (Q := Q) (c := c) hplain hseq hw hw'
  obtain ⟨hJ, hJ'⟩ := opOf_uIdem_sideways (h := h) (Q := Q) (c := c) hplain' hseq' hw₁ hw₁'
  refine divOp_injective ((divOp_comp _ _).trans (Eq.trans ?_ (divOp_comp _ _).symm))
  rw [hd, hd', hφ, hφ']
  refine cut_mul_sandwich (opOf_uIdem_mul_self hQ0 hw) (opOf_uIdem_mul_self hQ0 hw')
    (opOf_uIdem_mul_self hQ0 hw₁) (opOf_uIdem_mul_self hQ0 hw₁') ?_ ?_
    (leftCup_mul_row (h := h) (c := c) (Q := Q) m b) hs
  · rw [hI, hI']
    exact sidewaysIdem_mul_row (h := h) (c := c) (Q := Q) hij m b
  · rw [hJ, hJ']
    exact sidewaysIdem_mul_row (h := h) (c := c) (Q := Q) hij (m + 1) (b + 1)

end FoamCat

end
