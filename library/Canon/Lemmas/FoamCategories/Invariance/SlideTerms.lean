/-
The terms and maps of the half slide in the completed categories of 1-morphisms.
-/
import Canon.Lemmas.FoamCategories.Invariance.DivPowOperator
import Canon.Lemmas.FoamCategories.Invariance.SlideSquare

/-!
# The terms and maps of the half slide

For two neighbouring colours `i`, `j` with the same `d` and a weight with `⟨h_i, λ⟩ = r - l`,
where `l` or `r` is zero, the products of divided powers `FoamCat.slideWord t i j (l + q) (r + q)`
with the shifts `FoamCat.SlideCase.shiftOf` are objects of the completed category from `λ` to
`λ + α_j + (l + 1 - r) α_i` (`FoamCat.SlideCase.obj`).  A morphism between two of them is fixed by
its operator (`FoamCat.divOp_injective`), and the maps and differentials of a column are
morphisms of degree zero between them (`FoamCat.SlideCase.exists_mapHom`,
`FoamCat.SlideCase.exists_diffHom`).
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody KLRAlgebra MulOpposite

namespace FoamCat

noncomputable section

variable {I : Type u} {X : Type v} [AddCommGroup X]

/-- The data of a half slide: two neighbouring colours, the linear entry of `Q` between them, the
weight on the right, the smallest exponents and a shift. -/
structure SlideCase {k : Type w} [CommRing k] (h : I → X →+ ℤ)
    (Q : I → I → MvPolynomial (Fin 2) k) (C : QuantumGroup.CartanDatum I) where
  /-- the colour of the blocks -/
  i : I
  /-- the colour of the single strand -/
  j : I
  /-- the colours differ -/
  hij : i ≠ j
  /-- minus the coefficient of the dot of colour `i` -/
  unit : kˣ
  /-- the coefficient of the dot of colour `j` -/
  coeff : k
  /-- `Q i j` is linear -/
  linear : Q i j = MvPolynomial.C (-(unit : k)) * MvPolynomial.X 0 +
    MvPolynomial.C coeff * MvPolynomial.X 1
  /-- the two colours have one degree -/
  d_eq : C.d j = C.d i
  /-- the colours are neighbours -/
  cartan_ij : C.cartan i j = -1
  /-- the colours are neighbours -/
  cartan_ji : C.cartan j i = -1
  /-- the weight on the right -/
  base : X
  /-- the smallest exponent of `E_i` beside the two thin strands -/
  l : ℕ
  /-- the smallest exponent of `F_i` -/
  r : ℕ
  /-- one of the smallest exponents is zero -/
  hlr : l = 0 ∨ r = 0
  /-- the value of the coroot -/
  hbase : h i base = (r : ℤ) - l
  /-- the shift of the first term -/
  shift : ℤ

namespace SlideCase

variable {k : Type w} [CommRing k] {α : I → X} {h : I → X →+ ℤ}
  {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ} [Fact (IsBubbleCompatible α h Q c)]
  {C : QuantumGroup.CartanDatum I} (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (S : SlideCase h Q C)

variable (α) in
/-- The weight on the left. -/
def target : X :=
  S.base + (α S.j + ((S.l : ℤ) + 1 - S.r) • α S.i)

/-- The words of the terms lead from the weight on the right to that on the left. -/
theorem add_wtDiv (t : SlideTerm) (q : ℕ) :
    S.base + QuantumGroup.Udot.wtDiv α (slideWord t S.i S.j (S.l + q) (S.r + q)) =
      S.target α := by
  rw [target, wtDiv_slideWord,
    show ((S.l + q : ℕ) : ℤ) + 1 - (S.r + q : ℕ) = (S.l : ℤ) + 1 - S.r by push_cast; ring]

/-- The grading shift of a term beside its `KacMoody.divShift`. -/
def shiftOf : SlideTerm → ℕ → ℤ
  | .srcA, q => S.shift - (C.d S.i : ℤ) * q
  | .lowL, _ => S.shift + (C.d S.i : ℤ) * S.l
  | _, q => S.shift - (C.d S.i : ℤ) * (q + 1 : ℕ)

variable (α c) in
/-- The data of the columns. -/
@[simps]
def data : SlideData α
    (fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y ∪ extendedRel k α h c lam x y) Q where
  hQ0 := hQ0
  hQs := hQs
  i := S.i
  j := S.j
  hij := S.hij
  unit := S.unit
  coeff := S.coeff
  hQ := S.linear
  scalar := c
  base := S.base
  left := []
  right := []

/-- The category of 1-morphisms from the weight on the right to that on the left. -/
abbrev Hom : Type _ :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  Idempotents.Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c S.base) : Shifted (U k α h Q c)) ⟶
    Shifted.mk (U.obj k α h Q c (S.target α))))

/-- A term of a column with its shift. -/
abbrev obj (t : SlideTerm) (q : ℕ) : S.Hom (c := c) (α := α) hα hQ0 hQ :=
  U.divPowObj k α h Q c C hα hQ0 hQ (slideWord t S.i S.j (S.l + q) (S.r + q)) S.base (S.target α)
    (S.add_wtDiv t q) (S.shiftOf t q)

variable {t t' t'' : SlideTerm} {q q' q'' : ℕ}

/-- The operator of an identity is the idempotent of the term. -/
theorem op_id (t : SlideTerm) (q : ℕ) :
    divOp (𝟙 (S.obj (c := c) (α := α) hα hQ0 hQ t q)) =
      (S.data α c hQ0 hQs).idem t (S.l + q) (S.r + q) :=
  (divOp_id).trans ((S.data α c hQ0 hQs).opOf_divIdem rfl rfl t _ _ (S.add_wtDiv t q))

/-- The grading shift of the divided powers of a term. -/
theorem divShift_slideWord {I : Type u} (C : QuantumGroup.CartanDatum I) (t : SlideTerm) (i j : I)
    (p s : ℕ) :
    divShift C (slideWord t i j p s) =
      -((C.d i : ℤ) * ((t.size p).choose 2 : ℤ)) + -((C.d i : ℤ) * (s.choose 2 : ℤ)) := by
  cases t <;> simp [divShift, slideWord, SlideTerm.letters, SlideTerm.size]

attribute [local instance] fintypeWordOf

/-- A differential of a column is a morphism between two terms. -/
theorem exists_diffHom (t : SlideTerm) (q : ℕ) :
    ∃ φ : S.obj (c := c) (α := α) hα hQ0 hQ t q ⟶ S.obj hα hQ0 hQ t (q + 1),
      divOp φ = (S.data α c hQ0 hQs).diff t (S.l + q) (S.r + q) := by
  obtain ⟨θ, hdeg, hfix, hop⟩ := (S.data α c hQ0 hQs).exists_diffCell rfl rfl C hα t
    (S.add_wtDiv (α := α) t q) (S.add_wtDiv (α := α) t (q + 1))
  have hn : (C.d S.i : ℤ) * (1 - h S.i S.base + 2 * (S.r + q : ℕ)) +
      t.onLowW (-((C.d S.j : ℤ) * C.cartan S.j S.i)) =
      divShift C (slideWord t S.i S.j (S.l + q) (S.r + q)) + S.shiftOf t q -
        (divShift C (slideWord t S.i S.j (S.l + q + 1) (S.r + q + 1)) + S.shiftOf t (q + 1)) := by
    rw [S.hbase, S.cartan_ji, S.d_eq, divShift_slideWord, divShift_slideWord]
    cases t <;> simp [SlideTerm.size, SlideTerm.onLowW, shiftOf, Nat.choose_succ_succ',
      Nat.choose_one_right] <;> ring
  obtain ⟨φ, hφ⟩ := exists_divMap (C := C) (hα := hα) (hQ0 := hQ0) (hQ := hQ) θ hdeg hfix hn
  exact ⟨φ, hφ.trans hop⟩

/-- A homogeneous map of the column is a morphism between two terms. -/
theorem exists_mapHom {x : Module.End k (UFam k α
      (fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y ∪ extendedRel k α h c lam x y)
      (S.data α c hQ0 hQs).base)}
    {z : (KLRAlgebra Q (markedLetters S.i S.j (S.l + q + 1)))ᵐᵒᵖ} {n : ℤ}
    (hz : (S.data α c hQ0 hQs).window (S.l + q + 1) (S.r + q) z = x)
    (hends : IsBetween
      ((S.data α c hQ0 hQs).winIdem (S.l + q + 1) ((S.data α c hQ0 hQs).tail (S.r + q))
        (t.place (S.l + q)) t.start (t.size (S.l + q)))
      ((S.data α c hQ0 hQs).winIdem (S.l + q + 1) ((S.data α c hQ0 hQs).tail (S.r + q))
        (t'.place (S.l + q)) t'.start (t'.size (S.l + q))) x)
    (hzends : IsBetween
      (kIdem (markedP Q S.i S.j (S.l + q + 1)) (markedX Q S.i S.j (S.l + q + 1))
        (markedT Q S.i S.j (S.l + q + 1)) (t.place (S.l + q)) t.start (t.size (S.l + q)))
      (kIdem (markedP Q S.i S.j (S.l + q + 1)) (markedX Q S.i S.j (S.l + q + 1))
        (markedT Q S.i S.j (S.l + q + 1)) (t'.place (S.l + q)) t'.start (t'.size (S.l + q))) z)
    (hzn : unop z ∈ grading C.pairing Q (markedLetters S.i S.j (S.l + q + 1)) n)
    (hn : n = -((C.d S.i : ℤ) * ((t.size (S.l + q)).choose 2 : ℤ)) + S.shiftOf t q -
      (-((C.d S.i : ℤ) * ((t'.size (S.l + q)).choose 2 : ℤ)) + S.shiftOf t' q)) :
    ∃ φ : S.obj (c := c) (α := α) hα hQ0 hQ t q ⟶ S.obj hα hQ0 hQ t' q,
      divOp φ = x * (S.data α c hQ0 hQs).down (S.l + q + 1) (S.r + q) := by
  have : Fact (IsHomogeneous C.pairing Q) := ⟨isHomogeneous_of_isWeightedHomogeneous C hQ⟩
  obtain ⟨θ, hdeg, hfix, hop⟩ := (S.data α c hQ0 hQs).exists_mapCell rfl rfl C hα
    (S.add_wtDiv (α := α) t q) (S.add_wtDiv (α := α) t' q) hz hends hzends hzn
  obtain ⟨φ, hφ⟩ := exists_divMap (C := C) (hα := hα) (hQ0 := hQ0) (hQ := hQ)
    (t := S.shiftOf t q) (t' := S.shiftOf t' q) θ hdeg hfix (by
      simp only [data_i, data_j]
      rw [hn, divShift_slideWord, divShift_slideWord]
      ring)
  exact ⟨φ, hφ.trans hop⟩

variable (α c) in
/-- The operator of a map of the column of the exponents of `q`. -/
abbrev columnOp (x : MergedColumn (Module.End k (UFam k α
      (fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y ∪ extendedRel k α h c lam x y)
      (S.data α c hQ0 hQs).base)) → Module.End k (UFam k α
      (fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y ∪ extendedRel k α h c lam x y)
      (S.data α c hQ0 hQs).base)) (q : ℕ) :=
  (S.data α c hQ0 hQs).mapOp x (S.l + q) (S.r + q)

/-- The seven maps of a column as morphisms. -/
structure ColumnHoms (q : ℕ) where
  /-- the crossing -/
  cross : S.obj (c := c) (α := α) hα hQ0 hQ .srcA q ⟶ S.obj hα hQ0 hQ .srcB q
  /-- the thick crossing -/
  low : S.obj (c := c) (α := α) hα hQ0 hQ .lowL q ⟶ S.obj hα hQ0 hQ .lowW q
  /-- the projection of the source -/
  projA : S.obj (c := c) (α := α) hα hQ0 hQ .srcA q ⟶ S.obj hα hQ0 hQ .lowL q
  /-- the projection of the target -/
  projB : S.obj (c := c) (α := α) hα hQ0 hQ .srcB q ⟶ S.obj hα hQ0 hQ .lowW q
  /-- the inclusion in the source -/
  inclA : S.obj (c := c) (α := α) hα hQ0 hQ .lowL q ⟶ S.obj hα hQ0 hQ .srcA q
  /-- the inclusion in the target -/
  inclB : S.obj (c := c) (α := α) hα hQ0 hQ .lowW q ⟶ S.obj hα hQ0 hQ .srcB q
  /-- the homotopy -/
  back : S.obj (c := c) (α := α) hα hQ0 hQ .srcB q ⟶ S.obj hα hQ0 hQ .srcA q
  op_cross : divOp cross = S.columnOp α c hQ0 hQs MergedColumn.cross q
  op_low : divOp low = S.columnOp α c hQ0 hQs MergedColumn.low q
  op_projA : divOp projA = S.columnOp α c hQ0 hQs MergedColumn.projA q
  op_projB : divOp projB = S.columnOp α c hQ0 hQs MergedColumn.projB q
  op_inclA : divOp inclA = S.columnOp α c hQ0 hQs MergedColumn.inclA q
  op_inclB : divOp inclB = S.columnOp α c hQ0 hQs MergedColumn.inclB q
  op_back : divOp back = S.columnOp α c hQ0 hQs MergedColumn.back q

/-- The seven maps of a column are morphisms of degree zero. -/
theorem nonempty_columnHoms (q : ℕ) :
    Nonempty (S.ColumnHoms (c := c) (α := α) hα hQ0 hQ hQs q) := by
  have hM := isLinearMarked_markedLetters (Q := Q) (S.l + q + 1) S.hij S.linear (hQs _ _)
  have hd : C.pairing S.i S.i = (C.d S.i : ℤ) + C.d S.i := by
    simp [QuantumGroup.CartanDatum.pairing, C.cartan_diag, mul_two]
  have hd' : -C.pairing S.i S.j = (C.d S.i : ℤ) := by
    simp [QuantumGroup.CartanDatum.pairing, S.cartan_ij]
  have hdj : C.pairing S.j S.j = (C.d S.i : ℤ) + C.d S.i := by
    simp [QuantumGroup.CartanDatum.pairing, C.cartan_diag, S.d_eq, mul_two]
  have hG0 := isMarkedGraded_markedLetters Q S.i S.j (S.l + q + 1) C.pairing (C.symm S.j S.i)
  rw [hd, hd'] at hG0
  let G : ℤ → Submodule k (KLRAlgebra Q (markedLetters S.i S.j (S.l + q + 1)))ᵐᵒᵖ := fun n =>
    (grading C.pairing Q (markedLetters S.i S.j (S.l + q + 1)) n).comap
      (MulOpposite.opLinearEquiv k).symm.toLinearMap
  have hcol : ColumnDegrees G (C.d S.i : ℤ) (S.l + q)
      (cornerColumn S.coeff (markedP Q S.i S.j (S.l + q + 1)) (markedX Q S.i S.j (S.l + q + 1))
        (markedT Q S.i S.j (S.l + q + 1)) S.unit (S.l + q)) :=
    hM.cornerColumn_mem (G := G) hG0 (fun j hj => by
      have := markedP_mul_markedX_self_mem Q S.i S.j (S.l + q + 1) C.pairing
        (Nat.lt_succ_iff.1 hj)
      rw [hdj] at this
      exact this) le_rfl
  have hP := (S.data α c hQ0 hQs).winColumn_paired (p := S.l + q) (N := S.l + q + 1) le_rfl
    (S.r + q)
  have hE := (S.data α c hQ0 hQs).columnEnds (S.l + q) (S.r + q)
  have hz := hM.columnEnds_corner (p := S.l + q) le_rfl
  obtain ⟨cross, op_cross⟩ := S.exists_mapHom hα hQ0 hQ hQs (t := .srcA) (t' := .srcB)
    hP.cross hE.cross hz.cross hcol.cross (by simp [shiftOf, SlideTerm.size]; ring)
  obtain ⟨low, op_low⟩ := S.exists_mapHom hα hQ0 hQ hQs (t := .lowL) (t' := .lowW)
    hP.low hE.low hz.low hcol.low (by simp [shiftOf, SlideTerm.size]; ring)
  obtain ⟨projA, op_projA⟩ := S.exists_mapHom hα hQ0 hQ hQs (t := .srcA) (t' := .lowL)
    hP.projA hE.projA hz.projA hcol.projA
    (by simp [shiftOf, SlideTerm.size, Nat.choose_succ_succ', Nat.choose_one_right]; ring)
  obtain ⟨projB, op_projB⟩ := S.exists_mapHom hα hQ0 hQ hQs (t := .srcB) (t' := .lowW)
    hP.projB hE.projB hz.projB hcol.projB
    (by simp [shiftOf, SlideTerm.size, Nat.choose_succ_succ', Nat.choose_one_right]; ring)
  obtain ⟨inclA, op_inclA⟩ := S.exists_mapHom hα hQ0 hQ hQs (t := .lowL) (t' := .srcA)
    hP.inclA hE.inclA hz.inclA hcol.inclA
    (by simp [shiftOf, SlideTerm.size, Nat.choose_succ_succ', Nat.choose_one_right]; ring)
  obtain ⟨inclB, op_inclB⟩ := S.exists_mapHom hα hQ0 hQ hQs (t := .lowW) (t' := .srcB)
    hP.inclB hE.inclB hz.inclB hcol.inclB
    (by simp [shiftOf, SlideTerm.size, Nat.choose_succ_succ', Nat.choose_one_right]; ring)
  obtain ⟨back, op_back⟩ := S.exists_mapHom hα hQ0 hQ hQs (t := .srcB) (t' := .srcA)
    hP.back hE.back hz.back hcol.back (by simp [shiftOf, SlideTerm.size]; ring)
  exact ⟨⟨cross, low, projA, projB, inclA, inclB, back, op_cross, op_low, op_projA, op_projB,
    op_inclA, op_inclB, op_back⟩⟩

end SlideCase

end

end FoamCat
