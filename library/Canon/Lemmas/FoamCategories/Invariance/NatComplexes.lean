/-
Cochain complexes that begin in degree zero.
-/
import Canon.Lemmas.FoamCategories.Invariance.ColumnCollapse

/-!
# Cochain complexes that begin in degree zero

A sequence `X 0 ⟶ X 1 ⟶ ⋯` with vanishing composites is a cochain complex indexed by the
integers, with a given zero object in negative degrees (`FoamCat.natComplex`).  A map of
complexes, the data of collapsing columns and a contraction of the identity are each given by
their components in degrees `q ≥ 0` (`FoamCat.natMap`, `FoamCat.natColumnData`,
`FoamCat.natContraction`).

## Main definitions

* `FoamCat.natComplex`, `FoamCat.natMap`, `FoamCat.natColumnData`, `FoamCat.natContraction`.
-/

open CategoryTheory Limits

noncomputable section

namespace FoamCat

variable {V : Type*} [Category V] [Preadditive V] {Z : V} (hZ : IsZero Z) {X Y : ℕ → V}

variable (Z X) in
/-- The terms of a complex that begins in degree zero. -/
def natTerm : ℤ → V
  | .ofNat q => X q
  | .negSucc _ => Z

variable (Z) in
/-- A family of morphisms, zero in negative degrees. -/
def natFamily (f : ∀ q, X q ⟶ Y q) : ∀ p, natTerm Z X p ⟶ natTerm Z Y p
  | .ofNat q => f q
  | .negSucc _ => 0

variable (dX : ∀ q, X q ⟶ X (q + 1)) (hX : ∀ q, dX q ≫ dX (q + 1) = 0)

variable (Z) in
/-- The differential of a complex that begins in degree zero. -/
def natDiff : ∀ p : ℤ, natTerm Z X p ⟶ natTerm Z X (p + 1)
  | .ofNat q => dX q
  | .negSucc _ => 0

variable (Z) in
/-- The cochain complex of a sequence of composable morphisms with vanishing composites. -/
def natComplex : CochainComplex V ℤ :=
  CochainComplex.of (natTerm Z X) (natDiff Z dX) fun
    | .ofNat q => hX q
    | .negSucc _ => zero_comp

/-- The differential out of a degree. -/
theorem natComplex_d (p : ℤ) : (natComplex Z dX hX).d p (p + 1) = natDiff Z dX p :=
  CochainComplex.of_d _ _ _

variable {dY : ∀ q, Y q ⟶ Y (q + 1)} {hY : ∀ q, dY q ≫ dY (q + 1) = 0}

/-- A map of complexes that begin in degree zero. -/
def natMap (f : ∀ q, X q ⟶ Y q) (comm : ∀ q, f q ≫ dY q = dX q ≫ f (q + 1)) :
    natComplex Z dX hX ⟶ natComplex Z dY hY where
  f := natFamily Z f
  comm' p p' hp := by
    obtain rfl : p + 1 = p' := hp
    rw [natComplex_d, natComplex_d]
    cases p with
    | ofNat q => exact comm q
    | negSucc n => exact hZ.eq_of_src _ _

variable {L W : ℕ → V} {dL : ∀ q, L q ⟶ L (q + 1)} {hL : ∀ q, dL q ≫ dL (q + 1) = 0}
  {dW : ∀ q, W q ⟶ W (q + 1)} {hW : ∀ q, dW q ≫ dW (q + 1) = 0}
  {M : ∀ q, X q ⟶ Y q} {hM : ∀ q, M q ≫ dY q = dX q ≫ M (q + 1)}

/-- The data of collapsing columns from the columns in degrees `q ≥ 0`. -/
def natColumnData (projA : ∀ q, X q ⟶ L q) (projB : ∀ q, Y q ⟶ W q) (low : ∀ q, L q ⟶ W q)
    (inclA : ∀ q, L q ⟶ X q) (inclB : ∀ q, W q ⟶ Y q) (back : ∀ q, Y q ⟶ X q)
    (commA : ∀ q, projA q ≫ dL q = dX q ≫ projA (q + 1))
    (commB : ∀ q, projB q ≫ dW q = dY q ≫ projB (q + 1))
    (commLow : ∀ q, low q ≫ dW q = dL q ≫ low (q + 1))
    (comm : ∀ q, M q ≫ projB q = projA q ≫ low q)
    (inclA_comm : ∀ q, inclA q ≫ M q = low q ≫ inclB q)
    (inclA_projA : ∀ q, inclA q ≫ projA q = 𝟙 _) (inclB_projB : ∀ q, inclB q ≫ projB q = 𝟙 _)
    (back_projA : ∀ q, back q ≫ projA q = 0)
    (totalA : ∀ q, projA q ≫ inclA q + M q ≫ back q = 𝟙 _)
    (totalB : ∀ q, projB q ≫ inclB q + back q ≫ M q = 𝟙 _) :
    ColumnData (natMap hZ dX hX (hY := hY) M hM) (natComplex Z dL hL) (natComplex Z dW hW) where
  projA := natMap hZ dX hX projA commA
  projB := natMap hZ dY hY projB commB
  low := natMap hZ dL hL low commLow
  inclA := natFamily Z inclA
  inclB := natFamily Z inclB
  back := natFamily Z back
  comm := by
    ext p
    cases p with
    | ofNat q => exact comm q
    | negSucc n => exact hZ.eq_of_src _ _
  inclA_comm
    | .ofNat q => inclA_comm q
    | .negSucc _ => hZ.eq_of_src _ _
  inclA_projA
    | .ofNat q => inclA_projA q
    | .negSucc _ => hZ.eq_of_src _ _
  inclB_projB
    | .ofNat q => inclB_projB q
    | .negSucc _ => hZ.eq_of_src _ _
  back_projA
    | .ofNat q => back_projA q
    | .negSucc _ => hZ.eq_of_src _ _
  totalA
    | .ofNat q => totalA q
    | .negSucc _ => hZ.eq_of_src _ _
  totalB
    | .ofNat q => totalB q
    | .negSucc _ => hZ.eq_of_src _ _

variable (Z) in
/-- The maps back of a contraction, into the degree before. -/
def natBack (back : ∀ q, X (q + 1) ⟶ X q) : ∀ p : ℤ, natTerm Z X (p + 1) ⟶ natTerm Z X p
  | .ofNat q => back q
  | .negSucc _ => 0

variable (Z) in
/-- The maps back of a contraction between any two degrees. -/
def natHomotopy (back : ∀ q, X (q + 1) ⟶ X q) (p p' : ℤ) : natTerm Z X p ⟶ natTerm Z X p' :=
  if h : p' + 1 = p then eqToHom (congrArg (natTerm Z X) h.symm) ≫ natBack Z back p' else 0

/-- The map back into the degree before. -/
theorem natHomotopy_succ (back : ∀ q, X (q + 1) ⟶ X q) (p : ℤ) :
    natHomotopy Z back (p + 1) p = natBack Z back p := by
  rw [natHomotopy, dif_pos rfl, eqToHom_refl, Category.id_comp]

/-- A complex that begins in degree zero contracts when the differential out of each degree
followed by the map back, plus the map back followed by the differential, is the identity. -/
def natContraction (back : ∀ q, X (q + 1) ⟶ X q) (zero : dX 0 ≫ back 0 = 𝟙 _)
    (succ : ∀ q, dX (q + 1) ≫ back (q + 1) + back q ≫ dX q = 𝟙 _) :
    Homotopy (𝟙 (natComplex Z dX hX)) 0 where
  hom := natHomotopy Z back
  zero p p' hp := dif_neg hp
  comm p := by
    have e1 : ∀ p, dNext (C := natComplex Z dX hX) (D := natComplex Z dX hX) p
        (natHomotopy Z back) = natDiff Z dX p ≫ natBack Z back p := fun p =>
      (dNext_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl)).trans
        (congrArg₂ (· ≫ ·) (natComplex_d dX hX p) (natHomotopy_succ back p))
    have e2 : ∀ p, prevD (C := natComplex Z dX hX) (D := natComplex Z dX hX) (p + 1)
        (natHomotopy Z back) = natBack Z back p ≫ natDiff Z dX p := fun p =>
      (prevD_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl)).trans
        (congrArg₂ (· ≫ ·) (natHomotopy_succ back p) (natComplex_d dX hX p))
    rw [HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero, e1]
    match p with
    | .negSucc n => exact hZ.eq_of_src _ _
    | .ofNat 0 =>
      refine zero.symm.trans ((add_zero _).symm.trans (congrArg _ ?_))
      exact ((e2 (Int.negSucc 0)).trans zero_comp).symm
    | .ofNat (q + 1) =>
      exact (succ q).symm.trans (congrArg _ (e2 (Int.ofNat q)).symm)

end FoamCat

end
