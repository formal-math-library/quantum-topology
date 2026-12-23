import Canon.KhovanovRozansky.CobordismMap
import Canon.Lemmas.KhovanovRozansky.TensorListCoordinates

/-!
# The complex of a marked diagram on its basis of choices

A basis element of the complex of a marked link diagram is a choice of a basis element at every
crossing, arc and circle without marks.  Its parity, cohomological degree and internal degree are
the sums of those of the choices, and the two differentials change one choice at a time, by the
matrices of the factorization or of the map `χ` of that factor, with the Koszul signs of the
factors before it.

## Main definitions

* `KhovanovRozansky.LinkMarking.genDeg`: the internal degree of a basis element of a factor.
* `KhovanovRozansky.LinkMarking.dEntry`, `KhovanovRozansky.LinkMarking.eEntry`: the matrices of
  the factorizations and of the differential of one factor.

## Main results

* `KhovanovRozansky.LinkMarking.factorDifferential_single`,
  `KhovanovRozansky.LinkMarking.edgeDifferential_single`: the differentials on a basis element.
* `KhovanovRozansky.LinkMarking.degrees_indexEquiv`: its three degrees.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.GradedFactorization

namespace KhovanovRozansky

variable {ι : Type} {n : ℕ}

/-- The coordinates of the image of a basis vector under a matrix. -/
theorem repr_toLin'_basisFun {G H : Type} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
    (A : Matrix H G (MvPolynomial ι ℚ)) (g : G) :
    (Pi.basisFun (MvPolynomial ι ℚ) H).repr
        (Matrix.toLin' A ((Pi.basisFun (MvPolynomial ι ℚ) G) g)) =
      ∑ h, Finsupp.single h (A h g) := by
  refine Finsupp.ext fun h => ?_
  rw [Finsupp.finsetSum_apply, Pi.basisFun_repr, Finset.sum_eq_single h
    (fun h' _ hh => Finsupp.single_eq_of_ne hh.symm)
    (fun hh => absurd (Finset.mem_univ h) hh), Finsupp.single_eq_same]
  simp

/-- The differential at a term known by an equation. -/
theorem pieceD_single_of_eq (P : complex.Piece ι n) {k : ℤ} {M : GradedFactorization ι n P.1}
    (hM : P.2.X k = M) (g : M.Gen) :
    pieceD P (Finsupp.single ⟨k, cast (congrArg GradedFactorization.Gen hM.symm) g⟩ 1) =
      Finsupp.mapDomain
        (fun h => (⟨k, cast (congrArg GradedFactorization.Gen hM.symm) h⟩ : PieceGen P))
        (M.basis.repr (M.d (M.basis g))) := by
  subst hM
  exact pieceD_single P ⟨k, g⟩

/-- The differential of the complex between two terms known by equations. -/
theorem pieceE_single_of_eq (P : complex.Piece ι n) {k k' : ℤ} (hk : k + 1 = k')
    {M M' : GradedFactorization ι n P.1} (hM : P.2.X k = M) (hM' : P.2.X k' = M') (φ : M ⟶ M')
    (hφ : P.2.d k k' = eqToHom hM ≫ φ ≫ eqToHom hM'.symm) (g : M.Gen) :
    pieceE P (Finsupp.single ⟨k, cast (congrArg GradedFactorization.Gen hM.symm) g⟩ 1) =
      Finsupp.mapDomain
        (fun h => (⟨k', cast (congrArg GradedFactorization.Gen hM'.symm) h⟩ : PieceGen P))
        (M'.basis.repr (φ.1 (M.basis g))) := by
  subst hk hM hM'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hφ
  subst hφ
  exact pieceE_single P ⟨k, g⟩

/-- No differential leaves a term. -/
theorem pieceE_single_of_zero (P : complex.Piece ι n) (x : PieceGen P)
    (h : P.2.d x.1 (x.1 + 1) = 0) : pieceE P (Finsupp.single x 1) = 0 := by
  rw [pieceE_single, h]
  exact (congrArg _ (map_zero _)).trans Finsupp.mapDomain_zero

/-- The degrees of a term known by an equation. -/
theorem pieceParity_deg_of_eq (P : complex.Piece ι n) {k : ℤ} {M : GradedFactorization ι n P.1}
    (hM : P.2.X k = M) (g : M.Gen) :
    pieceParity P ⟨k, cast (congrArg GradedFactorization.Gen hM.symm) g⟩ = M.parity g ∧
      pieceDeg P ⟨k, cast (congrArg GradedFactorization.Gen hM.symm) g⟩ = M.deg g := by
  subst hM
  exact ⟨rfl, rfl⟩

/-- The matrices of the factorizations of the two resolutions. -/
def resolutionBlocks (n : ℕ) (b : Bool) (i₁ i₂ i₃ i₄ : ι) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (MvPolynomial ι ℚ) :=
  let x : ι → MvPolynomial ι ℚ := MvPolynomial.X
  bif b then
    Matrix.fromBlocks 0 (resolutionOneMatrices n (x i₁) (x i₂) (x i₃) (x i₄)).2
      (resolutionOneMatrices n (x i₁) (x i₂) (x i₃) (x i₄)).1 0
  else
    Matrix.fromBlocks 0 (resolutionZeroMatrices n (x i₁) (x i₂) (x i₃) (x i₄)).2
      (resolutionZeroMatrices n (x i₁) (x i₂) (x i₃) (x i₄)).1 0

/-- The matrix of `χ₀` or `χ₁`, leaving the resolution `b`. -/
def chiBlocks (n : ℕ) (b : Bool) (i₁ i₂ i₃ i₄ : ι) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (MvPolynomial ι ℚ) :=
  let x : ι → MvPolynomial ι ℚ := MvPolynomial.X
  bif b then
    Matrix.fromBlocks (chiOneMatrices n 0 (x i₁) (x i₂) (x i₃) (x i₄)).1 0 0
      (chiOneMatrices n 0 (x i₁) (x i₂) (x i₃) (x i₄)).2
  else
    Matrix.fromBlocks (chiZeroMatrices n 0 (x i₁) (x i₂) (x i₃) (x i₄)).1 0 0
      (chiZeroMatrices n 0 (x i₁) (x i₂) (x i₃) (x i₄)).2

/-- The degree of a basis element of a crossing with the sign `s`. -/
def factorGenDeg (n : ℕ) (s : Bool) (g : Bool × (Fin 2 ⊕ Fin 2)) : ℤ :=
  bif g.1 then
    Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g.2 + -1 + (bif s then -(n : ℤ) else n)
  else
    Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] g.2 +
      (bif s then 1 - (n : ℤ) else n - 1)

/-- The complex of a crossing on its labelled basis. -/
theorem crossingPiece_coordinates (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (s : Bool)
    (g : Bool × (Fin 2 ⊕ Fin 2)) :
    let P : complex.Piece ι n := ⟨_, crossingComplexB n s i₁ i₂ i₃ i₄⟩
    let e := crossingGenEquiv n i₁ i₂ i₃ i₄ s
    (pieceD P (Finsupp.single (e g) 1) = ∑ h, Finsupp.single (e h)
        (if h.1 = g.1 then resolutionBlocks n g.1 i₁ i₂ i₃ i₄ h.2 g.2 else 0)) ∧
      (pieceE P (Finsupp.single (e g) 1) = ∑ h, Finsupp.single (e h)
        (if g.1 = !s ∧ h.1 = s then chiBlocks n g.1 i₁ i₂ i₃ i₄ h.2 g.2 else 0)) ∧
      pieceParity P (e g) = Sum.elim (fun _ => 0) (fun _ => 1) g.2 ∧
      pieceDeg P (e g) = factorGenDeg n s g := by
  intro P e
  have sum_pick : ∀ (b : Bool) (A : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ),
      ∑ h, Finsupp.single (e h) (if h.1 = b then A h.2 else 0) =
        Finsupp.mapDomain (fun z => e (b, z)) (∑ z, Finsupp.single z (A z)) := by
    intro b A
    rw [Finsupp.mapDomain_finsetSum, Fintype.sum_prod_type, Fintype.sum_bool]
    cases b <;> simp [Finsupp.mapDomain_single]
  obtain ⟨b, g⟩ := g
  cases s <;> cases b
  · have hM : P.2.X 0 = (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (n - 1) := by
      simp [P, crossingComplexB, HomologicalComplex.double]
    obtain ⟨hp, hd⟩ := pieceParity_deg_of_eq P hM g
    refine ⟨?_, ?_, hp, hd⟩
    · refine (pieceD_single_of_eq P hM g).trans ?_
      rw [sum_pick false fun z => resolutionBlocks n false i₁ i₂ i₃ i₄ z g,
        ← repr_toLin'_basisFun]
      rfl
    · refine (pieceE_single_of_zero P _ ?_).trans (Finset.sum_eq_zero fun h _ => ?_).symm
      · show (crossingComplexB n false i₁ i₂ i₃ i₄).d 0 (0 + 1) = 0
        exact HomologicalComplex.double_d_eq_zero₀ (chiOneB n 0 i₁ i₂ i₃ i₄)
          (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) _ _ (by simp)
      · simp
  · have hM : P.2.X (-1) = (resolutionOne n i₁ i₂ i₃ i₄).gradingShift n := by
      simp [P, crossingComplexB, HomologicalComplex.double]
    have hM' : P.2.X 0 = (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (n - 1) := by
      simp [P, crossingComplexB, HomologicalComplex.double]
    obtain ⟨hp, hd⟩ := pieceParity_deg_of_eq P hM g
    refine ⟨?_, ?_, hp, hd⟩
    · refine (pieceD_single_of_eq P hM g).trans ?_
      rw [sum_pick true fun z => resolutionBlocks n true i₁ i₂ i₃ i₄ z g,
        ← repr_toLin'_basisFun]
      rfl
    · refine (pieceE_single_of_eq P (k' := 0) (by simp) hM hM' (chiOneB n 0 i₁ i₂ i₃ i₄) ?_ g).trans
        ?_
      · show (crossingComplexB n false i₁ i₂ i₃ i₄).d (-1) 0 = _
        exact HomologicalComplex.double_d (chiOneB n 0 i₁ i₂ i₃ i₄)
          (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) (by decide)
      · simp only [Bool.not_false, true_and]
        rw [sum_pick false fun z => chiBlocks n true i₁ i₂ i₃ i₄ z g, ← repr_toLin'_basisFun]
        rfl
  · have hM : P.2.X 0 = (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (1 - n) := by
      simp [P, crossingComplexB, HomologicalComplex.double]
    have hM' : P.2.X 1 = (resolutionOne n i₁ i₂ i₃ i₄).gradingShift (-n) := by
      simp [P, crossingComplexB, HomologicalComplex.double]
    obtain ⟨hp, hd⟩ := pieceParity_deg_of_eq P hM g
    refine ⟨?_, ?_, hp, hd⟩
    · refine (pieceD_single_of_eq P hM g).trans ?_
      rw [sum_pick false fun z => resolutionBlocks n false i₁ i₂ i₃ i₄ z g,
        ← repr_toLin'_basisFun]
      rfl
    · refine (pieceE_single_of_eq P (k' := 1) (by simp) hM hM' (chiZeroB n 0 i₁ i₂ i₃ i₄) ?_ g).trans
        ?_
      · show (crossingComplexB n true i₁ i₂ i₃ i₄).d 0 1 = _
        exact HomologicalComplex.double_d (chiZeroB n 0 i₁ i₂ i₃ i₄)
          (show (ComplexShape.up ℤ).Rel 0 1 by simp) (by decide)
      · simp only [Bool.not_true, true_and]
        rw [sum_pick true fun z => chiBlocks n false i₁ i₂ i₃ i₄ z g, ← repr_toLin'_basisFun]
        rfl
  · have hM : P.2.X 1 = (resolutionOne n i₁ i₂ i₃ i₄).gradingShift (-n) := by
      simp [P, crossingComplexB, HomologicalComplex.double]
    obtain ⟨hp, hd⟩ := pieceParity_deg_of_eq P hM g
    refine ⟨?_, ?_, hp, hd⟩
    · refine (pieceD_single_of_eq P hM g).trans ?_
      rw [sum_pick true fun z => resolutionBlocks n true i₁ i₂ i₃ i₄ z g,
        ← repr_toLin'_basisFun]
      rfl
    · refine (pieceE_single_of_zero P _ ?_).trans (Finset.sum_eq_zero fun h _ => ?_).symm
      · show (crossingComplexB n true i₁ i₂ i₃ i₄).d 1 (1 + 1) = 0
        exact HomologicalComplex.double_d_eq_zero₀ (chiZeroB n 0 i₁ i₂ i₃ i₄)
          (show (ComplexShape.up ℤ).Rel 0 1 by simp) _ _ (by simp)
      · simp

/-- A factorization in degree zero on its basis. -/
theorem singlePiece_coordinates {w : MvPolynomial ι ℚ} (M : GradedFactorization ι n w)
    (g : M.Gen) :
    let P := complex.Piece.ofFactorization M
    let e := singleGenEquiv M
    pieceD P (Finsupp.single (e g) 1) =
        Finsupp.mapDomain e (M.basis.repr (M.d (M.basis g))) ∧
      pieceE P (Finsupp.single (e g) 1) = 0 ∧
      (e g).1 = 0 ∧ pieceParity P (e g) = M.parity g ∧ pieceDeg P (e g) = M.deg g := by
  intro P e
  obtain ⟨hp, hd⟩ := pieceParity_deg_of_eq P
    (HomologicalComplex.single_obj_X_self (c := ComplexShape.up ℤ) 0 M) g
  refine ⟨pieceD_single_of_eq P
    (HomologicalComplex.single_obj_X_self (c := ComplexShape.up ℤ) 0 M) g, ?_, rfl, hp, hd⟩
  refine pieceE_single_of_zero P _ ?_
  exact HomologicalComplex.single_obj_d _ _ _ _ _

/-- The differentials and degrees carried along an equality of complexes. -/
theorem piece_transport {P Q : complex.Piece ι n} (h : P = Q) (x : PieceGen P) :
    let c : PieceGen P → PieceGen Q := cast (congrArg PieceGen h)
    pieceD Q (Finsupp.single (c x) 1) = Finsupp.mapDomain c (pieceD P (Finsupp.single x 1)) ∧
      pieceE Q (Finsupp.single (c x) 1) = Finsupp.mapDomain c (pieceE P (Finsupp.single x 1)) ∧
      (c x).1 = x.1 ∧ pieceParity Q (c x) = pieceParity P x ∧ pieceDeg Q (c x) = pieceDeg P x := by
  subst h
  exact ⟨(Finsupp.mapDomain_id).symm, (Finsupp.mapDomain_id).symm, rfl, rfl, rfl⟩

/-- The cohomological degree and the internal degree of a choice are the sums of those chosen. -/
theorem height_deg_tensorListIndexEquiv : ∀ (l : List (complex.Piece ι n))
    (f : ∀ r : Fin l.length, PieceGen (l.get r)),
    (tensorListIndexEquiv l f).1 = ∑ r, (f r).1 ∧
      pieceDeg (complex.Piece.tensorList l) (tensorListIndexEquiv l f) =
        ∑ r, pieceDeg (l.get r) (f r)
  | [], f => by
    suffices h : ∀ x : PieceGen (complex.Piece.unit ι n), x.1 = 0 ∧ pieceDeg _ x = 0 from
      ⟨(h _).1.trans (Finset.sum_eq_zero fun r _ => r.elim0).symm,
        (h _).2.trans (Finset.sum_eq_zero fun r _ => r.elim0).symm⟩
    intro x
    obtain ⟨g, rfl⟩ := (singleGenEquiv
      (GradedFactorization.zeroDifferential ι n Unit (fun _ => 0) fun _ => 0)).surjective x
    refine ⟨rfl, ?_⟩
    suffices h : ∀ (M N : GradedFactorization ι n 0) (_ : M = N), (∀ g, N.deg g = 0) →
        ∀ g, M.deg g = 0 from
      h _ _ (HomologicalComplex.single_obj_X_self (c := ComplexShape.up ℤ) 0 _) (fun _ => rfl) _
    rintro M _ rfl h g
    exact h g
  | [P], f => ⟨(Fin.sum_univ_one fun r : Fin 1 => (f r).1).symm,
      (Fin.sum_univ_one fun r : Fin 1 => pieceDeg ([P].get r) (f r)).symm⟩
  | P :: Q :: l, f => by
    obtain ⟨h₁, h₂⟩ := height_deg_tensorListIndexEquiv (Q :: l) fun r => f r.succ
    rw [tensorListIndexEquiv_cons]
    refine ⟨?_, ?_⟩
    · refine (show (f ⟨0, Nat.succ_pos _⟩).1 + (tensorListIndexEquiv (Q :: l) fun r => f r.succ).1
        = _ from ?_)
      rw [h₁]
      exact (Fin.sum_univ_succ fun r => (f r).1).symm
    · refine (pieceDeg_tensorGenEquiv P _ _ _).trans ?_
      rw [h₂]
      exact (Fin.sum_univ_succ fun r => pieceDeg ((P :: Q :: l).get r) (f r)).symm

/-- A choice in every member of a family as a choice in every entry of its list. -/
def listChoice {N : ℕ} (F : Fin N → complex.Piece ι n) (g : ∀ i, PieceGen (F i))
    (r : Fin (List.ofFn F).length) : PieceGen ((List.ofFn F).get r) :=
  cast (congrArg PieceGen (List.get_ofFn F r).symm) (g (Fin.cast List.length_ofFn r))

/-- The differentials of the product of a family on a choice. -/
theorem tensor_ofFn_coordinates {N : ℕ} (F : Fin N → complex.Piece ι n)
    (g : ∀ i, PieceGen (F i)) :
    let K : (∀ i, PieceGen (F i)) → PieceGen (complex.Piece.tensorList (List.ofFn F)) :=
      fun g => tensorListIndexEquiv _ (listChoice F g)
    pieceD _ (Finsupp.single (K g) 1) =
        ∑ i, paritySign (∑ j with j < i, pieceParity (F j) (g j)) •
          Finsupp.mapDomain (fun b => K (Function.update g i b))
            (pieceD (F i) (Finsupp.single (g i) 1)) ∧
      pieceE _ (Finsupp.single (K g) 1) =
        ∑ i, ((∑ j with j < i, (g j).1).negOnePow : ℤ) •
          Finsupp.mapDomain (fun b => K (Function.update g i b))
            (pieceE (F i) (Finsupp.single (g i) 1)) ∧
      (K g).1 = ∑ i, (g i).1 ∧ pieceParity _ (K g) = ∑ i, pieceParity (F i) (g i) ∧
      pieceDeg _ (K g) = ∑ i, pieceDeg (F i) (g i) := by
  intro K
  let e : Fin (List.ofFn F).length ≃ Fin N := finCongr List.length_ofFn
  have hF : ∀ r, F (e r) = (List.ofFn F).get r := fun r => (List.get_ofFn F r).symm
  have ht := fun r => piece_transport (hF r) (g (e r))
  have sum_lt : ∀ {M : Type} [AddCommMonoid M] (A : Fin N → M) (r : Fin (List.ofFn F).length),
      ∑ s with s < r, A (e s) = ∑ j with j < e r, A j := by
    intro M _ A r
    rw [Finset.sum_filter, Finset.sum_filter, ← e.sum_comp (fun j => if j < e r then A j else 0)]
    rfl
  have hu : ∀ r (b : PieceGen (F (e r))),
      Function.update (listChoice F g) r (cast (congrArg PieceGen (hF r)) b) =
        listChoice F (Function.update g (e r) b) := by
    intro r b
    funext s
    by_cases h : s = r
    · subst h
      rw [Function.update_self]
      show _ = cast _ (Function.update g (e s) b (e s))
      rw [Function.update_self]
    · rw [Function.update_of_ne h]
      show cast _ (g (e s)) = cast _ (Function.update g (e r) b (e s))
      rw [Function.update_of_ne fun he => h (e.injective he)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (pieceD_tensorListIndexEquiv _ _).trans (Eq.trans ?_ (e.sum_comp _))
    refine Finset.sum_congr rfl fun r _ => congrArg₂ (· • ·) ?_ ?_
    · exact congrArg paritySign ((Finset.sum_congr rfl fun s _ => (ht s).2.2.2.1).trans
        (sum_lt (fun j => pieceParity (F j) (g j)) r))
    · refine (congrArg (Finsupp.mapDomain _) (ht r).1).trans ?_
      refine Finsupp.mapDomain_comp.symm.trans ?_
      exact congrArg (fun h => Finsupp.mapDomain h _)
        (funext fun b => congrArg (tensorListIndexEquiv _) (hu r b))
  · refine (pieceE_tensorListIndexEquiv _ _).trans (Eq.trans ?_ (e.sum_comp _))
    refine Finset.sum_congr rfl fun r _ => congrArg₂ (· • ·) ?_ ?_
    · exact congrArg (fun a => (Int.negOnePow a : ℤ))
        ((Finset.sum_congr rfl fun s _ => (ht s).2.2.1).trans (sum_lt (fun j => (g j).1) r))
    · refine (congrArg (Finsupp.mapDomain _) (ht r).2.1).trans ?_
      refine Finsupp.mapDomain_comp.symm.trans ?_
      exact congrArg (fun h => Finsupp.mapDomain h _)
        (funext fun b => congrArg (tensorListIndexEquiv _) (hu r b))
  · exact (height_deg_tensorListIndexEquiv _ _).1.trans
      ((Finset.sum_congr rfl fun r _ => (ht r).2.2.1).trans (e.sum_comp fun i => (g i).1))
  · exact (pieceParity_tensorListIndexEquiv _ _).trans
      ((Finset.sum_congr rfl fun r _ => (ht r).2.2.2.1).trans
        (e.sum_comp fun i => pieceParity (F i) (g i)))
  · exact (height_deg_tensorListIndexEquiv _ _).2.trans
      ((Finset.sum_congr rfl fun r _ => (ht r).2.2.2.2).trans
        (e.sum_comp fun i => pieceDeg (F i) (g i)))

namespace LinkMarking

variable {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (n : ℕ)

/-- The internal degree of a basis element of one factor, told by its kind. -/
def genDeg : ∀ k : Bool ⊕ (Unit ⊕ Unit), FactorGen n k → ℤ
  | .inl s, g => factorGenDeg n s g
  | .inr (.inl _), g => if (g : Fin 2) = 0 then 0 else n + 1 - 2 * n
  | .inr (.inr _), g => 2 * ((g : Fin n) : ℕ) + 1 - n

/-- All basis elements of one factor, told by its kind. -/
def genFinset : ∀ k : Bool ⊕ (Unit ⊕ Unit), Finset (FactorGen n k)
  | .inl _ => (Finset.univ : Finset (Bool × (Fin 2 ⊕ Fin 2)))
  | .inr (.inl _) => (Finset.univ : Finset (Fin 2))
  | .inr (.inr _) => (Finset.univ : Finset (Fin n))

/-- Every basis element of a factor is among all of them. -/
theorem mem_genFinset : ∀ {k : Bool ⊕ (Unit ⊕ Unit)} (g : FactorGen n k), g ∈ genFinset n k
  | .inl _, g => Finset.mem_univ (g : Bool × (Fin 2 ⊕ Fin 2))
  | .inr (.inl _), g => Finset.mem_univ (g : Fin 2)
  | .inr (.inr _), g => Finset.mem_univ (g : Fin n)

/-- The matrix of the factorizations of one factor. -/
def dEntry : ∀ r : m.Position, FactorGen n (m.kind r) → FactorGen n (m.kind r) →
    MvPolynomial m.MarkVar ℚ
  | .inl c, h, g =>
    let x := complex.crossingMarks _ (linkOrientation X.1 X.2) m c
    if h.1 = g.1 then resolutionBlocks n g.1 x.1 x.2.1 x.2.2.1 x.2.2.2 h.2 g.2 else 0
  | .inr (.inl a), h, g =>
    let x := MvPolynomial.X (R := ℚ) (m.linkArcs.get a).2
    let y := MvPolynomial.X (R := ℚ) (m.linkArcs.get a).1
    !![0, x - y; arcPoly n x y, 0] h g
  | .inr (.inr _), _, _ => 0

/-- The matrix of the differential of one factor. -/
def eEntry : ∀ r : m.Position, FactorGen n (m.kind r) → FactorGen n (m.kind r) →
    MvPolynomial m.MarkVar ℚ
  | .inl c, h, g =>
    let x := complex.crossingMarks _ (linkOrientation X.1 X.2) m c
    let s := complex.isPositive _ (linkOrientation X.1 X.2) c
    if g.1 = !s ∧ h.1 = s then chiBlocks n g.1 x.1 x.2.1 x.2.2.1 x.2.2.2 h.2 g.2 else 0
  | .inr _, _, _ => 0

/-- One factor of the complex of a marked diagram on its labelled basis. -/
theorem factor_coordinates : ∀ (r : m.Position) (g : FactorGen n (m.kind r)),
    pieceD (m.factor n r) (Finsupp.single (m.genEquiv n r g) 1) =
        ∑ h ∈ genFinset n (m.kind r), Finsupp.single (m.genEquiv n r h) (m.dEntry n r h g) ∧
      pieceE (m.factor n r) (Finsupp.single (m.genEquiv n r g) 1) =
        ∑ h ∈ genFinset n (m.kind r), Finsupp.single (m.genEquiv n r h) (m.eEntry n r h g) ∧
      (m.genEquiv n r g).1 = genHeight n (m.kind r) g ∧
      pieceParity (m.factor n r) (m.genEquiv n r g) = genParity n (m.kind r) g ∧
      pieceDeg (m.factor n r) (m.genEquiv n r g) = genDeg n (m.kind r) g
  | .inl c, g => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := crossingPiece_coordinates n _ _ _ _
      (complex.isPositive _ (linkOrientation X.1 X.2) c) g
    exact ⟨h₁, h₂, rfl, h₃, h₄⟩
  | .inr (.inl a), g => by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := singlePiece_coordinates
      (arcFactorizationB n (m.linkArcs.get a).2 (m.linkArcs.get a).1) g
    refine ⟨h₁.trans ?_, h₂.trans (Finset.sum_eq_zero fun h _ => Finsupp.single_zero _).symm, h₃,
      h₄.trans ?_, h₅⟩
    · refine (congrArg (Finsupp.mapDomain _) (repr_toLin'_basisFun (G := Fin 2) (H := Fin 2) _ g)).trans ?_
      exact Finsupp.mapDomain_finsetSum.trans
        (Finset.sum_congr rfl fun h _ => Finsupp.mapDomain_single)
    · revert g
      exact fun g _ _ _ _ _ => (show ∀ g : Fin 2, (if g = 0 then (0 : ZMod 2) else 1) = (g : ℕ) by
        decide) g
  | .inr (.inr l), g => by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := singlePiece_coordinates (loopFactor m.MarkVar n) g
    refine ⟨h₁.trans ?_, h₂.trans (Finset.sum_eq_zero fun h _ => Finsupp.single_zero _).symm, h₃,
      h₄, h₅⟩
    refine ((congrArg (Finsupp.mapDomain _) (map_zero _)).trans Finsupp.mapDomain_zero).trans ?_
    exact (Finset.sum_eq_zero fun h _ => Finsupp.single_zero _).symm

/-- The basis element of a choice is that of the product of the factors in their places. -/
theorem indexEquiv_eq (γ : m.Index n) :
    m.indexEquiv n γ = cast (congrArg (fun l => PieceGen (complex.Piece.tensorList l))
        (m.pieces_eq n).symm)
      (tensorListIndexEquiv _ (listChoice (fun i => m.factor n (m.positionEquiv.symm i))
        fun i => m.genEquiv n (m.positionEquiv.symm i) (γ (m.positionEquiv.symm i)))) :=
  rfl

/-- The places before a factor, as factors. -/
theorem sum_lt_positionEquiv {M : Type*} [AddCommMonoid M] (A : m.Position → M) (r : m.Position) :
    ∑ j with j < m.positionEquiv r, A (m.positionEquiv.symm j) =
      ∑ s, if m.positionEquiv s < m.positionEquiv r then A s else 0 := by
  rw [Finset.sum_filter, ← m.positionEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]

/-- The basis element obtained by changing one choice. -/
theorem indexEquiv_update (γ : m.Index n) (i : Fin (X.1.numCrossings +
    (m.linkArcs.length + m.marklessLoops.length)))
    (b : FactorGen n (m.kind (m.positionEquiv.symm i))) :
    (fun j => m.genEquiv n (m.positionEquiv.symm j)
        (Function.update γ (m.positionEquiv.symm i) b (m.positionEquiv.symm j))) =
      Function.update (fun j => m.genEquiv n (m.positionEquiv.symm j)
        (γ (m.positionEquiv.symm j))) i (m.genEquiv n (m.positionEquiv.symm i) b) := by
  funext j
  by_cases h : j = i
  · subst h
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h,
      Function.update_of_ne fun e => h (m.positionEquiv.symm.injective e)]

/-- The parity, the cohomological degree and the internal degree of a basis element. -/
theorem degrees_indexEquiv (γ : m.Index n) :
    pieceParity (m.tensorProduct n) (m.indexEquiv n γ) = ∑ r, genParity n (m.kind r) (γ r) ∧
      (m.indexEquiv n γ).1 = ∑ r, genHeight n (m.kind r) (γ r) ∧
      pieceDeg (m.tensorProduct n) (m.indexEquiv n γ) = ∑ r, genDeg n (m.kind r) (γ r) := by
  obtain ⟨-, -, h₁, h₂, h₃⟩ := tensor_ofFn_coordinates
    (fun i => m.factor n (m.positionEquiv.symm i))
    fun i => m.genEquiv n (m.positionEquiv.symm i) (γ (m.positionEquiv.symm i))
  obtain ⟨-, -, t₁, t₂, t₃⟩ := piece_transport
    (congrArg complex.Piece.tensorList (m.pieces_eq n).symm)
    (tensorListIndexEquiv _ (listChoice (fun i => m.factor n (m.positionEquiv.symm i))
      fun i => m.genEquiv n (m.positionEquiv.symm i) (γ (m.positionEquiv.symm i))))
  rw [indexEquiv_eq]
  refine ⟨(t₂.trans h₂).trans ?_, (t₁.trans h₁).trans ?_, (t₃.trans h₃).trans ?_⟩
  · rw [← m.positionEquiv.symm.sum_comp fun r => genParity n (m.kind r) (γ r)]
    exact Finset.sum_congr rfl fun i _ => (m.factor_coordinates n _ _).2.2.2.1
  · rw [← m.positionEquiv.symm.sum_comp fun r => genHeight n (m.kind r) (γ r)]
    exact Finset.sum_congr rfl fun i _ => (m.factor_coordinates n _ _).2.2.1
  · rw [← m.positionEquiv.symm.sum_comp fun r => genDeg n (m.kind r) (γ r)]
    exact Finset.sum_congr rfl fun i _ => (m.factor_coordinates n _ _).2.2.2.2

/-- The differential of the factorizations on a basis element changes one choice. -/
theorem factorDifferential_single (γ : m.Index n) :
    m.factorDifferential n (Finsupp.single γ 1) =
      ∑ r, paritySign (∑ s, if m.positionEquiv s < m.positionEquiv r then
          genParity n (m.kind s) (γ s) else 0) •
        ∑ h ∈ genFinset n (m.kind r),
          Finsupp.single (Function.update γ r h) (m.dEntry n r h (γ r)) := by
  let e := m.indexEquiv n
  have hD : m.factorDifferential n (Finsupp.single γ 1) =
      Finsupp.mapDomain e.symm (pieceD (m.tensorProduct n) (Finsupp.single (e γ) 1)) := by
    rw [factorDifferential, Finsupp.linearCombination_single, one_smul, pieceD_single]
    exact Finsupp.mapDomain_comp
  rw [hD, show e γ = _ from m.indexEquiv_eq n γ]
  refine (congrArg (Finsupp.mapDomain e.symm) ((piece_transport
    (congrArg complex.Piece.tensorList (m.pieces_eq n).symm) _).1)).trans ?_
  rw [(tensor_ofFn_coordinates (fun i => m.factor n (m.positionEquiv.symm i)) _).1,
    ← m.positionEquiv.symm.sum_comp]
  rw [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_smul]
  refine congrArg₂ (fun (a : ℤ) b => a • b) (congrArg paritySign ?_) ?_
  · rw [← m.sum_lt_positionEquiv (fun s => genParity n (m.kind s) (γ s)), Equiv.apply_symm_apply]
    exact Finset.sum_congr rfl fun j _ => (m.factor_coordinates n _ _).2.2.2.1
  · rw [(m.factor_coordinates n _ _).1]
    simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
    refine Finset.sum_congr rfl fun h _ => congrArg (fun x => Finsupp.single x _) ?_
    rw [Equiv.symm_apply_eq]
    refine Eq.trans ?_ (m.indexEquiv_eq n _).symm
    exact congrArg (fun v => cast _ (tensorListIndexEquiv _ (listChoice _ v)))
      (m.indexEquiv_update n γ i h).symm

/-- The differential of the complex on a basis element changes one choice. -/
theorem edgeDifferential_single (γ : m.Index n) :
    m.edgeDifferential n (Finsupp.single γ 1) =
      ∑ r, ((∑ s, if m.positionEquiv s < m.positionEquiv r then
          genHeight n (m.kind s) (γ s) else 0).negOnePow : ℤ) •
        ∑ h ∈ genFinset n (m.kind r),
          Finsupp.single (Function.update γ r h) (m.eEntry n r h (γ r)) := by
  let e := m.indexEquiv n
  have hE : m.edgeDifferential n (Finsupp.single γ 1) =
      Finsupp.mapDomain e.symm (pieceE (m.tensorProduct n) (Finsupp.single (e γ) 1)) := by
    rw [edgeDifferential, Finsupp.linearCombination_single, one_smul, pieceE_single]
    exact Finsupp.mapDomain_comp
  rw [hE, show e γ = _ from m.indexEquiv_eq n γ]
  refine (congrArg (Finsupp.mapDomain e.symm) ((piece_transport
    (congrArg complex.Piece.tensorList (m.pieces_eq n).symm) _).2.1)).trans ?_
  rw [(tensor_ofFn_coordinates (fun i => m.factor n (m.positionEquiv.symm i)) _).2.1,
    ← m.positionEquiv.symm.sum_comp]
  rw [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_smul]
  refine congrArg₂ (fun (a : ℤ) b => a • b) (congrArg (fun a => (Int.negOnePow a : ℤ)) ?_) ?_
  · rw [← m.sum_lt_positionEquiv (fun s => genHeight n (m.kind s) (γ s)), Equiv.apply_symm_apply]
    exact Finset.sum_congr rfl fun j _ => (m.factor_coordinates n _ _).2.2.1
  · rw [(m.factor_coordinates n _ _).2.1]
    simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
    refine Finset.sum_congr rfl fun h _ => congrArg (fun x => Finsupp.single x _) ?_
    rw [Equiv.symm_apply_eq]
    refine Eq.trans ?_ (m.indexEquiv_eq n _).symm
    exact congrArg (fun v => cast _ (tensorListIndexEquiv _ (listChoice _ v)))
      (m.indexEquiv_update n γ i h).symm

end LinkMarking

end KhovanovRozansky
