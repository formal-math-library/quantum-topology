/-
The complex of a tangle diagram does not depend on the parameters of the maps χ₀ and χ₁.
-/
import Canon.KhovanovRozansky.Complex
import Canon.Lemmas.KhovanovRozansky.CrossingRoot
import Canon.Lemmas.MatrixFactorization.TensorHomotopy

/-!
# The parameters of the maps `χ₀` and `χ₁` do not matter

Khovanov and Rozansky write the maps `χ₀` and `χ₁` between the factorizations of the two
resolutions of a crossing with an integer parameter, and different parameters give homotopic
maps.  `KhovanovRozansky.complex` takes the parameter `0` at every crossing.  Here the complex of
a marked oriented tangle diagram is built with an arbitrary parameter at every crossing, and it
is shown to be the same complex of objects and morphisms of the homotopy category.

The proof follows the construction of the complex: two complexes of graded factorizations with
the same terms and homotopic differentials (`KhovanovRozansky.complex.Piece.HomotopicD`) have
tensor products with the same terms and homotopic differentials, and they become equal complexes
in the homotopy category.

## Main results

* `KhovanovRozansky.homotopic_chiZero`, `KhovanovRozansky.homotopic_chiOne`: the maps with any
  parameter are homotopic to the maps with the parameter `0`.
* `KhovanovRozansky.complex.complexWith_eq_complexWith`,
  `KhovanovRozansky.complex.complexWith_eq_complex`: the complex of a diagram does not depend on
  the parameters.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {ι : Type}

/-- A difference of block diagonal maps is `h d + d' h` for a block antidiagonal map `h` as soon
as this holds for the blocks. -/
theorem toLin'_fromBlocks_sub_eq_comp_add_comp {R : Type} [CommRing R]
    (A₀ A₁ B₀ B₁ H₀ H₁ D₀ D₁ D₀' D₁' : Matrix (Fin 2) (Fin 2) R)
    (h₀ : A₀ - B₀ = H₁ * D₀ + D₁' * H₀) (h₁ : A₁ - B₁ = H₀ * D₁ + D₀' * H₁) :
    Matrix.toLin' (Matrix.fromBlocks A₀ 0 0 A₁) - Matrix.toLin' (Matrix.fromBlocks B₀ 0 0 B₁)
      = Matrix.toLin' (Matrix.fromBlocks 0 H₁ H₀ 0) ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0 D₁ D₀ 0)
        + Matrix.toLin' (Matrix.fromBlocks 0 D₁' D₀' 0)
          ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0 H₁ H₀ 0) := by
  have e : Matrix.fromBlocks A₀ 0 0 A₁ - Matrix.fromBlocks B₀ 0 0 B₁
      = Matrix.fromBlocks (A₀ - B₀) 0 0 (A₁ - B₁) := by
    ext (i | i) (j | j) <;> simp
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_add, ← map_sub,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, e, h₀, h₁]
  simp

/-- The map `χ₀` with the parameter `μ` is homotopic to the map `χ₀` with the parameter `0`. -/
theorem homotopic_chiZero (n : ℕ) (μ : ℤ) (i₁ i₂ i₃ i₄ : ι) :
    GradedFactorization.Homotopic (chiZeroB n μ i₁ i₂ i₃ i₄) (chiZeroB n 0 i₁ i₂ i₃ i₄) := by
  suffices h : GradedFactorization.Homotopic (chiZeroB n 0 i₁ i₂ i₃ i₄)
      (chiZeroB n μ i₁ i₂ i₃ i₄) from h.symm
  refine ⟨Matrix.toLin' (Matrix.fromBlocks 0 0 !![-(μ : MvPolynomial ι ℚ), 0; 0, 0] 0),
    isGradedMap_toLin'_fromBlocks_antidiag _ _ _ _ _ (fun i j => ?_)
      (fun i j => HasDegree.zero _), ?_⟩
  · fin_cases i <;> fin_cases j
    · refine (HasDegree.intCast (ι := ι) μ).neg.congr ?_
      show (0 : ℤ) = 0 + (1 - n) + -(n + 1) - (1 - n + -1 + -n)
      ring
    · exact HasDegree.zero _
    · exact HasDegree.zero _
    · exact HasDegree.zero _
  · refine toLin'_fromBlocks_sub_eq_comp_add_comp _ _ _ _ _ 0 _ _ _ _ ?_ ?_
    · refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [chiZeroMatrices, resolutionOneMatrices]
      all_goals ring
    · refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [chiZeroMatrices, resolutionZeroMatrices]
      all_goals ring

/-- The map `χ₁` with the parameter `l` is homotopic to the map `χ₁` with the parameter `0`. -/
theorem homotopic_chiOne (n : ℕ) (l : ℤ) (i₁ i₂ i₃ i₄ : ι) :
    GradedFactorization.Homotopic (chiOneB n l i₁ i₂ i₃ i₄) (chiOneB n 0 i₁ i₂ i₃ i₄) := by
  suffices h : GradedFactorization.Homotopic (chiOneB n 0 i₁ i₂ i₃ i₄)
      (chiOneB n l i₁ i₂ i₃ i₄) from h.symm
  refine ⟨Matrix.toLin' (Matrix.fromBlocks 0 !![0, 0; 0, -(l : MvPolynomial ι ℚ)] 0 0),
    isGradedMap_toLin'_fromBlocks_antidiag _ _ _ _ _ (fun i j => HasDegree.zero _)
      (fun i j => ?_), ?_⟩
  · fin_cases i <;> fin_cases j
    · exact HasDegree.zero _
    · exact HasDegree.zero _
    · exact HasDegree.zero _
    · refine (HasDegree.intCast (ι := ι) l).neg.congr ?_
      show (0 : ℤ) = 3 - n + -1 + n + -(n + 1) - (2 - 2 * n + (n - 1))
      ring
  · refine toLin'_fromBlocks_sub_eq_comp_add_comp _ _ _ _ 0 _ _ _ _ _ ?_ ?_
    · refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [chiOneMatrices, resolutionOneMatrices]
      all_goals ring
    · refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [chiOneMatrices, resolutionZeroMatrices]
      all_goals ring

/-- The complex of a crossing with the maps `χ₀`, `χ₁` taken at the parameter `μ`; at `μ = 0` it
is `KhovanovRozansky.crossingComplexB`. -/
noncomputable def crossingComplexWith (n : ℕ) (μ : ℤ) (positive : Bool) (i₁ i₂ i₃ i₄ : ι) :
    CochainComplex (GradedFactorization ι n (crossingPotential n i₁ i₂ i₃ i₄)) ℤ :=
  if positive then
    HomologicalComplex.double (chiZeroB n μ i₁ i₂ i₃ i₄)
      (show (ComplexShape.up ℤ).Rel 0 1 by simp)
  else
    HomologicalComplex.double (chiOneB n μ i₁ i₂ i₃ i₄)
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)

namespace complex

namespace Piece

variable {ι : Type} {n : ℕ}

/-- Two complexes of graded factorizations of the same potential with the same terms and with
homotopic differentials. -/
inductive HomotopicD : Piece ι n → Piece ι n → Prop
  /-- A complex `X` and the complex with the same terms and with differentials `d'` homotopic to
  those of `X`. -/
  | mk (w : MvPolynomial ι ℚ) (X : CochainComplex (GradedFactorization ι n w) ℤ)
      (d' : ∀ i j, X.X i ⟶ X.X j) (s : ∀ i j, ¬(ComplexShape.up ℤ).Rel i j → d' i j = 0)
      (c : ∀ i j k, (ComplexShape.up ℤ).Rel i j → (ComplexShape.up ℤ).Rel j k →
        d' i j ≫ d' j k = 0)
      (h : ∀ i j, GradedFactorization.Homotopic (X.d i j) (d' i j)) :
      HomotopicD ⟨w, X⟩ ⟨w, ⟨X.X, d', s, c⟩⟩

/-- A complex of graded factorizations has the same terms as itself and differentials homotopic
to its own. -/
theorem HomotopicD.refl (P : Piece ι n) : HomotopicD P P := by
  obtain ⟨w, X⟩ := P
  exact HomotopicD.mk w X X.d X.shape X.d_comp_d' fun i j =>
    GradedFactorization.Homotopic.refl _

/-- Two complexes in two degrees with homotopic maps have the same terms and homotopic
differentials. -/
theorem HomotopicD.double {w : MvPolynomial ι ℚ} {X₀ X₁ : GradedFactorization ι n w}
    {f f' : X₀ ⟶ X₁} (hf : GradedFactorization.Homotopic f f') {i₀ i₁ : ℤ}
    (h : (ComplexShape.up ℤ).Rel i₀ i₁) :
    HomotopicD (⟨w, HomologicalComplex.double f h⟩ : Piece ι n)
      ⟨w, HomologicalComplex.double f' h⟩ := by
  have hne : i₀ ≠ i₁ := by
    have h' : i₀ + 1 = i₁ := h
    omega
  refine HomotopicD.mk w (HomologicalComplex.double f h) (HomologicalComplex.double f' h).d
    (HomologicalComplex.double f' h).shape (HomologicalComplex.double f' h).d_comp_d'
    fun i j => ?_
  by_cases hi : i = i₀
  · by_cases hj : j = i₁
    · subst hi hj
      rw [HomologicalComplex.double_d f h hne, HomologicalComplex.double_d f' h hne]
      exact (hf.comp_right _).comp_left _
    · rw [HomologicalComplex.double_d_eq_zero₁ f h i j hj,
        HomologicalComplex.double_d_eq_zero₁ f' h i j hj]
      exact GradedFactorization.Homotopic.refl _
  · rw [HomologicalComplex.double_d_eq_zero₀ f h i j hi,
      HomologicalComplex.double_d_eq_zero₀ f' h i j hi]
    exact GradedFactorization.Homotopic.refl _

/-- Two complexes whose terms are equal and whose differentials from each degree to the next are
homotopic have the same terms and homotopic differentials. -/
theorem HomotopicD.of_heq {w : MvPolynomial ι ℚ}
    {T T' : CochainComplex (GradedFactorization ι n w) ℤ} (hX : ∀ k, T.X k = T'.X k)
    (h : ∀ k (f : T.X k ⟶ T.X (k + 1)), f ≍ T'.d k (k + 1) →
      GradedFactorization.Homotopic (T.d k (k + 1)) f) :
    HomotopicD (⟨w, T⟩ : Piece ι n) ⟨w, T'⟩ := by
  obtain ⟨X, d, s, c⟩ := T
  obtain ⟨X', d', s', c'⟩ := T'
  obtain rfl : X = X' := funext hX
  refine HomotopicD.mk w ⟨X, d, s, c⟩ d' s' c' fun i j => ?_
  by_cases hij : i + 1 = j
  · subst hij
    exact h i _ HEq.rfl
  · have e : d i j = d' i j := (s i j hij).trans (s' i j hij).symm
    exact e ▸ GradedFactorization.Homotopic.refl _

/-- The tensor products of complexes with the same terms and homotopic differentials have the
same terms and homotopic differentials. -/
theorem HomotopicD.tensor {P P' Q Q' : Piece ι n} (hP : HomotopicD P P')
    (hQ : HomotopicD Q Q') : HomotopicD (P.tensor Q) (P'.tensor Q') := by
  obtain ⟨w₁, X, d', sd, cd, hd⟩ := hP
  obtain ⟨w₂, Y, e', se, ce, he⟩ := hQ
  have key : HomotopicD (⟨w₁ + w₂, tensorComplex X Y⟩ : Piece ι n) ⟨w₁ + w₂, tensorComplex
      (⟨X.X, d', sd, cd⟩ : CochainComplex (GradedFactorization ι n w₁) ℤ)
      (⟨Y.X, e', se, ce⟩ : CochainComplex (GradedFactorization ι n w₂) ℤ)⟩ := by
    refine HomotopicD.of_heq (fun _ => rfl) fun k f hf => ?_
    rw [eq_of_heq hf, tensorComplex_d, tensorComplex_d]
    exact homotopic_tensorComplexD X Y d' sd cd e' se ce hd he k
  exact key

/-- The tensor products of two lists of complexes which have, factor by factor, the same terms
and homotopic differentials, have the same terms and homotopic differentials. -/
theorem HomotopicD.tensorList {l l' : List (Piece ι n)} (h : List.Forall₂ HomotopicD l l') :
    HomotopicD (Piece.tensorList l) (Piece.tensorList l') := by
  induction h with
  | nil => exact HomotopicD.refl _
  | cons hP hl ih =>
    cases hl with
    | nil => exact hP
    | cons hQ hl' => exact hP.tensor ih

/-- Complexes of graded factorizations with the same terms and homotopic differentials become
equal when they are seen over a smaller polynomial ring, with terms and differentials in the
homotopy category. -/
theorem HomotopicD.mapHomologicalComplex_eq {κ : Type} {f : κ → ι} (hf : Function.Injective f)
    {w : MvPolynomial κ ℚ} {P P' : Piece ι n} (h : HomotopicD P P')
    (e : P.1 = MvPolynomial.rename f w) (e' : P'.1 = MvPolynomial.rename f w) :
    (((ofEqFunctor e ⋙ restrictFunctor f hf n w) ⋙ toHmfAll κ n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P.2 =
      (((ofEqFunctor e' ⋙ restrictFunctor f hf n w) ⋙ toHmfAll κ n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P'.2 := by
  obtain ⟨w', X, d', s, c, hd⟩ := h
  dsimp only at e e'
  subst e
  have key : ∀ i j, (toHmfAll κ n w).map ((restrictFunctor f hf n w).map
      ((ofEqFunctor rfl).map (X.d i j))) = (toHmfAll κ n w).map
        ((restrictFunctor f hf n w).map ((ofEqFunctor e').map (d' i j))) := fun i j =>
    (toHmfAll_map_eq_iff _ _).2 (GradedFactorization.Homotopic.restrict f hf (hd i j))
  refine HomologicalComplex.ext rfl fun i j _ => ?_
  simp only [Functor.mapHomologicalComplex_obj_d, Functor.comp_map]
  rw [key i j]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end Piece

/-- The complexes of a crossing taken at two parameters have the same terms and homotopic
differentials. -/
theorem homotopicD_crossingComplexWith {ι : Type} (n : ℕ) (μ μ' : ℤ) (positive : Bool)
    (i₁ i₂ i₃ i₄ : ι) :
    Piece.HomotopicD
      (⟨crossingPotential n i₁ i₂ i₃ i₄, crossingComplexWith n μ positive i₁ i₂ i₃ i₄⟩ :
        Piece ι n)
      ⟨crossingPotential n i₁ i₂ i₃ i₄, crossingComplexWith n μ' positive i₁ i₂ i₃ i₄⟩ := by
  unfold crossingComplexWith
  split_ifs
  · exact Piece.HomotopicD.double
      ((homotopic_chiZero n μ i₁ i₂ i₃ i₄).trans (homotopic_chiZero n μ' i₁ i₂ i₃ i₄).symm) _
  · exact Piece.HomotopicD.double
      ((homotopic_chiOne n μ i₁ i₂ i₃ i₄).trans (homotopic_chiOne n μ' i₁ i₂ i₃ i₄).symm) _

variable {a b : ℕ}

/-- The complex of the crossing `c` of a marked oriented diagram, with the maps `χ₀`, `χ₁` taken
at the parameter `μ c`. -/
noncomputable def crossingPieceWith (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation)
    (m : Marking D) (μ : D.Crossing → ℤ) (c : D.Crossing) : Piece (m.Mark o) n :=
  ⟨_, crossingComplexWith n (μ c) (isPositive D o c) (crossingMarks D o m c).1
    (crossingMarks D o m c).2.1 (crossingMarks D o m c).2.2.1 (crossingMarks D o m c).2.2.2⟩

/-- The tensor factors of the complex of a marked oriented diagram, the complexes of the
crossings taken with the parameters `μ`. -/
noncomputable def piecesWith (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    (μ : D.Crossing → ℤ) : List (Piece (m.Mark o) n) :=
  List.ofFn (crossingPieceWith n D o m μ) ++
    (m.arcs o).map (fun p => Piece.ofFactorization (arcFactorizationB n p.2 p.1)) ++
    m.marklessLoops.map (fun _ => Piece.ofFactorization (loopFactor (m.Mark o) n))

/-- The tensor factors of the complex of a diagram taken with two families of parameters have,
factor by factor, the same terms and homotopic differentials. -/
theorem forall₂_homotopicD_piecesWith (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation)
    (m : Marking D) (μ μ' : D.Crossing → ℤ) :
    List.Forall₂ Piece.HomotopicD (piecesWith n D o m μ) (piecesWith n D o m μ') := by
  unfold piecesWith
  refine List.rel_append (List.rel_append ?_ (List.forall₂_same.2 fun P _ =>
    Piece.HomotopicD.refl P)) (List.forall₂_same.2 fun P _ => Piece.HomotopicD.refl P)
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.forall₂_map_left_iff,
    List.forall₂_map_right_iff, List.forall₂_same]
  intro c _
  exact homotopicD_crossingComplexWith n (μ c) (μ' c) _ _ _ _ _

/-- The potential of the tensor product of all pieces, for any parameters, is the potential of
the end points of the diagram. -/
theorem tensorList_piecesWith_fst (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation)
    (m : Marking D) (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p)
    (μ : D.Crossing → ℤ) :
    (Piece.tensorList (piecesWith n D o m μ)).1
      = MvPolynomial.rename (m.boundaryMark o) (boundaryPotential n ε) := by
  have key := m.sum_crossings_add_sum_arcs o
    (fun i => (MvPolynomial.X i : MvPolynomial (m.Mark o) ℚ) ^ (n + 1))
  rw [Piece.tensorList_fst]
  unfold piecesWith
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, List.map_ofFn,
    List.sum_ofFn, List.map_map, List.map_map]
  have h0 : (m.marklessLoops.map (Sigma.fst ∘ fun _ =>
      Piece.ofFactorization (loopFactor (m.Mark o) n))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    rfl
  rw [h0, add_zero]
  refine Eq.trans ?_ (key.trans ?_)
  · rfl
  · unfold boundaryPotential
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hε p, map_mul, map_pow, MvPolynomial.rename_X]
    split_ifs <;> simp

/-- The complex of a marked oriented tangle diagram built as `KhovanovRozansky.complex`, but with
the maps `χ₀`, `χ₁` of the crossing `c` taken at the parameter `μ c`. -/
noncomputable def complexWith (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p) (μ : D.Crossing → ℤ) :
    CochainComplex (hmfAll (Fin a ⊕ Fin b) n (boundaryPotential n ε)) ℤ :=
  (((ofEqFunctor (tensorList_piecesWith_fst n D o m ε hε μ) ⋙
      restrictFunctor (m.boundaryMark o) (m.boundaryMark_injective o) n
        (boundaryPotential n ε)) ⋙ toHmfAll (Fin a ⊕ Fin b) n
          (boundaryPotential n ε)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (Piece.tensorList (piecesWith n D o m μ)).2

/-- At the parameters `0` this is the complex `KhovanovRozansky.complex`. -/
theorem complexWith_zero (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p) :
    complexWith n D o m ε hε (fun _ => 0) = complex n D o m ε hε :=
  rfl

/-- The complex of a marked oriented tangle diagram is the same for any two families of
parameters of the maps `χ₀`, `χ₁`. -/
theorem complexWith_eq_complexWith (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation)
    (m : Marking D) (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p)
    (μ μ' : D.Crossing → ℤ) :
    complexWith n D o m ε hε μ = complexWith n D o m ε hε μ' :=
  Piece.HomotopicD.mapHomologicalComplex_eq (m.boundaryMark_injective o)
    (Piece.HomotopicD.tensorList (forall₂_homotopicD_piecesWith n D o m μ μ'))
    (tensorList_piecesWith_fst n D o m ε hε μ) (tensorList_piecesWith_fst n D o m ε hε μ')

/-- The complex of a marked oriented tangle diagram does not depend on the parameters of the maps
`χ₀`, `χ₁`: with any parameters it has the same terms and the same differentials in the homotopy
category. -/
theorem complexWith_eq_complex (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p) (μ : D.Crossing → ℤ) :
    complexWith n D o m ε hε μ = complex n D o m ε hε := by
  exact (complexWith_eq_complexWith n D o m ε hε μ fun _ => 0).trans
    (complexWith_zero n D o m ε hε)

end complex

end KhovanovRozansky
