import Canon.Lemmas.KhovanovRozansky.Moves.Contract
import Canon.Lemmas.KhovanovRozansky.Moves.RenameWiring

/-!
# Wirings with wide edges

The factorization of a closed marked graph is a tensor product of factorizations of wide edges,
of arcs and of circles.  The wirings of `KhovanovRozansky.PieceCode` have crossings, arcs and
circles as factors; here a wide edge is allowed as a factor as well.  The operations on wirings
that do not look inside the factors hold for any complex with its potential, seen over a
boundary: equivalent complexes may be exchanged, the variables may be renamed by a bijection,
and a Koszul factor `{a, xᵢ - xⱼ}` may be removed, `xⱼ` being substituted for `xᵢ`.  From these
the reordering of the factors, the contraction of an arc and the contraction of a forest of arcs
follow for lists with wide edges.

## Main definitions

* `KhovanovRozansky.GraphCode`: a code of a wiring, or a wide edge at four variables.
* `KhovanovRozansky.complex.Piece.restrict`: a complex with its potential, over a boundary.
* `KhovanovRozansky.graphComplex`: the complex of a list of such factors over a boundary.

## Main statements

* `KhovanovRozansky.complexEquiv_graphComplex_of_perm`: the order of the factors.
* `KhovanovRozansky.complexEquiv_graphComplex_map_equiv`: renaming by a bijection.
* `KhovanovRozansky.complexEquiv_graphComplex_contract`: contraction of an arc.
* `KhovanovRozansky.complexEquiv_graphComplex_multiContract`: contraction of a forest of arcs.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {ι ι' κ : Type} {n : ℕ}

/-- A factor of the factorization of a marked graph: a code of a wiring (a crossing, an arc or a
circle), or a wide edge at the variables `i₁`, `i₂` of its outgoing edges and `i₃`, `i₄` of its
incoming edges. -/
inductive GraphCode (ι : Type) : Type
  | code (p : PieceCode ι)
  | wide (i₁ i₂ i₃ i₄ : ι)

namespace GraphCode

/-- The factor with its variables renamed. -/
def map (f : ι → κ) : GraphCode ι → GraphCode κ
  | code p => code (p.map f)
  | wide i₁ i₂ i₃ i₄ => wide (f i₁) (f i₂) (f i₃) (f i₄)

/-- The potential of a factor: that of the code, or `x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹` for a wide
edge. -/
noncomputable def potential (n : ℕ) : GraphCode ι → MvPolynomial ι ℚ
  | code p => p.potential n
  | wide i₁ i₂ i₃ i₄ => crossingPotential n i₁ i₂ i₃ i₄

/-- The complex of factorizations of a factor: that of the code, or the factorization of the
wide edge placed in cohomological degree `0`. -/
noncomputable def piece (n : ℕ) : GraphCode ι → complex.Piece ι n
  | code p => p.piece n
  | wide i₁ i₂ i₃ i₄ => complex.Piece.ofFactorization (resolutionOne n i₁ i₂ i₃ i₄)

/-- The potential carried by the complex of a factor is the potential of the factor. -/
theorem piece_fst (p : GraphCode ι) : (p.piece n).1 = p.potential n := by
  cases p with
  | code p => exact p.piece_fst
  | wide i₁ i₂ i₃ i₄ => rfl

/-- Renaming the variables of a factor twice is renaming them along the composite map. -/
theorem map_map {μ : Type} (g : κ → μ) (f : ι → κ) (p : GraphCode ι) :
    (p.map f).map g = p.map (g ∘ f) := by
  cases p with
  | code p => exact congrArg code (p.map_map g f)
  | wide i₁ i₂ i₃ i₄ => rfl

/-- The potential of a factor with renamed variables is the potential of the factor with its
variables renamed. -/
theorem potential_map (f : ι → κ) (p : GraphCode ι) :
    (p.map f).potential n = MvPolynomial.rename f (p.potential n) := by
  cases p with
  | code p => exact p.potential_map f
  | wide i₁ i₂ i₃ i₄ => exact crossingPotential_rename f i₁ i₂ i₃ i₄

end GraphCode

/-- The factorization of a wide edge at renamed variables is the renamed factorization. -/
noncomputable def wideRenameIso (f : ι → κ) (i₁ i₂ i₃ i₄ : ι) :
    (ofEqFunctor (crossingPotential_rename f i₁ i₂ i₃ i₄)).obj
        (resolutionOne n (f i₁) (f i₂) (f i₃) (f i₄)) ≅
      (renameFunctor f n _).obj (resolutionOne n i₁ i₂ i₃ i₄) :=
  GradedFactorization.isoBaseChange (MvPolynomial.rename f) (hasDegree_rename_X f)
    (crossingPotential_rename f i₁ i₂ i₃ i₄) (resolutionOne n i₁ i₂ i₃ i₄)
    (resolutionOne n (f i₁) (f i₂) (f i₃) (f i₄)) (Equiv.refl _)
    (fun _ => rfl) (fun _ => rfl) (fun (g g' : Fin 2 ⊕ Fin 2) => by
      have e := map_resolutionOneMatrices
        ((MvPolynomial.rename f : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ) :
          MvPolynomial ι ℚ →+* MvPolynomial κ ℚ) n (MvPolynomial.X i₁) (MvPolynomial.X i₂)
        (MvPolynomial.X i₃) (MvPolynomial.X i₄)
      simp only [RingHom.coe_coe, MvPolynomial.rename_X] at e
      refine (basisFun_repr_toLin'_basisFun _ g g').trans
        (Eq.trans ?_ (congrArg (MvPolynomial.rename f) (basisFun_repr_toLin'_basisFun _ g g')).symm)
      rw [e]
      rcases g with g | g <;> rcases g' with g' | g' <;> simp)

/-- The complex of a factor at renamed variables is the renamed complex of the factor. -/
theorem GraphCode.equiv_piece_map (f : ι → κ) (p : GraphCode ι) :
    ((p.map f).piece n).Equiv ((p.piece n).rename f) := by
  cases p with
  | code p => exact PieceCode.equiv_piece_map f p
  | wide i₁ i₂ i₃ i₄ =>
    exact complex.Piece.equiv_ofFactorization_rename f (crossingPotential_rename f i₁ i₂ i₃ i₄)
      _ _ (wideRenameIso f i₁ i₂ i₃ i₄)

/-- The tensor product of the factors named by a list, with its potential. -/
noncomputable def graphPiece (n : ℕ) (l : List (GraphCode ι)) : complex.Piece ι n :=
  complex.Piece.tensorList (l.map (GraphCode.piece n))

/-- The potential of the tensor product of a list of factors is the sum of their potentials. -/
theorem graphPiece_fst (l : List (GraphCode ι)) :
    (graphPiece n l).1 = (l.map (GraphCode.potential n)).sum := by
  rw [graphPiece, complex.Piece.tensorList_fst, List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => p.piece_fst

/-- The potential of a list of factors does not depend on the order of the factors. -/
theorem graphPiece_fst_of_perm {l l' : List (GraphCode ι)} (h : l.Perm l') :
    (graphPiece n l).1 = (graphPiece n l').1 := by
  rw [graphPiece_fst, graphPiece_fst]
  exact (h.map _).sum_eq

/-- The potential of a list with one more factor. -/
theorem graphPiece_cons_fst (p : GraphCode ι) (l : List (GraphCode ι)) :
    (graphPiece n (p :: l)).1 = p.potential n + (graphPiece n l).1 := by
  rw [graphPiece_fst, graphPiece_fst, List.map_cons, List.sum_cons]

/-- The potential of a list of factors with renamed variables is the renamed potential. -/
theorem graphPiece_map_fst (g : ι → ι') (l : List (GraphCode ι)) :
    (graphPiece n (l.map (GraphCode.map g))).1 = MvPolynomial.rename g (graphPiece n l).1 := by
  rw [graphPiece_fst, graphPiece_fst, List.map_map, map_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => GraphCode.potential_map g p

open ZeroObject in
open Classical in
/-- A complex of graded factorizations with its potential, over all variables `ι`, seen over the
polynomial ring in the variables `κ` of the boundary `f : κ → ι`, where it is a complex of graded
factorizations of `w`.  It is the zero complex unless `f` is injective and the potential is
`w`. -/
noncomputable def complex.Piece.restrict (P : complex.Piece ι n) (f : κ → ι)
    (w : MvPolynomial κ ℚ) : CochainComplex (GradedFactorization κ n w) ℤ :=
  if h : Function.Injective f ∧ P.1 = MvPolynomial.rename f w then
    ((ofEqFunctor h.2 ⋙ restrictFunctor f h.1 n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      P.2
  else 0

/-- If `f` is injective and the potential of `P` is `w` with its variables renamed along `f`, then
`P.restrict f w` is the complex of `P` with the restriction functor along `f` applied in each
degree. -/
theorem complex.Piece.restrict_of (P : complex.Piece ι n) (f : κ → ι) (w : MvPolynomial κ ℚ)
    (hf : Function.Injective f) (hw : P.1 = MvPolynomial.rename f w) :
    P.restrict f w =
      ((ofEqFunctor hw ⋙ restrictFunctor f hf n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        P.2 :=
  dif_pos ⟨hf, hw⟩

/-- Equivalent complexes with their potentials are equivalent over any boundary. -/
theorem complex.Piece.Equiv.restrict {P P' : complex.Piece ι n} (h : P.Equiv P') (f : κ → ι)
    (w : MvPolynomial κ ℚ) : ComplexEquiv (P.restrict f w) (P'.restrict f w) := by
  obtain ⟨hw, he⟩ := h
  by_cases hc : Function.Injective f ∧ P.1 = MvPolynomial.rename f w
  · have hc' : P'.1 = MvPolynomial.rename f w := hw ▸ hc.2
    rw [P.restrict_of f w hc.1 hc.2, P'.restrict_of f w hc.1 hc']
    exact complexEquiv_restrict_ofEq hw he f hc.1 w hc.2 hc'
  · have hc' : ¬(Function.Injective f ∧ P'.1 = MvPolynomial.rename f w) :=
      fun h' => hc ⟨h'.1, hw.trans h'.2⟩
    unfold complex.Piece.restrict
    rw [dif_neg hc, dif_neg hc']

/-- Renaming the variables of a complex with its potential by a bijection does not change it over
the boundary, up to equivalence. -/
theorem complex.Piece.complexEquiv_restrict_rename_equiv (e : ι ≃ ι') (P : complex.Piece ι n)
    (f : κ → ι) (w : MvPolynomial κ ℚ) :
    ComplexEquiv (P.restrict f w) ((P.rename e).restrict (e ∘ f) w) := by
  by_cases hc : Function.Injective f ∧ P.1 = MvPolynomial.rename f w
  · obtain ⟨hf, hw⟩ := hc
    have hw₂ : MvPolynomial.rename e P.1 = MvPolynomial.rename (e ∘ f) w := by
      rw [hw, MvPolynomial.rename_rename]
    rw [P.restrict_of f w hf hw, (P.rename e).restrict_of (e ∘ f) w (e.injective.comp hf) hw₂]
    exact (complexEquiv_restrict_rename_equiv_of e f hf w
      (nonempty_iso_renameFunctor_restrictFunctor_equiv e f hf w) _ hw hw₂).symm
  · have hc' : ¬(Function.Injective (e ∘ f) ∧
        (P.rename e).1 = MvPolynomial.rename (e ∘ f) w) := by
      rintro ⟨hf', hw'⟩
      refine hc ⟨hf'.of_comp, MvPolynomial.rename_injective e e.injective ?_⟩
      rw [MvPolynomial.rename_rename]
      exact hw'
    unfold complex.Piece.restrict
    rw [dif_neg hc, dif_neg hc']

/-- **Exclusion of a variable** from a complex with its potential, over a boundary.  Let `xᵢ` be
the only variable outside the image of `e`, with a retraction `σ` of `e`, and let `K` be the
Koszul factorization `{a, xᵢ - x_{σ i}}`.  Then the tensor product of a complex `P` with `K`,
seen over a boundary in the image of `e`, is equivalent to `P` with its variables renamed along
`σ`. -/
theorem complex.Piece.complexEquiv_restrict_tensor_koszul (e : ι' → ι)
    (he : Function.Injective e) {i : ι} (hi : ∀ x, x ∉ Set.range e ↔ x = i) (σ : ι → ι')
    (hσe : ∀ x, σ (e x) = x) (f' : κ → ι') (hf' : Function.Injective f') (w : MvPolynomial κ ℚ)
    (P K : complex.Piece ι n) {a : MvPolynomial ι ℚ} {k : ℤ} (ha : HasDegree a k)
    (hb : HasDegree
      (MvPolynomial.X i - MvPolynomial.rename e (MvPolynomial.X (σ i)) : MvPolynomial ι ℚ)
      (2 * (n + 1) - k))
    (hK : K.Equiv (complex.Piece.ofFactorization
      (koszul n a (MvPolynomial.X i - MvPolynomial.rename e (MvPolynomial.X (σ i))) k ha hb)))
    (hw : (P.tensor K).1 = MvPolynomial.rename (e ∘ f') w) :
    ComplexEquiv ((P.tensor K).restrict (e ∘ f') w) ((P.rename σ).restrict f' w) := by
  obtain ⟨h1w, h1e⟩ := complex.Piece.Equiv.tensor (complex.Piece.Equiv.refl P) hK
  have hw₂ : P.1 + a * (MvPolynomial.X i - MvPolynomial.rename e (MvPolynomial.X (σ i))) =
      MvPolynomial.rename (e ∘ f') w := h1w.symm.trans hw
  have hw₄ : MvPolynomial.rename σ P.1 = MvPolynomial.rename f' w := by
    rw [← substOutside_X_eq_rename he hi σ hσe]
    exact substOutside_eq_of_add_mul_eq he hi
      (hw₂.trans (MvPolynomial.rename_rename f' e w).symm)
  rw [(P.tensor K).restrict_of _ w (he.comp hf') hw, (P.rename σ).restrict_of _ w hf' hw₄]
  refine (complexEquiv_restrict_ofEq h1w h1e (e ∘ f') (he.comp hf') w hw hw₂).trans ?_
  exact KhovanovRozansky.complexEquiv_restrict_tensor_koszul e he hi f' hf' w (HasDegree.X _) ha
    hb P.2 hw₂ (MvPolynomial.rename σ) (hasDegree_rename_X σ)
    (substOutside_X_eq_rename he hi σ hσe).symm hw₄

/-- The complex of a list of factors: their tensor product, seen over the polynomial ring in the
variables of the boundary `f : κ → ι`.  It is the zero complex unless `f` is injective and the
potentials of the factors add up to `w`. -/
noncomputable def graphComplex (n : ℕ) (l : List (GraphCode ι)) (f : κ → ι)
    (w : MvPolynomial κ ℚ) : CochainComplex (GradedFactorization κ n w) ℤ :=
  (graphPiece n l).restrict f w

/-- The complex of a list of factors does not depend on the order of the factors. -/
theorem complexEquiv_graphComplex_of_perm {l l' : List (GraphCode ι)} (h : l.Perm l')
    (f : κ → ι) (w : MvPolynomial κ ℚ) :
    ComplexEquiv (graphComplex n l f w) (graphComplex n l' f w) :=
  (complex.Piece.tensorList_perm (h.map (GraphCode.piece n))).equiv.restrict f w

/-- The tensor product of a list of factors at renamed variables is the renamed tensor
product. -/
theorem equiv_graphPiece_map (f : ι → κ) (l : List (GraphCode ι)) :
    (graphPiece n (l.map (GraphCode.map f))).Equiv ((graphPiece n l).rename f) := by
  refine (complex.Piece.Equiv.tensorList ?_).trans
    (complex.Piece.baseChange_tensorList _ _ (l.map (GraphCode.piece n))).symm
  rw [List.map_map, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same]
  exact fun p _ => GraphCode.equiv_piece_map f p

/-- Renaming the variables of a list of factors by a bijection does not change its complex over
the boundary, up to equivalence. -/
theorem complexEquiv_graphComplex_map_equiv (e : ι ≃ ι') (l : List (GraphCode ι)) (f : κ → ι)
    (w : MvPolynomial κ ℚ) :
    ComplexEquiv (graphComplex n l f w) (graphComplex n (l.map (GraphCode.map e)) (e ∘ f) w) :=
  ((graphPiece n l).complexEquiv_restrict_rename_equiv e f w).trans
    ((equiv_graphPiece_map e l).restrict (e ∘ f) w).symm

/-- **Contraction of an arc** in a list of factors with wide edges.  Let `i` be the only variable
outside the image of `e : ι' → ι`, not on the boundary, and let the list have an arc from `j ≠ i`
to `i`.  Then its complex is equivalent to the complex of the list without the arc, at the
variables renamed along a retraction `σ` of `e` with `σ i = σ j`. -/
theorem complexEquiv_graphComplex_contract (e : ι' → ι) (he : Function.Injective e) {i j : ι}
    (hi : ∀ x, x ∉ Set.range e ↔ x = i) (hij : j ≠ i) (σ : ι → ι') (hσe : ∀ x, σ (e x) = x)
    (hσ : σ i = σ j) (f' : κ → ι') (hf' : Function.Injective f') (w : MvPolynomial κ ℚ)
    (l : List (GraphCode ι))
    (hw : (graphPiece n (GraphCode.code (PieceCode.arc j i) :: l)).1 =
      MvPolynomial.rename (e ∘ f') w) :
    ComplexEquiv (graphComplex n (GraphCode.code (PieceCode.arc j i) :: l) (e ∘ f') w)
      (graphComplex n (l.map (GraphCode.map σ)) f' w) := by
  have hb := X_sub_rename_X_eq hi hij σ hσe hσ
  have hbd := hasDegree_X_sub_rename_X (n := n) hi hij σ hσe hσ
  -- the arc as the last factor of the tensor product
  have h1 : (graphPiece n (GraphCode.code (PieceCode.arc j i) :: l)).Equiv
      ((graphPiece n l).tensor ((PieceCode.arc j i).piece n)) :=
    ((complex.Piece.tensorList_append' [(PieceCode.arc j i).piece n]
      (l.map (GraphCode.piece n))).trans (complex.Piece.tensor_comm _ _)).equiv
  exact (h1.restrict (e ∘ f') w).trans
    ((complex.Piece.complexEquiv_restrict_tensor_koszul e he hi σ hσe f' hf' w (graphPiece n l)
      ((PieceCode.arc j i).piece n) _ hbd (PieceCode.equiv_piece_arc i j hb hbd)
      (h1.1.symm.trans hw)).trans ((equiv_graphPiece_map σ l).restrict f' w).symm)

/-- Contraction of a forest of arcs, by induction on the number `k` of variables that
disappear. -/
theorem complexEquiv_graphComplex_multiContract_aux (k : ℕ) :
    ∀ {ι : Type} (e : ι' → ι) (_ : Function.Injective e) (σ : ι → ι') (_ : ∀ x, σ (e x) = x)
      (xs : List ι) (_ : xs.length = k) (_ : xs.Nodup) (_ : ∀ x, x ∈ xs ↔ x ∉ Set.range e)
      (p : ι → ι) (h : ι → ℕ) (_ : ∀ x ∈ xs, σ (p x) = σ x)
      (_ : ∀ x ∈ xs, h (p x) < h x) (f' : κ → ι') (_ : Function.Injective f')
      (w : MvPolynomial κ ℚ) (l : List (GraphCode ι))
      (_ : (graphPiece n (xs.map (fun x => GraphCode.code (PieceCode.arc (p x) x)) ++ l)).1 =
        MvPolynomial.rename (e ∘ f') w),
      ComplexEquiv
        (graphComplex n (xs.map (fun x => GraphCode.code (PieceCode.arc (p x) x)) ++ l)
          (e ∘ f') w)
        (graphComplex n (l.map (GraphCode.map σ)) f' w) := by
  classical
  induction k with
  | zero =>
    intro ι e he σ hσe xs hk hxs hmem p h hp hh f' hf' w l hw
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp hk
    have hsurj : ∀ x, e (σ x) = x := fun x => by
      have hx : x ∈ Set.range e := by
        by_contra hx
        exact List.not_mem_nil ((hmem x).2 hx)
      obtain ⟨y, rfl⟩ := hx
      rw [hσe]
    have key := complexEquiv_graphComplex_map_equiv (n := n) (⟨σ, e, hsurj, hσe⟩ : ι ≃ ι') l
      (e ∘ f') w
    have hf : (⟨σ, e, hsurj, hσe⟩ : ι ≃ ι') ∘ (e ∘ f') = f' := funext fun y => hσe (f' y)
    rw [hf] at key
    exact key
  | succ k ih =>
    intro ι e he σ hσe xs hk hxs hmem p h hp hh f' hf' w l hw
    -- a variable of largest height: it is the parent of no other variable
    have hne : xs.toFinset.Nonempty := by
      rw [List.toFinset_nonempty_iff]
      rintro rfl
      simp at hk
    obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image xs.toFinset h hne
    rw [List.mem_toFinset] at hx
    have hmax' : ∀ y ∈ xs, h y ≤ h x := fun y hy => hmax y (List.mem_toFinset.mpr hy)
    have hpx : p x ≠ x := fun hpx => absurd (hh x hx) (by rw [hpx]; exact lt_irrefl _)
    have hxe : x ∉ Set.range e := (hmem x).1 hx
    have hperm : xs.Perm (x :: xs.erase x) := List.perm_cons_erase hx
    have hmem' : ∀ y, y ∈ xs.erase x ↔ y ≠ x ∧ y ∈ xs := fun y => hxs.mem_erase_iff
    have hpy : ∀ y ∈ xs.erase x, p y ≠ x := fun y hy hpy => by
      have h1 := hh y ((hmem' y).1 hy).2
      have h2 := hmax' y ((hmem' y).1 hy).2
      rw [hpy] at h1
      exact absurd h1 (not_lt.mpr h2)
    -- the variables other than `x`
    let e₁ : {y : ι // y ≠ x} → ι := Subtype.val
    let σ₁ : ι → {y : ι // y ≠ x} := fun y => if hy : y = x then ⟨p x, hpx⟩ else ⟨y, hy⟩
    let e' : ι' → {y : ι // y ≠ x} := fun y => ⟨e y, fun hy => hxe ⟨y, hy⟩⟩
    have hσ₁ : ∀ y : {y : ι // y ≠ x}, σ₁ y.1 = y := fun y => dif_neg y.2
    have hσ₁x : σ₁ x = σ₁ (p x) := by
      rw [show σ₁ x = ⟨p x, hpx⟩ from dif_pos rfl, show σ₁ (p x) = ⟨p x, hpx⟩ from dif_neg hpx]
    -- first step: the arc at `x` is brought to the front and contracted
    have hperm' : (xs.map (fun x => GraphCode.code (PieceCode.arc (p x) x)) ++ l).Perm
        (GraphCode.code (PieceCode.arc (p x) x) ::
          ((xs.erase x).map (fun x => GraphCode.code (PieceCode.arc (p x) x)) ++ l)) :=
      (hperm.map fun x => GraphCode.code (PieceCode.arc (p x) x)).append_right l
    have hw₁ : (graphPiece n (GraphCode.code (PieceCode.arc (p x) x) ::
        ((xs.erase x).map (fun x => GraphCode.code (PieceCode.arc (p x) x)) ++ l))).1 =
        MvPolynomial.rename (e₁ ∘ (e' ∘ f')) w :=
      (graphPiece_fst_of_perm hperm'.symm).trans hw
    have step₁ := complexEquiv_graphComplex_of_perm (n := n) hperm' (e ∘ f') w
    have step₂ := complexEquiv_graphComplex_contract (n := n) e₁ Subtype.val_injective
      (i := x) (j := p x)
      (fun y => ⟨fun hy => by
        by_contra hyx
        exact hy ⟨⟨y, hyx⟩, rfl⟩, fun hy => by
        rintro ⟨z, rfl⟩
        exact z.2 hy⟩)
      hpx σ₁ hσ₁ hσ₁x
      (e' ∘ f') (fun a b hab => hf' (he (congrArg Subtype.val hab))) w
      ((xs.erase x).map (fun x => GraphCode.code (PieceCode.arc (p x) x)) ++ l) hw₁
    -- the remaining arcs form a forest on the variables other than `x`
    let xs₁ : List {y : ι // y ≠ x} :=
      (xs.erase x).attach.map fun y => ⟨y.1, ((hmem' y.1).1 y.2).1⟩
    have hxs₁ : xs₁.map Subtype.val = xs.erase x := by
      rw [List.map_map]
      exact List.attach_map_subtype_val _
    have hmem₁ : ∀ y : {y : ι // y ≠ x}, y ∈ xs₁ ↔ y.1 ∈ xs.erase x := fun y => by
      constructor
      · intro hy
        rw [← hxs₁]
        exact List.mem_map_of_mem hy
      · intro hy
        exact List.mem_map.mpr ⟨⟨y.1, hy⟩, List.mem_attach _ _, Subtype.ext rfl⟩
    have harcs : ((xs.erase x).map fun x => GraphCode.code (PieceCode.arc (p x) x)).map
        (GraphCode.map σ₁) =
        xs₁.map fun y => GraphCode.code (PieceCode.arc (σ₁ (p y.1)) y) := by
      rw [← hxs₁, List.map_map, List.map_map]
      refine List.map_congr_left fun y _ => ?_
      show GraphCode.map σ₁ (GraphCode.code (PieceCode.arc (p y.1) y.1)) = _
      simp [GraphCode.map, PieceCode.map, hσ₁]
    have hrest : ((xs.erase x).map (fun x => GraphCode.code (PieceCode.arc (p x) x)) ++ l).map
        (GraphCode.map σ₁) =
        xs₁.map (fun y => GraphCode.code (PieceCode.arc (σ₁ (p y.1)) y)) ++
          l.map (GraphCode.map σ₁) := by
      rw [List.map_append, harcs]
    have hw₂ : (graphPiece n (xs₁.map (fun y => GraphCode.code (PieceCode.arc (σ₁ (p y.1)) y)) ++
        l.map (GraphCode.map σ₁))).1 = MvPolynomial.rename (e' ∘ f') w := by
      rw [← hrest, graphPiece_map_fst]
      have h1 := congrArg (MvPolynomial.rename σ₁) hw₁
      rw [graphPiece_cons_fst, map_add, MvPolynomial.rename_rename] at h1
      have h2 : MvPolynomial.rename σ₁
          ((GraphCode.code (PieceCode.arc (p x) x)).potential n) = 0 := by
        simp [GraphCode.potential, PieceCode.potential, hσ₁x]
      rw [h2, zero_add] at h1
      rw [h1]
      congr 2
      funext a
      exact hσ₁ _
    have step₃ := ih (ι := {y : ι // y ≠ x}) e'
      (fun a b hab => he (congrArg Subtype.val hab)) (fun y => σ y.1) hσe xs₁
      (by
        have h1 := congrArg List.length hxs₁
        rw [List.length_map, List.length_erase_of_mem hx, hk] at h1
        simpa using h1)
      (by
        have h1 : (xs₁.map Subtype.val).Nodup := by
          rw [hxs₁]
          exact hxs.erase x
        exact List.Nodup.of_map _ h1)
      (fun y => by
        rw [hmem₁, hmem', hmem y.1]
        constructor
        · rintro ⟨-, hy⟩ ⟨z, hz⟩
          exact hy ⟨z, congrArg Subtype.val hz⟩
        · intro hy
          exact ⟨y.2, fun ⟨z, hz⟩ => hy ⟨z, Subtype.ext hz⟩⟩)
      (fun y => σ₁ (p y.1)) (fun y => h y.1)
      (fun y hy => by
        have hy' := (hmem₁ y).1 hy
        show σ (σ₁ (p y.1)).1 = σ y.1
        rw [show σ₁ (p y.1) = ⟨p y.1, hpy y.1 hy'⟩ from dif_neg (hpy y.1 hy')]
        exact hp y.1 ((hmem' y.1).1 hy').2)
      (fun y hy => by
        have hy' := (hmem₁ y).1 hy
        show h (σ₁ (p y.1)).1 < h y.1
        rw [show σ₁ (p y.1) = ⟨p y.1, hpy y.1 hy'⟩ from dif_neg (hpy y.1 hy')]
        exact hh y.1 ((hmem' y.1).1 hy').2)
      f' hf' w (l.map (GraphCode.map σ₁)) hw₂
    have hfinal : (l.map (GraphCode.map σ₁)).map (GraphCode.map fun y => σ y.1) =
        l.map (GraphCode.map σ) := by
      rw [List.map_map]
      refine List.map_congr_left fun q _ => ?_
      show (q.map σ₁).map (fun y => σ y.1) = q.map σ
      rw [GraphCode.map_map]
      congr 1
      funext y
      show σ (σ₁ y).1 = σ y
      by_cases hy : y = x
      · rw [show σ₁ y = ⟨p x, hpx⟩ from dif_pos hy, hy]
        exact hp x hx
      · rw [show σ₁ y = ⟨y, hy⟩ from dif_neg hy]
    rw [hrest] at step₂
    rw [hfinal] at step₃
    exact step₁.trans (step₂.trans step₃)

/-- **Contraction of a forest of arcs** in a list of factors with wide edges.  Let
`e : ι' → ι` be injective with retraction `σ`, and let `xs` list the variables outside the image
of `e`.  Let every `x` in `xs` have a parent `p x` with `σ (p x) = σ x` and smaller height.  A
list made, up to the order, of the arcs from `p x` to `x` for every `x` in `xs` and of further
factors `l`, over a boundary in the image of `e`, has the complex of the list `l` in which `σ` is
applied to the variables. -/
theorem complexEquiv_graphComplex_multiContract (e : ι' → ι) (he : Function.Injective e)
    (σ : ι → ι') (hσe : ∀ x, σ (e x) = x) (xs : List ι) (hxs : xs.Nodup)
    (hmem : ∀ x, x ∈ xs ↔ x ∉ Set.range e) (p : ι → ι) (h : ι → ℕ)
    (hp : ∀ x ∈ xs, σ (p x) = σ x) (hh : ∀ x ∈ xs, h (p x) < h x) (f' : κ → ι')
    (hf' : Function.Injective f') (w : MvPolynomial κ ℚ) (l L : List (GraphCode ι))
    (hL : L.Perm (xs.map (fun x => GraphCode.code (PieceCode.arc (p x) x)) ++ l))
    (hw : (graphPiece n L).1 = MvPolynomial.rename (e ∘ f') w) :
    ComplexEquiv (graphComplex n L (e ∘ f') w) (graphComplex n (l.map (GraphCode.map σ)) f' w) :=
  (complexEquiv_graphComplex_of_perm hL (e ∘ f') w).trans
    (complexEquiv_graphComplex_multiContract_aux xs.length e he σ hσe xs rfl hxs hmem p h hp hh
      f' hf' w l ((graphPiece_fst_of_perm hL.symm).trans hw))

end KhovanovRozansky
