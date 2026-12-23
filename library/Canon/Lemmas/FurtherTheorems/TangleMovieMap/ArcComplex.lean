/-
The complexes of a diagram that is a single arc and of the empty diagram.
-/
import Canon.KhovanovRozansky.Complex
import Canon.Lemmas.MatrixFactorization.RestrictId
import Canon.Lemmas.FurtherTheorems.TangleMovieMap.ArcHomomorphisms

/-!
# The complex of a diagram with at most one arc

If a marked diagram is one arc between two end points, without further marks, then its complex is
the factorization of the arc over the polynomial ring in the end points, in cohomological degree
`0`.  The complex of the empty diagram is not zero.

## Main results

* `FurtherTheorems.TangleMovie.Arc.nonempty_complex_iso`: the isomorphism.
* `FurtherTheorems.TangleMovie.Arc.zsmul_id_complex_ne_zero`: the complex of the empty diagram is not
  zero.
* `FurtherTheorems.TangleMovie.Arc.strandFactorization`: the factorization of a strand.
* `FurtherTheorems.TangleMovie.Arc.mapToComplexesIso`: a functor applied term by term to a complex with
  one term.
-/

open CategoryTheory MatrixFactorization KhovanovRozansky MvPolynomial

namespace FurtherTheorems.TangleMovie.Arc

variable {ι κ : Type} {n : ℕ}

/-- If a multiple of the identity is zero on an object, then also on an isomorphic object. -/
theorem zsmul_id_eq_zero_of_iso {C : Type*} [Category* C] [Preadditive C] {A B : C} (e : A ≅ B)
    {k : ℤ} (h : k • 𝟙 A = 0) : k • 𝟙 B = 0 := by
  have h' : e.inv ≫ (k • 𝟙 A) ≫ e.hom = 0 := by rw [h, Limits.zero_comp, Limits.comp_zero]
  rwa [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, e.inv_hom_id] at h'

/-- The renaming of the variables in both coordinates. -/
noncomputable def renamePair (f : κ → ι) :
    (Fin 2 → MvPolynomial κ ℚ) →ₗ[MvPolynomial κ ℚ]
      RestrictVariables f (Fin 2 → MvPolynomial ι ℚ) where
  toFun x g := rename f (x g)
  map_add' x y := funext fun g => map_add (rename f) (x g) (y g)
  map_smul' p x := funext fun g => map_mul (rename f) p (x g)

/-- The factorization of an arc in all its variables is the one over the same variables with other
names. -/
noncomputable def restrictArcIso {f : κ → ι} (hf : Function.Bijective f) (i j : κ)
    {w : MvPolynomial κ ℚ} (h : X (f i) ^ (n + 1) - X (f j) ^ (n + 1) = rename f w)
    (h' : X i ^ (n + 1) - X j ^ (n + 1) = w) :
    (arcFactorizationB n i j).ofEq h' ≅
      ((arcFactorizationB n (f i) (f j)).ofEq h).restrict f hf.injective :=
  have : IsEmpty {i // i ∉ Set.range f} := ⟨fun x => x.2 (hf.surjective x.1)⟩
  have h0 : (default : {i // i ∉ Set.range f} →₀ ℕ) = 0 := Subsingleton.elim _ _
  GradedFactorization.isoOfBasisEquiv (M := (arcFactorizationB n i j).ofEq h')
    (N := ((arcFactorizationB n (f i) (f j)).ofEq h).restrict f hf.injective) (renamePair f)
    (Equiv.prodUnique (Fin 2) _).symm
    (fun (g : Fin 2) => by
      refine Eq.trans ?_ (restrictBasis_apply hf.injective
        (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)) g default).symm
      rw [splitVariables_symm_monomial_one, h0, Finsupp.mapDomain_zero]
      refine Eq.trans (funext fun k => ?_)
        (one_smul (MvPolynomial ι ℚ) (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) g)).symm
      show rename f (Pi.basisFun (MvPolynomial κ ℚ) (Fin 2) g k) = _
      rw [Pi.basisFun_apply, Pi.basisFun_apply, Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp)
    (fun _ => rfl)
    (fun g => by
      show _ + 2 * ((Finsupp.degree (default : {i // i ∉ Set.range f} →₀ ℕ) : ℕ) : ℤ) = _
      rw [h0, map_zero]
      exact add_zero _)
    (fun (x : Fin 2 → MvPolynomial κ ℚ) => by
      have e := map_arcPoly (rename f : MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom n (X i)
        (X j)
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X] at e
      refine funext fun k => ?_
      show rename f (Matrix.toLin' !![0, X i - X j; arcPoly n (X i) (X j), 0] x k) =
        Matrix.toLin' !![0, X (f i) - X (f j); arcPoly n (X (f i)) (X (f j)), 0]
          (fun g => rename f (x g)) k
      fin_cases k <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, e])

/-- The complex of a diagram, from the tensor product `P` of its factors. -/
theorem exists_complex_iso {a b : ℕ} {D : TangleB.PD a b} (o : D.Orientation) (m : Marking D)
    {ε : Fin a ⊕ Fin b → Bool} (hε : ∀ p, o.out (Sum.inr p) = ε p) {P : complex.Piece (m.Mark o) n}
    (hP : complex.Piece.tensorList (complex.pieces n D o m) = P) :
    ∃ h : P.1 = rename (m.boundaryMark o) (boundaryPotential n ε),
      Nonempty (complex n D o m ε hε ≅ ((ofEqFunctor h ⋙ restrictFunctor _
        (m.boundaryMark_injective o) n _ ⋙ toHmfAll _ n _).mapHomologicalComplex _).obj P.2) := by
  subst hP
  exact ⟨complex.tensorList_pieces_fst n D o m ε hε, ⟨Iso.refl _⟩⟩

/-- The complex of a diagram that is a single arc without further marks: the factorization of the
arc, in cohomological degree `0`. -/
theorem nonempty_complex_iso {a b : ℕ} {D : TangleB.PD a b} (o : D.Orientation) (m : Marking D)
    {ε : Fin a ⊕ Fin b → Bool} (hε : ∀ p, o.out (Sum.inr p) = ε p) (hc : D.numCrossings = 0)
    (hl : D.loops = 0) (hm : ∀ d, m.marks d = 0) {p q : Fin a ⊕ Fin b}
    (ha : m.arcs o = [(m.boundaryMark o p, m.boundaryMark o q)])
    (hw : X q ^ (n + 1) - X p ^ (n + 1) = boundaryPotential n ε) :
    Nonempty (complex n D o m ε hε ≅ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      ((toHmfAll _ n _).obj ((arcFactorizationB n q p).ofEq hw))) := by
  have hb : Function.Bijective (m.boundaryMark o) := by
    refine ⟨m.boundaryMark_injective o, ?_⟩
    rintro (p | ⟨e, r⟩ | ⟨l, -⟩)
    exacts [⟨p, rfl⟩, (Fin.cast (hm e.1) r).elim0, (Fin.cast hl l).elim0]
  have hP : complex.pieces n D o m = [complex.Piece.ofFactorization
      (arcFactorizationB n (m.boundaryMark o q) (m.boundaryMark o p))] := by
    have h₁ : List.ofFn (complex.crossingPiece n D o m) = [] := List.ofFn_eq_nil_iff.2 hc
    have h₂ : m.marklessLoops = [] :=
      List.eq_nil_iff_forall_not_mem.2 fun l => (Fin.cast hl l).elim0
    rw [complex.pieces, h₁, h₂, ha]
    rfl
  obtain ⟨h, ⟨e⟩⟩ := exists_complex_iso o m hε (congrArg complex.Piece.tensorList hP)
  exact ⟨e ≪≫ (HomologicalComplex.singleMapHomologicalComplex _ _ 0).app _ ≪≫
    (HomologicalComplex.single _ _ 0).mapIso
      ((toHmfAll _ n _).mapIso (restrictArcIso hb q p h hw).symm)⟩

/-- No multiple of the identity is zero on the complex of a diagram without crossings, arcs and
circles. -/
theorem zsmul_id_complex_ne_zero {a b : ℕ} {D : TangleB.PD a b} (o : D.Orientation) (m : Marking D)
    {ε : Fin a ⊕ Fin b → Bool} (hε : ∀ p, o.out (Sum.inr p) = ε p)
    (hP : complex.pieces n D o m = []) {k : ℤ} (hk : k ≠ 0) :
    k • 𝟙 ((HomotopyCategory.quotient _ _).obj (complex n D o m ε hε)) ≠ 0 := by
  obtain ⟨h, ⟨e⟩⟩ := exists_complex_iso o m hε (congrArg complex.Piece.tensorList hP)
  let M := (restrictFunctor _ (m.boundaryMark_injective o) n _).obj ((ofEqFunctor h).obj
    (GradedFactorization.zeroDifferential _ n Unit (fun _ => 0) fun _ => 0))
  let i := (HomotopyCategory.quotient _ _).mapIso (e ≪≫
    (HomologicalComplex.singleMapHomologicalComplex (ofEqFunctor h ⋙ restrictFunctor _
      (m.boundaryMark_injective o) n _ ⋙ toHmfAll _ n _) _ 0).app _)
  intro h₀
  have h₁ : (toComplexes _ n _).map (k • 𝟙 M) = 0 := by
    rw [Functor.map_zsmul, CategoryTheory.Functor.map_id]
    exact zsmul_id_eq_zero_of_iso i h₀
  obtain ⟨t, -, ht⟩ := (toComplexes_map_eq_zero_iff (k • 𝟙 M)).1 h₁
  let g : M.Gen := ((), 0)
  have h₂ : k • M.basis g - 0 = t (0 : M.carrier) + 0 := LinearMap.congr_fun ht (M.basis g)
  rw [map_zero, add_zero, sub_zero] at h₂
  have h₃ := DFunLike.congr_fun (congrArg M.basis.repr h₂) g
  rw [map_zsmul, M.basis.repr_self, map_zero, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.zero_apply, zsmul_one, Int.cast_eq_zero] at h₃
  exact hk h₃

/-- The factorization of a strand from the bottom to the top of a box, over the polynomial ring in
its two end points. -/
noncomputable def strandFactorization (n : ℕ) :
    GradedFactorization (Fin 1 ⊕ Fin 1) n (boundaryPotential n Sum.isLeft) :=
  (arcFactorizationB n (Sum.inr 0) (Sum.inl 0)).ofEq
    (by simp [boundaryPotential, sub_eq_neg_add])

/-- The multiplication by the `k`-th power of the variable at the top end point of a strand is
homotopic to zero exactly for `k ≥ n`. -/
theorem exists_smul_strand {k : ℕ} {q : ℤ} (hq : q = -2 * k) :
    ∃ u : strandFactorization n ⟶ (strandFactorization n).gradingShift q,
      (∀ m, u.1 m = (X (Sum.inr 0) : MvPolynomial (Fin 1 ⊕ Fin 1) ℚ) ^ k • m) ∧
        (GradedFactorization.Homotopic u 0 ↔ n ≤ k) := by
  have hr : HasDegree (X (Sum.inr 0) ^ k : MvPolynomial (Fin 1 ⊕ Fin 1) ℚ) (-q) :=
    ((HasDegree.X _).pow k).congr (by rw [hq]; ring)
  refine ⟨smulHom _ hr, fun m => ?_, (homotopic_zero_iff _ hr rfl).trans X_pow_mem_span_iff⟩
  show Matrix.toLin' _ m = _
  rw [map_smul, Matrix.toLin'_one]
  rfl

/-- An additive functor applied term by term to a complex with one term. -/
noncomputable def mapToComplexesIso {w : MvPolynomial ι ℚ} (G : hmfAll ι n w ⥤ hmfAll ι n w)
    [G.Additive] (M : GradedFactorization ι n w) :
    (G.mapHomotopyCategory (ComplexShape.up ℤ)).obj ((toComplexes ι n w).obj M) ≅
      (HomotopyCategory.quotient _ _).obj
        ((HomologicalComplex.single _ _ 0).obj (G.obj ((toHmfAll ι n w).obj M))) :=
  (HomotopyCategory.quotient _ _).mapIso
    ((HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) 0).app _)

section Transport

variable {C : Type*} [Category* C] [Preadditive C] {X Y X' Y' : C} (e : X ≅ X') (e' : Y ≅ Y')

include e e'

/-- Between isomorphic objects there is a morphism other than zero or none. -/
theorem exists_ne_zero_congr : (∃ φ : X ⟶ Y, φ ≠ 0) ↔ ∃ φ : X' ⟶ Y', φ ≠ 0 := by
  refine (e.homCongr e').exists_congr fun φ => not_congr ?_
  rw [Iso.homCongr_apply, Preadditive.IsIso.comp_left_eq_zero,
    Preadditive.IsIso.comp_right_eq_zero]

/-- If any two morphisms between two objects are proportional, so are those between isomorphic
objects. -/
theorem exists_zsmul_eq_zsmul_of_iso
    (h : ∀ φ ψ : X' ⟶ Y', ∃ s t : ℤ, (s ≠ 0 ∨ t ≠ 0) ∧ s • φ = t • ψ) (φ ψ : X ⟶ Y) :
    ∃ s t : ℤ, (s ≠ 0 ∨ t ≠ 0) ∧ s • φ = t • ψ := by
  obtain ⟨s, t, hst, h⟩ := h (e.homCongr e' φ) (e.homCongr e' ψ)
  refine ⟨s, t, hst, (e.homCongr e').injective ?_⟩
  rw [Iso.homCongr_apply, Iso.homCongr_apply] at h ⊢
  simpa only [Preadditive.zsmul_comp, Preadditive.comp_zsmul] using h

end Transport

end FurtherTheorems.TangleMovie.Arc
