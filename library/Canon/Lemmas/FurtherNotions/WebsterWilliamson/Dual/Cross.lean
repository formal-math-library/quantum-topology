import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.AffineCovers
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.UnionWeights

/-!
# The weights of the constant sheaf on the union of two lines

The curve `x y = 0` in the plane is not smooth at the origin. The constant sheaf of rank one and
weight `w` on it has weights at least `w - 1`, but not at least `w`.

## Main definitions and results

* `FurtherNotions.WebsterWilliamson.axesIdeal k`: the equation of the curve.
* `FurtherNotions.WebsterWilliamson.hasChartWeights_axes_iff`: the weights of the constant sheaf.
-/

open CategoryTheory DerivedCategory MvPolynomial RefinedNotions Opposite WebsterWilliamson
  WebsterWilliamson.QuotientStack StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- The common zeros of the functions in two sets. -/
theorem locus_union {k F : Type} [Field k] [Field F] [Algebra k F] {S : QuotientStack k}
    (Z Z' : Set (SemiInvariant S)) (p : Chart S F) :
    p.locus (Z ∪ Z') = p.locus Z ∩ p.locus Z' :=
  Set.ext fun _ ↦ forall₂_or_left

/-- The coordinates of affine space are smooth coordinates. -/
theorem isSmoothCoordinate_X {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F]
    [Algebra.IsAlgebraic k F] {n r : ℕ} {e : Fin r → Fin n} (he : Function.Injective e)
    (p : Chart (affineStack k (MvPolynomial (Fin n) k)) F) (i : Fin r) :
    let c (i : Fin r) : SemiInvariant (affineStack k (MvPolynomial (Fin n) k)) :=
      affineFunction (X (e i))
    IsSmoothCoordinate F
      (Ideal.Quotient.mk (p.locusIdeal (c '' Set.Iio i)) ((c i).value p.point)) := by
  intro c
  let f : MvPolynomial (Fin n) k →ₐ[k] p.ring := p.point
  let : Algebra (MvPolynomial (Fin n) k) p.ring := f.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin n) k) p.ring :=
    .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have := formallySmooth_of_isSmooth (S := affineStack k (MvPolynomial (Fin n) k))
    (y := AlgHom.id k _) (fun A _ _ ↦ bijective_mapPoint_id A) (R := p.ring) p.isSmooth
  have h : (Matrix.of fun i j ↦ pderiv (R := k) (e j) (X (e i))) = 1 := by
    ext i j
    simp [pderiv_X, Matrix.one_apply, Pi.single_apply, he.eq_iff]
  exact p.isSmoothCoordinate_of_isUnit_det (s := c) (c := fun i ↦ X (e i)) (fun _ ↦ rfl)
    (D := fun j ↦ pderiv (e j)) (by rw [h, Matrix.det_one, map_one]; exact isUnit_one) i

variable (k : Type) [Field k]

/-- The equation of the union of the two axes in the plane. -/
def axesIdeal : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {X 0 * X 1}

/-- The coordinates on the union of the two axes in the plane. -/
def axesCoordinate (i : Fin 2) :
    SemiInvariant (affineStack k (MvPolynomial (Fin 2) k ⧸ axesIdeal k)) :=
  affineFunction (Ideal.Quotient.mk (axesIdeal k) (X i))

/-- The axes and the origin are smooth. -/
theorem hasSmoothZeros_axes {s : Set (Fin 2)} (hs : s.Nonempty) :
    HasSmoothZeros (axesCoordinate k '' s) := by
  classical
  refine hasSmoothZeros_of_lift fun A _ _ I _ (y : _ →ₐ[k] A ⧸ I) hy ↦ ?_
  choose b hb using fun i ↦ Ideal.Quotient.mk_surjective (y (Ideal.Quotient.mk (axesIdeal k) (X i)))
  let f : MvPolynomial (Fin 2) k →ₐ[k] A := aeval fun i ↦ if i ∈ s then 0 else b i
  have hf (i : Fin 2) : f (X i) = if i ∈ s then 0 else b i := aeval_X _ i
  have h (a) (ha : a ∈ axesIdeal k) : f a = 0 := by
    refine (Ideal.span_le (I := RingHom.ker f)).2 (Set.singleton_subset_iff.2 ?_) ha
    obtain ⟨i, hi⟩ := hs
    refine (map_mul f _ _).trans ?_
    fin_cases i <;> simp_all
  refine ⟨Ideal.Quotient.liftₐ _ f h, Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i ↦
    ?_), Set.forall_mem_image.2 fun i hi ↦ (hf i).trans (if_pos hi)⟩
  refine (congrArg (Ideal.Quotient.mk I) (hf i)).trans ?_
  split_ifs with hi
  · exact (map_zero _).trans (hy _ ⟨i, hi, rfl⟩).symm
  · exact hb i

variable {k}

/-- The product of the coordinates is zero on the curve. -/
theorem mk_mul_eq_zero : Ideal.Quotient.mk (axesIdeal k) (X 0 * X 1) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

/-- The curve is the union of the two axes. -/
theorem locus_axes {F : Type} [Field F] [Algebra k F]
    (p : Chart (affineStack k (MvPolynomial (Fin 2) k ⧸ axesIdeal k)) F) :
    p.locus ∅ = p.locus (axesCoordinate k '' {0}) ∪ p.locus (axesCoordinate k '' {1}) := by
  let f : MvPolynomial (Fin 2) k ⧸ axesIdeal k →ₐ[k] p.ring := p.point
  let x (i : Fin 2) : MvPolynomial (Fin 2) k ⧸ axesIdeal k := Ideal.Quotient.mk (axesIdeal k) (X i)
  refine (Set.eq_univ_of_forall fun P _ h ↦ absurd h (Set.notMem_empty _)).trans
    (Set.eq_univ_of_forall fun P ↦ ?_).symm
  have h : f (x 0) * f (x 1) ∈ P.asIdeal := by
    rw [← map_mul, (map_mul (Ideal.Quotient.mk (axesIdeal k)) _ _).symm.trans mk_mul_eq_zero,
      map_zero]
    exact zero_mem _
  rw [Set.image_singleton, Set.image_singleton]
  exact (P.isPrime.mem_or_mem h).imp (fun h _ hc ↦ hc ▸ h) fun h _ hc ↦ hc ▸ h

/-- The curve in the plane is the union of the two axes. -/
theorem locus_mul {F : Type} [Field F] [Algebra k F]
    (p : Chart (affineStack k (MvPolynomial (Fin 2) k)) F) :
    p.locus {affineFunction (X 0 * X 1)} =
      p.locus {affineFunction (X 0)} ∪ p.locus {affineFunction (X 1)} := by
  let f : MvPolynomial (Fin 2) k →ₐ[k] p.ring := p.point
  have h (a : MvPolynomial (Fin 2) k) (P) : P ∈ p.locus {affineFunction a} ↔ f a ∈ P.asIdeal :=
    forall_eq
  ext P
  rw [Set.mem_union, h, h, h, map_mul, P.isPrime.mul_mem_iff_mem_or_mem]

/-- The image of the curve in the plane. -/
theorem haveSameZeros_axes :
    HaveSameZeros (identityPoint k (MvPolynomial (Fin 2) k ⧸ axesIdeal k)) ∅
      {affineFunction (X 0 * X 1)} := by
  refine fun P ↦ ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨Q, rfl⟩ := exists_comap_quotientMk_eq (P := P) (I := axesIdeal k)
      ((Ideal.span_singleton_le_iff_mem P.asIdeal).2 (h (affineFunction _) rfl))
    exact ⟨Q, fun _ h ↦ absurd h (Set.notMem_empty _), rfl⟩
  · rintro ⟨Q, -, rfl⟩ _ rfl
    have h : Ideal.Quotient.mk (axesIdeal k) (X 0 * X 1) ∈ Q.asIdeal :=
      mk_mul_eq_zero (k := k) ▸ zero_mem _
    exact h

variable [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E]

/-- **The weights of the constant sheaf on the union of two lines.** -/
theorem hasChartWeights_axes_iff {u : (IntegerRing E)ˣ} {v w : ℤ} (hu : IsWeilNumber (Nat.card k) w
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u)) :
    Weil.HasChartWeights ℓ v ((toSystem (affineStack k (MvPolynomial (Fin 2) k ⧸ axesIdeal k)) F
      _).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
        (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) ∅))) ↔ v ≤ w - 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ (hasChartWeights_union hu (hasSmoothZeros_axes k
    (Set.singleton_nonempty 0)) (hasSmoothZeros_axes k (Set.singleton_nonempty 1))
      (hasSmoothZeros_axes k (s := {0} ∪ {1}) ⟨0, .inl rfl⟩) locus_axes fun p ↦ ?_).mono h⟩
  · have : Algebra.Smooth k (MvPolynomial (Fin 2) k) := ⟨inferInstance, inferInstance⟩
    let c (i : Fin 2) : SemiInvariant (affineStack k (MvPolynomial (Fin 2) k)) :=
      affineFunction (X i)
    let e : MvPolynomial (Fin 2) k →ₐ[k] F := (Algebra.ofId k F).comp (aeval 0)
    obtain ⟨φ⟩ := nonempty_iterate_atlasPoint_iso F
      (isSmooth_identityPoint (k := k) (A := MvPolynomial (Fin 2) k)) (r := 1) e fun a ↦ by
        rw [pow_one]
        exact (map_pow (algebraMap k F) _ _).symm.trans (congrArg _ (FiniteField.pow_card _))
    have h := (h (MvPolynomial (Fin 2) k) (axesIdeal k) (identityPoint k _) isSmooth_identityPoint
      (2 * (1 : ℕ) + 1)).of_iso ((Weil.dualHomology _ F _ ℓ (2 * (1 : ℕ) + 1)).mapIso
        (constantComplexImageIso isSmooth_identityPoint (scalarAut _ u) haveSameZeros_axes).symm.op)
    have := le_of_hasPointwiseWeights_union hu (r := 1) (c₁ := fun _ ↦ c 0) (c₂ := fun _ ↦ c 1)
      (c₃ := c) (isSmoothCoordinate_X (Function.injective_of_subsingleton _))
      (isSmoothCoordinate_X (Function.injective_of_subsingleton _))
      (isSmoothCoordinate_X Function.injective_id) (fun p ↦ ?_) (fun p ↦ ?_) (fun i ↦ ?_)
      one_ne_zero φ h
    · lia
    · rw [Set.range_const, Set.range_const]
      exact locus_mul p
    · rw [Set.range_const, Set.range_const, ← locus_union]
      exact congrArg p.locus (Set.ext fun _ ↦ by simp [Fin.exists_fin_two, eq_comm, or_comm])
    · have he : e (X i) = 0 := (congrArg (algebraMap k F) (aeval_X _ i)).trans (map_zero _)
      exact mem_openPart_iff.not.2 (not_not.2 ((semiValue_atlasPoint F _ e (c i)).trans he))
  · rw [Set.image_union, locus_union]

end FurtherNotions.WebsterWilliamson
