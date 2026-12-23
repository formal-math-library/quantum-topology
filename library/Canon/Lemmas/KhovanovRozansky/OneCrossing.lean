/-
The factorizations of the two resolutions of a crossing for n = 1, with closed-up arcs.
-/
import Canon.KhovanovRozansky.Complex
import Canon.KhovanovRozansky.Resolution
import Canon.Lemmas.KhovanovRozansky.Potential
import Canon.Lemmas.MatrixFactorization.Computations
import Canon.Lemmas.MatrixFactorization.Degree

/-!
# The resolutions of a crossing for `n = 1`

For `n = 1` the polynomial `u₂` of a wide edge is the constant `-2`, so the factorization of a
wide edge is contractible.  The factorization of the oriented resolution of a crossing whose two
arcs are closed up to circles is the Koszul complex of the two variables at the marks of the
circles; the contraction with the Euler vector field shows that its cohomology is of dimension
one.  These are the two facts behind the computation of the homology of a diagram of the unknot
with one crossing.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {A : Type*} [CommRing A]

/-- For `n = 1` the polynomial `u₂` of a wide edge is the constant `-2`. -/
theorem wideEdgeU₂_one (x₁ x₂ x₃ x₄ : A) : wideEdgeU₂ 1 x₁ x₂ x₃ x₄ = -2 := by
  have hf : powerSumPoly 1 (Polynomial.C (x₃ + x₄)) (Polynomial.X : Polynomial A)
      = Polynomial.C ((x₃ + x₄) ^ 2) - 2 * Polynomial.X := by
    unfold powerSumPoly
    rw [show (1 : ℕ) + 1 = 2 from rfl, Polynomial.dickson_two]
    simp
    ring
  unfold wideEdgeU₂
  rw [hf, evalSubFactor_val,
    Polynomial.sum_over_range' _ (by simp) 2 (by
      have : (Polynomial.C ((x₃ + x₄) ^ 2) - 2 * Polynomial.X : Polynomial A).natDegree ≤ 1 := by
        compute_degree
      omega)]
  simp [Finset.sum_range_succ, Polynomial.powSubPowFactor, Polynomial.coeff_X]
  rw [← Polynomial.C_add, ← Polynomial.C_pow, Polynomial.coeff_C, if_neg one_ne_zero]

variable {ι : Type}

/-- For `n = 1` the factorization of a wide edge is contractible: its identity is homotopic to
zero, as `u₂` is a nonzero constant. -/
theorem homotopic_id_zero_resolutionOne_one (i₁ i₂ i₃ i₄ : ι) (k : ℤ) :
    GradedFactorization.Homotopic (𝟙 ((resolutionOne 1 i₁ i₂ i₃ i₄).gradingShift k)) 0 := by
  refine ⟨Matrix.toLin' (Matrix.fromBlocks 0 !![0, MvPolynomial.C (-1 / 2); 0, 0]
    !![0, MvPolynomial.C (-1 / 2); 0, 0] 0), ?_, ?_⟩
  · show IsGradedMap (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
      (Sum.elim (fun _ => 0) (fun _ => 1))
      (fun g => Sum.elim ![0, 4 - 2 * ((1 : ℕ) : ℤ)] ![1 - ((1 : ℕ) : ℤ), 3 - ((1 : ℕ) : ℤ)] g
        + (-1) + k)
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2)) (Sum.elim (fun _ => 0) (fun _ => 1))
      (fun g => Sum.elim ![0, 4 - 2 * ((1 : ℕ) : ℤ)] ![1 - ((1 : ℕ) : ℤ), 3 - ((1 : ℕ) : ℤ)] g
        + (-1) + k) _ 1 (-(((1 : ℕ) : ℤ) + 1))
    rw [isGradedMap_matrix_iff]
    rintro (g | g) (h | h) <;> fin_cases g <;> fin_cases h <;>
      refine ⟨fun hne => ?_, ?_⟩ <;>
      first
        | exact HasDegree.zero _
        | rfl
        | exact absurd rfl hne
        | exact (HasDegree.C _).congr (by simp; ring)
  · have hu : wideEdgeU₂ 1 (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
        (MvPolynomial.X i₃) (MvPolynomial.X i₄) = -2 := wideEdgeU₂_one _ _ _ _
    show (LinearMap.id : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _) - 0
      = Matrix.toLin' (Matrix.fromBlocks 0 !![0, MvPolynomial.C (-1 / 2); 0, 0]
          !![0, MvPolynomial.C (-1 / 2); 0, 0] 0)
        ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0
          (resolutionOneMatrices 1 (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
            (MvPolynomial.X i₃) (MvPolynomial.X i₄)).2
          (resolutionOneMatrices 1 (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
            (MvPolynomial.X i₃) (MvPolynomial.X i₄)).1 0)
        + Matrix.toLin' (Matrix.fromBlocks 0
          (resolutionOneMatrices 1 (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
            (MvPolynomial.X i₃) (MvPolynomial.X i₄)).2
          (resolutionOneMatrices 1 (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
            (MvPolynomial.X i₃) (MvPolynomial.X i₄)).1 0)
        ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0 !![0, MvPolynomial.C (-1 / 2); 0, 0]
          !![0, MvPolynomial.C (-1 / 2); 0, 0] 0)
    have hC : (MvPolynomial.C (-1 / 2) : MvPolynomial ι ℚ) * -2 = 1 := by
      rw [show (-2 : MvPolynomial ι ℚ) = MvPolynomial.C (-2) by
        rw [map_neg]; rfl, ← MvPolynomial.C_mul]
      norm_num
    rw [sub_zero, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_add, ← Matrix.toLin'_one]
    congr 1
    unfold resolutionOneMatrices
    rw [hu, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
      ← Matrix.fromBlocks_one]
    generalize (MvPolynomial.C (-1 / 2) : MvPolynomial ι ℚ) = c at hC ⊢
    congr 1 <;> refine Matrix.ext fun a b => ?_ <;> fin_cases a <;> fin_cases b <;>
      simp <;>
      first | ring1 | linear_combination (-1 : MvPolynomial ι ℚ) * hC

/-- The contraction with twice the Euler vector field of the plane with coordinates `x_a`, `x_b`,
on the free module of rank four with basis `1, e_a e_b` and `e_a, e_b`. -/
noncomputable def eulerContraction (a b : ι) :
    (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) →ₗ[ℚ] (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) where
  toFun v := Sum.elim
    ![MvPolynomial.pderiv a (v (Sum.inr 0)) + MvPolynomial.pderiv b (v (Sum.inr 1)), 0]
    ![MvPolynomial.pderiv b (v (Sum.inl 1)), -MvPolynomial.pderiv a (v (Sum.inl 1))]
  map_add' v v' := by
    funext g
    rcases g with g | g <;> fin_cases g <;> simp <;> abel
  map_smul' r v := by
    funext g
    rcases g with g | g <;> fin_cases g <;> simp

/-- The differential of the factorization of two circles with the marks `a` and `b`, for `n = 1`,
and the contraction with twice the Euler vector field: their anticommutator multiplies by twice
the degree of a polynomial plus `4`, `0`, `2`, `2` on the four basis elements. -/
theorem resolutionZeroMatrices_eulerContraction (a b : ι) (hab : a ≠ b)
    (v : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) (g : Fin 2 ⊕ Fin 2) :
    (Matrix.toLin' (Matrix.fromBlocks 0
        (resolutionZeroMatrices 1 (MvPolynomial.X a : MvPolynomial ι ℚ) (MvPolynomial.X b)
          (MvPolynomial.X b) (MvPolynomial.X a)).2
        (resolutionZeroMatrices 1 (MvPolynomial.X a : MvPolynomial ι ℚ) (MvPolynomial.X b)
          (MvPolynomial.X b) (MvPolynomial.X a)).1 0) (eulerContraction a b v)
      + eulerContraction a b (Matrix.toLin' (Matrix.fromBlocks 0
        (resolutionZeroMatrices 1 (MvPolynomial.X a : MvPolynomial ι ℚ) (MvPolynomial.X b)
          (MvPolynomial.X b) (MvPolynomial.X a)).2
        (resolutionZeroMatrices 1 (MvPolynomial.X a : MvPolynomial ι ℚ) (MvPolynomial.X b)
          (MvPolynomial.X b) (MvPolynomial.X a)).1 0) v)) g
      = 2 * (MvPolynomial.X a * MvPolynomial.pderiv a (v g)
          + MvPolynomial.X b * MvPolynomial.pderiv b (v g))
        + Sum.elim ![4, 0] ![2, 2] g * v g := by
  rcases g with g | g <;> fin_cases g <;>
    simp [eulerContraction, resolutionZeroMatrices, arcPoly, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Finset.sum_range_succ, Fin.sum_univ_two, MvPolynomial.pderiv_X_of_ne hab,
      MvPolynomial.pderiv_X_of_ne hab.symm] <;>
    ring



/-- For `n = 1` the factorization of the oriented resolution of a crossing whose two arcs are
closed up to circles, one through the mark `a` and one through the mark `b`, regarded over the
rational numbers: its cohomology is of dimension one, in even parity and in the degree `k` by
which the grading was shifted. -/
theorem finite_and_finrank_cohomology_restrict_resolutionZero_one {κ : Type} [IsEmpty κ]
    (a b c d : ι) (hd : a = d) (hc : b = c) (hab : a ≠ b) (hι : ∀ i, i = a ∨ i = b) (f : κ → ι)
    (hf : Function.Injective f) {w : MvPolynomial κ ℚ}
    (hw : crossingPotential 1 a b c d = MvPolynomial.rename f w) (k : ℤ) (ε : ZMod 2) (j : ℤ) :
    Module.Finite ℚ
        (((((resolutionZero 1 a b c d).gradingShift k).ofEq hw).restrict f hf).cohomology ε j) ∧
      Module.finrank ℚ
        (((((resolutionZero 1 a b c d).gradingShift k).ofEq hw).restrict f hf).cohomology ε j)
        = if ε = 0 ∧ j = k then 1 else 0 := by
  classical
  subst hd
  subst hc
  -- the contraction, as a map of the restricted module
  let hE : ((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).carrier
      →ₗ[MvPolynomial κ ℚ]
      ((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).carrier :=
    { toFun := eulerContraction a b
      map_add' := (eulerContraction a b).map_add
      map_smul' := fun p (v : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) => by
        show eulerContraction a b ((MvPolynomial.rename f p : MvPolynomial ι ℚ) • v)
          = (MvPolynomial.rename f p : MvPolynomial ι ℚ) • eulerContraction a b v
        rw [MvPolynomial.eq_C_of_isEmpty p, MvPolynomial.rename_C]
        have e : ∀ u : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ,
            (MvPolynomial.C (MvPolynomial.coeff 0 p) : MvPolynomial ι ℚ) • u
              = (MvPolynomial.coeff 0 p) • u := fun u => by
          funext g
          exact (MvPolynomial.smul_eq_C_mul _ _).symm
        rw [e, e, map_smul] }
  let W : (Fin 2 ⊕ Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ) → ℚ :=
    fun x => 2 * ((Finsupp.degree x.2 : ℕ) : ℚ) + Sum.elim ![4, 0] ![2, 2] x.1
  have hdeg : ∀ m : {i // i ∉ Set.range f} →₀ ℕ,
      (m.mapDomain Subtype.val) a + (m.mapDomain Subtype.val) b = Finsupp.degree m := by
    intro m
    rw [← Finsupp.degree_mapDomain Subtype.val m, Finsupp.degree_apply]
    have hsub : (m.mapDomain Subtype.val).support ⊆ {a, b} := by
      intro i _
      rcases hι i with h | h <;> simp [h]
    rw [Finset.sum_subset hsub (fun i _ hi => Finsupp.notMem_support_iff.1 hi),
      Finset.sum_pair hab]
  have hW : ∀ x : (Fin 2 ⊕ Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ),
      ((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).d
        (hE (((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).basis x))
      + hE (((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).d
        (((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).basis x))
      = (MvPolynomial.C (W x) : MvPolynomial κ ℚ)
        • ((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).basis x := by
    rintro ⟨g, m⟩
    have hb : ((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).basis (g, m)
        = (MvPolynomial.monomial (m.mapDomain Subtype.val) (1 : ℚ))
          • (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) g) := by
      refine (restrictBasis_apply hf _ g m).trans ?_
      rw [splitVariables_symm_monomial]
      rfl
    have key : ∀ v : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ,
        v = (MvPolynomial.monomial (m.mapDomain Subtype.val) (1 : ℚ))
          • (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) g) →
        ((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).d (hE v)
          + hE (((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).d v)
          = (MvPolynomial.C (W (g, m)) : MvPolynomial ι ℚ) • v := by
      intro v hv
      subst hv
      funext g'
      refine (resolutionZeroMatrices_eulerContraction a b hab _ g').trans ?_
      show _ = (MvPolynomial.C (W (g, m)) : MvPolynomial ι ℚ)
        * ((MvPolynomial.monomial (m.mapDomain Subtype.val) (1 : ℚ))
          • (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) g)) g'
      rw [Pi.smul_apply, Pi.basisFun_apply, Pi.single_apply, smul_eq_mul]
      by_cases hg : g' = g
      · subst hg
        rw [if_pos rfl, mul_one, X_mul_pderiv_monomial, X_mul_pderiv_monomial, ← add_mul,
          ← Nat.cast_add, hdeg m]
        show _ = MvPolynomial.C (2 * ((Finsupp.degree m : ℕ) : ℚ) + Sum.elim ![4, 0] ![2, 2] g') * _
        rw [map_add, map_mul, map_natCast]
        have h2 : (MvPolynomial.C (2 : ℚ) : MvPolynomial ι ℚ) = 2 := rfl
        have hc : (MvPolynomial.C (Sum.elim ![(4 : ℚ), 0] ![2, 2] g') : MvPolynomial ι ℚ)
            = Sum.elim ![4, 0] ![2, 2] g' := by
          rcases g' with g' | g' <;> fin_cases g' <;> simp <;> rfl
        rw [h2, hc]
        ring
      · rw [if_neg hg, mul_zero, map_zero, map_zero, mul_zero, mul_zero, add_zero, mul_zero,
          mul_zero, zero_add, mul_zero]
    have e : ∀ B : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ,
        (MvPolynomial.C (W (g, m)) : MvPolynomial ι ℚ) • B
          = (MvPolynomial.rename f (MvPolynomial.C (W (g, m))) : MvPolynomial ι ℚ) • B :=
      fun B => by rw [MvPolynomial.rename_C]
    exact (key _ hb).trans (e _)
  have h0 : ∀ x : (Fin 2 ⊕ Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ), W x = 0 →
      ((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).d
        (((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).basis x) = 0 := by
    rintro ⟨g, m⟩ hx
    have hm : (0 : ℚ) ≤ 2 * ((Finsupp.degree m : ℕ) : ℚ) := by positivity
    have hg : g = Sum.inl 1 := by
      have hx' : 2 * ((Finsupp.degree m : ℕ) : ℚ) + Sum.elim ![4, 0] ![2, 2] g = 0 := hx
      rcases g with g | g <;> fin_cases g <;> first | rfl | (exfalso; simp at hx'; linarith)
    subst hg
    have hb : ((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).basis
        (Sum.inl 1, m)
        = (MvPolynomial.monomial (m.mapDomain Subtype.val) (1 : ℚ))
          • (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 1)) := by
      refine (restrictBasis_apply hf _ (Sum.inl 1) m).trans ?_
      rw [splitVariables_symm_monomial]
      rfl
    have key : ∀ v : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ,
        v = (MvPolynomial.monomial (m.mapDomain Subtype.val) (1 : ℚ))
          • (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 1)) →
        ((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).d v = 0 := by
      intro v hv
      subst hv
      show Matrix.toLin' (Matrix.fromBlocks 0
        (resolutionZeroMatrices 1 (MvPolynomial.X a : MvPolynomial ι ℚ) (MvPolynomial.X b)
          (MvPolynomial.X b) (MvPolynomial.X a)).2
        (resolutionZeroMatrices 1 (MvPolynomial.X a : MvPolynomial ι ℚ) (MvPolynomial.X b)
          (MvPolynomial.X b) (MvPolynomial.X a)).1 0) _ = 0
      rw [map_smul]
      have hcol : Matrix.toLin' (Matrix.fromBlocks 0
          (resolutionZeroMatrices 1 (MvPolynomial.X a : MvPolynomial ι ℚ) (MvPolynomial.X b)
            (MvPolynomial.X b) (MvPolynomial.X a)).2
          (resolutionZeroMatrices 1 (MvPolynomial.X a : MvPolynomial ι ℚ) (MvPolynomial.X b)
            (MvPolynomial.X b) (MvPolynomial.X a)).1 0)
          (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 1)) = 0 := by
        funext g'
        rcases g' with g' | g' <;> fin_cases g' <;>
          simp [resolutionZeroMatrices, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two]
      rw [hcol, smul_zero]
    exact key _ hb
  have hS : ∀ x : (Fin 2 ⊕ Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ), W x = 0 →
      x = (Sum.inl 1, 0) := by
    rintro ⟨g, m⟩ hx
    have hm : (0 : ℚ) ≤ 2 * ((Finsupp.degree m : ℕ) : ℚ) := by positivity
    have hx' : 2 * ((Finsupp.degree m : ℕ) : ℚ) + Sum.elim ![4, 0] ![2, 2] g = 0 := hx
    have hg : g = Sum.inl 1 := by
      rcases g with g | g <;> fin_cases g <;> first | rfl | (exfalso; simp at hx'; linarith)
    subst hg
    have hm0 : Finsupp.degree m = 0 := by
      have : 2 * ((Finsupp.degree m : ℕ) : ℚ) = 0 := by simpa using hx'
      exact_mod_cast (mul_eq_zero.1 this).resolve_left two_ne_zero
    rw [(Finsupp.degree_eq_zero_iff m).1 hm0]
  have hW0 : W (Sum.inl 1, 0) = 0 := by simp [W]
  have hpar : ((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).parity
      (Sum.inl 1, 0) = 0 := rfl
  have hdeg0 : ((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).deg
      (Sum.inl 1, 0) = k := by
    show (![0, 2 - 2 * ((1 : ℕ) : ℤ)] 1 + k)
      + 2 * ((Finsupp.degree (0 : {i // i ∉ Set.range f} →₀ ℕ) : ℕ) : ℤ) = k
    simp
  have hfin : Finite {x : ((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).Gen
      //
      W x = 0 ∧
      ((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).parity x = ε ∧
      ((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).deg x = j} :=
    have : Subsingleton {x : ((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f
        hf).Gen // W x = 0 ∧
      ((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).parity x = ε ∧
      ((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).deg x = j} :=
      ⟨fun x y => Subtype.ext ((hS x.1 x.2.1).trans (hS y.1 y.2.1).symm)⟩
    inferInstance
  have key := GradedFactorization.finite_and_finrank_cohomology_of_scale
    ((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf) hE W hW h0 ε j
  refine ⟨key.1, key.2.trans ?_⟩
  refine Eq.trans (GradedFactorization.natCard_subtype_eq_ite
    (fun x : ((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).Gen =>
      W x = 0 ∧
      ((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).parity x = ε ∧
      ((((resolutionZero 1 a b b a).gradingShift k).ofEq hw).restrict f hf).deg x = j)
    fun x y hx hy => (hS x hx.1).trans (hS y hy.1).symm) ?_
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨x, hx, hp, hd⟩
    have hx0 := hS x hx
    subst hx0
    exact ⟨hp.symm.trans hpar, hd.symm.trans hdeg0⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Sum.inl 1, 0), hW0, hpar.trans h1.symm, hdeg0.trans h2.symm⟩

/-- For `n = 1`, the complex of a closed diagram with a single crossing and no further pieces,
in which the marks next to the crossing are `x₁ = x₄` and `x₂ = x₃`, distinct and the only marks
of the diagram: the two arcs at the crossing are closed up to a diagram of the unknot.  Whatever
the sign of the crossing, the resulting complex of graded rational vector spaces has homology of
dimension one in cohomological degree `0`, even parity and degree `0`, and none elsewhere. -/
theorem finite_and_finrank_homology_complex_one_of_pieces_eq (T : TangleB.PD 0 0)
    (O : T.Orientation) (M : Marking T) (c : T.Crossing) (ε : Fin 0 ⊕ Fin 0 → Bool)
    (hε : ∀ p, O.out (Sum.inr p) = ε p)
    (hpieces : complex.pieces 1 T O M = [complex.crossingPiece 1 T O M c])
    (h14 : (complex.crossingMarks T O M c).1 = (complex.crossingMarks T O M c).2.2.2)
    (h23 : (complex.crossingMarks T O M c).2.1 = (complex.crossingMarks T O M c).2.2.1)
    (h12 : (complex.crossingMarks T O M c).1 ≠ (complex.crossingMarks T O M c).2.1)
    (hall : ∀ x : M.Mark O, x = (complex.crossingMarks T O M c).1 ∨
      x = (complex.crossingMarks T O M c).2.1)
    (e : ZMod 2) (j : ℤ) (L : CochainComplex (ModuleCat ℚ) ℤ)
    (hL : L = ((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complex 1 T O M ε hε)) (i : ℤ) :
    Module.Finite ℚ (L.homology i) ∧
    Module.finrank ℚ (L.homology i) = if i = 0 ∧ e = 0 ∧ j = 0 then 1 else 0 := by
  have hE : IsEmpty (Fin 0 ⊕ Fin 0) := ⟨fun p => p.elim (fun i => i.elim0) fun i => i.elim0⟩
  cases hpos : complex.isPositive T O c with
  | false =>
    have hP : complex.Piece.tensorList (complex.pieces 1 T O M)
        = ⟨crossingPotential 1 (complex.crossingMarks T O M c).1
          (complex.crossingMarks T O M c).2.1
          (complex.crossingMarks T O M c).2.2.1
          (complex.crossingMarks T O M c).2.2.2,
          HomologicalComplex.double (chiOneB 1 0 (complex.crossingMarks T O M c).1
          (complex.crossingMarks T O M c).2.1
          (complex.crossingMarks T O M c).2.2.1
          (complex.crossingMarks T O M c).2.2.2)
          (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)⟩ := by
      rw [hpieces]
      show complex.crossingPiece 1 T O M c = _
      unfold complex.crossingPiece crossingComplexB
      rw [hpos]
      rfl
    have key := finite_and_finrank_homology_of_eq_double_left (M.boundaryMark O)
      (M.boundaryMark_injective O) (chiOneB 1 0 (complex.crossingMarks T O M c).1
          (complex.crossingMarks T O M c).2.1
          (complex.crossingMarks T O M c).2.2.1
          (complex.crossingMarks T O M c).2.2.2)
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) e j
      (complex.Piece.tensorList (complex.pieces 1 T O M)) hP
      (complex.tensorList_pieces_fst 1 T O M ε hε)
      (homotopic_id_zero_resolutionOne_one _ _ _ _ ((1 : ℕ) : ℤ))
      (if e = 0 ∧ j = (((1 : ℕ) : ℤ) - 1) then 1 else 0)
      (fun h' => finite_and_finrank_cohomology_restrict_resolutionZero_one
        (complex.crossingMarks T O M c).1 (complex.crossingMarks T O M c).2.1
        (complex.crossingMarks T O M c).2.2.1 (complex.crossingMarks T O M c).2.2.2
        h14 h23 h12 hall (M.boundaryMark O) (M.boundaryMark_injective O) h' (((1 : ℕ) : ℤ) - 1) e j)
      (complex.strict 1 T O M ε hε) rfl L hL i
    refine ⟨key.1, key.2.trans ?_⟩
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · simp [hi, hj]
      · simp [hi, hj]
    · simp [hi]
  | true =>
    have hP : complex.Piece.tensorList (complex.pieces 1 T O M)
        = ⟨crossingPotential 1 (complex.crossingMarks T O M c).1
          (complex.crossingMarks T O M c).2.1
          (complex.crossingMarks T O M c).2.2.1
          (complex.crossingMarks T O M c).2.2.2,
          HomologicalComplex.double (chiZeroB 1 0 (complex.crossingMarks T O M c).1
          (complex.crossingMarks T O M c).2.1
          (complex.crossingMarks T O M c).2.2.1
          (complex.crossingMarks T O M c).2.2.2)
          (show (ComplexShape.up ℤ).Rel 0 1 by simp)⟩ := by
      rw [hpieces]
      show complex.crossingPiece 1 T O M c = _
      unfold complex.crossingPiece crossingComplexB
      rw [hpos]
      rfl
    have key := finite_and_finrank_homology_of_eq_double_right (M.boundaryMark O)
      (M.boundaryMark_injective O) (chiZeroB 1 0 (complex.crossingMarks T O M c).1
          (complex.crossingMarks T O M c).2.1
          (complex.crossingMarks T O M c).2.2.1
          (complex.crossingMarks T O M c).2.2.2)
      (show (ComplexShape.up ℤ).Rel 0 1 by simp) e j
      (complex.Piece.tensorList (complex.pieces 1 T O M)) hP
      (complex.tensorList_pieces_fst 1 T O M ε hε)
      (homotopic_id_zero_resolutionOne_one _ _ _ _ (-((1 : ℕ) : ℤ)))
      (if e = 0 ∧ j = (1 - ((1 : ℕ) : ℤ)) then 1 else 0)
      (fun h' => finite_and_finrank_cohomology_restrict_resolutionZero_one
        (complex.crossingMarks T O M c).1 (complex.crossingMarks T O M c).2.1
        (complex.crossingMarks T O M c).2.2.1 (complex.crossingMarks T O M c).2.2.2
        h14 h23 h12 hall (M.boundaryMark O) (M.boundaryMark_injective O) h' (1 - ((1 : ℕ) : ℤ)) e j)
      (complex.strict 1 T O M ε hε) rfl L hL i
    refine ⟨key.1, key.2.trans ?_⟩
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · simp [hi, hj]
      · simp [hi, hj]
    · simp [hi]

end KhovanovRozansky
