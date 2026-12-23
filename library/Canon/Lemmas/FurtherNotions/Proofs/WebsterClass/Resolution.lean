/-
The class of an object of the derived category of a row is the alternating sum of the classes of
the terms of a projective resolution.
-/
import Canon.FoamCategories.Webster.Proofs.UpperResolutions
import Canon.Lemmas.FloerLinks.Webster.Proofs.ClassPairing
import Canon.Lemmas.FloerLinks.Webster.Proofs.ProjectiveSpan
import Canon.Lemmas.ShortProofs.Webster.ClassExamples

/-!
# The class of an object and its projective resolutions

Webster's Theorem 4.38 identifies the Grothendieck group of the graded projective modules over
`T^λ` with the tensor product `V_λ`. So an object of `𝒱^λ` has a class in the completion of `V_λ`:
it is isomorphic to a complex of projective modules of `C↑`, and the alternating sum of the classes
of the terms converges coefficient by coefficient. This is the class of `FoamCat.Webster.IsClass`,
which is described by Euler characteristics. In particular it does not depend on the resolution, and
every object has exactly one class.

The degrees are in units of `1 / D` for a divisor `D` of the determinant of the Cartan matrix, so
that their series are among those of the completed module: `D = 1` for the degrees of the algebra.

## Main results

* `FurtherNotions.WebsterClass.existsUnique_classMap`: the map of Theorem 4.38.
* `FurtherNotions.WebsterClass.existsUnique_isClass`: every object has exactly one class.
* `FurtherNotions.WebsterClass.exists_projectiveResolution`: every object has a projective resolution.
* `FurtherNotions.WebsterClass.isClass_iff_hasSum`: the class is the alternating sum of a resolution.
* `FurtherNotions.WebsterClass.isClass_iff_isResolutionClass`: it is the class of the source.
-/

noncomputable section

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

namespace FurtherNotions.WebsterClass

open KLR KLR.CupCap KLR.TensorProductAlgebra FoamCat.Webster QuantumGroup FloerLinks.Webster

section Units

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D m : ℕ} [NeZero D] [NeZero m]
  {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

/-- In units of `1 / (D m)` the graded dimensions are those in units of `1 / D` with the `m`-th
power of the variable. -/
theorem qSubst_gram [Fact (IsParameterPolynomials C Q)] {N : ℕ} (h : D * m = N)
    (s t : StendhalTriple ls ν) : qSubst m (gram C Q D ls s t) = gram C Q N ls s t := by
  subst h
  have : NeZero (D * m) := ⟨mul_ne_zero (NeZero.ne D) (NeZero.ne m)⟩
  have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne m)
  refine qSeries_ext fun j => ?_
  by_cases hj : (m : ℤ) ∣ j
  · obtain ⟨i, rfl⟩ := hj
    refine (coeff_qSubst_mul m _ i).trans ?_
    by_cases hi : (D : ℤ) ∣ i
    · obtain ⟨p, rfl⟩ := hi
      rw [show (m : ℤ) * (D * p) = ((D * m : ℕ) : ℤ) * p by push_cast; ring]
      exact (coeff_gram_mul s t p).trans (coeff_gram_mul s t p).symm
    · refine (coeff_gram_eq_zero s t hi).trans (coeff_gram_eq_zero s t fun hd => hi ?_).symm
      rw [Nat.cast_mul, mul_comm (m : ℤ) i] at hd
      exact Int.dvd_of_mul_dvd_mul_right hm hd
  · refine (coeff_qSubst_eq_zero m _ hj).trans (coeff_gram_eq_zero s t fun hd => hj ?_).symm
    rw [Nat.cast_mul] at hd
    exact (dvd_mul_left _ _).trans hd

/-- Numbers are the coefficients in units of `1 / (D m)` of a series in units of `1 / D` if they are
the coefficients of the series with the `m`-th power of the variable. -/
theorem isSameSeries_iff_qSubst {N : ℤ} (h : (D : ℤ) * m = N) (f : ℤ → ℤ) (g : QSeries) :
    IsSameSeries N D f (QSeries.coeff g) ↔ ∀ i, f i = QSeries.coeff (qSubst m g) i := by
  subst h
  have hD : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne D)
  have hdvd : ∀ i : ℤ, (D : ℤ) * m ∣ i * D ↔ (m : ℤ) ∣ i := fun i => by
    rw [mul_comm i]
    exact mul_dvd_mul_iff_left hD
  constructor
  · intro hs i
    by_cases hi : (m : ℤ) ∣ i
    · obtain ⟨j, rfl⟩ := hi
      exact (hs.1 _ j (by ring)).trans (coeff_qSubst_mul m g j).symm
    · exact (hs.2.1 i fun hd => hi ((hdvd i).1 hd)).trans (coeff_qSubst_eq_zero m g hi).symm
  · intro hs
    refine ⟨fun i j hij => ?_, fun i hi => ?_, fun j hj => absurd ?_ hj⟩
    · obtain rfl : i = m * j := mul_right_cancel₀ hD (hij.trans (by ring))
      exact (hs _).trans (coeff_qSubst_mul m g j)
    · exact (hs i).trans (coeff_qSubst_eq_zero m g fun hd => hi ((hdvd i).2 hd))
    · exact (dvd_mul_right _ _).trans (dvd_mul_left _ j)

end Units

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w} {n : ℕ} {r : Fin n → (I → ℕ) × Bool}

/-- A pairing of the completed module of a row with the idempotents: an injective linear map that
takes the vector of a triple to its graded dimensions. -/
structure IsGramPairing (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)]
    (Λ : Completion col r →ₗ[QSeries] ((Σ ν, StendhalTriple (labels C w r) ν) → QSeries)) :
    Prop where
  /-- The pairing determines the vector. -/
  injective : Function.Injective Λ
  /-- The values in the block of the triple. -/
  apply_same (ν : Multiset I) (s t : StendhalTriple (labels C w r) ν) :
    Λ ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) ⟨ν, s⟩ =
      gram C Q C.index.natAbs (labels C w r) s t
  /-- The values in the other blocks. -/
  apply_of_ne (ν μ : Multiset I) (s : StendhalTriple (labels C w r) ν)
    (t : StendhalTriple (labels C w r) μ) (h : ν ≠ μ) :
    Λ ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) ⟨ν, s⟩ = 0

variable (Q col r) in
/-- There is such a pairing. -/
theorem exists_isGramPairing : ∃ Λ, IsGramPairing (col := col) (r := r) Q Λ := by
  have : NeZero C.index.natAbs := ⟨Int.natAbs_ne_zero.2 (C.index_ne_zero hC)⟩
  obtain ⟨Λ, h1, h2, h3⟩ := exists_gramPairing Q col (D := C.index.natAbs)
    (Int.natAbs_of_nonneg (C.index_pos hC).le) r
  exact ⟨Λ, h1, h2, h3⟩

variable {Λ : Completion col r →ₗ[QSeries] ((Σ ν, StendhalTriple (labels C w r) ν) → QSeries)}

/-- The pairing of a combination of the vectors of the triples. -/
theorem IsGramPairing.apply_finsum (h : IsGramPairing Q Λ)
    (a : ∀ ν : Multiset I, StendhalTriple (labels C w r) ν → QSeries)
    (ha : {ν | ∃ t, a ν t ≠ 0}.Finite) (μ : Multiset I) (s : StendhalTriple (labels C w r) μ) :
    Λ (∑ᶠ ν, ∑ᶠ t, (a ν t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r)) ⟨μ, s⟩ =
      ∑ t, a μ t * gram C Q C.index.natAbs (labels C w r) s t := by
  let Λp : Completion col r →+ QSeries :=
    (LinearMap.proj (R := QSeries) (φ := fun _ => QSeries)
      (⟨μ, s⟩ : Σ ν, StendhalTriple (labels C w r) ν) ∘ₗ Λ).toAddMonoidHom
  have hfin : (Function.support fun ν => ∑ᶠ t,
      (a ν t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r)).Finite := by
    refine ha.subset fun ν hν => ?_
    by_contra hc
    refine hν (finsum_eq_zero_of_forall_eq_zero fun t => ?_)
    have h0 : a ν t = 0 := by
      by_contra h0
      exact hc ⟨t, h0⟩
    rw [h0]
    exact TensorProduct.zero_tmul _ _
  refine (Λp.map_finsum hfin).trans ?_
  rw [finsum_eq_single _ μ fun ν hν => ?_]
  · rw [finsum_eq_sum_of_fintype]
    refine (apply_sum_tmul_projectiveVector col Λ (a μ) ⟨μ, s⟩).trans ?_
    exact Finset.sum_congr rfl fun t _ => congrArg (a μ t * ·) (h.apply_same μ s t)
  · rw [finsum_eq_sum_of_fintype]
    refine (apply_sum_tmul_projectiveVector col Λ (a ν) ⟨μ, s⟩).trans ?_
    exact Finset.sum_eq_zero fun t _ =>
      (congrArg (a ν t * ·) (h.apply_of_ne μ ν s t hν.symm)).trans (mul_zero _)

variable {D m : ℕ} [NeZero D] [NeZero m]

/-- The Euler characteristics of an object are a combination of the graded dimensions. -/
theorem exists_qSubst_eulerSeries_eq (hC : C.IsFiniteType) (hD : D * m = C.index.natAbs)
    (X : Cat C Q D (labels C w r)) :
    ∃ a : ∀ ν : Multiset I, StendhalTriple (labels C w r) ν → QSeries,
      {ν | ∃ t, a ν t ≠ 0}.Finite ∧ (∀ ν s, qSubst m (eulerSeries s (X ν)) =
        ∑ t, a ν t * gram C Q C.index.natAbs (labels C w r) s t) := by
  obtain ⟨a, hfin, ha⟩ := exists_eulerSeries_eq_finite_sum_gram hC X
  refine ⟨fun ν t => qSubst m (a ν t), hfin.subset fun ν ⟨t, ht⟩ => ⟨t, fun h0 => ht ?_⟩,
    fun ν s => ?_⟩
  · show qSubst m (a ν t) = 0
    rw [h0]
    exact map_zero (qSubst m)
  · rw [ha]
    refine (map_sum (qSubst m) _ _).trans (Finset.sum_congr rfl fun t _ => ?_)
    exact (map_mul (qSubst m) _ _).trans (congrArg (qSubst m (a ν t) * ·) (qSubst_gram hD s t))

/-- An element is the class of an object if its pairing is the Euler characteristics of the
object. -/
theorem IsGramPairing.isClass_iff (h : IsGramPairing Q Λ) (hD : D * m = C.index.natAbs)
    (X : Cat C Q D (labels C w r)) (x : Completion col r) :
    IsClass Q D col X x ↔ ∀ ν s, Λ x ⟨ν, s⟩ = qSubst m (eulerSeries s (X ν)) := by
  have hidx : (D : ℤ) * m = C.index := by
    rw [← Int.natAbs_of_nonneg (C.index_pos hC).le, ← hD, Nat.cast_mul]
  have key : ∀ a : ∀ ν : Multiset I, StendhalTriple (labels C w r) ν → QSeries,
      (∀ ν s, IsSameSeries C.index D
        (QSeries.coeff (∑ᶠ t, a ν t * gram C Q C.index.natAbs (labels C w r) s t))
        (eulerCoeff C Q D (labels C w r) s (X ν))) ↔
      ∀ ν s, ∑ t, a ν t * gram C Q C.index.natAbs (labels C w r) s t =
        qSubst m (eulerSeries s (X ν)) := fun a => by
    refine forall_congr' fun ν => forall_congr' fun s => ?_
    rw [finsum_eq_sum_of_fintype]
    refine (isSameSeries_iff_qSubst hidx _ (eulerSeries s (X ν))).trans ⟨fun hs => qSeries_ext hs,
      fun hs i => by rw [hs]⟩
  constructor
  · rintro ⟨a, hfin, ha, rfl⟩ ν s
    exact (h.apply_finsum a hfin ν s).trans ((key a).1 ha ν s)
  · intro hx
    obtain ⟨a, hfin, ha⟩ := exists_qSubst_eulerSeries_eq hC hD X
    refine ⟨a, hfin, (key a).2 fun ν s => (ha ν s).symm, h.injective (funext fun ⟨ν, s⟩ => ?_)⟩
    exact (hx ν s).trans ((ha ν s).trans (h.apply_finsum a hfin ν s).symm)

/-- **Every object has exactly one class**, for degrees in units of `1 / D` with `D` a divisor of
the determinant of the Cartan matrix. -/
theorem existsUnique_isClass (hD : D ∣ C.index.natAbs) (X : Cat C Q D (labels C w r)) :
    ∃! x : Completion col r, IsClass Q D col X x := by
  obtain ⟨m, hm⟩ := hD
  have : NeZero m := ⟨fun h0 => Int.natAbs_ne_zero.2 (C.index_ne_zero hC) (by
    rw [hm, h0, mul_zero])⟩
  obtain ⟨Λ, h⟩ := exists_isGramPairing Q col r
  obtain ⟨a, hfin, ha⟩ := exists_qSubst_eulerSeries_eq hC hm.symm X
  refine ⟨_, (h.isClass_iff hm.symm X _).2 fun ν s =>
    (h.apply_finsum a hfin ν s).trans (ha ν s).symm, fun y hy =>
      h.injective (funext fun ⟨ν, s⟩ => ?_)⟩
  exact ((h.isClass_iff hm.symm X y).1 hy ν s).trans
    ((ha ν s).trans (h.apply_finsum a hfin ν s).symm)

section ClassMap

variable {ν : Multiset I}

variable (col r m) in
/-- The conditions of Webster's Theorem 4.38 on a map from the Grothendieck group of a block to the
completed module, whose series are in `q^(-1/(D m))`: a shift of the degrees up by `a / D` goes to
the multiplication by `q^(-a/D)`, and the projective modules of the triples go to their vectors. -/
structure IsClassMap
    (κ : KTheory.GradedK0 (grading C Q D (labels C w r) ν) →+ Completion col r) : Prop where
  /-- Shifts go to powers of the variable. -/
  map_T_smul (a : ℤ) (y : KTheory.GradedK0 (grading C Q D (labels C w r) ν)) :
    κ ((LaurentPolynomial.T a : ℤ[T;T⁻¹]) • y) = QSeries.single (m * a) 1 • κ y
  /-- The projective module of a triple goes to its vector. -/
  map_projClass (t : StendhalTriple (labels C w r) ν) :
    κ (K0.projClass (form C D) (symmetrizer C D) Q (labels C w r) t) =
      (1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- The identity functor commutes with the shifts. -/
theorem commutesWithShifts_id : CommutesWithShifts (𝟭 (Mod C Q D (labels C w r) ν)) :=
  fun _ => ⟨Iso.refl _⟩

/-- The graded dimensions of a class of projective modules. -/
abbrev dimSeries (s : StendhalTriple (labels C w r) ν) :
    KTheory.GradedK0 (grading C Q D (labels C w r) ν) →+ QSeries :=
  k0Series (𝟭 (Mod C Q D (labels C w r) ν)) s

/-- The pairing of the image of a class is its graded dimensions, in its block. -/
theorem IsClassMap.apply_same (h : IsGramPairing Q Λ) (hD : D * m = C.index.natAbs)
    {κ : KTheory.GradedK0 (grading C Q D (labels C w r) ν) →+ Completion col r}
    (hκ : IsClassMap col r m κ) (y : KTheory.GradedK0 (grading C Q D (labels C w r) ν))
    (p : Σ ν, StendhalTriple (labels C w r) ν) :
    (∀ s, p = ⟨ν, s⟩ → Λ (κ y) p = qSubst m (dimSeries s y)) ∧ (p.1 ≠ ν → Λ (κ y) p = 0) := by
  have : IsDomain QSeries := inferInstanceAs (IsDomain (LaurentSeries ℤ))
  let ψ : ℤ[T;T⁻¹] →+* QSeries := (qSubst m).comp shiftHom
  have hψ : Function.Injective ψ := (qSubst_injective m).comp shiftHom_injective
  let f : KTheory.GradedK0 (grading C Q D (labels C w r) ν) →+ QSeries :=
    (LinearMap.proj (R := QSeries) (φ := fun _ => QSeries) p ∘ₗ Λ).toAddMonoidHom.comp κ
  have hf : ∀ (b : ℤ[T;T⁻¹]) z, f (b • z) = ψ b * f z := map_laurent_smul f ψ fun a z => by
    show Λ (κ ((LaurentPolynomial.T a : ℤ[T;T⁻¹]) • z)) p =
      qSubst m (shiftHom (LaurentPolynomial.T a)) * Λ (κ z) p
    rw [hκ.map_T_smul, map_smul, shiftHom_T]
    refine congrArg (· * Λ (κ z) p) ?_
    exact (qSubst_single m a 1).symm
  obtain ⟨d, hd, a, ha⟩ :=
    hasProjectiveSpan (Q := Q) (C := C) (D := D) (ls := labels C w r) (ν := ν) y
  have hd' : ψ d ≠ 0 := fun h0 => hd (hψ (h0.trans (map_zero ψ).symm))
  have hfd : ψ d * f y = ∑ t, ψ (a t) * Λ ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t :
      Completion col r) p := by
    rw [← hf, ha, map_sum]
    refine Finset.sum_congr rfl fun t _ => (hf _ _).trans (congrArg (ψ (a t) * ·) ?_)
    exact congrArg (fun z => Λ z p) (hκ.map_projClass t)
  constructor
  · rintro s rfl
    refine mul_left_cancel₀ hd' (hfd.trans ?_)
    have h1 : dimSeries s (d • y) = shiftHom d * dimSeries s y :=
      k0Series_smul _ commutesWithShifts_id s d y
    have h2 : dimSeries s (d • y) = ∑ t, shiftHom (a t) * gram C Q D (labels C w r) s t := by
      rw [ha, map_sum]
      refine Finset.sum_congr rfl fun t _ =>
        (k0Series_smul _ commutesWithShifts_id s (a t) _).trans (congrArg (shiftHom (a t) * ·) ?_)
      exact pieceSeries_projObj s t
    refine Eq.trans ?_ ((congrArg (qSubst m) (h2.symm.trans h1)).trans (map_mul (qSubst m) _ _))
    refine Eq.trans ?_ (map_sum (qSubst m) _ _).symm
    refine Finset.sum_congr rfl fun t _ => Eq.trans ?_ (map_mul (qSubst m) _ _).symm
    exact congrArg (ψ (a t) * ·) ((h.apply_same ν s t).trans (qSubst_gram hD s t).symm)
  · intro hne
    refine mul_left_cancel₀ hd' (hfd.trans ?_)
    rw [mul_zero]
    exact Finset.sum_eq_zero fun t _ =>
      (congrArg (ψ (a t) * ·) (h.apply_of_ne p.1 ν p.2 t hne)).trans (mul_zero _)

/-- **The map of Theorem 4.38**: there is exactly one map from the Grothendieck group of a block to
the completed module that takes shifts to powers of the variable and the projective modules of
triples to their vectors. -/
theorem existsUnique_classMap (hD : D * m = C.index.natAbs) :
    ∃! κ : KTheory.GradedK0 (grading C Q D (labels C w r) ν) →+ Completion col r,
      IsClassMap col r m κ := by
  classical
  obtain ⟨Λ, h⟩ := exists_isGramPairing Q col r
  have hext {x y : Completion col r} (hs : ∀ s, Λ x ⟨ν, s⟩ = Λ y ⟨ν, s⟩)
      (hne : ∀ p : Σ ν, StendhalTriple (labels C w r) ν, p.1 ≠ ν → Λ x p = Λ y p) : x = y :=
    h.injective (funext fun ⟨μ, s⟩ => by
      by_cases hμ : μ = ν
      · subst hμ
        exact hs s
      · exact hne ⟨μ, s⟩ hμ)
  -- the vector of a projective module
  have hex (M : (GradedModuleCatB.isFGProjective
      (grading C Q D (labels C w r) ν)).FullSubcategory) : ∃ v : Completion col r,
      (∀ s, Λ v ⟨ν, s⟩ = qSubst m (dimSeries s (KTheory.SplitK0.of M))) ∧
        ∀ p : Σ ν, StendhalTriple (labels C w r) ν, p.1 ≠ ν → Λ v p = 0 := by
    let X := ShortProofs.WebsterClass.moduleObject C Q D (labels C w r)
      ((projToMod C Q D _ ν).obj M)
    obtain ⟨x, hx, -⟩ := existsUnique_isClass (col := col) ⟨m, hD.symm⟩ X
    have hx' := (h.isClass_iff hD X x).1 hx
    refine ⟨x, fun s => (hx' ν s).trans (congrArg (qSubst m) (qSeries_ext fun j => ?_)),
      fun p hp => (hx' p.1 p.2).trans ?_⟩
    · refine (ShortProofs.WebsterClass.eulerCoeff_moduleObject C Q D _ _ s j).trans ?_
      rfl
    · rw [show eulerSeries p.2 (X p.1) = 0 from qSeries_ext fun j =>
        (ShortProofs.WebsterClass.eulerCoeff_moduleObject_of_ne C Q D _ _ hp p.2 j).trans rfl]
      exact map_zero (qSubst m)
  choose v hv hv' using hex
  let κ : KTheory.GradedK0 (grading C Q D (labels C w r) ν) →+ Completion col r :=
    KTheory.SplitK0.lift v fun X Y Z e => by
      have he : (KTheory.SplitK0.of X : KTheory.GradedK0 (grading C Q D (labels C w r) ν)) =
        KTheory.SplitK0.of Y + KTheory.SplitK0.of Z := KTheory.SplitK0.of_eq_add_of_iso e.some
      refine hext (fun s => ?_) fun p hp => ?_
      · rw [map_add, Pi.add_apply, hv, hv, hv, he, map_add]
        exact map_add (qSubst m) _ _
      · rw [map_add, Pi.add_apply, hv' _ _ hp, hv' _ _ hp, hv' _ _ hp, add_zero]
  let Λp (p : Σ ν, StendhalTriple (labels C w r) ν) : Completion col r →+ QSeries :=
    (LinearMap.proj (R := QSeries) (φ := fun _ => QSeries) p ∘ₗ Λ).toAddMonoidHom
  have hκ (s) (y) : Λ (κ y) ⟨ν, s⟩ = qSubst m (dimSeries s y) := by
    have h1 : (Λp ⟨ν, s⟩).comp κ = (qSubst m).toAddMonoidHom.comp (dimSeries s) :=
      KTheory.GradedK0.hom_ext fun M => (congrArg (Λp ⟨ν, s⟩) (KTheory.SplitK0.lift_of v _ M)).trans
        (hv M s)
    exact DFunLike.congr_fun h1 y
  have hκ' (p : Σ ν, StendhalTriple (labels C w r) ν) (hp : p.1 ≠ ν) (y) : Λ (κ y) p = 0 := by
    have h1 : (Λp p).comp κ = 0 :=
      KTheory.GradedK0.hom_ext fun M => (congrArg (Λp p) (KTheory.SplitK0.lift_of v _ M)).trans
        (hv' M p hp)
    exact DFunLike.congr_fun h1 y
  refine ⟨κ, ⟨fun a y => hext (fun s => ?_) fun p hp => ?_,
    fun t => hext (fun s => ?_) fun p hp => ?_⟩,
    fun κ' hκ₁ => AddMonoidHom.ext fun y => hext (fun s => ?_) fun p hp => ?_⟩
  · refine (hκ s _).trans
      ((congrArg (qSubst m) (k0Series_T_smul _ commutesWithShifts_id s a y)).trans
        ((map_mul (qSubst m) _ _).trans (Eq.trans ?_ (congrFun (map_smul Λ _ _) _).symm)))
    exact congrArg₂ (· * ·) (qSubst_single m a 1) (hκ s y).symm
  · refine (hκ' p hp _).trans (Eq.trans ?_ (congrFun (map_smul Λ _ _) _).symm)
    exact ((congrArg (_ * ·) (hκ' p hp y)).trans (mul_zero _)).symm
  · refine (hκ s _).trans (((congrArg (qSubst m) (pieceSeries_projObj s t)).trans
      (qSubst_gram hD s t)).trans (h.apply_same ν s t).symm)
  · exact (hκ' p hp _).trans (h.apply_of_ne p.1 ν p.2 t hp).symm
  · exact ((hκ₁.apply_same h hD y ⟨ν, s⟩).1 s rfl).trans (hκ s y).symm
  · exact ((hκ₁.apply_same h hD y p).2 hp).trans (hκ' p hp y).symm

end ClassMap

/-- If the product with a nonzero series vanishes in low degrees, so does the other factor. -/
theorem coeff_eq_zero_of_mul {d f : QSeries} (hd : d ≠ 0) {J : ℤ}
    (h : ∀ j ≤ J, QSeries.coeff (d * f) j = 0) (j : ℤ)
    (hj : (d : LaurentSeries ℤ).order + j ≤ J) : QSeries.coeff f j = 0 := by
  by_contra hne
  have h1 : (f : LaurentSeries ℤ).order ≤ j := HahnSeries.order_le_of_coeff_ne_zero hne
  have h2 : (d * f : LaurentSeries ℤ).coeff
        ((d : LaurentSeries ℤ).order + (f : LaurentSeries ℤ).order) =
      (d : LaurentSeries ℤ).leadingCoeff * (f : LaurentSeries ℤ).leadingCoeff :=
    HahnSeries.coeff_mul_order_add_order _ _
  have h3 := h _ ((add_le_add_right h1 _).trans hj)
  refine mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 hd) (HahnSeries.leadingCoeff_ne_zero.2 ?_)
    (h2.symm.trans h3)
  rintro rfl
  exact hne rfl

/-- A linear form on the completed module is, up to a factor, a combination of values of the
pairing. -/
theorem IsGramPairing.exists_mul_apply_eq (h : IsGramPairing Q Λ)
    (φ : Module.Dual QSeries (Completion col r)) :
    ∃ d : QSeries, d ≠ 0 ∧ ∃ (F : Finset (Σ ν, StendhalTriple (labels C w r) ν)) (c : F → QSeries),
      ∀ x, d * φ x = ∑ p : F, c p * Λ x p := by
  classical
  have : IsDomain QSeries := inferInstanceAs (IsDomain (LaurentSeries ℤ))
  have : Module.Free QSeries (Completion col r) := inferInstanceAs (Module.Free QSeries
    (QSeries ⊗[ℤ[T;T⁻¹]] (RibbonDiagramB.obj (rowObj col.obj r)).obj.V))
  have : Module.Finite QSeries (Completion col r) := inferInstanceAs (Module.Finite QSeries
    (QSeries ⊗[ℤ[T;T⁻¹]] (RibbonDiagramB.obj (rowObj col.obj r)).obj.V))
  let b := Module.Free.chooseBasis QSeries (Completion col r)
  choose a hfin ha using fun j => exists_eq_finsum_projectiveVector col r (b j)
  let F : Finset (Σ ν, StendhalTriple (labels C w r) ν) :=
    (Finset.univ.biUnion fun j => (hfin j).toFinset).sigma fun _ => Finset.univ
  have hF (p) (hp : p ∉ F) (j) : Λ (b j) p = 0 := by
    rw [ha j]
    refine (h.apply_finsum (a j) (hfin j) p.1 p.2).trans (Finset.sum_eq_zero fun t _ => ?_)
    have h0 : a j p.1 t = 0 := by
      by_contra h0
      exact hp (Finset.mem_sigma.2 ⟨Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j,
        (hfin j).mem_toFinset.2 ⟨t, h0⟩⟩, Finset.mem_univ _⟩)
    rw [h0, zero_mul]
  obtain ⟨d, hd, c, hc⟩ := exists_ne_zero_mul_eq_sum (fun (p : F) j => Λ (b j) p) (fun j => φ (b j))
    fun a ha => by
      have h0 : ∑ j, a j • b j = 0 := h.injective (funext fun p => by
        rw [map_zero, map_sum, Finset.sum_apply]
        by_cases hp : p ∈ F
        · refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (ha ⟨p, hp⟩)
          rw [map_smul]
          rfl
        · refine Finset.sum_eq_zero fun j _ => ?_
          rw [map_smul]
          exact (congrArg (a j * ·) (hF p hp j)).trans (mul_zero _))
      have h1 := congrArg φ h0
      rw [map_sum, map_zero] at h1
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
      rw [map_smul]
      rfl
  refine ⟨d, hd, F, c, fun x => ?_⟩
  have key : d • φ = ∑ p : F, c p • (LinearMap.proj (R := QSeries) (φ := fun _ => QSeries)
      (p : Σ ν, StendhalTriple (labels C w r) ν) ∘ₗ Λ) := b.ext fun j => by
    refine (hc j).trans ?_
    rw [LinearMap.sum_apply]
    rfl
  refine (LinearMap.congr_fun key x).trans ?_
  rw [LinearMap.sum_apply]
  rfl

/-- If the pairings of finite sums agree in low degrees with those of an element, the sum converges
to the element coefficient by coefficient. -/
theorem IsGramPairing.hasSum (h : IsGramPairing Q Λ) {ι : Type*} {y : ι → Completion col r}
    {x : Completion col r} (hy : ∀ p J, ∃ S₀ : Finset ι, ∀ S, S₀ ⊆ S → ∀ j ≤ J,
      QSeries.coeff (Λ (∑ i ∈ S, y i) p) j = QSeries.coeff (Λ x p) j)
    (φ : Module.Dual QSeries (Completion col r)) (j : ℤ) :
    HasSum (fun i => QSeries.coeff (φ (y i)) j) (QSeries.coeff (φ x) j) := by
  classical
  obtain ⟨d, hd, F, c, hc⟩ := h.exists_mul_apply_eq φ
  obtain ⟨B, hB⟩ := exists_forall_coeff_eq_zero c
  choose S₀ hS₀ using fun p => hy p ((d : LaurentSeries ℤ).order + j - B)
  refine tendsto_const_nhds.congr' ?_
  rw [SummationFilter.unconditional_filter]
  refine Filter.eventually_atTop.2 ⟨F.biUnion S₀, fun S hS => ?_⟩
  have hz : QSeries.coeff (φ (x - ∑ i ∈ S, y i)) j = 0 :=
    coeff_eq_zero_of_mul hd (fun l hl => by
      rw [hc, coeff_finsetSum]
      refine Finset.sum_eq_zero fun p _ => ?_
      refine (coeff_mul_congr (g' := 0) (hB p) fun l' hl' => ?_).trans (by rw [mul_zero]; rfl)
      rw [map_sub]
      refine (map_sub (coeffHom l') _ _).trans (sub_eq_zero.2 (Eq.symm ?_))
      exact hS₀ p S ((Finset.subset_biUnion_of_mem S₀ p.2).trans hS) l' (by omega)) j le_rfl
  rw [map_sub, map_sum] at hz
  refine (sub_eq_zero.1 ((map_sub (coeffHom j) _ _).symm.trans hz)).trans ?_
  exact map_sum (coeffHom j) _ _

/-- The class in the Grothendieck group of a block of a term of a complex of projective modules. -/
abbrev termClass {ν : Multiset I} {P : Cplx C Q D (labels C w r) ν} (hP : IsProjectiveCplx P)
    (i : ℤ) : KTheory.GradedK0 (grading C Q D (labels C w r) ν) :=
  KTheory.GradedK0.of (P.obj.X i).obj
    ⟨(isFiniteDimensional_iff_finite _).1 (P.obj.X i).property, (projective_iff _).1 (hP i)⟩

/-- **The class of an object is the alternating sum of a projective resolution.** Let `κ` be the
maps of Theorem 4.38 from the Grothendieck groups of the blocks to the completed module, and let `P`
be a complex of projective modules of `C↑` in each block that is isomorphic to `X` in the derived
category. Then `x` is the class of `X` exactly when it is the sum of the `(-1) ^ i κ [P^i]` over all
blocks and all `i`: for every linear form each coefficient is the sum of those of the terms, of
which only finitely many are not zero. -/
theorem isClass_iff_hasSum (hD : D * m = C.index.natAbs)
    {κ : ∀ ν, KTheory.GradedK0 (grading C Q D (labels C w r) ν) →+ Completion col r}
    (hκ : ∀ ν, IsClassMap col r m (κ ν)) {X : Cat C Q D (labels C w r)}
    {P : ∀ ν, Cplx C Q D (labels C w r) ν} (hP : ∀ ν, IsProjectiveCplx (P ν))
    (e : ∀ ν, (scaledQuasiIso C Q D (labels C w r) ν).Q.obj (P ν) ≅ X ν) (x : Completion col r) :
    IsClass Q D col X x ↔ ∀ (φ : Module.Dual QSeries (Completion col r)) (j : ℤ),
      HasSum (fun p : Multiset I × ℤ =>
        (p.2.negOnePow : ℤ) * QSeries.coeff (φ (κ p.1 (termClass (hP p.1) p.2))) j)
        (QSeries.coeff (φ x) j) := by
  classical
  obtain ⟨Λ, h⟩ := exists_isGramPairing Q col r
  let y : Multiset I × ℤ → Completion col r := fun p =>
    (p.2.negOnePow : ℤ) • κ p.1 (termClass (hP p.1) p.2)
  have hy (φ : Module.Dual QSeries (Completion col r)) (j : ℤ) (p : Multiset I × ℤ) :
      QSeries.coeff (φ (y p)) j =
        (p.2.negOnePow : ℤ) * QSeries.coeff (φ (κ p.1 (termClass (hP p.1) p.2))) j := by
    refine (congrArg (QSeries.coeff · j) (map_zsmul φ _ _)).trans ?_
    exact coeff_zsmul _ _ _
  have hsum {x : Completion col r} (hx : IsClass Q D col X x)
      (φ : Module.Dual QSeries (Completion col r)) (j : ℤ) :
      HasSum (fun p => QSeries.coeff (φ (y p)) j) (QSeries.coeff (φ x) j) := by
    refine h.hasSum (fun p J => ?_) φ j
    obtain ⟨μ, s⟩ := p
    obtain ⟨S₀, hS₀⟩ := exists_coeff_eulerSeries_eq_sum s (P μ) |J|
    refine ⟨S₀.image (Prod.mk μ), fun S hS j hj => ?_⟩
    have hinj : Function.Injective (Prod.mk μ : ℤ → Multiset I × ℤ) := Prod.mk_right_injective μ
    have hS' : S₀ ⊆ S.preimage (Prod.mk μ) hinj.injOn := fun i hi =>
      Finset.mem_preimage.2 (hS (Finset.mem_image_of_mem _ hi))
    have h1 : Λ (∑ p ∈ S, y p) ⟨μ, s⟩ = qSubst m (∑ i ∈ S.preimage (Prod.mk μ) hinj.injOn,
        (i.negOnePow : ℤ) • pieceSeries s ((P μ).obj.X i)) := by
      rw [map_sum, Finset.sum_apply, ← Finset.sum_preimage (Prod.mk μ) S hinj.injOn
        (fun p => Λ (y p) ⟨μ, s⟩) fun p _ hp => ?_]
      · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (map_sum (qSubst m) _ _).symm
        refine (congrFun (map_zsmul Λ _ _) _).trans (Eq.trans ?_ (map_zsmul (qSubst m) _ _).symm)
        exact congrArg ((i.negOnePow : ℤ) • ·)
          (((hκ μ).apply_same h hD (termClass (hP μ) i) ⟨μ, s⟩).1 s rfl)
      · have hne : μ ≠ p.1 := fun h0 => hp ⟨p.2, by rw [h0]⟩
        refine (congrFun (map_zsmul Λ _ _) _).trans ?_
        exact (congrArg ((p.2.negOnePow : ℤ) • ·)
          (((hκ p.1).apply_same h hD (termClass (hP p.1) p.2) ⟨μ, s⟩).2 hne)).trans (smul_zero _)
    rw [h1, (h.isClass_iff hD X x).1 hx μ s]
    by_cases hm : (m : ℤ) ∣ j
    · obtain ⟨i, rfl⟩ := hm
      have hi : i ≤ |J| := by
        have hm : (1 : ℤ) ≤ m := by exact_mod_cast NeZero.one_le
        rcases le_or_gt i 0 with h0 | h0
        · exact h0.trans (abs_nonneg J)
        · exact ((le_mul_of_one_le_left h0.le hm).trans hj).trans (le_abs_self J)
      refine (coeff_qSubst_mul m _ i).trans (Eq.trans ?_ (coeff_qSubst_mul m _ i).symm)
      exact (hS₀ _ hS' i hi).symm.trans (eulerCoeff_congr s (e μ) i)
    · exact (coeff_qSubst_eq_zero m _ hm).trans (coeff_qSubst_eq_zero m _ hm).symm
  constructor
  · intro hx φ j
    simpa only [hy] using hsum hx φ j
  · intro hx
    obtain ⟨z, hz, -⟩ := existsUnique_isClass (col := col) ⟨m, hD.symm⟩ X
    have h0 (φ : Module.Dual QSeries (Completion col r)) : φ x = φ z := qSeries_ext fun j =>
      (hx φ j).unique (by simpa only [hy] using hsum hz φ j)
    have : Module.Free QSeries (Completion col r) := inferInstanceAs (Module.Free QSeries
      (QSeries ⊗[ℤ[T;T⁻¹]] (RibbonDiagramB.obj (rowObj col.obj r)).obj.V))
    let b := Module.Free.chooseBasis QSeries (Completion col r)
    have hxz : x = z := b.ext_elem fun i => h0 (b.coord i)
    exact hxz ▸ hz

omit [DecidableEq I] in
/-- **Every object has a projective resolution**: it is isomorphic to a complex of projective
modules of `C↑` in each block. -/
theorem exists_projectiveResolution (hC : C.IsFiniteType) {ls : Fin n → I → ℕ} (X : Cat C Q D ls) :
    ∃ P : ∀ ν, Cplx C Q D ls ν, (∀ ν, IsProjectiveCplx (P ν)) ∧
      ∀ ν, Nonempty ((scaledQuasiIso C Q D ls ν).Q.obj (P ν) ≅ X ν) := by
  have h (ν) : ∃ P : Cplx C Q D ls ν, IsProjectiveCplx P ∧
      Nonempty ((scaledQuasiIso C Q D ls ν).Q.obj P ≅ X ν) := by
    let W := scaledQuasiIso C Q D ls ν
    obtain ⟨K, hK⟩ := (Localization.Construction.objEquiv W).surjective (X ν)
    obtain ⟨P, ε, hP, hε⟩ :=
      exists_resolution_cplx C Q D ls ν (hasUpperResolutions_of_isFiniteType hC ls ν) K
    have := Localization.inverts W.Q W ε ((scaledQuasiIso_iff C Q D ls ν ε).2 hε)
    exact ⟨P, hP, ⟨asIso (W.Q.map ε) ≪≫ eqToIso hK⟩⟩
  choose P hP e using h
  exact ⟨P, hP, e⟩

/-- The class of an object as the source takes it: the object is isomorphic to a complex `P` of
graded projective modules of `C↑`, and `x` is the alternating sum of the classes of the terms `P^i`,
taken in the completed module by the maps of Theorem 4.38. The sum converges coefficient by
coefficient. -/
def IsResolutionClass (X : Cat C Q D (labels C w r)) (x : Completion col r) : Prop :=
  ∃ (κ : ∀ ν, KTheory.GradedK0 (grading C Q D (labels C w r) ν) →+ Completion col r)
    (P : ∀ ν, Cplx C Q D (labels C w r) ν) (hP : ∀ ν, IsProjectiveCplx (P ν)),
    (∀ ν, IsClassMap col r (C.index.natAbs / D) (κ ν)) ∧
    (∀ ν, Nonempty ((scaledQuasiIso C Q D (labels C w r) ν).Q.obj (P ν) ≅ X ν)) ∧
    ∀ (φ : Module.Dual QSeries (Completion col r)) (j : ℤ),
      HasSum (fun p : Multiset I × ℤ =>
        (p.2.negOnePow : ℤ) * QSeries.coeff (φ (κ p.1 (termClass (hP p.1) p.2))) j)
        (QSeries.coeff (φ x) j)

/-- **`IsClass` is the class of the source**, for degrees in units of `1 / D` with `D` a divisor of
the determinant of the Cartan matrix. -/
theorem isClass_iff_isResolutionClass (hD : D ∣ C.index.natAbs) {X : Cat C Q D (labels C w r)}
    {x : Completion col r} : IsClass Q D col X x ↔ IsResolutionClass X x := by
  obtain ⟨m, hm⟩ := hD
  have hm0 : C.index.natAbs / D = m := by rw [hm, Nat.mul_div_cancel_left m (NeZero.pos D)]
  have : NeZero m := ⟨fun h0 => Int.natAbs_ne_zero.2 (C.index_ne_zero hC) (by
    rw [hm, h0, mul_zero])⟩
  constructor
  · intro hx
    obtain ⟨P, hP, e⟩ := exists_projectiveResolution hC X
    choose κ hκ _ using fun ν =>
      existsUnique_classMap (Q := Q) (col := col) (r := r) (ν := ν) hm.symm
    exact ⟨κ, P, hP, hm0 ▸ hκ, e, (isClass_iff_hasSum hm.symm hκ hP (fun ν => (e ν).some) x).1 hx⟩
  · rintro ⟨κ, P, hP, hκ, e, hx⟩
    rw [hm0] at hκ
    exact (isClass_iff_hasSum hm.symm hκ hP (fun ν => (e ν).some) x).2 hx

end FurtherNotions.WebsterClass

end
