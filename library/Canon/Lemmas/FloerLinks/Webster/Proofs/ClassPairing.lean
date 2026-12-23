import Canon.Lemmas.FloerLinks.Webster.Proofs.ClassLattice
import Canon.Lemmas.FloerLinks.Webster.ClassFactorGram
import Canon.Lemmas.FloerLinks.Webster.ClassTensorGram
import Canon.Lemmas.FloerLinks.Webster.ClassUnique
import Canon.Lemmas.FloerLinks.Webster.CompletionBasis
import Canon.Lemmas.FloerLinks.Webster.DerivedSpan
import Canon.Lemmas.FloerLinks.Webster.Proofs.ClassCoefficients
import Canon.Lemmas.QuantumGroup.RestrictedBaseChange

/-!
# Classes exist, are unique and exhaust the completed module

By Webster's Theorem 4.38 the graded dimensions `gram` are the values of the twisted form on the
standard vectors, and over the Laurent series in `q^(-1/D)` this form is unimodular on a basis of
the completed module in which the vector of a triple has the specialised coordinates of its
standard vector. So the pairing with the idempotents is an injective linear map on the completed
module, and a combination of the vectors of the triples and its graded dimensions determine each
other.

## Main results

* `FloerLinks.Webster.exists_gramPairing`: the pairing with the idempotents.
* `FloerLinks.Webster.vectorsSeparated`, `FloerLinks.Webster.gramCompatible`
* `FloerLinks.Webster.hasClasses`
-/

noncomputable section

universe u v

open scoped TensorProduct DirectSum LaurentPolynomial RatFunc

namespace FloerLinks.Webster

open KLR KLR.CupCap KLR.TensorProductAlgebra FoamCat.Webster QuantumGroup
  QuantumGroup.RestrictedUq QuantumGroup.IntegrableModule

/-- Vectors over a domain that span after one embedding have only the trivial orthogonal after
another. -/
theorem eq_zero_of_forall_sum_mul_eq_zero {R A ι κ : Type*} [CommRing R] [IsDomain R] [CommRing A]
    [IsDomain A] [Fintype κ] (φ ψ : R →+* A) (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) (c : ι → κ → R)
    (hc : Submodule.span A (Set.range fun p j => φ (c p j)) = ⊤) (y : κ → A)
    (hy : ∀ p, ∑ j, ψ (c p j) * y j = 0) : y = 0 := by
  classical
  choose F hFsub hF using fun j : κ => Submodule.mem_span_finite_of_mem_span
    (hc.ge (Submodule.mem_top (x := (Pi.single j 1 : κ → A))))
  choose g hg using fun (j : κ) (z : F j) => hFsub j z.2
  let U : (Σ j, F j) → κ → R := fun i => c (g i.1 i.2)
  have hker : ∀ v : κ → R, (∀ i, ∑ j, v j * U i j = 0) → ∀ j₀, v j₀ = 0 := fun v hv j₀ => hφ (by
    let f : (κ → A) →ₗ[A] A := ∑ j, φ (v j) • LinearMap.proj j
    have h0 : f (Pi.single j₀ 1) = 0 := by
      refine LinearMap.mem_ker.1 (Submodule.span_le.2 (fun z hz => ?_) (hF j₀))
      have hz' : _ = z := hg j₀ ⟨z, hz⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← hz']
      simpa [f, U] using congrArg φ (hv ⟨j₀, z, hz⟩)
    simpa [f, Pi.single_apply] using h0)
  funext j₀
  obtain ⟨d, hd, u, hu⟩ := exists_ne_zero_mul_eq_sum U (Pi.single j₀ 1) fun v hv =>
    Finset.sum_eq_zero fun j _ => by rw [hker v hv j, zero_mul]
  have h : ψ d * y j₀ = ∑ i, ψ (u i) * ∑ j, ψ (U i j) * y j :=
    calc ψ d * y j₀ = ∑ j, ψ (d * (Pi.single j₀ 1 : κ → R) j) * y j := by
          rw [Finset.sum_eq_single j₀ (fun j _ hne => by rw [Pi.single_eq_of_ne hne, mul_zero,
            map_zero, zero_mul]) fun h => absurd (Finset.mem_univ j₀) h, Pi.single_eq_same,
            mul_one]
      _ = ∑ i, ψ (u i) * ∑ j, ψ (U i j) * y j := by
        simp only [hu, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
  rw [Finset.sum_eq_zero fun i _ => by rw [hy, mul_zero]] at h
  exact (mul_eq_zero.1 h).resolve_left fun hd' => hd (hψ (hd'.trans (map_zero ψ).symm))

variable (D : ℕ) [NeZero D]

/-- The second map to series is injective on Laurent polynomials. -/
theorem barSeriesHom_laurentToBar_injective :
    Function.Injective fun a : laurentSubalgebra ℤ ℚ => barSeriesHom D (laurentToBar a) :=
  fun _ _ h => Subtype.ext
    (ratFuncBar.injective (congrArg Subtype.val (seriesHom_injective D h)))

variable {D} {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  (col : Colouring C hC hN S.q w) {n : ℕ}

/-- The specialisation at the parameter, read among the series, is the map of the variable in
which the form is antilinear. -/
theorem algebraMap_specializationHom (hD : (D : ℤ) = C.index) (a : laurentSubalgebra ℤ ℚ) :
    algebraMap ℤ[T;T⁻¹] QSeries (specializationHom ℤ[T;T⁻¹] S.q a) =
      barSeriesHom D (laurentToBar a) := by
  have h : ((Units.map (algebraMap ℤ[T;T⁻¹] QSeries).toMonoidHom S.q : QSeriesˣ) : QSeries) =
      algebraMap ℤ[T;T⁻¹] QSeries (LaurentPolynomial.T D) := by
    rw [Units.coe_map, hD, ← stData_q_eq_T S]
    rfl
  rw [barSeriesHom_laurentToBar D h]
  exact RingHom.congr_fun (comp_specializationHom (algebraMap ℤ[T;T⁻¹] QSeries) S.q) a

/-- **The pairing with the idempotents**: an injective linear map on the completed module that
takes the vector of a triple to its graded dimensions. -/
theorem exists_gramPairing (hD : (D : ℤ) = C.index) (r : Fin n → (I → ℕ) × Bool) :
    ∃ Λ : Completion col r →ₗ[QSeries]
        ((Σ ν, StendhalTriple (labels C w r) ν) → QSeries),
      Function.Injective Λ ∧
      (∀ (ν : Multiset I) (s t : StendhalTriple (labels C w r) ν),
        Λ ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) ⟨ν, s⟩ =
          gram C Q D (labels C w r) s t) ∧
      ∀ (ν μ : Multiset I) (s : StendhalTriple (labels C w r) ν)
        (t : StendhalTriple (labels C w r) μ), ν ≠ μ →
        Λ ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) ⟨ν, s⟩ = 0 := by
  classical
  have : IsDomain QSeries := inferInstanceAs (IsDomain (LaurentSeries ℤ))
  obtain ⟨η, -, hmem, honto, -, hstd, hint, hgram, hzero⟩ :=
    exists_classLattice C Q D (labels C w r)
  choose N e deg hspan hdeg hlint horth using fun m =>
    exists_basis_orthonormal_at_zero C (labels C w r m) hC
  obtain ⟨B, hB⟩ := exists_completionBasis col r e deg hdeg hspan
  let b := Basis.piTensorProduct e
  have hL : Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range b) =
      Carrier.piTensorIntegralForm C (labels C w r) :=
    span_range_piTensorBasis C (labels C w r) e hspan
  -- the matrix of the form, read among the series
  have hG : ∀ J K, twistedGram C (labels C w r) e J K ∈ integerExpansion := fun J K => by
    obtain ⟨x, hx⟩ := honto _ (hL.le (Submodule.subset_span (Set.mem_range_self J)))
    obtain ⟨y, hy⟩ := honto _ (hL.le (Submodule.subset_span (Set.mem_range_self K)))
    show Carrier.twistedShapovalov C (labels C w r) (b J) (b K) ∈ integerExpansion
    rw [← hx, ← hy]
    exact hint x y
  let M : Matrix (∀ m, Fin (N m)) (∀ m, Fin (N m)) integerExpansion :=
    Matrix.of fun J K => ⟨_, hG J K⟩
  have hM : IsUnit M.det := by
    have h : (M.det : RatFunc ℚ) = (twistedGram C (labels C w r) e).det :=
      integerExpansion.subtype.map_det M
    have h1 := isOnePlusExpansion_det_gram C (labels C w r) e deg hdeg hlint horth
    exact IsUnit.of_mul_eq_one ⟨_, h1.inv.mem_integerExpansion⟩ (Subtype.ext (by
      rw [Subring.coe_mul, h, mul_inv_cancel₀ h1.ne_zero]
      rfl))
  let G : Matrix (∀ m, Fin (N m)) (∀ m, Fin (N m)) QSeries := (seriesHom D).mapMatrix M
  have hGu : IsUnit G.det := by
    rw [show G.det = seriesHom D M.det from ((seriesHom D).map_det M).symm]
    exact hM.map _
  -- the coordinates of the standard vectors
  have hc' : ∀ (p : Σ ν, StendhalTriple (labels C w r) ν) J,
      b.repr (Carrier.standardVector C (labels C w r) p.2) J ∈ laurentSubalgebra ℤ ℚ := by
    intro p J
    have h := hL.ge (hstd p.1 p.2 ▸ hmem (DirectSum.of
      (fun ν => KTheory.GradedK0 (plainGrading C Q _ ν)) p.1
      (K0.projClass C.pairing (fun i => (C.d i : ℤ)) Q _ p.2)))
    obtain ⟨a, ha⟩ := (b.mem_span_iff_repr_mem (laurentSubalgebra ℤ ℚ) _).1 h J
    exact ha ▸ a.2
  let c : (Σ ν, StendhalTriple (labels C w r) ν) → (∀ m, Fin (N m)) → laurentSubalgebra ℤ ℚ :=
    fun p J => ⟨_, hc' p J⟩
  let sh : laurentSubalgebra ℤ ℚ →+* QSeries := (seriesHom D).comp
    (Subring.inclusion (S := (laurentSubalgebra ℤ ℚ).toSubring)
      fun _ ha => mem_integerExpansion_of_mem_laurentSubalgebra ha)
  let β : laurentSubalgebra ℤ ℚ →+* QSeries := (barSeriesHom D).comp laurentToBar
  have hrepr : ∀ p : Σ ν, StendhalTriple (labels C w r) ν,
      B.equivFun ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r p.2 : Completion col r) =
        fun J => β (c p J) :=
    fun p => by
    rw [hB p.2 (c p) fun J => rfl]
    simp only [algebraMap_specializationHom hD]
    exact B.equivFun.apply_symm_apply (fun J => β (c p J)) ▸ congrArg B.equivFun
      (B.equivFun_symm_apply fun J => β (c p J)).symm
  let Λ : Completion col r →ₗ[QSeries] ((Σ ν, StendhalTriple (labels C w r) ν) → QSeries) :=
    LinearMap.pi fun p =>
      (∑ J, sh (c p J) • LinearMap.proj (R := QSeries) J) ∘ₗ G.mulVecLin ∘ₗ B.equivFun.toLinearMap
  have hΛ : ∀ x p, Λ x p = ∑ J, sh (c p J) * G.mulVec (B.equivFun x) J := fun x p => by
    simp [Λ]
  -- the value at the vector of a triple
  let a : (Σ ν, StendhalTriple (labels C w r) ν) → (Σ ν, StendhalTriple (labels C w r) ν) →
      integerExpansion := fun p p' => ∑ J,
    ⟨(c p J : RatFunc ℚ), mem_integerExpansion_of_mem_laurentSubalgebra (c p J).2⟩ *
      ∑ K, M J K * ⟨ratFuncBar (laurentToBar (c p' K) : RatFunc ℚ), (laurentToBar (c p' K)).2⟩
  have hval : ∀ p p',
      Λ ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r p'.2 : Completion col r) p =
        seriesHom D (a p p') := fun p p' => by
    refine (hΛ _ p).trans ?_
    refine (congrArg (fun y => ∑ J, sh (c p J) * G.mulVec y J) (hrepr p')).trans ?_
    simp only [a, map_sum, map_mul, Matrix.mulVec, dotProduct]
    rfl
  have ha : ∀ p p', (a p p' : RatFunc ℚ) = Carrier.twistedShapovalov C (labels C w r)
      (Carrier.standardVector C (labels C w r) p.2)
      (Carrier.standardVector C (labels C w r) p'.2) := fun p p' => by
    conv_rhs => rw [← b.sum_repr (Carrier.standardVector C (labels C w r) p.2)]
    simp only [a, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, map_sum, LinearMap.sum_apply,
      map_smul, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun J _ => congrArg₂ (· * ·) rfl ?_
    conv_rhs => rw [← b.sum_repr (Carrier.standardVector C (labels C w r) p'.2)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [LinearMap.map_smulₛₗ, smul_eq_mul, mul_comm]
    rfl
  refine ⟨Λ, ?_, fun ν s t => ?_, fun ν μ s t hne => ?_⟩
  rotate_left
  · rw [hval ⟨ν, s⟩ ⟨ν, t⟩]
    exact hgram ν s t _ (ha ⟨ν, s⟩ ⟨ν, t⟩)
  · rw [hval ⟨ν, s⟩ ⟨μ, t⟩, show a ⟨ν, s⟩ ⟨μ, t⟩ = 0 from
      Subtype.ext ((ha ⟨ν, s⟩ ⟨μ, t⟩).trans (hzero ν μ s t hne)), map_zero]
  refine (injective_iff_map_eq_zero Λ).2 fun x hx => ?_
  have hspanβ : Submodule.span QSeries (Set.range fun p J => β (c p J)) = ⊤ := by
    have h := congrArg (Submodule.map B.equivFun.toLinearMap) (span_projectiveVector_eq_top col r)
    refine (congrArg (fun F => Submodule.span QSeries (Set.range F)) (funext hrepr)).symm.trans
      ((congrArg (Submodule.span QSeries) (Set.range_comp' B.equivFun _)).trans ?_)
    refine (Submodule.map_span B.equivFun.toLinearMap _).symm.trans (h.trans ?_)
    exact (Submodule.map_top _).trans B.equivFun.range
  have hy := eq_zero_of_forall_sum_mul_eq_zero β sh (barSeriesHom_laurentToBar_injective D)
    (fun u v huv => Subtype.ext (congrArg (fun z : integerExpansion => (z : RatFunc ℚ))
      (seriesHom_injective D huv)))
    c hspanβ (G.mulVec (B.equivFun x)) fun p => (hΛ x p).symm.trans (congrFun hx p)
  have h := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det G).2 hGu)
  exact B.equivFun.injective ((h (hy.trans (Matrix.mulVec_zero G).symm)).trans (map_zero _).symm)

/-- A coefficient times the vector of a triple. -/
theorem tmul_projectiveVector (r : Fin n → (I → ℕ) × Bool) {ν : Multiset I}
    (t : StendhalTriple (labels C w r) ν) (a : QSeries) :
    (a ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) =
      a • ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) :=
  ((TensorProduct.smul_tmul' a (1 : QSeries) _).trans (by rw [smul_eq_mul, mul_one])).symm

/-- The value of a linear map at a combination of the vectors of the triples of a block. -/
theorem apply_sum_tmul_projectiveVector {r : Fin n → (I → ℕ) × Bool} {κ : Type*}
    (Λ : Completion col r →ₗ[QSeries] κ → QSeries) {ν : Multiset I}
    (a : StendhalTriple (labels C w r) ν → QSeries) (p : κ) :
    Λ (∑ t, (a t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r)) p =
      ∑ t, a t *
        Λ ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) p :=
  (congrFun ((map_sum Λ _ _).trans (Finset.sum_congr rfl fun t _ =>
      (congrArg Λ (tmul_projectiveVector col r t (a t))).trans (map_smul Λ _ _))) p).trans
    (Finset.sum_apply p _ _)

/-- **A combination without graded dimensions has no vector.** -/
theorem vectorsSeparated (hD : (D : ℤ) = C.index) (r : Fin n → (I → ℕ) × Bool) :
    VectorsSeparated Q D col r := fun ν a ha => by
  classical
  obtain ⟨Λ, hinj, hsame, hne⟩ := exists_gramPairing Q col hD r
  refine hinj ((funext fun ⟨μ, s⟩ => ?_).trans (map_zero Λ).symm)
  refine (apply_sum_tmul_projectiveVector col Λ a _).trans ?_
  by_cases h : μ = ν
  · subst h
    exact (Finset.sum_congr rfl fun t _ => congrArg (a t * ·) (hsame μ s t)).trans (ha s)
  · exact Finset.sum_eq_zero fun t _ => (congrArg (a t * ·) (hne μ ν s t h)).trans (mul_zero _)

/-- **The graded dimensions of a combination depend only on its vector.** -/
theorem gramCompatible (hD : (D : ℤ) = C.index) (r : Fin n → (I → ℕ) × Bool) :
    GramCompatible Q D col r := fun ν a ha s => by
  obtain ⟨Λ, -, hsame, -⟩ := exists_gramPairing Q col hD r
  refine (Finset.sum_congr rfl fun t _ => congrArg (a t * ·) (hsame ν s t).symm).trans ?_
  refine (apply_sum_tmul_projectiveVector col Λ a ⟨ν, s⟩).symm.trans ?_
  exact congrFun ((congrArg Λ ha).trans (map_zero Λ)) _

/-- **The vectors of the triples generate the completed module.** -/
theorem exists_eq_finsum_projectiveVector (r : Fin n → (I → ℕ) × Bool) (x : Completion col r) :
    ∃ a : ∀ ν : Multiset I, StendhalTriple (labels C w r) ν → QSeries,
      {ν | ∃ t, a ν t ≠ 0}.Finite ∧
      x = ∑ᶠ ν, ∑ᶠ t, (a ν t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) := by
  classical
  obtain ⟨f, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1
    ((span_projectiveVector_eq_top col r).ge (Submodule.mem_top (x := x)))
  refine ⟨fun ν t => f ⟨ν, t⟩, (f.support.image Sigma.fst).finite_toSet.subset
    fun ν ⟨t, ht⟩ => Finset.mem_image.2 ⟨⟨ν, t⟩, Finsupp.mem_support_iff.2 ht, rfl⟩, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s := f.support.image Sigma.fst) fun ν hν => by
    by_contra h
    refine hν (finsum_eq_zero_of_forall_eq_zero fun t => ?_)
    have h0 : f ⟨ν, t⟩ = 0 := Finsupp.notMem_support_iff.1 fun hs =>
      h (Finset.mem_image.2 ⟨_, hs, rfl⟩)
    show (f ⟨ν, t⟩ ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) = 0
    rw [h0]
    exact TensorProduct.zero_tmul _ _]
  simp only [finsum_eq_sum_of_fintype]
  refine (Finset.sum_subset (s₁ := f.support)
    (s₂ := (f.support.image Sigma.fst).sigma fun _ => Finset.univ) (fun p hp => Finset.mem_sigma.2
      ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩) fun p _ hp => ?_).trans
    ((Finset.sum_sigma _ _ _).trans (Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl
      fun t _ => (tmul_projectiveVector col r t (f ⟨ν, t⟩)).symm))
  exact (congrArg (fun z : QSeries => z • _) (Finsupp.notMem_support_iff.1 hp)).trans
    (zero_smul QSeries _)

/-- **Every object has exactly one class, every element is a class and classes add up on exact
triangles**, for the degrees in units of the determinant of the Cartan matrix. -/
theorem hasClasses (hD : (D : ℤ) = C.index) : HasClasses k Q D col :=
  hasClasses_of_inputs Q D col hD (fun r => vectorsSeparated Q col hD r)
    (fun _ X => exists_eulerSeries_eq_finite_sum_gram hC X)
    fun r x => exists_eq_finsum_projectiveVector col r x

end FloerLinks.Webster
