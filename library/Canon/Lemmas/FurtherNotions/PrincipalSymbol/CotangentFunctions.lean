import Canon.Lemmas.FurtherNotions.PrincipalSymbol.Commutator
import Canon.Lemmas.RingTheory.SmoothReduced
import Canon.Lemmas.SatakeTheory.DModuleFoundations.CotangentVectors
import Canon.Lemmas.Unicity.Density

/-!
# Principal symbols as functions on the cotangent bundle

For an affine open `U` of a smooth scheme over an algebraically closed field of characteristic zero
the graded ring `gr D_X(U)` is the ring of regular functions on the cotangent bundle `T*U`. The
principal symbol of an operator `P` of order at most `p` is the function whose value at a cotangent
vector `df(x)` is `(1 / p!) σ_p(P)(f, …, f)(x)`, with the iterated commutator
`σ_p(P)(f₁, …, f_p) = [… [[P, f₁], f₂] …, f_p]`.

## Main results

* `FurtherNotions.PrincipalSymbol.generatedSymbols_eq_top`: functions and vector fields generate
  `gr D_X(U)`.
* `FurtherNotions.PrincipalSymbol.symbolRingEquiv`: `gr D_X(U)` as the regular functions on `T*U`.
* `FurtherNotions.PrincipalSymbol.symbolRingEquiv_principalSymbol`: the principal symbol as a function.
-/

universe u

noncomputable section

namespace FurtherNotions.PrincipalSymbol

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry TopologicalSpace

attribute [local instance] sectionsAlgebra operatorsRing symbolRingCommRing

section Graded

variable {D : Type u} {B : Type*} [Ring D] [CommRing B] {F : ℕ → AddSubgroup D}
  (hF : IsCommutatorFiltration F) (s : ℕ → D →+ B)

/-- The sum of the values of the maps `s p` on the coefficients of a polynomial. -/
def coefficientSum : Polynomial D →+ B where
  toFun f := f.sum fun p P => s p P
  map_zero' := Polynomial.sum_zero_index _
  map_add' f g := Polynomial.sum_add_index f g _ (fun _ => map_zero _) fun _ _ _ => map_add _ _ _

/-- A monomial of degree `p` has the value of `s p` on its coefficient as its sum. -/
theorem coefficientSum_monomial (p : ℕ) (P : D) :
    coefficientSum s (Polynomial.monomial p P) = s p P :=
  Polynomial.sum_monomial_index P _ (map_zero _)

/-- The map out of the associated graded ring of a filtration given by multiplicative maps on the
pieces that vanish on the elements of lower degree. -/
def gradedLift (h0 : ∀ p, ∀ P ∈ belowDegree F p, s p P = 0) (h1 : s 0 1 = 1)
    (hmul : ∀ p q, ∀ P ∈ F p, ∀ Q ∈ F q, s (p + q) (P * Q) = s p P * s q Q) :
    GradedQuotient hF →+* B :=
  Ideal.Quotient.lift (reesIdeal hF)
    { toFun := fun f => coefficientSum s f.1
      map_zero' := map_zero _
      map_add' := fun f g => map_add (coefficientSum s) f.1 g.1
      map_one' := (coefficientSum_monomial s 0 1).trans h1
      map_mul' := fun f g => by
        change coefficientSum s (f.1 * g.1) = coefficientSum s f.1 * coefficientSum s g.1
        rw [f.1.as_sum_support, g.1.as_sum_support]
        simp only [Finset.sum_mul_sum, map_sum, Polynomial.monomial_mul_monomial,
          coefficientSum_monomial]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          hmul i j _ (f.2 i) _ (g.2 j) }
    fun f hf => Finset.sum_eq_zero fun i _ => h0 i _ (hf i)

/-- The class of an element `P` of degree `p` goes to `s p P`. -/
theorem gradedLift_gradedClass (h0 : ∀ p, ∀ P ∈ belowDegree F p, s p P = 0) (h1 : s 0 1 = 1)
    (hmul : ∀ p q, ∀ P ∈ F p, ∀ Q ∈ F q, s (p + q) (P * Q) = s p P * s q Q) {p : ℕ} {P : D}
    (hP : P ∈ F p) : gradedLift hF s h0 h1 hmul (gradedClass hF P hP) = s p P :=
  coefficientSum_monomial s p P

end Graded

section Values

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens}

/-- The map `gr D_X(U) → O(U)` given by a function `f` on `U`: the symbol of an operator `P` of
order at most `p` goes to `(1 / p!) σ_p(P)(f, …, f)`. It is the restriction of functions on `T*U` to
the graph of `df`. -/
def symbolPullback (f : Γ(X.left, U)) : SymbolRing X U →+* Γ(X.left, U) :=
  gradedLift orderFiltration_isCommutatorFiltration
    (fun p => (symbolAlong k p f).comp (AddMonoidHom.mk' (fun P => P.1 ⟨U, le_rfl⟩) fun _ _ => rfl))
    (fun p P hP => by
      cases p with
      | zero =>
        obtain rfl : P = 0 := hP
        exact map_zero _
      | succ p => exact symbolAlong_succ_eq_zero (hP ⟨U, le_rfl⟩) f)
    (symbolAlong_zero_apply f 1)
    fun _ _ _ hP _ hQ => symbolAlong_mul (hP ⟨U, le_rfl⟩) (hQ ⟨U, le_rfl⟩) f

/-- The symbol of an operator `P` of order at most `p` goes to `(1 / p!) σ_p(P)(f, …, f)`. -/
theorem symbolPullback_principalSymbol (f : Γ(X.left, U)) {p : ℕ} {P : differentialOperatorsOn X U}
    (hP : P ∈ orderFiltration X U p) :
    symbolPullback f (principalSymbol P hP) = symbolAlong k p f (P.1 ⟨U, le_rfl⟩) :=
  gradedLift_gradedClass _ _ _ _ _ hP

/-- A symbol on an affine open is determined by its restrictions to the graphs of differentials. -/
theorem eq_zero_of_symbolPullback_eq_zero (hU : IsAffineOpen U) {s : SymbolRing X U}
    (h : ∀ f : Γ(X.left, U), symbolPullback f s = 0) : s = 0 := by
  have : Infinite k := Infinite.of_injective _ (Nat.cast_injective (R := k))
  obtain ⟨t, P, hP, rfl⟩ := exists_sum_gradedClass_eq _ s
  refine Finset.sum_eq_zero fun a ha => gradedClass_eq_zero _ _ ?_
  have h0 (f : Γ(X.left, U)) : symbolAlong k a f ((P a).1 ⟨U, le_rfl⟩) = 0 := by
    refine eq_zero_of_forall_sum_pow_smul_eq_zero (k := k) (s := t)
      (m := fun a => symbolAlong k a f ((P a).1 ⟨U, le_rfl⟩)) (fun c => ?_) ha
    rw [← h (c • f), map_sum]
    exact Finset.sum_congr rfl fun a _ => ((symbolPullback_principalSymbol (c • f) (hP a)).trans
      (symbolAlong_smul a c f _)).symm
  cases a with
  | zero =>
    have h1 := h0 0
    rw [symbolAlong_zero_apply] at h1
    refine Subtype.ext ((bijOn_eval_of_isAffineOpen hU).injOn (P 0).2 (zero_mem _) ?_)
    refine LinearMap.ext fun x => ?_
    have h2 := hP 0 ⟨U, le_rfl⟩ x 1
    rw [smul_eq_mul, mul_one, h1, smul_zero] at h2
    exact h2
  | succ p =>
    exact fun V => isDifferentialOperatorLE_of_isAffineOpen hU (P (p + 1))
      (isDifferentialOperatorLE_of_symbolAlong_eq_zero (hP (p + 1) ⟨U, le_rfl⟩) h0) V

set_option maxHeartbeats 400000 in
omit [CharZero k] in
/-- The symbols of degree one are the symbols of vector fields. -/
theorem exists_vectorSymbol_eq {P : differentialOperatorsOn X U} (hP : P ∈ orderFiltration X U 1) :
    ∃ θ, vectorSymbol X U θ = principalSymbol P hP := by
  obtain ⟨⟨a, θ⟩, h⟩ := (orderOneEquiv X U).surjective ⟨P, hP⟩
  have h' : mulOn X U a + θ.1 = P := congrArg Subtype.val h
  have h0 : θ.1 - P ∈ belowDegree (orderFiltration X U) 1 := by
    rw [← h', sub_add_cancel_right]
    exact neg_mem fun _ => IsDifferentialOperatorLE.lsmul _
  exact ⟨θ, gradedClass_eq_of_sub_mem orderFiltration_isCommutatorFiltration
    (vectorField_mem_orderFiltration θ) hP h0⟩

variable (X U) in
/-- The subring of `gr D_X(U)` generated by the symbols of functions and vector fields. -/
def generatedSymbols : Subring (SymbolRing X U) :=
  Subring.closure (Set.range (functionSymbol X U) ∪ Set.range (vectorSymbol X U))

omit [CharZero k] in
/-- The symbol of a function is one of the generated symbols. -/
theorem functionSymbol_mem_generatedSymbols (a : Γ(X.left, U)) :
    functionSymbol X U a ∈ generatedSymbols X U :=
  Subring.subset_closure (.inl ⟨a, rfl⟩)

omit [CharZero k] in
/-- The symbol of an operator of order at most one is one of the generated symbols. -/
theorem principalSymbol_mem_generatedSymbols {P : differentialOperatorsOn X U}
    (hP : P ∈ orderFiltration X U 1) : principalSymbol P hP ∈ generatedSymbols X U :=
  Subring.subset_closure (.inr (exists_vectorSymbol_eq hP))

/-- On a basic open with coordinates every symbol becomes, after multiplication with a power of the
function, the restriction of a symbol generated by functions and vector fields. -/
theorem exists_restrictSymbols_eq [Smooth X.hom] (hU : IsAffineOpen U) (g : Γ(X.left, U)) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, X.left.basicOpen g) (Fin n))
    (z : SymbolRing X (X.left.basicOpen g)) : ∃ N : ℕ, ∃ r ∈ generatedSymbols X U,
      restrictSymbols X (X.left.basicOpen_le g) r =
        functionSymbol X _ (restrictSections X (X.left.basicOpen_le g) g) ^ N * z := by
  obtain ⟨q, rfl⟩ := (symbolHom_bijective (hU.basicOpen g) c).surjective z
  have hg := restrictSymbols_functionSymbol (X.left.basicOpen_le g) g
  induction q using MvPolynomial.induction_on with
  | C a =>
    let := restrictionAlgebra X (X.left.basicOpen_le g)
    have : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
      hU.isLocalization_basicOpen g
    obtain ⟨⟨b, _, N, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers g) a
    refine ⟨N, functionSymbol X U b, functionSymbol_mem_generatedSymbols b, ?_⟩
    rw [restrictSymbols_functionSymbol, symbolHom, MvPolynomial.eval₂Hom_C, ← map_pow, ← map_mul,
      mul_comm, ← map_pow]
    exact congrArg _ h.symm
  | add p q hp hq =>
    obtain ⟨N, r, hr, e⟩ := hp
    obtain ⟨N', r', hr', e'⟩ := hq
    refine ⟨N + N', functionSymbol X U g ^ N' * r + functionSymbol X U g ^ N * r',
      add_mem (mul_mem (pow_mem (functionSymbol_mem_generatedSymbols g) _) hr)
        (mul_mem (pow_mem (functionSymbol_mem_generatedSymbols g) _) hr'), ?_⟩
    simp only [map_add, map_mul, map_pow, hg, e, e', pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨N, r, hr, e⟩ := hp
    obtain ⟨N', P, hP, e'⟩ :=
      exists_restrictOperators_eq_pow_mul hU g (op_mem_orderFiltration (hU.basicOpen g) c i)
    refine ⟨N + N', r * principalSymbol P hP,
      mul_mem hr (principalSymbol_mem_generatedSymbols hP), ?_⟩
    have h : restrictSymbols X (X.left.basicOpen_le g) (principalSymbol P hP) =
        functionSymbol X _ (restrictSections X (X.left.basicOpen_le g) g) ^ N' *
          symbolHom (hU.basicOpen g) c (MvPolynomial.X i) := by
      rw [restrictSymbols_principalSymbol, ← map_pow, symbolHom, MvPolynomial.eval₂Hom_X',
        functionSymbol_mul_principalSymbol]
      exact principalSymbol_congr rfl _ _ e'
    rw [map_mul, e, h, map_mul, pow_add]
    ring

/-- On a basic open with coordinates every symbol is generated by functions and vector fields, after
multiplication with a power of the function. -/
theorem exists_pow_mul_mem_generatedSymbols [Smooth X.hom] (hU : IsAffineOpen U)
    (g : Γ(X.left, U)) {n : ℕ} (c : CoordinateSystem k Γ(X.left, X.left.basicOpen g) (Fin n))
    (y : SymbolRing X U) : ∃ N : ℕ, functionSymbol X U g ^ N * y ∈ generatedSymbols X U := by
  obtain ⟨N, r, hr, e⟩ := exists_restrictSymbols_eq hU g c
    (restrictSymbols X (X.left.basicOpen_le g) y)
  have h0 : restrictSymbols X (X.left.basicOpen_le g) (functionSymbol X U g ^ N * y - r) = 0 := by
    refine (RingHom.map_sub _ _ _).trans (sub_eq_zero.2 (Eq.trans ?_ e.symm))
    rw [map_mul, map_pow, restrictSymbols_functionSymbol]
  obtain ⟨M, h⟩ := exists_pow_mul_eq_zero hU g _ h0
  refine ⟨M + N, ?_⟩
  rw [mul_sub, sub_eq_zero, ← mul_assoc, ← pow_add] at h
  rw [h]
  exact mul_mem (pow_mem (functionSymbol_mem_generatedSymbols g) M) hr

/-- On an affine open of a smooth scheme the symbols are generated by the symbols of functions and
vector fields. -/
theorem generatedSymbols_eq_top [Smooth X.hom] (hU : IsAffineOpen U) :
    generatedSymbols X U = ⊤ := by
  refine (Subring.eq_top_iff' _).2 fun y => ?_
  let J : Ideal Γ(X.left, U) :=
    { carrier := {a | functionSymbol X U a * y ∈ generatedSymbols X U}
      add_mem' := fun ha hb => by
        simpa only [Set.mem_ofPred_eq, map_add, add_mul] using add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simpa only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, mul_assoc] using
          mul_mem (functionSymbol_mem_generatedSymbols c) ha }
  suffices h : J.radical = ⊤ by
    have h1 : functionSymbol X U 1 * y ∈ generatedSymbols X U :=
      (Ideal.eq_top_iff_one J).1 (Ideal.radical_eq_top.1 h)
    rwa [map_one, one_mul] at h1
  obtain ⟨s, hs, hc⟩ := exists_coordinate_cover (k := k) hU
  refine top_unique ((hU.self_le_iSup_basicOpen_iff.1 hs).ge.trans (Ideal.span_le.2 fun g hg => ?_))
  obtain ⟨n, ⟨c⟩⟩ := hc g hg
  obtain ⟨N, h⟩ := exists_pow_mul_mem_generatedSymbols hU g c y
  rw [← map_pow] at h
  exact ⟨N, h⟩

end Values

section Functions

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}

variable (X U) in
/-- The points of the cotangent bundle `T*U`: the pairs `(x, ω)` of a rational point `x` of `U` and
a cotangent vector `ω ∈ 𝔪 / 𝔪²` at `x`. -/
abbrev CotangentPoint : Type u :=
  Σ x : Γ(X.left, U) →ₐ[k] k, (RingHom.ker x).Cotangent

/-- The point `(x, df(x))` of the cotangent bundle. -/
def differentialAt (x : Γ(X.left, U) →ₐ[k] k) (f : Γ(X.left, U)) : CotangentPoint X U :=
  ⟨x, pointDifferential x f⟩

/-- Every cotangent vector is the differential of a function at its point. -/
theorem exists_eq_differentialAt (z : CotangentPoint X U) : ∃ f, z = differentialAt z.1 f := by
  obtain ⟨x, ω⟩ := z
  obtain ⟨f, rfl⟩ := Ideal.toCotangent_surjective _ ω
  exact ⟨f, congrArg (Sigma.mk x) (pointDifferential_apply x f).symm⟩

/-- Functions on the cotangent bundle are equal if they agree at the differentials of functions. -/
theorem cotangentFunction_ext {F G : CotangentPoint X U → k}
    (h : ∀ x f, F (differentialAt x f) = G (differentialAt x f)) : F = G := by
  funext z
  obtain ⟨f, hf⟩ := exists_eq_differentialAt z
  exact (congrArg F hf).trans ((h z.1 f).trans (congrArg G hf).symm)

/-- Functions with the same differential at a point have the same derivatives at this point. -/
theorem apply_derivation_congr {x : Γ(X.left, U) →ₐ[k] k} {f g : Γ(X.left, U)}
    (h : differentialAt x f = differentialAt x g) (D : Derivation k Γ(X.left, U) Γ(X.left, U)) :
    x (D f) = x (D g) := by
  have h' : pointDifferential x f = pointDifferential x g := eq_of_heq (Sigma.mk.inj h).2
  have h2 : x (D (f - algebraMap k _ (x f) - (g - algebraMap k _ (x g)))) = 0 :=
    apply_derivation_of_mem_sq x D ((Ideal.toCotangent_eq _).1 h')
  simpa [sub_eq_zero] using h2

variable (X U) in
/-- The regular functions on the cotangent bundle `T*U` of an affine open `U`: the algebra generated
by the functions on `U` and by the vector fields `θ` on `U`, as the functions
`(x, df(x)) ↦ θ(f)(x)`. -/
def cotangentFunctions : Subalgebra k (CotangentPoint X U → k) :=
  Algebra.adjoin k (Set.range (fun a z => z.1 a) ∪
    {F | ∃ θ : vectorFields X U, ∀ x f, F (differentialAt x f) = x (vectorFieldApply θ f)})

variable [CharZero k]

variable (X U) in
/-- A symbol as a function on the cotangent bundle. -/
def symbolFunction : SymbolRing X U →+* (CotangentPoint X U → k) :=
  RingHom.pi fun z =>
    z.1.toRingHom.comp (symbolPullback (Classical.choose (exists_eq_differentialAt z)))

/-- A symbol has at `df(x)` the value at `x` of its restriction to the graph of `df`. -/
theorem symbolFunction_apply (s : SymbolRing X U) (x : Γ(X.left, U) →ₐ[k] k) (f : Γ(X.left, U)) :
    symbolFunction X U s (differentialAt x f) = x (symbolPullback f s) := by
  set g := Classical.choose (exists_eq_differentialAt (differentialAt x f))
  have hg : differentialAt x f = differentialAt x g :=
    Classical.choose_spec (exists_eq_differentialAt (differentialAt x f))
  change x (symbolPullback g s) = x (symbolPullback f s)
  obtain ⟨t, P, hP, rfl⟩ := exists_sum_gradedClass_eq _ s
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine (congrArg x (symbolPullback_principalSymbol g (hP p))).trans
    (Eq.trans ?_ (congrArg x (symbolPullback_principalSymbol f (hP p))).symm)
  rw [symbolAlong_apply, symbolAlong_apply, map_smul, map_smul]
  exact congrArg _ (apply_commutatorForm_congr (x := (x : Γ(X.left, U) →+ k)) (hP p ⟨U, le_rfl⟩)
    fun _ D => (apply_derivation_congr hg D).symm)

/-- The symbol of a function on `U` is the same function of the base point. -/
theorem symbolFunction_functionSymbol (a : Γ(X.left, U)) :
    symbolFunction X U (functionSymbol X U a) = fun z => z.1 a := by
  refine cotangentFunction_ext fun x f => (symbolFunction_apply _ x f).trans (congrArg x ?_)
  exact (coefficientSum_monomial _ 0 (mulOn X U a)).trans
    ((symbolAlong_zero_apply f _).trans ((mulOn_apply_self a 1).trans (mul_one a)))

/-- The symbol of a vector field `θ` has the value `θ(f)(x)` at `df(x)`. -/
theorem symbolFunction_vectorSymbol (θ : vectorFields X U) (x : Γ(X.left, U) →ₐ[k] k)
    (f : Γ(X.left, U)) :
    symbolFunction X U (vectorSymbol X U θ) (differentialAt x f) = x (vectorFieldApply θ f) := by
  rw [symbolFunction_apply, vectorSymbol_apply, symbolPullback_principalSymbol, symbolAlong_apply,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
  change x (vectorFieldApply θ (f * 1) - f * vectorFieldApply θ 1) = _
  rw [mul_one, show vectorFieldApply θ 1 = 0 from (toDerivation U θ).map_one_eq_zero, mul_zero,
    sub_zero]

/-- The symbols give the regular functions on the cotangent bundle. -/
theorem range_symbolFunction [Smooth X.hom] (hU : IsAffineOpen U) :
    (symbolFunction X U).range = (cotangentFunctions X U).toSubring := by
  refine le_antisymm ?_ ?_
  · rw [RingHom.range_eq_map, ← generatedSymbols_eq_top hU, generatedSymbols, RingHom.map_closure,
      Subring.closure_le]
    rintro _ ⟨_, ⟨a, rfl⟩ | ⟨θ, rfl⟩, rfl⟩
    · rw [symbolFunction_functionSymbol]
      exact Algebra.subset_adjoin (.inl ⟨a, rfl⟩)
    · exact Algebra.subset_adjoin (.inr ⟨θ, symbolFunction_vectorSymbol θ⟩)
  · let R : Subalgebra k (CotangentPoint X U → k) :=
      { (symbolFunction X U).range with
        algebraMap_mem' := fun c => ⟨functionSymbol X U (algebraMap k _ c), by
          rw [symbolFunction_functionSymbol]
          exact funext fun z => z.1.commutes c⟩ }
    change cotangentFunctions X U ≤ R
    refine Algebra.adjoin_le ?_
    rintro F (⟨a, rfl⟩ | ⟨θ, h⟩)
    · exact ⟨functionSymbol X U a, symbolFunction_functionSymbol a⟩
    · exact ⟨vectorSymbol X U θ, cotangentFunction_ext fun x f =>
        (symbolFunction_vectorSymbol θ x f).trans (h x f).symm⟩

/-- Over an algebraically closed field of characteristic zero a symbol on a smooth affine open is
determined by its values. -/
theorem symbolFunction_injective [Smooth X.hom] [IsAlgClosed k] (hU : IsAffineOpen U) :
    Function.Injective (symbolFunction X U) := by
  have hsm : (algebraMap k Γ(X.left, U)).Smooth :=
    (RingHom.Smooth.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv)).comp
      (X.hom.smooth_appLE (isAffineOpen_top _) hU _)
  have : Algebra.Smooth k Γ(X.left, U) := RingHom.smooth_algebraMap.1 hsm
  have := Algebra.Smooth.isReduced_of_field k (S := Γ(X.left, U))
  refine (injective_iff_map_eq_zero _).2 fun s hs =>
    eq_zero_of_symbolPullback_eq_zero hU fun f => ?_
  by_contra hne
  obtain ⟨x, hx⟩ := Unicity.exists_algHom_apply_ne_zero (k := k) hne
  exact hx ((symbolFunction_apply s x f).symm.trans (congrFun hs _))

/-- **The graded ring `gr D_X(U)` is the ring of regular functions on `T*U`**, for an affine open
`U` of a smooth scheme over an algebraically closed field of characteristic zero. -/
def symbolRingEquiv [Smooth X.hom] [IsAlgClosed k] (hU : IsAffineOpen U) :
    SymbolRing X U ≃+* cotangentFunctions X U :=
  (RingEquiv.ofBijective (symbolFunction X U).rangeRestrict
    ⟨fun _ _ h => symbolFunction_injective hU (congrArg Subtype.val h),
      (symbolFunction X U).rangeRestrict_surjective⟩).trans
    (RingEquiv.subringCongr (range_symbolFunction hU))

/-- **The principal symbol as a function on the cotangent bundle**: at a cotangent vector `df(x)`
the principal symbol of an operator `P` of order at most `p` is `(1 / p!) σ_p(P)(f, …, f)(x)`. -/
theorem symbolRingEquiv_principalSymbol [Smooth X.hom] [IsAlgClosed k] (hU : IsAffineOpen U) {p : ℕ}
    {P : differentialOperatorsOn X U} (hP : P ∈ orderFiltration X U p)
    (x : Γ(X.left, U) →ₐ[k] k) (f : Γ(X.left, U)) :
    (symbolRingEquiv hU (principalSymbol P hP)).1 (differentialAt x f) =
      (p.factorial : k)⁻¹ * x (commutatorForm p (P.1 ⟨U, le_rfl⟩) fun _ => f) := by
  refine (symbolFunction_apply _ x f).trans ?_
  rw [symbolPullback_principalSymbol, symbolAlong_apply, map_smul, smul_eq_mul]

end Functions

end FurtherNotions.PrincipalSymbol
