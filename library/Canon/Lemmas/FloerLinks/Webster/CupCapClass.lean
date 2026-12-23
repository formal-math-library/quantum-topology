import Canon.Lemmas.FloerLinks.Webster.CrossingClassLinear

/-!
# The functors of cups and caps on classes from their values on projectives

The functor of a cup and that of a cap map classes by the maps of the cup and of the cap as soon
as the values of the bimodule of the coevaluation and of its reflection on the projective modules
of the triples have the classes that these maps give, up to the shift of the cup.

## Main definitions

* `FloerLinks.Webster.cupFactor`: the factor of the shift of a cup.

## Main results

* `FloerLinks.Webster.mapsClasses_cup_of_values`
* `FloerLinks.Webster.mapsClasses_cap_of_values`
-/

universe u v

open CategoryTheory Limits

open scoped LaurentPolynomial TensorProduct

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

section Euler

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

/-- A zero object has no cohomology. -/
theorem eulerCoeff_eq_zero_of_isZero (s : StendhalTriple ls ν)
    {X : ScaledDerivedCategory C Q D ls ν} (hX : IsZero X) (j : ℤ) :
    eulerCoeff C Q D ls s X j = 0 := by
  obtain ⟨K, rfl⟩ := (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν)).surjective X
  refine finsum_eq_zero_of_forall_eq_zero fun i => ?_
  change IsZero ((scaledQuasiIso C Q D ls ν).Q.obj K) at hX
  let G := (piece C Q D ls s j).mapHomologicalComplex (ComplexShape.up ℤ)
  have h : IsZero ((cohomology C Q D ls s i j).obj ((scaledQuasiIso C Q D ls ν).Q.obj K)) := by
    rw [IsZero.iff_id_eq_zero]
    refine ((CategoryTheory.Functor.map_id _ _).symm.trans (congrArg _ (hX.eq_of_src (𝟙 _)
      ((scaledQuasiIso C Q D ls ν).Q.map (0 : K ⟶ K))))).trans ?_
    show HomologicalComplex.homologyMap (G.map (0 : K.obj ⟶ K.obj)) i = 0
    rw [G.map_zero, HomologicalComplex.homologyMap_zero]
  have : Subsingleton ((cohomology C Q D ls s i j).obj
      (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν) K)) :=
    ModuleCat.subsingleton_of_isZero h
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

end Euler

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w}

variable (C w D) in
/-- The factor `(-1) ^ 2ρ^∨(μ) q^(2⟨μ, ρ⟩)` by which the shift of a cup with the label `μ`
multiplies classes. -/
noncomputable abbrev cupFactor (μ : I → ℕ) : ℤ[T;T⁻¹] :=
  (((twoRhoCheck C w μ : ℤ).negOnePow : ℤ) : ℤ[T;T⁻¹]) *
    LaurentPolynomial.T ((D : ℤ) * twoRho C w μ)

omit [Fintype I] [DecidableEq I] in
/-- The factor of the opposite shift is inverse to it. -/
theorem cupFactor_mul_inv (μ : I → ℕ) :
    cupFactor C D w μ * ((((twoRhoCheck C w μ : ℤ).negOnePow : ℤ) : ℤ[T;T⁻¹]) *
      LaurentPolynomial.T (-((D : ℤ) * twoRho C w μ))) = 1 := by
  rw [cupFactor, mul_mul_mul_comm, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
    Units.val_one, Int.cast_one, one_mul, ← LaurentPolynomial.T_add, add_neg_cancel,
    LaurentPolynomial.T_zero]

variable [NeZero D]

omit [Fintype I] [DecidableEq I] in
/-- A shift multiplies Euler characteristics by its factor. -/
theorem eulerSeries_shift_cupFactor (μ : I → ℕ) {n : ℕ} {ls : Fin n → I → ℕ} {ν : Multiset I}
    (s : StendhalTriple ls ν) (X : ScaledDerivedCategory C Q D ls ν) :
    eulerSeries s ((shift C Q D ls ν (D * twoRho C w μ) (-(twoRhoCheck C w μ : ℤ))).obj X) =
      algebraMap ℤ[T;T⁻¹] QSeries (cupFactor C D w μ) * eulerSeries s X := by
  refine qSeries_ext fun j => ((coeff_eulerSeries s _ j).trans
    (eulerCoeff_shift C Q D ls s _ _ j X)).trans ?_
  rw [map_mul, map_intCast, algebraMap_T_eq_single, mul_assoc, ← zsmul_eq_mul, coeff_zsmul,
    Int.negOnePow_neg]
  refine congrArg _ (Eq.trans ?_ (HahnSeries.coeff_single_mul).symm)
  rw [one_mul, sub_neg_eq_add]
  rfl

/-- **The functor of a cup maps classes by the map of the cup**, if the values of the bimodule of
the coevaluation at the projective modules of the triples have the classes that this map gives,
divided by the factor of the shift. -/
theorem mapsClasses_cup_of_values (hD : (D : ℤ) = C.index) {n : ℕ}
    (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
    (hres : ∀ ν, HasUpperResolutions C Q D (labels C w (r ∘ gapSkip j)) ν)
    (hspan : ∀ ν, HasProjectiveSpan (Q := Q) C D (labels C w (r ∘ gapSkip j)) ν)
    (hsep : VectorsSeparated Q D col (r ∘ gapSkip j)) (hgram : GramCompatible Q D col r)
    (hshift : ∀ ν, ∀ [Module.Finite k (RestrictScalars k
        (TensorProductAlgebra Q (labels C w r ∘ gapSkip j) ν)
        (cupBimodule C Q D w (labels C w r) j ν).carrier)],
      CommutesWithShifts (tensorWith (cupBimodule C Q D w (labels C w r) j ν)))
    (hval : ∀ ν, ∀ [Module.Finite k (RestrictScalars k
        (TensorProductAlgebra Q (labels C w r ∘ gapSkip j) ν)
        (cupBimodule C Q D w (labels C w r) j ν).carrier)],
      ∀ t : StendhalTriple (labels C w (r ∘ gapSkip j)) ν,
      ∃ b : StendhalTriple (labels C w r) (ν + capContent C w (labels C w r) j) → QSeries,
        (∀ s, pieceSeries s ((tensorWith (cupBimodule C Q D w (labels C w r) j ν)).obj
            (projObj C Q D t)) = ∑ u, b u * gram C Q D (labels C w r) s u) ∧
        ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] rtHom col (.cup r j h (.nil _)) (projectiveVector col _ t) :
            Completion col r) =
          ∑ u, ((algebraMap ℤ[T;T⁻¹] QSeries (cupFactor C D w (labels C w r j.castSucc)) * b u)
            ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r u : Completion col r))
    (Φ : Cat C Q D (labels C w (r ∘ gapSkip j)) ⥤ Cat C Q D (labels C w r))
    (hΦ : IsCup C D Q w (labels C w r) j Φ) :
    MapsClasses Q D col (.cup r j h (.nil _)) Φ := by
  classical
  obtain ⟨hblock, hzero⟩ := hΦ
  choose K hK hiso using hblock
  choose hfin hK using hK
  set c : QSeries :=
    algebraMap ℤ[T;T⁻¹] QSeries (cupFactor C D w (labels C w r j.castSucc)) with hc
  set g := capContent C w (labels C w r) j
  choose b hb hf using fun ν => @hval ν (hfin ν)
  intro X x hx
  let val : ∀ ν, StendhalTriple (labels C w (r ∘ gapSkip j)) ν → ∀ μ,
      StendhalTriple (labels C w r) μ → QSeries := fun ν t =>
    Pi.single (ν + g) fun s => c * pieceSeries s ((@tensorWith _ C _ _ Q D _ _ _ _ _ _ _
      (cupBimodule C Q D w (labels C w r) j ν) (hfin ν)).obj (projObj C Q D t))
  refine isClass_baseChange_of_linear hD (rtHom col (.cup r j h (.nil _))) Φ val
    (fun ν t => ⟨Pi.single (ν + g) fun u => c * b ν t u,
      (Set.finite_singleton (ν + g)).subset fun μ ⟨u, hu⟩ => ?_, fun μ s => ?_, ?_⟩)
    (fun X a _ ha μ s => ?_) X x hx
  · by_contra hne
    exact hu (by rw [Pi.single_eq_of_ne hne]; rfl)
  · rcases eq_or_ne μ (ν + g) with rfl | hne
    · simp only [val, Pi.single_eq_same, hb ν t s, Finset.mul_sum, mul_assoc]
      rfl
    · simp only [val, Pi.single_eq_of_ne hne, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  · rw [hf ν t, finsum_eq_single _ (ν + g) fun μ hne => ?_]
    · simp only [Pi.single_eq_same, finsum_eq_sum_of_fintype]
      rfl
    · refine finsum_eq_zero_of_forall_eq_zero fun u => ?_
      rw [Pi.single_eq_of_ne hne]
      exact TensorProduct.zero_tmul _ _
  · by_cases hle : g ≤ μ
    · obtain ⟨ν, rfl⟩ : ∃ ν, μ = ν + g := ⟨μ - g, (Multiset.sub_add_cancel hle).symm⟩
      rw [finsum_eq_single _ ν fun ν' hne => Finset.sum_eq_zero fun t _ => by
        simp only [val, Pi.single_eq_of_ne fun e => hne (add_right_cancel e).symm, Pi.zero_apply,
          mul_zero]]
      obtain ⟨e⟩ := hiso ν
      refine (qSeries_ext (f := eulerSeries s (Φ.obj X (ν + g))) (g := eulerSeries s
        ((shift C Q D (labels C w r) (ν + g) (D * twoRho C w (labels C w r j.castSucc))
          (-(twoRhoCheck C w (labels C w r j.castSucc) : ℤ))).obj ((K ν).obj (X ν)))) fun i =>
        eulerCoeff_congr s (e.app X) i).trans ((eulerSeries_shift_cupFactor _ s _).trans ?_)
      simp only [val, Pi.single_eq_same]
      have := hfin ν
      let f := ((((twoRhoCheck C w (labels C w r j.castSucc) : ℤ).negOnePow : ℤ) : ℤ[T;T⁻¹]) *
        LaurentPolynomial.T (-((D : ℤ) * twoRho C w (labels C w r j.castSucc)))) •
          rtHom col (.cup r j h (.nil _))
      have hf' : ∀ t, ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] f (projectiveVector col _ t) :
          Completion col r) = ∑ u, (b ν t u ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r u :
            Completion col r) := fun t => by
        rw [LinearMap.smul_apply]
        set c' : ℤ[T;T⁻¹] := (((twoRhoCheck C w (labels C w r j.castSucc) : ℤ).negOnePow : ℤ) :
          ℤ[T;T⁻¹]) * LaurentPolynomial.T (-((D : ℤ) * twoRho C w (labels C w r j.castSucc)))
        have hc' : algebraMap ℤ[T;T⁻¹] QSeries c' * c = 1 := by
          rw [hc, mul_comm, ← map_mul, cupFactor_mul_inv, map_one]
        refine (TensorProduct.tmul_smul c' (1 : QSeries) _).trans ?_
        refine ((algebraMap_smul QSeries c' _).symm.trans (congrArg _ (hf ν t))).trans ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun u _ => (TensorProduct.smul_tmul' _ _ _).trans ?_
        rw [smul_eq_mul, ← mul_assoc, hc', one_mul]
      rw [@eulerSeries_derivedTensor _ _ _ C k _ Q D _ w hC hN S col _ _ (r ∘ gapSkip j) r _
        ν (ν + g) (hres ν) (hspan ν) hsep hgram
        (@tensorWith _ C _ _ Q D _ _ _ _ _ _ _ (cupBimodule C Q D w (labels C w r) j ν) (hfin ν))
        (@finiteBimoduleFunctor_additive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hfin ν)) _ (hshift ν)
        (K ν) (hK ν) f (b ν) (hb ν)
        hf' (X ν) (a ν) (fun s' => ha ν s') s, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _
    · rw [finsum_eq_zero_of_forall_eq_zero fun ν => Finset.sum_eq_zero fun t _ => by
        simp only [val, Pi.single_eq_of_ne fun e : μ = ν + g =>
          hle (e ▸ Multiset.le_add_left g ν), Pi.zero_apply, mul_zero]]
      exact qSeries_ext fun i => (coeff_eulerSeries s _ i).trans
        (eulerCoeff_eq_zero_of_isZero s (hzero μ hle X) i)

/-- **The functor of a cap maps classes by the map of the cap**, if the values of the reflected
bimodule at the projective modules of the triples have the classes that this map gives and the
map kills the vectors of the other blocks. -/
theorem mapsClasses_cap_of_values (hD : (D : ℤ) = C.index) {n : ℕ}
    (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
    (hres : ∀ ν, HasUpperResolutions C Q D (labels C w r) (ν + capContent C w (labels C w r) j))
    (hspan : ∀ ν, HasProjectiveSpan (Q := Q) C D (labels C w r)
      (ν + capContent C w (labels C w r) j))
    (hsep : VectorsSeparated Q D col r) (hgram : GramCompatible Q D col (r ∘ gapSkip j))
    (hshift : ∀ ν, ∀ [Module.Finite k (RestrictScalars k
        (TensorProductAlgebra Q (labels C w r) (ν + capContent C w (labels C w r) j))
        (capBimodule C Q D w (labels C w r) j ν).carrier)],
      CommutesWithShifts (tensorWith (capBimodule C Q D w (labels C w r) j ν)))
    (hzero : ∀ μ, ¬capContent C w (labels C w r) j ≤ μ →
      ∀ t : StendhalTriple (labels C w r) μ,
        ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] rtHom col (.cap r j h (.nil _)) (projectiveVector col r t) :
          Completion col (r ∘ gapSkip j)) = 0)
    (hval : ∀ ν, ∀ [Module.Finite k (RestrictScalars k
        (TensorProductAlgebra Q (labels C w r) (ν + capContent C w (labels C w r) j))
        (capBimodule C Q D w (labels C w r) j ν).carrier)],
      ∀ t : StendhalTriple (labels C w r) (ν + capContent C w (labels C w r) j),
      ∃ b : StendhalTriple (labels C w (r ∘ gapSkip j)) ν → QSeries,
        (∀ s, pieceSeries s ((tensorWith (capBimodule C Q D w (labels C w r) j ν)).obj
            (projObj C Q D t)) = ∑ u, b u * gram C Q D (labels C w (r ∘ gapSkip j)) s u) ∧
        ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] rtHom col (.cap r j h (.nil _)) (projectiveVector col r t) :
            Completion col (r ∘ gapSkip j)) =
          ∑ u, (b u ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col (r ∘ gapSkip j) u :
            Completion col (r ∘ gapSkip j)))
    (Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w (r ∘ gapSkip j)))
    (hΦ : IsCap C D Q w (labels C w r) j Φ) :
    MapsClasses Q D col (.cap r j h (.nil _)) Φ := by
  classical
  choose K hK hiso using hΦ
  choose hfin hK using hK
  set g := capContent C w (labels C w r) j
  choose b hb hf using fun ν => @hval ν (hfin ν)
  intro X x hx
  let val : ∀ μ, StendhalTriple (labels C w r) μ → ∀ ν,
      StendhalTriple (labels C w (r ∘ gapSkip j)) ν → QSeries := fun μ t ν s =>
    if e : ν + g = μ then pieceSeries s ((@tensorWith _ C _ _ Q D _ _ _ _ _ _ _
      (capBimodule C Q D w (labels C w r) j ν) (hfin ν)).obj (projObj C Q D (e ▸ t))) else 0
  refine isClass_baseChange_of_linear hD (rtHom col (.cap r j h (.nil _))) Φ val (fun μ t => ?_)
    (fun X a _ ha ν s => ?_) X x hx
  · by_cases hle : g ≤ μ
    · obtain ⟨ν, rfl⟩ : ∃ ν, μ = ν + g := ⟨μ - g, (Multiset.sub_add_cancel hle).symm⟩
      refine ⟨Pi.single ν (b ν t), (Set.finite_singleton ν).subset fun ν' ⟨u, hu⟩ => ?_,
        fun ν' s => ?_, ?_⟩
      · by_contra hne
        exact hu (by rw [Pi.single_eq_of_ne hne]; rfl)
      · rcases eq_or_ne ν' ν with rfl | hne
        · simp only [val, dite_true, Pi.single_eq_same]
          exact hb ν' t s
        · simp only [val, dif_neg fun e => hne (add_right_cancel e), Pi.single_eq_of_ne hne,
            Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      · rw [hf ν t, finsum_eq_single _ ν fun ν' hne => ?_]
        · simp only [Pi.single_eq_same, finsum_eq_sum_of_fintype]
        · refine finsum_eq_zero_of_forall_eq_zero fun u => ?_
          rw [Pi.single_eq_of_ne hne]
          exact TensorProduct.zero_tmul _ _
    · refine ⟨fun _ _ => 0, by simp, fun ν s => ?_, ?_⟩
      · simp only [val, dif_neg fun e : ν + g = μ => hle (e ▸ Multiset.le_add_left g ν), zero_mul,
          Finset.sum_const_zero]
      · rw [hzero μ hle t]
        exact (finsum_eq_zero_of_forall_eq_zero fun ν => finsum_eq_zero_of_forall_eq_zero fun u =>
          TensorProduct.zero_tmul _ _).symm
  · rw [finsum_eq_single _ (ν + g) fun μ hne => Finset.sum_eq_zero fun t _ => by
      simp only [val, dif_neg fun e : ν + g = μ => hne e.symm, mul_zero]]
    obtain ⟨e⟩ := hiso ν
    refine (qSeries_ext (f := eulerSeries s (Φ.obj X ν))
      (g := eulerSeries s ((K ν).obj (X (ν + g))))
      fun i => eulerCoeff_congr s (e.app X) i).trans ?_
    simp only [val, dite_true]
    have := hfin ν
    exact @eulerSeries_derivedTensor _ _ _ C k _ Q D _ w hC hN S col _ _ r (r ∘ gapSkip j) _
      (ν + g) ν (hres ν) (hspan ν) hsep hgram
      (tensorWith (capBimodule C Q D w (labels C w r) j ν))
      (finiteBimoduleFunctor_additive _ _ _ _ _) _ (hshift ν) (K ν) (hK ν) _ (b ν) (hb ν)
      (hf ν) (X (ν + g)) (a (ν + g)) (fun s' => ha (ν + g) s') s

end FloerLinks.Webster
