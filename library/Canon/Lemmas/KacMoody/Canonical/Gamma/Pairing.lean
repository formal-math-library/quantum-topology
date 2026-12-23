import Canon.Lemmas.KacMoody.Canonical.Gamma.Exists
import Canon.Lemmas.KLR.Gamma.Form

/-!
# The pairing of `K₀(R)` and Lusztig's form, for an orientation of a Dynkin graph

Over any field, a ring homomorphism `γ : A_f → K₀(R)` for the matrix of an orientation of a graph
of finite type that turns `q` into the shift and sends the products of divided powers to the
classes of their sequences takes Lusztig's form to the graded dimension pairing.  The two
pairings of the matrix `±(u - v)` and of the matrix `u + v` of the graph agree on words, because
the rescaling of the generators keeps the spaces `1_s R(ν)_N 1_t`.

## Main results

* `KLRAlgebra.IsRescaling.finrank_map_grading`: the rescaling keeps the dimensions of the
  spaces `1_s R(ν)_N 1_t`.
* `KLRAlgebra.coeff_pairing_gamma`: `γ` takes Lusztig's form to the pairing.
-/

universe u v w

open scoped DirectSum RatFunc

namespace KLRAlgebra

/-- A rescaling keeps the dimension of every space `1_s R(ν)_N 1_t`. -/
theorem IsRescaling.finrank_map_grading {I : Type u} {k : Type v} [CommRing k]
    {Q Q' : I → I → MvPolynomial (Fin 2) k} {ε : I → kˣ} {η : I → I → kˣ}
    (h : IsRescaling Q Q' ε η) (c : I → I → ℤ) {ν : Multiset I} (s t : Seq ν) (N : ℤ) :
    Module.finrank k ((grading c Q ν N).map
        ((LinearMap.mulLeft k (idem Q s)).comp (LinearMap.mulRight k (idem Q t)))) =
      Module.finrank k ((grading c Q' ν N).map
        ((LinearMap.mulLeft k (idem Q' s)).comp (LinearMap.mulRight k (idem Q' t)))) := by
  have hN : (grading c Q ν N).map (h.algEquiv ν).toLinearMap = grading c Q' ν N :=
    le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ hx => h.hom_mem_grading c hx)
      fun y hy => ⟨h.symm.hom ν y, h.symm.hom_mem_grading c hy, h.hom_symm_hom y⟩
  rw [← (h.algEquiv ν).toLinearEquiv.finrank_map_eq, ← hN, ← Submodule.map_comp,
    ← Submodule.map_comp]
  have e : (h.algEquiv ν).toLinearEquiv.toLinearMap.comp
      ((LinearMap.mulLeft k (idem Q s)).comp (LinearMap.mulRight k (idem Q t))) =
      ((LinearMap.mulLeft k (idem Q' s)).comp (LinearMap.mulRight k (idem Q' t))).comp
        (h.algEquiv ν).toLinearMap := by
    refine LinearMap.ext fun x => ?_
    change h.hom ν (idem Q s * (x * idem Q t)) = idem Q' s * (h.hom ν x * idem Q' t)
    rw [map_mul, map_mul, h.hom_idem, h.hom_idem]
  exact congrArg (fun f => Module.finrank k ((grading c Q ν N).map f)) e

/-- Two sequences with the entries of the same word have the same content and are equal. -/
theorem Seq.sigma_eq_of_entries {I : Type u} {m : ℕ} (i : Fin m → I) {ν ν' : Multiset I}
    (s : Seq ν) (s' : Seq ν') (h : Multiset.card ν = m) (h' : Multiset.card ν' = m)
    (hs : ∀ a, s a = i (Fin.cast h a)) (hs' : ∀ a, s' a = i (Fin.cast h' a)) :
    (⟨ν, s⟩ : Σ ν, Seq ν) = ⟨ν', s'⟩ := by
  have key : ∀ {μ : Multiset I} (t : Seq μ) (hμ : Multiset.card μ = m),
      (∀ a, t a = i (Fin.cast hμ a)) →
        μ = (Finset.univ : Finset (Fin m)).val.map i := by
    intro μ t hμ ht
    have e : t.1 = i ∘ finCongr hμ := funext ht
    conv_lhs => rw [← t.2]
    rw [e, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  obtain rfl : ν = ν' := (key s h hs).trans (key s' h' hs').symm
  rw [Seq.ext fun a => (hs a).trans (hs' a).symm]

open QuantumGroup

/-- **`γ` takes Lusztig's form to the pairing**, for an orientation of a graph of finite type
and any field: if `γ` turns `q` into the shift of the grading and sends products of divided
powers to the classes of their sequences, the coefficients of the pairing of `γ x` and `γ y` are
those of the expansion of the form at `x`, `y`. -/
theorem coeff_pairing_gamma {I : Type u} [Fintype I] [DecidableEq I] (D : Digraph I)
    [Fact (D.toSimpleGraphStrict = ⊥)]
    (hfin : (graphCartanDatum D.toSimpleGraphInclusive).IsFiniteType) (k : Type w) [Field k]
    (γ : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive) →+*
      grothendieckAlgebra (graphForm D.toSimpleGraphInclusive)
        (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩))
    (hγ1 : ∀ x y : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive),
      (y : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) =
        (RatFunc.X : RatFunc ℚ) •
          (x : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) →
      γ y = (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • γ x)
    (hγ2 : ∀ (w : List (I × ℕ))
        (x : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive)),
      (x : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) =
        (w.map fun p => dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (LusztigAlgebraB.theta (graphCartanDatum D.toSimpleGraphInclusive) p.1) p.2).prod →
      γ x = K0.divClass (graphForm D.toSimpleGraphInclusive)
        (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) w)
    {B : (⨁ ν, K₀ (graphForm D.toSimpleGraphInclusive)
          (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) ν) →+
      (⨁ ν, K₀ (graphForm D.toSimpleGraphInclusive)
          (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing (graphForm D.toSimpleGraphInclusive)
      (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) B)
    (x y : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive)) (N : ℤ) :
    ((B (γ x) (γ y)).coeff N : ℚ) =
      (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (LusztigAlgebraB.form
        (graphCartanDatum D.toSimpleGraphInclusive)
        (x : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive))
        (y : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)))).coeff N := by
  obtain ⟨ε, η, h⟩ := exists_isRescaling_orientedDatum (k := k) D
    (isAcyclic_of_isFiniteType _ hfin).colorable_two
  obtain ⟨γ₀, hγ₀⟩ := exists_isGamma D.toSimpleGraphInclusive k
  obtain ⟨B₀, hB₀⟩ := K0.exists_isGdimPairing_graph D.toSimpleGraphInclusive k
  -- the pairing with coefficients in `ℚ`, as a biadditive map on the integral form
  let φ : LaurentSeries ℤ →+* LaurentSeries ℚ := HahnSeries.mapRingHom (Int.castRingHom ℚ)
  let Ψ : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive) →+
      LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive) →+
        LaurentSeries ℚ :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => φ (B (γ x) (γ y)))
        fun y y' => by
          rw [map_add γ]
          exact (congrArg φ (map_add (B (γ x)) _ _)).trans (map_add φ _ _))
      fun x x' => AddMonoidHom.ext fun y => by
        change φ (B (γ (x + x')) (γ y)) = φ (B (γ x) (γ y)) + φ (B (γ x') (γ y))
        rw [map_add γ]
        exact (congrArg φ (DFunLike.congr_fun (map_add B _ _) (γ y))).trans (map_add φ _ _)
  have hX : algebraMap (RatFunc ℚ) (LaurentSeries ℚ) RatFunc.X = HahnSeries.single 1 1 :=
    RatFunc.coe_X
  have hφq : φ (HahnSeries.single 1 1) = HahnSeries.single 1 1 := by
    simp [φ]
  have key := LusztigAlgebraB.apply_eq_form_of_integralWord
    (graphCartanDatum D.toSimpleGraphInclusive) (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)) Ψ
    (fun x x' y e => by
      change φ (B (γ x') (γ y)) = _ * φ (B (γ x) (γ y))
      rw [hγ1 x x' e, hX, ← hφq, ← map_mul]
      exact congrArg φ (hB.1 _ _).1)
    (fun x y y' e => by
      change φ (B (γ x) (γ y')) = _ * φ (B (γ x) (γ y))
      rw [hγ1 y y' e, hX, ← hφq, ← map_mul]
      exact congrArg φ (hB.1 _ _).2)
    (fun u v => by
      change φ (B (γ _) (γ _)) = _
      rw [hγ2 (simpleWord u) _ (coe_integralWord_eq_prod_dividedPower _ _ u),
        hγ2 (simpleWord v) _ (coe_integralWord_eq_prod_dividedPower _ _ v)]
      refine HahnSeries.ext (funext fun N => ?_)
      have h0 := hγ₀.form_eq _ k hB₀ (LusztigAlgebraB.integralWord _ u)
        (LusztigAlgebraB.integralWord _ v) N
      rw [LusztigAlgebraB.coe_integralWord, LusztigAlgebraB.coe_integralWord,
        hγ₀.apply_integralWord, hγ₀.apply_integralWord] at h0
      rw [h0, HahnSeries.mapRingHom_coeff, eq_intCast, ← List.ofFn_get u, ← List.ofFn_get v]
      congr 1
      obtain ⟨ν, s, hν, hs, es⟩ := K0.exists_seq_divClass_simpleWord
        (graphForm D.toSimpleGraphInclusive)
        (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) u.get
      obtain ⟨ν₀, s₀, hν₀, hs₀, es₀⟩ := K0.exists_seq_divClass_simpleWord
        (graphForm D.toSimpleGraphInclusive)
        (graphDatum (k := k) D.toSimpleGraphInclusive) u.get
      obtain ⟨μ, t, hμ, ht, et⟩ := K0.exists_seq_divClass_simpleWord
        (graphForm D.toSimpleGraphInclusive)
        (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) v.get
      obtain ⟨μ₀, t₀, hμ₀, ht₀, et₀⟩ := K0.exists_seq_divClass_simpleWord
        (graphForm D.toSimpleGraphInclusive)
        (graphDatum (k := k) D.toSimpleGraphInclusive) v.get
      obtain ⟨rfl, e₁⟩ := Sigma.mk.inj (Seq.sigma_eq_of_entries u.get s s₀ hν hν₀ hs hs₀)
      obtain ⟨rfl, e₂⟩ := Sigma.mk.inj (Seq.sigma_eq_of_entries v.get t t₀ hμ hμ₀ ht ht₀)
      obtain rfl := eq_of_heq e₁
      obtain rfl := eq_of_heq e₂
      rw [es, et, es₀, et₀]
      by_cases hνμ : ν = μ
      · subst hνμ
        rw [K0.IsGdimPairing.coeff_apply_idem _ _ hB, K0.IsGdimPairing.coeff_apply_idem _ _ hB₀,
          h.finrank_map_grading]
      · rw [hB.2.1 _ _ _ _ hνμ, hB₀.2.1 _ _ _ _ hνμ]) x y
  rw [← key]
  rfl

end KLRAlgebra
