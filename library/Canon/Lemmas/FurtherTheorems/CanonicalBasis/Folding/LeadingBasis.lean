import Canon.Lemmas.QuantumGroup.Positivity.Operators.Form
import Canon.Lemmas.QuantumGroup.Positivity.Operators.VarLayout

/-!
# Bases of the operators with leading terms

The operators of degree `N` between two words have a basis of multiples of products of crossings
by monomials, whose leading terms are known. An operator whose divided differences have length less
than `k` is a combination of the members of the basis of length less than `k`.

* `QuantumGroup.PositivityRoute.exists_leadingBasis`.
-/

open Equiv MvPolynomial MvPolynomial.Schubert

noncomputable section

namespace QuantumGroup.PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) {ν : I → ℕ} {n : ℕ}
  {e : Var ν ≃ Fin (n + 1)}

/-- The product of the roots in the leading term of a product of crossings. -/
def leadingRoots (e : Var ν ≃ Fin (n + 1)) (w w' : Word ν) (u : Perm (Var ν)) :
    MvPolynomial (Fin (n + 1)) ℝ :=
  rootProduct (varColour e) (arrows C)
    (Young.leadingSet (varColour e) (wordLayout e w) (wordLayout e w') (e.permCongr u))

omit [Fintype I] [LinearOrder I] in
/-- The degree of a permutation in an ordering of the variables. -/
theorem permDegree_eq [Fintype I] [LinearOrder I] (e : Var ν ≃ Fin (n + 1)) (w w' : Word ν)
    (u : Perm (Var ν)) : permDegree C Sigma.fst (place w) (place w') u =
      -∑ x, ∑ y, if x < y ∧ (wordLayout e w' * e.permCongr u * (wordLayout e w)⁻¹) y <
          (wordLayout e w' * e.permCongr u * (wordLayout e w)⁻¹) x
        then C.pairing (varColour e ((wordLayout e w)⁻¹ x)) (varColour e ((wordLayout e w)⁻¹ y))
        else 0 := by
  rw [permDegree]
  refine congrArg Neg.neg (Fintype.sum_equiv (e.trans (wordLayout e w)) _ _ fun x =>
    Fintype.sum_equiv (e.trans (wordLayout e w)) _ _ fun y => if_congr ?_ (by simp) rfl)
  simp [wordLayout_lt_iff]

/-- Products of crossings of the operators between two words. -/
theorem exists_leadingOperator (hC : ∀ i, C.pairing i i = 2) (he : IsVarOrder e) (w w' : Word ν)
    {u : Perm (Var ν)} (hu : ∀ x, (u x).1 = x.1) :
    ∃ ψ ∈ gradedOperators C ν w w' (permDegree C Sigma.fst (place w) (place w') u),
      toFinEnd e ψ - leadingRoots C e w w' u • divDiffOfPerm ℝ (e.permCongr u) ∈
        Young.below ℝ (varColour e) (Perm.coxeterLength n (e.permCongr u)) := by
  have hu' : Young.IsPreserving (varColour e) (e.permCongr u) := fun x => by
    obtain ⟨v, rfl⟩ := e.surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, varColour_apply, varColour_apply, hu]
  obtain ⟨φ, hφ, hdeg, hlead⟩ := Young.exists_crossingProduct (R := ℝ) (arrows C)
    he.monotone_varColour (he.isLayout_wordLayout w) (he.isLayout_wordLayout w') hu'
  have hψ := (toFinEnd e).apply_symm_apply φ
  refine ⟨(toFinEnd e).symm φ, ⟨(mem_operators_iff C hC).2
    ⟨(isSymmetricLinear_toFinEnd_iff e _).1 fun s hs f => ?_,
      (dvd_toFinEnd_iff e _ _ _).1 fun f => ?_⟩, ?_⟩, by rwa [hψ]⟩
  · rw [hψ, hφ.linear hs]
  · have h := hφ.dvd f
    rwa [coeff_zero_lineProduct, coeff_zero_lineProduct, ← rename_entryRoots,
      ← rename_entryRoots, ← hψ] at h
  · have h := mem_shiftMaps_of_shiftsDegree C w w' (hdeg.map (renameEquiv ℝ e.symm)
      (fun h => h.rename_isHomogeneous) fun h => h.rename_isHomogeneous)
    rwa [operatorDegree, natDegree_entryProduct C e, natDegree_entryProduct C e,
      Young.crossingShift_eq _ _ he.monotone_varColour C.pairing hC (fun i k => C.symm i k)
        (fun i k h => pairing_eq_neg_arrows C h) (he.isLayout_wordLayout w)
        (he.isLayout_wordLayout w') hu', ← permDegree_eq] at h

omit [Fintype I] [LinearOrder I] in
theorem toFinEnd_smul (e : Var ν ≃ Fin (n + 1)) (p : Pol ν) (f : Module.End ℝ (Pol ν)) :
    toFinEnd e (p • f) = rename e p • toFinEnd e f :=
  LinearMap.ext fun g => by simp [toFinEnd_apply]

/-- The monomial of an index. -/
abbrev indexMonomial {w w' : Word ν} {N : ℤ}
    (z : monomialIndex C Sigma.fst (place w) (place w') N) : Pol ν :=
  monomial (Finsupp.equivFunOnFinite.symm z.1.2) 1

/-- A product of crossings multiplied by a monomial. -/
theorem indexMonomial_smul_mem (hC : ∀ i, C.pairing i i = 2) {w w' : Word ν} {N : ℤ}
    (z : monomialIndex C Sigma.fst (place w) (place w') N) {f : Module.End ℝ (Pol ν)}
    (hf : f ∈ gradedOperators C ν w w' (permDegree C Sigma.fst (place w) (place w') z.1.1)) :
    indexMonomial C z • f ∈ gradedOperators C ν w w' N := by
  have h := smul_mem_gradedOperators C hC hf
    (isHomogeneous_monomial (1 : ℝ) (rfl : (Finsupp.equivFunOnFinite.symm z.1.2).degree = _))
  have hz : permDegree C Sigma.fst (place w) (place w') z.1.1 +
      2 * ((Finsupp.equivFunOnFinite.symm z.1.2).degree : ℤ) = N := by
    rw [Finsupp.degree_eq_sum, Nat.cast_sum]
    exact z.2
  rwa [hz] at h

/-- The coefficients of the members of a step of the filtration by the length vanish beyond it. -/
theorem eq_zero_of_mem_below {w w' : Word ν} {N : ℤ}
    {ψ : Perm (Var ν) → Module.End ℝ (Pol ν)}
    (hlead : ∀ u : Perm (Var ν), (∀ x, (u x).1 = x.1) →
      toFinEnd e (ψ u) - leadingRoots C e w w' u • divDiffOfPerm ℝ (e.permCongr u) ∈
        Young.below ℝ (varColour e) (Perm.coxeterLength n (e.permCongr u)))
    [Fintype (monomialIndex C Sigma.fst (place w) (place w') N)] {k : ℕ}
    {g : monomialIndex C Sigma.fst (place w) (place w') N → ℝ}
    (hg : toFinEnd e (∑ z, g z • indexMonomial C z • ψ z.1.1) ∈ Young.below ℝ (varColour e) k)
    (z : monomialIndex C Sigma.fst (place w) (place w') N)
    (hz : k ≤ Perm.coxeterLength n (e.permCongr z.1.1)) : g z = 0 := by
  classical
  let T : {u : Perm (Var ν) // ∀ v, (u v).1 = v.1} ≃ Young.Preserving (varColour e) :=
    e.permCongr.subtypeEquiv fun u => ⟨fun h x => by
      obtain ⟨v, rfl⟩ := e.surjective x
      simp [Equiv.permCongr_apply, h v],
      fun h v => by
        have h' := h (e v)
        simpa [Equiv.permCongr_apply] using h'⟩
  let P (u : {u : Perm (Var ν) // ∀ v, (u v).1 = v.1}) : Pol ν :=
    ∑ z ∈ Finset.univ.filter (fun z : monomialIndex C Sigma.fst (place w) (place w') N =>
      z.1.1 = u), g z • indexMonomial C z
  let Ψ (u : Young.Preserving (varColour e)) :
      MvPolynomial (Fin (n + 1)) ℝ →+ Module.End ℝ (MvPolynomial (Fin (n + 1)) ℝ) :=
    ((LinearMap.id : MvPolynomial (Fin (n + 1)) ℝ →ₗ[MvPolynomial (Fin (n + 1)) ℝ] _).smulRight
      (toFinEnd e (ψ (T.symm u)))).toAddMonoidHom
  have hsum : ∑ u, Ψ u (rename e (P (T.symm u))) =
      toFinEnd e (∑ z, g z • indexMonomial C z • ψ z.1.1) := by
    rw [Fintype.sum_equiv T.symm (fun u => Ψ u (rename e (P (T.symm u))))
      (fun u => toFinEnd e (P u • ψ u)) fun u => (toFinEnd_smul e _ _).symm, ← map_sum]
    refine congrArg _ (Eq.trans ?_ (Finset.sum_fiberwise Finset.univ
      (fun z : monomialIndex C Sigma.fst (place w) (place w') N => z.1.1) _))
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [← (Finset.mem_filter.1 hz).2, smul_assoc]
  have h := Young.eq_zero_of_sum_mem_below (arrows C) (p := wordLayout e w) (p' := wordLayout e w')
    Ψ (fun u Q => ?_) (hsum ▸ hg) (u₀ := T z.1.1) hz
  · rw [T.symm_apply_apply, map_eq_zero_iff _ (rename_injective _ e.injective)] at h
    have h' := congrArg (coeff (Finsupp.equivFunOnFinite.symm z.1.2)) h
    rw [coeff_sum, Finset.sum_eq_single z] at h'
    · simpa using h'
    · intro y hy hne
      rw [coeff_smul, coeff_monomial, if_neg, smul_zero]
      exact fun he => hne (Subtype.ext (Prod.ext (Finset.mem_filter.1 hy).2
        (Finsupp.equivFunOnFinite.symm.injective he)))
    · simp
  · obtain ⟨u, rfl⟩ := T.surjective u
    have h := Submodule.smul_mem _ Q (hlead u.1 u.2)
    rw [smul_sub, smul_smul] at h
    simp only [Ψ, T.symm_apply_apply]
    exact h

/-- The operators of degree `N` between two words have a basis of products of crossings multiplied
by monomials. An operator in a step of the filtration by the length is a combination of members of
that step. -/
theorem exists_leadingBasis (hC : ∀ i, C.pairing i i = 2) (he : IsVarOrder e) (w w' : Word ν)
    (N : ℤ) :
    ∃ b : Module.Basis (monomialIndex C Sigma.fst (place w) (place w') N) ℝ
        (gradedOperators C ν w w' N),
      (∀ z, toFinEnd e (b z) - (rename e (indexMonomial C z) * leadingRoots C e w w' z.1.1) •
          divDiffOfPerm ℝ (e.permCongr z.1.1) ∈
        Young.below ℝ (varColour e) (Perm.coxeterLength n (e.permCongr z.1.1))) ∧
      ∀ (k : ℕ) (f : gradedOperators C ν w w' N),
        toFinEnd e (f : Module.End ℝ (Pol ν)) ∈ Young.below ℝ (varColour e) k →
          ∀ z : monomialIndex C Sigma.fst (place w) (place w') N,
            k ≤ Perm.coxeterLength n (e.permCongr z.1.1) → b.repr f z = 0 := by
  classical
  choose! ψ hψ hlead using fun (u : Perm (Var ν)) (hu : ∀ x, (u x).1 = x.1) =>
    exists_leadingOperator C hC he w w' hu
  have := Fintype.ofFinite (monomialIndex C Sigma.fst (place w) (place w') N)
  let v (z : monomialIndex C Sigma.fst (place w) (place w') N) : Module.End ℝ (Pol ν) :=
    indexMonomial C z • ψ z.1.1
  have hli : LinearIndependent ℝ v := Fintype.linearIndependent_iff.2 fun g hg z =>
    eq_zero_of_mem_below C hlead (g := g) (k := 0)
      (by rw [show ∑ z, g z • indexMonomial C z • ψ z.1.1 = 0 from hg, map_zero]; exact zero_mem _)
      z (Nat.zero_le _)
  have hspan : Submodule.span ℝ (Set.range v) = gradedOperators C ν w w' N := by
    have := finiteDimensional_gradedOperators C hC w w' N
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨z, rfl⟩
      exact indexMonomial_smul_mem C hC z (hψ z.1.1 z.1.1.2)
    · obtain ⟨b, hb, hb'⟩ := exists_gradedBasis C hC w w' N
      rw [← hb', finrank_span_eq_card hb, finrank_span_eq_card hli]
  let b := (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)
  have hb : ∀ z, (b z : Module.End ℝ (Pol ν)) = v z := fun z => by
    simp [b, Module.Basis.span_apply]
  refine ⟨b, fun z => ?_, fun k f hf z hz => ?_⟩
  · have h := Submodule.smul_mem _ (rename e (indexMonomial C z)) (hlead z.1.1 z.1.1.2)
    rwa [smul_sub, smul_smul, ← toFinEnd_smul, ← show _ = indexMonomial C z • ψ z.1.1 from hb z]
      at h
  · refine eq_zero_of_mem_below C hlead (g := fun z => b.repr f z) ?_ z hz
    have h := congrArg (Submodule.subtype _) (b.sum_repr f)
    simp only [map_sum, map_smul, Submodule.subtype_apply, hb] at h
    rwa [show ∑ z, b.repr f z • indexMonomial C z • ψ z.1.1 = f from h]

end QuantumGroup.PositivityRoute
