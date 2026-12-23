import Canon.Lemmas.GarsideBaxter.Prefundamental.Specialisation

/-!
# The ℓ-weights at a special point of a family

Suppose that at infinitely many points `s` a module of highest ℓ-weight
`familyLWeight i (ρ s) (σ s)` has at most `N` vectors of some weight, with ℓ-weights among
finitely many families `Φ_x (s)` that are polynomial in `s`. The product of the
`(φ_{y_x} - Φ_{x, y_x} (s)) ^ N` kills that weight space at those points, hence at every point on
the simple module, so that the ℓ-weights of the simple module at `s₀` are among the `Φ_x (s₀)`.

## Main statements

* `GarsideBaxter.Prefundamental.exists_lWeight_eq_of_specialisation`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine
open QuantumGroup.QuantumAffine.Borel (IsSimpleOfLWeight)
open GarsideBaxter.Borel
open scoped ModuleCat

namespace GarsideBaxter.Prefundamental

/-- A product of commuting operators kills what one of them kills. -/
theorem list_prod_apply_eq_zero {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {l : List (Module.End R V)} (hl : ∀ f ∈ l, ∀ g ∈ l, Commute f g) {f : Module.End R V}
    (hf : f ∈ l) {x : V} (hx : f x = 0) : l.prod x = 0 := by
  induction l with
  | nil => simp at hf
  | cons a l ih =>
    rw [List.prod_cons, End.mul_apply]
    rcases List.mem_cons.1 hf with rfl | hf
    · rw [← End.mul_apply, (Commute.list_prod_right l f fun g hg =>
        hl f List.mem_cons_self g (List.mem_cons_of_mem _ hg)).eq, End.mul_apply, hx, map_zero]
    · rw [ih (fun g hg g' hg' => hl g (List.mem_cons_of_mem _ hg) g' (List.mem_cons_of_mem _ hg'))
        hf, map_zero]

/-- A product of operators injective on a stable subspace is injective on it. -/
theorem list_prod_apply_mem {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {U : Submodule R V} {l : List (Module.End R V)}
    (hl : ∀ f ∈ l, ∀ x ∈ U, f x ∈ U ∧ (f x = 0 → x = 0)) {x : V} (hx : x ∈ U) :
    l.prod x ∈ U ∧ (l.prod x = 0 → x = 0) := by
  induction l with
  | nil => simpa using hx
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih fun f hf => hl f (List.mem_cons_of_mem _ hf)
    obtain ⟨h3, h4⟩ := hl a List.mem_cons_self _ h1
    rw [List.prod_cons, End.mul_apply]
    exact ⟨h3, fun h => h2 (h4 h)⟩

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- Evaluation of polynomials over the Borel algebra at a scalar. -/
noncomputable def evalScalar (s : ℂ) : Polynomial (borel C q) →+* borel C q :=
  Polynomial.eval₂RingHom' (RingHom.id _) (algebraMap ℂ _ s) fun a => (Algebra.commutes s a).symm

/-- Evaluation at a scalar of the variable and of constants. -/
theorem evalScalar_sub_pow (a : borel C q) (P : Polynomial ℂ) (N : ℕ) (s : ℂ) :
    evalScalar s ((Polynomial.C a - P.map (algebraMap ℂ (borel C q))) ^ N) =
      (a - algebraMap ℂ (borel C q) (P.eval s)) ^ N := by
  rw [map_pow, map_sub]
  change (Polynomial.eval₂ (RingHom.id _) (algebraMap ℂ (borel C q) s) (Polynomial.C a) -
    Polynomial.eval₂ (RingHom.id _) (algebraMap ℂ (borel C q) s) (P.map _)) ^ N = _
  rw [Polynomial.eval₂_C, RingHom.id_apply, Polynomial.eval₂_map, RingHom.id_comp,
    Polynomial.eval₂_at_apply]

/-- The component along the highest vector of a polynomial family is polynomial. -/
theorem exists_polynomial_topPoly (i : I) (ρ σ : Polynomial ℂ) (u y : borel C q)
    (Q : Polynomial (borel C q)) : ∃ P : Polynomial ℂ, ∀ s : ℂ, P.eval s =
      (topPoly C q i ρ σ ((u * evalScalar s Q * y : borel C q) : QuantumLoop C q)).eval s := by
  refine ⟨∑ k ∈ Finset.range (Q.natDegree + 1), Polynomial.X ^ k *
    topPoly C q i ρ σ ((u * Q.coeff k * y : borel C q) : QuantumLoop C q), fun s => ?_⟩
  have hsum : u * evalScalar s Q * y =
      ∑ k ∈ Finset.range (Q.natDegree + 1), s ^ k • (u * Q.coeff k * y) := by
    change u * Polynomial.eval₂ (RingHom.id _) (algebraMap ℂ (borel C q) s) Q * y = _
    rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RingHom.id_apply, ← map_pow, ← Algebra.commutes, ← Algebra.smul_def, mul_smul_comm,
      smul_mul_assoc]
  rw [hsum, eval_topPoly, Polynomial.eval_finsetSum,
    show ((∑ k ∈ Finset.range (Q.natDegree + 1), s ^ k • (u * Q.coeff k * y) : borel C q) :
      QuantumLoop C q) = ∑ k ∈ Finset.range (Q.natDegree + 1),
        s ^ k • ((u * Q.coeff k * y : borel C q) : QuantumLoop C q) by
      push_cast; rfl, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, eval_topPoly, map_smul,
    smul_eq_mul]

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- **Purity.** The ℓ-weights of a weight space of a simple module at a special point are values
of the polynomial families of the ℓ-weights of that weight space along the family. -/
theorem exists_lWeight_eq_of_specialisation {i : I} {ρ σ : Polynomial ℂ}
    {L : ModuleCat.{0} (borel C q)} {s₀ : ℂ}
    (hL : IsSimpleOfLWeight C q L (familyLWeight i (ρ.eval s₀) (σ.eval s₀)))
    (n : I → ℕ) {N : ℕ} {S : Set ℂ} (hS : S.Infinite) {X : Type*} (T : Finset X)
    (Φ : X → I → ℕ → Polynomial ℂ)
    (hM : ∀ s ∈ S, ∃ M : ModuleCat.{0} (borel C q),
      IsSimpleOfLWeight C q M (familyLWeight i (ρ.eval s) (σ.eval s)) ∧
      Module.Finite ℂ (QuantumAffine.Borel.weightSpace C q M
        (rootWeight C q (-fun j => (n j : ℤ)))) ∧
      finrank ℂ (QuantumAffine.Borel.weightSpace C q M
        (rootWeight C q (-fun j => (n j : ℤ)))) ≤ N ∧
      ∀ Θ, QuantumAffine.Borel.weightSpace C q M (rootWeight C q (-fun j => (n j : ℤ))) ⊓
          QChar.phiSpace C q M Θ ≠ ⊥ →
        ∃ x ∈ T, ∀ j m, PowerSeries.coeff m (Θ j) = (Φ x j m).eval s)
    {Θ : I → PowerSeries ℂ}
    (hΘ : QuantumAffine.Borel.weightSpace C q L (rootWeight C q (-fun j => (n j : ℤ))) ⊓
      QChar.phiSpace C q L Θ ≠ ⊥) :
    ∃ x ∈ T, ∀ j m, PowerSeries.coeff m (Θ j) = (Φ x j m).eval s₀ := by
  classical
  have : Nonempty I := ⟨i⟩
  by_contra! hne
  choose! y₁ y₂ hy using hne
  have hφ : ∀ (j : I) (m : ℕ), toLoop C q (phi C q 1 j m) ∈ borel C q := fun j m =>
    phi_mem_borel hC hind hq j m
  obtain ⟨w, ⟨hwn, hwΘ⟩, hw0⟩ := (Submodule.ne_bot_iff _).1 hΘ
  have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight hL
  obtain ⟨hsimple, hhigh⟩ := hL
  obtain ⟨v, hv0, hv, hspan, hx, heig, htop, huniq⟩ := exists_familyVector hC hind hq hhigh
  obtain ⟨Y, hY, hYμ, hYw⟩ := exists_act_eq_of_mem_weightSpace hC hind hq hspan hx heig hv n
    (w := w) (by rw [one_mul]; exact hwn)
  set fac : X → Polynomial (borel C q) := fun x =>
    (Polynomial.C (QChar.phiBorel hφ (y₁ x, y₂ x)) -
      (Φ x (y₁ x) (y₂ x)).map (algebraMap ℂ (borel C q))) ^ N with hfac
  set Q := (T.toList.map fac).prod with hQ
  have hop : ∀ (s : ℂ) (V : Type) [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
      [IsScalarTower ℂ (borel C q) V], Algebra.lsmul ℂ ℂ V (evalScalar s Q) =
        (T.toList.map fun x => (phiPlus C q V (y₁ x) (y₂ x) -
          (Φ x (y₁ x) (y₂ x)).eval s • 1) ^ N).prod := by
    intro s V _ _ _ _
    rw [hQ, map_list_prod, map_list_prod, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun x _ => ?_)
    rw [Function.comp_apply, Function.comp_apply, hfac, evalScalar_sub_pow, map_pow, map_sub,
      AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      QChar.phiPlus_eq hφ (y₁ x, y₂ x)]
  have hcomm : ∀ (s : ℂ) (V : Type) [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
      [IsScalarTower ℂ (borel C q) V], ∀ f ∈ (T.toList.map fun x => (phiPlus C q V (y₁ x) (y₂ x) -
          (Φ x (y₁ x) (y₂ x)).eval s • 1) ^ N), ∀ g ∈ (T.toList.map fun x =>
          (phiPlus C q V (y₁ x) (y₂ x) - (Φ x (y₁ x) (y₂ x)).eval s • 1) ^ N), Commute f g := by
    intro s V _ _ _ _ f hf g hg
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hg
    exact (((QChar.commute_phiPlus hφ (y₁ a, y₂ a) (y₁ b, y₂ b)).sub_left
      ((Commute.one_left _).smul_left _)).sub_right ((Commute.one_right _).smul_right _)).pow_pow
        N N
  -- it does not kill `w`
  have hw' : evalScalar s₀ Q • w ≠ 0 := by
    intro h0
    refine hw0 ((list_prod_apply_mem (U := QChar.phiSpace C q L Θ)
      (l := T.toList.map fun x => (phiPlus C q L (y₁ x) (y₂ x) -
        (Φ x (y₁ x) (y₂ x)).eval s₀ • 1) ^ N) (fun f hf z hz => ?_) hwΘ).2 ?_)
    · obtain ⟨x, hxT, rfl⟩ := List.mem_map.1 hf
      refine ⟨?_, fun h => ?_⟩
      · simp only [QChar.phiSpace, Submodule.mem_iInf] at hz ⊢
        exact fun p => End.mapsTo_maxGenEigenspace_of_comm
          (((QChar.commute_phiPlus hφ p (y₁ x, y₂ x)).sub_right
            ((Commute.one_right _).smul_right _)).pow_right N) _ (hz p)
      · have hz1 := (Submodule.mem_iInf _).1 hz (y₁ x, y₂ x)
        have hz2 : z ∈ End.maxGenEigenspace (phiPlus C q L (y₁ x) (y₂ x))
            ((Φ x (y₁ x) (y₂ x)).eval s₀) :=
          (End.mem_maxGenEigenspace _ _ _).2 ⟨N, h⟩
        exact Submodule.disjoint_def.1
          (End.disjoint_genEigenspace _ (hy x (Finset.mem_toList.1 hxT)) ⊤ ⊤) z hz1 hz2
    · rw [← hop s₀ L]
      exact h0
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1
    (((eq_bot_or_eq_top (Submodule.span (borel C q) {evalScalar s₀ Q • w})).resolve_left
      (by simpa [Submodule.span_singleton_eq_bot] using hw')).symm ▸ Submodule.mem_top :
        v ∈ Submodule.span (borel C q) {evalScalar s₀ Q • w})
  obtain ⟨P, hP⟩ := exists_polynomial_topPoly i ρ σ b ⟨Y, hY⟩ Q
  -- along the family it kills the weight space, so the component along `v` vanishes
  have hP0 : P = 0 := by
    refine P.eq_zero_of_infinite_isRoot (hS.mono fun s hs => ?_)
    obtain ⟨M, hMh, hfin, hMN, hMw⟩ := hM s hs
    have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight hMh
    obtain ⟨vM, -, hvM, -, -, -, htopM, huniqM⟩ := exists_familyVector hC hind hq hMh.2
    set U := QuantumAffine.Borel.weightSpace C q M (rootWeight C q (-fun j => (n j : ℤ))) with hU
    have hkill : ∀ z ∈ U, evalScalar s Q • z = 0 := by
      intro z hz
      have hle : U ≤ LinearMap.ker (Algebra.lsmul ℂ ℂ M (evalScalar s Q)) := by
        rw [hU, ← QChar.iSup_weightSpace_inf_phiSpace hφ]
        refine iSup_le fun Θ' u hu => LinearMap.mem_ker.2 ?_
        by_cases h0 : U ⊓ QChar.phiSpace C q M Θ' = ⊥
        · rw [(Submodule.eq_bot_iff _).1 h0 u hu, map_zero]
        obtain ⟨x, hxT, hxΘ⟩ := hMw Θ' h0
        rw [hop s M]
        refine list_prod_apply_eq_zero (hcomm s M)
          (List.mem_map.2 ⟨x, Finset.mem_toList.2 hxT, rfl⟩) ?_
        have hpow := QChar.pow_finrank_apply_eq_zero (U := U)
          (f := fun p : I × ℕ => phiPlus C q M p.1 p.2)
          (fun p _ hu' => QChar.phiPlus_mem_weightSpace hφ p hu') hu.1 hu.2 (y₁ x, y₂ x)
        rw [hxΘ] at hpow
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hMN
        rw [hr, Nat.add_comm, pow_add, End.mul_apply, hpow, map_zero]
      exact hle hz
    have hzU : act C q M Y vM ∈ U := by
      rw [hU, ← one_mul (rootWeight C q _)]
      exact act_mem_weightSpace_of_mem_adWeight hY hYμ hvM
    change P.eval s = 0
    rw [hP]
    refine huniqM _ ?_
    have h := htopM ((b * evalScalar s Q * ⟨Y, hY⟩ : borel C q) : QuantumLoop C q) (Subtype.prop _)
    rw [act_coe, Algebra.lsmul_apply, mul_smul, mul_smul,
      show (⟨Y, hY⟩ : borel C q) • vM = act C q M Y vM from (act_apply hY vM).symm,
      hkill _ hzU, smul_zero, zero_sub, neg_mem_iff] at h
    exact h
  have hfin := htop ((b * evalScalar s₀ Q * ⟨Y, hY⟩ : borel C q) : QuantumLoop C q)
    (Subtype.prop _)
  rw [← hP, hP0, Polynomial.eval_zero, zero_smul, sub_zero, act_coe, Algebra.lsmul_apply,
    mul_smul, mul_smul, show (⟨Y, hY⟩ : borel C q) • v = w by rw [← act_apply hY, hYw],
    hb] at hfin
  exact one_ne_zero (huniq 1 (by rwa [one_smul]))

end GarsideBaxter.Prefundamental
