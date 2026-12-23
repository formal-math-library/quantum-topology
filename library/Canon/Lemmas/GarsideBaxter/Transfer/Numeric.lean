/-
From the eigenvalues at a generic point of the torus to those at almost every complex point.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.EigenSeries
import Canon.Lemmas.GarsideBaxter.Transfer.Evaluation
import Canon.Lemmas.GarsideBaxter.Transfer.Specialisation
import Canon.Lemmas.GarsideBaxter.Transfer.TorusAlgebra

/-!
# Spectra at almost every point of the torus

On a weight space of `W` the coefficients of the transfer matrix of a type 1 module form a matrix
of Laurent polynomials, whose value at `u` is the block of `t_V(z, u)`.  If at one generic point,
over some algebraically closed field, every system of joint eigenvalues on every weight space is
given by polynomials `Q_i` through the q-characters, then the same holds at every complex point off
the zero set of some nonzero polynomial.

## Main declarations

* `GarsideBaxter.Transfer.weightBlock`, `GarsideBaxter.Transfer.coefficientMatrix`.
* `GarsideBaxter.Transfer.exists_mvPolynomial_forall_spectrum`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

section Block

variable (W : TypeOneModule C q) (z : I → ℤ)

/-- The block of an operator on a weight space. -/
noncomputable def weightBlock :
    End ℂ W →ₗ[ℂ] End ℂ (QuantumAffine.weightSpace C q W z) where
  toFun T := componentProjection (QuantumAffine.weightSpace C q W) z ∘ₗ T ∘ₗ
    (QuantumAffine.weightSpace C q W z).subtype
  map_add' T T' := by simp [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c T := by simp [LinearMap.smul_comp, LinearMap.comp_smul]

variable {W z}

omit [Fintype I] [DecidableEq I] in
/-- The block of an operator that keeps the weight space is its restriction. -/
theorem coe_weightBlock_apply (hq : ¬ IsOfFinOrder q) {T : End ℂ W}
    (hT : ∀ w ∈ QuantumAffine.weightSpace C q W z, T w ∈ QuantumAffine.weightSpace C q W z)
    (w : QuantumAffine.weightSpace C q W z) : (weightBlock W z T w : W) = T w :=
  componentProjection_apply_of_mem
    (QuantumAffine.iSupIndep_weightSpace (Borel.not_isOfFinOrder_qPow hq)) W.typeOne.2 (hT w w.2)

omit [Fintype I] [DecidableEq I] in
/-- Blocks multiply. -/
theorem weightBlock_mul (hq : ¬ IsOfFinOrder q) {S T : End ℂ W}
    (hS : ∀ w ∈ QuantumAffine.weightSpace C q W z, S w ∈ QuantumAffine.weightSpace C q W z)
    (hT : ∀ w ∈ QuantumAffine.weightSpace C q W z, T w ∈ QuantumAffine.weightSpace C q W z) :
    weightBlock W z (S * T) = weightBlock W z S * weightBlock W z T := by
  refine LinearMap.ext fun w => Subtype.ext ?_
  rw [coe_weightBlock_apply hq (fun x hx => hS (T x) (hT x hx)), Module.End.mul_apply,
    Module.End.mul_apply, coe_weightBlock_apply hq hS, coe_weightBlock_apply hq hT]

omit [Fintype I] [DecidableEq I] in
/-- A generalised eigenvector in a weight space is one of the block. -/
theorem mem_maxGenEigenspace_weightBlock (hq : ¬ IsOfFinOrder q) {n : Type*} [Fintype n]
    [DecidableEq n] (b : Basis n ℂ (QuantumAffine.weightSpace C q W z)) {T : End ℂ W}
    (hT : ∀ w ∈ QuantumAffine.weightSpace C q W z, T w ∈ QuantumAffine.weightSpace C q W z)
    {c : ℂ} {w : QuantumAffine.weightSpace C q W z} (hw : (w : W) ∈ T.maxGenEigenspace c) :
    (⇑(b.repr w) : n → ℂ) ∈ Module.End.maxGenEigenspace
      (Matrix.toLinAlgEquiv' (LinearMap.toMatrix b b (weightBlock W z T))) c := by
  obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).1 hw
  refine (End.mem_maxGenEigenspace _ _ _).2 ⟨k, ?_⟩
  set B : End ℂ (QuantumAffine.weightSpace C q W z) := weightBlock W z T
  have hpow : ∀ j : ℕ, ((((B - c • (1 : End ℂ _)) ^ j :
      End ℂ (QuantumAffine.weightSpace C q W z)) w : QuantumAffine.weightSpace C q W z) : W) =
      ((T - c • (1 : End ℂ W)) ^ j) w := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, ← ih]
      simp [B, coe_weightBlock_apply hq hT]
  have hconj : Matrix.toLinAlgEquiv' (LinearMap.toMatrix b b B) - c • (1 : End ℂ (n → ℂ)) =
      Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv b (B - c • 1)) := by
    rw [map_sub, map_smul, map_one, map_sub, map_smul, map_one]
    rfl
  rw [hconj, ← map_pow, ← map_pow, Matrix.toLinAlgEquiv'_apply]
  change Matrix.mulVec (LinearMap.toMatrix b b _) _ = _
  rw [LinearMap.toMatrix_mulVec_repr]
  have h0 : ((B - c • (1 : End ℂ _)) ^ k : End ℂ (QuantumAffine.weightSpace C q W z)) w = 0 :=
    Subtype.ext ((hpow k).trans hk)
  rw [h0, map_zero, Finsupp.coe_zero]

end Block

variable (Θ : (Option I → ℕ) → TensorProduct ℂ (borel C q) (QuantumLoop C q)) (h : ℂ)
  (W : TypeOneModule C q) (hq : ¬ IsOfFinOrder q) {z : I → ℤ} {n : Type*} [Fintype n]
  [DecidableEq n] (b : Basis n ℂ (QuantumAffine.weightSpace C q W z))

/-- The coefficient of `z^m` of `t_V(z, u)` on a weight space of `W`, as a matrix of Laurent
polynomials in `u`. -/
noncomputable def coefficientMatrix (V : TypeOneModule C q) (m : ℕ) :
    Matrix n n (TorusAlgebra I) :=
  ∑ y ∈ (finite_setOf_weightSpace_ne_bot V hq).toFinset,
    (LinearMap.toMatrix b b
      (weightBlock W z (twistedTrace C q Θ h (Borel.restrict C q V) W m y))).map
        (AddMonoidAlgebra.single y)

/-- At a complex point the matrix is the block of the transfer matrix. -/
theorem map_coefficientMatrix (V : TypeOneModule C q) (m : ℕ) (u : I → ℂˣ) :
    (coefficientMatrix Θ h W hq b V m).map (torusEval u) =
      LinearMap.toMatrix b b
        (weightBlock W z (torusSum (twistedTrace C q Θ h (Borel.restrict C q V) W m) u)) := by
  rw [transferMatrix_restrict_eq_sum h W u m
      (S := (finite_setOf_weightSpace_ne_bot V hq).toFinset)
      (fun y hy => (Set.Finite.mem_toFinset _).2 hy),
    map_sum, map_sum, coefficientMatrix]
  ext r c
  simp [Matrix.sum_apply, torusEval_single, mul_comm]

variable {Θ h W}

/-- The matrices commute when the transfer matrices do at every complex point. -/
theorem commute_coefficientMatrix {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ)
    (hcomm : ∀ (u : I → ℂˣ) (V V' : TypeOneModule C q) (m m' : ℕ),
      Commute (torusSum (twistedTrace C q Θ h (Borel.restrict C q V) W m) u)
        (torusSum (twistedTrace C q Θ h (Borel.restrict C q V') W m') u))
    (V V' : TypeOneModule C q) (m m' : ℕ) :
    Commute (coefficientMatrix Θ h W hq b V m) (coefficientMatrix Θ h W hq b V' m') := by
  refine Matrix.ext fun r c => torusAlgebra_ext fun u => ?_
  have key : ((coefficientMatrix Θ h W hq b V m) * coefficientMatrix Θ h W hq b V' m').map
      (torusEval u) =
      ((coefficientMatrix Θ h W hq b V' m') * coefficientMatrix Θ h W hq b V m).map
        (torusEval u) := by
    have hpres := fun V m (w : W) (hw : w ∈ QuantumAffine.weightSpace C q W z) =>
      transferMatrix_restrict_mem_weightSpace V hq hΘ h W u m hw
    rw [Matrix.map_mul, Matrix.map_mul, map_coefficientMatrix, map_coefficientMatrix,
      ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul,
      ← weightBlock_mul hq (hpres V m) (hpres V' m'),
      ← weightBlock_mul hq (hpres V' m') (hpres V m), (hcomm u V V' m m').eq]
  exact congrFun (congrFun key r) c

/-- A joint generalised eigenvector of weight `z` gives a system of joint eigenvalues of the
matrices at the point. -/
theorem isEigenSystem_map_coefficientMatrix {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ)
    (hcomm : ∀ (u : I → ℂˣ) (V V' : TypeOneModule C q) (m m' : ℕ),
      Commute (torusSum (twistedTrace C q Θ h (Borel.restrict C q V) W m) u)
        (torusSum (twistedTrace C q Θ h (Borel.restrict C q V') W m') u))
    (u : I → ℂˣ) {μ : TypeOneModule C q × ℕ → ℂ} {w : QuantumAffine.weightSpace C q W z}
    (hw : w ≠ 0) (hμ : ∀ x : TypeOneModule C q × ℕ, (w : W) ∈ End.maxGenEigenspace
      (torusSum (twistedTrace C q Θ h (Borel.restrict C q x.1) W x.2) u) (μ x)) :
    IsEigenSystem (fun x : TypeOneModule C q × ℕ =>
      (coefficientMatrix Θ h W hq b x.1 x.2).map (torusEval u)) μ := by
  refine isEigenSystem_of_maxGenEigenspace (w := (⇑(b.repr w) : n → ℂ)) ?_ ?_ fun x => ?_
  · intro x y
    exact (commute_coefficientMatrix hq b hΘ hcomm x.1 y.1 x.2 y.2).map
      (torusEval u).toRingHom.mapMatrix
  · intro h0
    exact hw (b.repr.map_eq_zero_iff.1 (DFunLike.coe_injective (h0.trans Finsupp.coe_zero.symm)))
  · rw [map_coefficientMatrix]
    exact mem_maxGenEigenspace_weightBlock hq b
      (fun w' hw' => transferMatrix_restrict_mem_weightSpace x.1 hq hΘ h W u x.2 hw') (hμ x)

section Equations

variable (C q h)
variable (ω : I → ℤ) (top : I × ℂˣ →₀ ℤ) (ht : I → ℕ)

/-- The equation saying that the unknown of `(V, m)` is the `m`-th coefficient of the series of
`V`, in the unknown coefficients of the `Q_i`. -/
noncomputable def spectrumEquation (x : TypeOneModule C q × ℕ) :
    MvPolynomial ((Σ i, Fin (ht i)) ⊕ TypeOneModule C q × ℕ) (TorusAlgebra I) :=
  MvPolynomial.X (Sum.inr x) - PowerSeries.coeff x.2
    (eigenSeries C q h ω top ht
      (fun i => Units.map MvPolynomial.C.toMonoidHom (coordUnit i))
      (fun a => MvPolynomial.X (Sum.inl a)) x.1)

variable {F : Type*} [Field F] [Algebra ℂ F]

/-- The value of the equation at a point. -/
theorem eval_spectrumEquation (v : I → Fˣ) (p : (Σ i, Fin (ht i)) → F)
    (ν : TypeOneModule C q × ℕ → F) (x : TypeOneModule C q × ℕ) :
    MvPolynomial.eval₂ (torusEval v).toRingHom (Sum.elim p ν)
        (spectrumEquation C q h ω top ht x) =
      ν x - PowerSeries.coeff x.2 (eigenSeries C q h ω top ht v p x.1) := by
  set g := MvPolynomial.aevalTower (torusEval v) (Sum.elim p ν)
  change g (spectrumEquation C q h ω top ht x) = _
  rw [spectrumEquation, map_sub, MvPolynomial.aevalTower_X, Sum.elim_inr]
  congr 1
  refine ((PowerSeries.coeff_map g.toRingHom x.2 _).symm.trans ?_)
  rw [map_eigenSeries]
  congr 2
  · funext i
    exact Units.ext ((MvPolynomial.aevalTower_C _ _ _).trans (torusEval_coordUnit v i))
  · funext a
    exact MvPolynomial.aevalTower_X _ _ _

/-- The product of the top coefficients of the unknown polynomials. -/
noncomputable def leadingProduct : MvPolynomial (Σ i, Fin (ht i)) (TorusAlgebra I) :=
  ∏ i, (polyOf ht MvPolynomial.X i).coeff (ht i)

omit [DecidableEq I] in
/-- The value of the product of the top coefficients. -/
theorem eval_leadingProduct (v : I → Fˣ) (p : (Σ i, Fin (ht i)) → F) :
    MvPolynomial.eval₂ (torusEval v).toRingHom p (leadingProduct ht) =
      ∏ i, (polyOf ht p i).coeff (ht i) := by
  change MvPolynomial.eval₂Hom _ p _ = _
  rw [leadingProduct, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Polynomial.coeff_map, map_polyOf]
  congr 2
  funext a
  simp

end Equations

variable {e₀ : borel C q} {f₀ : QuantumLoop C q} {ω : I → ℤ} {top : I × ℂˣ →₀ ℤ}
  {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra ℂ Ω] {v : I → Ωˣ}

/-- **One weight space.** -/
theorem exists_mvPolynomial_of_weight {ht : I → ℕ}
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ)
    (hcomm : ∀ (u : I → ℂˣ) (V V' : TypeOneModule C q) (m m' : ℕ),
      Commute (torusSum (twistedTrace C q Θ h (Borel.restrict C q V) W m) u)
        (torusSum (twistedTrace C q Θ h (Borel.restrict C q V') W m') u))
    (hv : Function.Injective (torusEval v))
    (hspec : ∀ (μ : TypeOneModule C q → ℕ → Ω) (w : n → Ω), w ≠ 0 →
      (∀ V m, ((coefficientMatrix Θ h W hq b V m).map (torusEval v)).mulVec w = μ V m • w) →
      ∃ Q : I → Polynomial Ω, (∀ i, (Q i).coeff 0 = 1 ∧ (Q i).natDegree = ht i) ∧
        ∀ V, HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.mk (μ V)) =
          spectrumSeries C q h ω top ht (fun i => (v i : Ω)) Q V) :
    ∃ P : MvPolynomial I ℂ, P ≠ 0 ∧ ∀ u : I → ℂˣ,
      MvPolynomial.eval (fun i => (u i : ℂ)) P ≠ 0 →
      ∀ (μ : TypeOneModule C q → ℕ → ℂ) (w : W), w ≠ 0 →
        w ∈ QuantumAffine.weightSpace C q W z →
        (∀ V m, w ∈ End.maxGenEigenspace
          (torusSum (twistedTrace C q Θ h (Borel.restrict C q V) W m) u) (μ V m)) →
        ∃ Q : I → Polynomial ℂ, (∀ i, (Q i).coeff 0 = 1 ∧ (Q i).natDegree = ht i) ∧
          ∀ V, HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk (μ V)) =
            spectrumSeries C q h ω top ht (fun i => (u i : ℂ)) Q V := by
  let _ : Algebra (TorusAlgebra I) Ω := (torusEval v).toRingHom.toAlgebra
  obtain ⟨P, hP, hPspec⟩ := exists_ne_zero_forall_specialisation (Ω := Ω) hv
    (fun x : TypeOneModule C q × ℕ => coefficientMatrix Θ h W hq b x.1 x.2)
    (fun x y => commute_coefficientMatrix hq b hΘ hcomm x.1 y.1 x.2 y.2)
    (spectrumEquation C q h ω top ht) (leadingProduct ht) fun μ ⟨w, hw, hμ⟩ => by
      obtain ⟨Q, hQ, hid⟩ := hspec (fun V m => μ (V, m)) w hw fun V m => hμ (V, m)
      have hpoly : polyOf ht (fun a => (Q a.1).coeff ((a.2 : ℕ) + 1)) = Q :=
        funext fun i => polyOf_coeff (fun i => (hQ i).1) (fun i => (hQ i).2.le) i
      refine ⟨fun a => (Q a.1).coeff ((a.2 : ℕ) + 1), fun x => ?_, ?_⟩
      · refine (eval_spectrumEquation C q h ω top ht v _ μ x).trans ?_
        have := hid x.1
        rw [← hpoly, ← ofPowerSeries_eigenSeries] at this
        rw [← HahnSeries.ofPowerSeries_injective this, PowerSeries.coeff_mk, sub_self]
      · refine (eval_leadingProduct ht v _).trans_ne ?_
        rw [hpoly]
        refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
        rw [← (hQ i).2]
        exact Polynomial.leadingCoeff_ne_zero.2 fun h0 => by simpa [h0] using (hQ i).1
  obtain ⟨P', hP', hP'P⟩ := exists_eval_polynomial hP
  refine ⟨P', hP', fun u hu μ w hw0 hw hμ => ?_⟩
  obtain ⟨p, hp, hpg⟩ := hPspec (torusEval u) (hP'P u hu) (fun x => μ x.1 x.2)
    (isEigenSystem_map_coefficientMatrix hq b hΘ hcomm u (w := ⟨w, hw⟩)
      (fun h0 => hw0 (congrArg Subtype.val h0)) fun x => hμ x.1 x.2)
  rw [eval_leadingProduct, Finset.prod_ne_zero_iff] at hpg
  refine ⟨polyOf ht p, fun i => ⟨coeff_zero_polyOf ht p i,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (natDegree_polyOf_le ht p i)
      (hpg i (Finset.mem_univ i))⟩, fun V => ?_⟩
  rw [← ofPowerSeries_eigenSeries]
  congr 1
  ext m
  have := hp (V, m)
  rw [eval_spectrumEquation, sub_eq_zero] at this
  rw [PowerSeries.coeff_mk]
  exact this

/-- **Spectra at almost every point from spectra at a generic point.** -/
theorem exists_mvPolynomial_forall_spectrum (hC : C.IsFiniteType)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ)
    (hcomm : ∀ (u : I → ℂˣ) (V V' : TypeOneModule C q) (m m' : ℕ),
      Commute (torusSum (twistedTrace C q Θ h (Borel.restrict C q V) W m) u)
        (torusSum (twistedTrace C q Θ h (Borel.restrict C q V') W m') u))
    (hv : Function.Injective (torusEval v))
    (hspec : ∀ (y : I → ℤ) (ht : I → ℕ),
      (∀ j, ω j - y j = ∑ i, C.cartan j i * (ht i : ℤ)) →
      ∀ (D : ℕ) (b : Basis (Fin D) ℂ (QuantumAffine.weightSpace C q W y))
        (μ : TypeOneModule C q → ℕ → Ω) (w : Fin D → Ω), w ≠ 0 →
      (∀ V m, ((coefficientMatrix Θ h W hq b V m).map (torusEval v)).mulVec w = μ V m • w) →
      ∃ Q : I → Polynomial Ω, (∀ i, (Q i).coeff 0 = 1 ∧ (Q i).natDegree = ht i) ∧
        ∀ V, HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.mk (μ V)) =
          spectrumSeries C q h ω top ht (fun i => (v i : Ω)) Q V) :
    ∃ P : MvPolynomial I ℂ, P ≠ 0 ∧ ∀ u : I → ℂˣ,
      MvPolynomial.eval (fun i => (u i : ℂ)) P ≠ 0 →
      ∀ (y : I → ℤ) (ht : I → ℕ), (∀ j, ω j - y j = ∑ i, C.cartan j i * (ht i : ℤ)) →
      ∀ (μ : TypeOneModule C q → ℕ → ℂ) (w : W), w ≠ 0 →
        w ∈ QuantumAffine.weightSpace C q W y →
        (∀ V m, w ∈ End.maxGenEigenspace
          (torusSum (twistedTrace C q Θ h (Borel.restrict C q V) W m) u) (μ V m)) →
        ∃ Q : I → Polynomial ℂ, (∀ i, (Q i).coeff 0 = 1 ∧ (Q i).natDegree = ht i) ∧
          ∀ V, HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk (μ V)) =
            spectrumSeries C q h ω top ht (fun i => (u i : ℂ)) Q V := by
  classical
  have hone : ∀ y : I → ℤ, ∃ P : MvPolynomial I ℂ, P ≠ 0 ∧ ∀ u : I → ℂˣ,
      MvPolynomial.eval (fun i => (u i : ℂ)) P ≠ 0 →
      ∀ ht : I → ℕ, (∀ j, ω j - y j = ∑ i, C.cartan j i * (ht i : ℤ)) →
      ∀ (μ : TypeOneModule C q → ℕ → ℂ) (w : W), w ≠ 0 →
        w ∈ QuantumAffine.weightSpace C q W y →
        (∀ V m, w ∈ End.maxGenEigenspace
          (torusSum (twistedTrace C q Θ h (Borel.restrict C q V) W m) u) (μ V m)) →
        ∃ Q : I → Polynomial ℂ, (∀ i, (Q i).coeff 0 = 1 ∧ (Q i).natDegree = ht i) ∧
          ∀ V, HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk (μ V)) =
            spectrumSeries C q h ω top ht (fun i => (u i : ℂ)) Q V := fun y => by
    by_cases hy : ∃ ht : I → ℕ, ∀ j, ω j - y j = ∑ i, C.cartan j i * (ht i : ℤ)
    · obtain ⟨ht, hht⟩ := hy
      obtain ⟨P, hP, hPu⟩ := exists_mvPolynomial_of_weight (z := y) (ht := ht) hq
        (Module.finBasis ℂ (QuantumAffine.weightSpace C q W y)) hΘ hcomm hv
        (hspec y ht hht _ _)
      refine ⟨P, hP, fun u hu ht' hht' => ?_⟩
      have heq : (fun i => (ht' i : ℤ)) = fun i => (ht i : ℤ) := hC.toWeight_injective <| by
        funext j
        simp only [C.toWeight_apply, mul_comm _ (C.cartan j _)]
        rw [← hht', hht]
      obtain rfl : ht' = ht := funext fun i => by exact_mod_cast congrFun heq i
      exact hPu u hu
    · exact ⟨1, one_ne_zero, fun u _ ht hht => absurd ⟨ht, hht⟩ hy⟩
  choose P hP hPu using hone
  set S := (finite_setOf_weightSpace_ne_bot W hq).toFinset
  refine ⟨∏ y ∈ S, P y, Finset.prod_ne_zero_iff.2 fun y _ => hP y,
    fun u hu y ht hht μ w hw0 hw hμ => hPu y u ?_ ht hht μ w hw0 hw hμ⟩
  rw [map_prod] at hu
  exact Finset.prod_ne_zero_iff.1 hu y ((Set.Finite.mem_toFinset _).2
    ((Submodule.ne_bot_iff _).2 ⟨w, hw, hw0⟩))

/-- Over `ℂ` the quotient of Laurent series is the one displayed by the spectral theorem. -/
theorem spectrumSeries_complex (ht : I → ℕ) (u : I → ℂ) (Q : I → Polynomial ℂ)
    (V : TypeOneModule C q) :
    spectrumSeries C q h ω top ht u Q V =
      (qCharacter C q V).coeff.sum fun mon c => (c : LaurentSeries ℂ) *
        mon.prod fun x e =>
          (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C
              (((q : ℂ) ^ C.d x.1) ^ ht x.1 *
                Complex.exp (-h * (weightPairing C (Pi.single x.1 1) ω : ℂ)) * u x.1)) *
            HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale
              ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹)
              ((Q x.1 : PowerSeries ℂ) * baxterSeries C q top x.1)) /
            HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale
              ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1)
              ((Q x.1 : PowerSeries ℂ) * baxterSeries C q top x.1))) ^ e := by
  simp [spectrumSeries, PowerSeries.map_id]

end GarsideBaxter.Transfer
