/-
The completed module of a row is the Grothendieck group with scalars extended to the series.
-/
import Canon.Lemmas.FloerLinks.Webster.CompletionBasis
import Canon.Lemmas.FurtherNotions.Proofs.WebsterClass.Resolution

/-!
# The completed module is the completed Grothendieck group

By Webster's Theorem 4.38 the Grothendieck group of the graded projective modules over `T^λ` is a
form of the tensor product `V_λ`. So the completed module of a row is this group, with scalars
extended from the Laurent polynomials to the Laurent series in `q^(-1/D)`: the group has a finite
basis that goes to a basis of the completed module, and every map of the group into a module over
the series that takes shifts to powers of the variable factors through the completed module in
exactly one way.

## Main results

* `FurtherNotions.WebsterClass.exists_basis_classMap`: a finite basis of the Grothendieck group goes to
  a basis of the completed module.
* `FurtherNotions.WebsterClass.existsUnique_lift`: the universal property of the extension of scalars.
-/

noncomputable section

universe u v

open CategoryTheory

open scoped DirectSum LaurentPolynomial TensorProduct

namespace FurtherNotions.WebsterClass

open KLR KLR.CupCap KLR.TensorProductAlgebra FoamCat.Webster QuantumGroup FloerLinks.Webster

section Form

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D l : ℕ}
  {ls : Fin l → I → ℕ} {ν : Multiset I}

omit [Fact (IsParameterPolynomials C Q)] in
/-- The piece of `T^λ` cut by two idempotents is the corner. -/
theorem map_cutMap_eq_corner (s t : StendhalTriple ls ν) (j : ℤ) :
    (grading C Q D ls ν j).map (cutMap Q ls s t) =
      IdemModule.corner (grading C Q D ls ν) (idem Q ls s) (idem Q ls t) j := by
  refine le_antisymm ?_ fun x ⟨hx, hxn⟩ => ⟨x, hxn, hx⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨?_, ?_⟩
  · show idem Q ls s * (idem Q ls s * x * idem Q ls t) * idem Q ls t = idem Q ls s * x * idem Q ls t
    rw [← mul_assoc, ← mul_assoc, idem_mul_idem Q ls s, mul_assoc (_ * x), idem_mul_idem Q ls t]
  · have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded
      (idem_mem_grading (form C D) (symmetrizer C D) Q ls s) hx)
      (idem_mem_grading (form C D) (symmetrizer C D) Q ls t)
    rwa [zero_add, add_zero] at h

end Form

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)]
  {D m : ℕ} [NeZero D] [NeZero m] {n : ℕ}

section Form

variable {ls : Fin n → I → ℕ}
  {B : (⨁ ν, KTheory.GradedK0 (grading C Q D ls ν)) →+
    (⨁ ν, KTheory.GradedK0 (grading C Q D ls ν)) →+ LaurentSeries ℤ}

omit [Fintype I] in
/-- The Euler form with the projective module of a triple is the graded dimension. -/
theorem eulerForm_projClass (hB : K0.IsEulerForm (form C D) (symmetrizer C D) Q ls B)
    {ν : Multiset I} (s : StendhalTriple ls ν) (y : KTheory.GradedK0 (grading C Q D ls ν)) :
    (B (DirectSum.of (fun ν => KTheory.GradedK0 (grading C Q D ls ν)) ν
        (K0.projClass (form C D) (symmetrizer C D) Q ls s))
      (DirectSum.of (fun ν => KTheory.GradedK0 (grading C Q D ls ν)) ν y) : QSeries) =
      k0Series (𝟭 (Mod C Q D ls ν)) s y := by
  have : IsDomain QSeries := inferInstanceAs (IsDomain (LaurentSeries ℤ))
  set u := DirectSum.of (fun ν => KTheory.GradedK0 (grading C Q D ls ν)) ν
    (K0.projClass (form C D) (symmetrizer C D) Q ls s)
  let f : KTheory.GradedK0 (grading C Q D ls ν) →+ QSeries :=
    (B u).comp (DirectSum.of (fun ν => KTheory.GradedK0 (grading C Q D ls ν)) ν)
  have hT (a : ℤ) z : f ((LaurentPolynomial.T a : ℤ[T;T⁻¹]) • z) =
      shiftHom (LaurentPolynomial.T a) * f z := by
    rw [shiftHom_T]
    show B _ (DirectSum.of (fun ν => KTheory.GradedK0 (grading C Q D ls ν)) ν _) = _
    rw [DirectSum.of_smul]
    exact hB.T_smul_right _ _ _ _ a _ _
  have hf (p : ℤ[T;T⁻¹]) z : f (p • z) = shiftHom p * f z := map_laurent_smul f shiftHom hT p z
  have hg (p : ℤ[T;T⁻¹]) (z : KTheory.GradedK0 (grading C Q D ls ν)) :
      k0Series (𝟭 (Mod C Q D ls ν)) s (p • z) = shiftHom p * k0Series (𝟭 (Mod C Q D ls ν)) s z :=
    k0Series_smul _ (fun _ => ⟨Iso.refl _⟩) s p z
  have hfg (t) : f (K0.projClass (form C D) (symmetrizer C D) Q ls t) =
      k0Series (𝟭 (Mod C Q D ls ν)) s (K0.projClass (form C D) (symmetrizer C D) Q ls t) := by
    refine Eq.trans ?_ (pieceSeries_projObj s t).symm
    refine qSeries_ext fun j => ((hB.coeff_projClass _ _ _ _ s t j).2).trans ?_
    rw [coeff_gram, gramDim, map_cutMap_eq_corner]
  obtain ⟨d, hd, a, ha⟩ := hasProjectiveSpan (Q := Q) (C := C) (D := D) (ls := ls) (ν := ν) y
  have hd' : shiftHom d ≠ 0 := fun h0 => hd (shiftHom_injective (h0.trans (map_zero shiftHom).symm))
  refine mul_left_cancel₀ (M₀ := QSeries) hd' ((hf d y).symm.trans (Eq.trans ?_ (hg d y)))
  rw [ha, map_sum, map_sum]
  exact Finset.sum_congr rfl fun t _ => (hf _ _).trans ((congrArg _ (hfg t)).trans (hg _ _).symm)

/-- The Euler form is unimodular in units of `1 / D`. -/
theorem exists_unimodular_scaled (hC : C.IsFiniteType) (Q : I → I → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials C Q)] (D : ℕ) [NeZero D] (ls : Fin n → I → ℕ) :
    ∃ (B : (⨁ ν, KTheory.GradedK0 (grading C Q D ls ν)) →+
        (⨁ ν, KTheory.GradedK0 (grading C Q D ls ν)) →+ LaurentSeries ℤ)
      (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (x : J → ⨁ ν, KTheory.GradedK0 (grading C Q D ls ν)),
      K0.IsEulerForm (form C D) (symmetrizer C D) Q ls B ∧
        Submodule.span ℤ[T;T⁻¹] (Set.range x) = ⊤ ∧
          IsUnit (Matrix.of fun i j => B (x i) (x j)).det := by
  have : Fact (IsParameterPolynomials (scaledDatum C D) Q) :=
    ⟨isParameterPolynomials_scaledDatum Fact.out⟩
  have transport : ∀ (c : I → I → ℤ) (d : I → ℤ) [Fact (KLRAlgebra.IsHomogeneous c Q)]
      [Fact (∀ i, c i i = 2 * d i)],
      (scaledDatum C D).pairing = c → (fun i => ((scaledDatum C D).d i : ℤ)) = d →
      ∃ (B : (⨁ ν, KTheory.GradedK0 (TensorProductAlgebra.grading c d Q ls ν)) →+
          (⨁ ν, KTheory.GradedK0 (TensorProductAlgebra.grading c d Q ls ν)) →+ LaurentSeries ℤ)
        (J : Type) (_ : Fintype J) (_ : DecidableEq J)
        (x : J → ⨁ ν, KTheory.GradedK0 (TensorProductAlgebra.grading c d Q ls ν)),
        K0.IsEulerForm c d Q ls B ∧ Submodule.span ℤ[T;T⁻¹] (Set.range x) = ⊤ ∧
          IsUnit (Matrix.of fun i j => B (x i) (x j)).det := by
    rintro _ _ _ _ rfl rfl
    obtain ⟨B, hB⟩ := K0.exists_isEulerForm (scaledDatum C D).pairing
      (fun i => ((scaledDatum C D).d i : ℤ)) Q ls fun _ =>
        finite_of_parameters (Fact.out : IsParameterPolynomials C Q) _ _
    obtain ⟨J, hJ, hJ', x, hx⟩ := exists_unimodular_family (OneRed.isFiniteType_scaledDatum hC) hB
    exact ⟨B, J, hJ, hJ', x, hB, hx⟩
  exact transport _ _ (scaledDatum_pairing C D) (scaledDatum_d C D)

end Form

variable {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w} {r : Fin n → (I → ℕ) × Bool}
  {κ : ∀ ν, KTheory.GradedK0 (grading C Q D (labels C w r) ν) →+ Completion col r}

omit [Fintype I] [NeZero D] in
/-- A family of maps of the Grothendieck groups of the blocks that takes shifts to powers of the
variable is semilinear on their sum. -/
theorem toAddMonoid_smul {N : Type*} [AddCommGroup N] [Module QSeries N]
    {f : ∀ ν, KTheory.GradedK0 (grading C Q D (labels C w r) ν) →+ N}
    (hf : ∀ ν (a : ℤ) y, f ν ((LaurentPolynomial.T a : ℤ[T;T⁻¹]) • y) =
      QSeries.single (m * a) 1 • f ν y) (p : ℤ[T;T⁻¹])
    (z : ⨁ ν, KTheory.GradedK0 (grading C Q D (labels C w r) ν)) :
    DirectSum.toAddMonoid f (p • z) =
      ((qSubst m).comp shiftHom : ℤ[T;T⁻¹] →+* QSeries) p • DirectSum.toAddMonoid f z := by
  set ψ : ℤ[T;T⁻¹] →+* QSeries := (qSubst m).comp shiftHom
  have hT (a : ℤ) : ψ (LaurentPolynomial.T a) = QSeries.single (m * a) 1 :=
    (congrArg (qSubst m) (shiftHom_T a)).trans (qSubst_single m a 1)
  induction z using DirectSum.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | of ν y =>
    rw [← DirectSum.of_smul, DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of]
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_smul]
    | C_mul_T a b =>
      have hC : LaurentPolynomial.C b = (b : ℤ[T;T⁻¹]) := map_intCast LaurentPolynomial.C b
      rw [hC, mul_smul, Int.cast_smul_eq_zsmul, map_zsmul, hf, map_mul, map_intCast, mul_smul,
        Int.cast_smul_eq_zsmul, hT]

/-- The pairing of the image of a class with a triple is the Euler form with its projective
module. -/
theorem apply_toAddMonoid
    {Λ : Completion col r →ₗ[QSeries] ((Σ ν, StendhalTriple (labels C w r) ν) → QSeries)}
    (h : IsGramPairing Q Λ) (hD : D * m = C.index.natAbs) (hκ : ∀ ν, IsClassMap col r m (κ ν))
    {B : (⨁ ν, KTheory.GradedK0 (grading C Q D (labels C w r) ν)) →+
      (⨁ ν, KTheory.GradedK0 (grading C Q D (labels C w r) ν)) →+ LaurentSeries ℤ}
    (hB : K0.IsEulerForm (form C D) (symmetrizer C D) Q (labels C w r) B) {ν : Multiset I}
    (s : StendhalTriple (labels C w r) ν)
    (z : ⨁ ν, KTheory.GradedK0 (grading C Q D (labels C w r) ν)) :
    Λ (DirectSum.toAddMonoid κ z) ⟨ν, s⟩ =
      qSubst m (B (DirectSum.of (fun ν => KTheory.GradedK0 (grading C Q D (labels C w r) ν)) ν
        (K0.projClass (form C D) (symmetrizer C D) Q (labels C w r) s)) z) := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero, Pi.zero_apply]
  | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy, map_add, map_add]
  | of μ y =>
    rw [DirectSum.toAddMonoid_of]
    by_cases hμ : ν = μ
    · subst hμ
      exact (((hκ ν).apply_same h hD y ⟨ν, s⟩).1 s rfl).trans
        (congrArg (qSubst m) (eulerForm_projClass hB s y).symm)
    · refine (((hκ μ).apply_same h hD y ⟨ν, s⟩).2 hμ).trans ?_
      rw [hB.1 _ _ _ _ hμ, map_zero]

/-- **The completed module is the completed Grothendieck group**: the Grothendieck group of the
blocks of `T^λ` has a finite basis that goes to a basis of the completed module. -/
theorem exists_basis_classMap (hD : D * m = C.index.natAbs)
    (hκ : ∀ ν, IsClassMap col r m (κ ν)) :
    ∃ (J : Type) (_ : Fintype J)
      (b : Module.Basis J ℤ[T;T⁻¹] (⨁ ν, KTheory.GradedK0 (grading C Q D (labels C w r) ν)))
      (b' : Module.Basis J QSeries (Completion col r)),
      ∀ j, b' j = DirectSum.toAddMonoid κ (b j) := by
  have : IsDomain QSeries := inferInstanceAs (IsDomain (LaurentSeries ℤ))
  obtain ⟨Λ, h⟩ := exists_isGramPairing Q col r
  obtain ⟨B, J, _, _, x, hB, hspan, hdet⟩ := exists_unimodular_scaled hC Q D (labels C w r)
  set κ' := DirectSum.toAddMonoid κ
  let ψ : ℤ[T;T⁻¹] →+* QSeries := (qSubst m).comp shiftHom
  have hψ : Function.Injective ψ := (qSubst_injective m).comp shiftHom_injective
  have hsmul (p : ℤ[T;T⁻¹]) z : κ' (p • z) = ψ p • κ' z :=
    toAddMonoid_smul (fun ν => (hκ ν).map_T_smul) p z
  have hli : LinearIndependent QSeries fun j => κ' (x j) := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    let E : (⨁ ν, KTheory.GradedK0 (grading C Q D (labels C w r) ν)) →+ QSeries :=
      ∑ j, (AddMonoidHom.mulLeft (c j)).comp ((qSubst m).toAddMonoidHom.comp (B.flip (x j)))
    have hE z : E z = ∑ j, c j * qSubst m (B z (x j)) := AddMonoidHom.finsetSum_apply _ _ _
    have hEs (p : ℤ[T;T⁻¹]) z : E (p • z) = ψ (LaurentPolynomial.invert p) * E z :=
      map_laurent_smul E (ψ.comp LaurentPolynomial.invert.toRingEquiv.toRingHom) (fun a z => by
        have h1 : ψ (LaurentPolynomial.invert (LaurentPolynomial.T a)) =
            qSubst m (HahnSeries.single (-a) 1) := by
          rw [LaurentPolynomial.invert_T]
          exact congrArg (qSubst m) (shiftHom_T (-a))
        refine (hE _).trans (Eq.trans ?_ (congrArg₂ (· * ·) h1 (hE z)).symm)
        refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (Finset.mul_sum _ _ _).symm
        rw [hB.T_smul_left, map_mul, mul_left_comm]) p z
    have hE1 (ν) (s : StendhalTriple (labels C w r) ν) :
        E (DirectSum.of (fun ν => KTheory.GradedK0 (grading C Q D (labels C w r) ν)) ν
          (K0.projClass (form C D) (symmetrizer C D) Q (labels C w r) s)) = 0 := by
      have h1 := congrFun (congrArg Λ hc) ⟨ν, s⟩
      rw [map_sum, map_zero, Finset.sum_apply] at h1
      refine (hE _).trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1)
      rw [← apply_toAddMonoid h hD hκ hB s (x j), map_smul]
      rfl
    have hE0 : E = 0 := DirectSum.addHom_ext fun ν y => by
      obtain ⟨d, hd, a, ha⟩ :=
        hasProjectiveSpan (Q := Q) (C := C) (D := D) (ls := labels C w r) (ν := ν) y
      have h1 : ψ (LaurentPolynomial.invert d) ≠ 0 := fun h0 => hd
        (LaurentPolynomial.invert.injective ((hψ (h0.trans (map_zero ψ).symm)).trans
          (map_zero LaurentPolynomial.invert).symm))
      refine mul_left_cancel₀ h1 ((hEs _ _).symm.trans (Eq.trans ?_ (mul_zero _).symm))
      rw [← DirectSum.of_smul, ha, map_sum, map_sum]
      exact Finset.sum_eq_zero fun t _ => by rw [DirectSum.of_smul, hEs, hE1, mul_zero]
    have h0 : (Matrix.of fun i j => qSubst m (B (x i) (x j))).mulVec c = 0 := funext fun i =>
      (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans
        ((hE (x i)).symm.trans (DFunLike.congr_fun hE0 (x i)))
    have hdet' : (Matrix.of fun i j => qSubst m (B (x i) (x j))).det ≠ 0 :=
      (RingHom.map_det (qSubst m) (Matrix.of fun i j => B (x i) (x j))) ▸ (hdet.map _).ne_zero
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet' h0)
  have hmem z : κ' z ∈ Submodule.span QSeries (Set.range fun j => κ' (x j)) := by
    have hz : z ∈ Submodule.span ℤ[T;T⁻¹] (Set.range x) := hspan ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact Submodule.subset_span ⟨j, rfl⟩
    | zero => exact (map_zero κ').symm ▸ zero_mem _
    | add y z _ _ hy hz => exact (map_add κ' y z).symm ▸ add_mem hy hz
    | smul p z _ hz => exact (hsmul p z).symm ▸ Submodule.smul_mem _ _ hz
  have htop : ⊤ ≤ Submodule.span QSeries (Set.range fun j => κ' (x j)) := by
    refine (span_projectiveVector_eq_top col r).ge.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨⟨ν, t⟩, rfl⟩
    have h1 := hmem (DirectSum.of (fun ν => KTheory.GradedK0 (grading C Q D (labels C w r) ν)) ν
      (K0.projClass (form C D) (symmetrizer C D) Q (labels C w r) t))
    rw [DirectSum.toAddMonoid_of, (hκ ν).map_projClass] at h1
    exact h1
  have hli' : LinearIndependent ℤ[T;T⁻¹] x := Fintype.linearIndependent_iff.2 fun c hc j =>
    hψ ((Fintype.linearIndependent_iff.1 hli (fun j => ψ (c j)) (by
      have h1 := congrArg κ' hc
      rw [map_sum, map_zero] at h1
      exact (Finset.sum_congr rfl fun j _ => (hsmul (c j) (x j)).symm).trans h1) j).trans
        (map_zero ψ).symm)
  exact ⟨J, inferInstance, Module.Basis.mk hli' hspan.ge, Module.Basis.mk hli htop, fun j => by
    rw [Module.Basis.mk_apply, Module.Basis.mk_apply]⟩

/-- **The universal property**: a family of maps of the Grothendieck groups of the blocks into a
module over the series that takes shifts to powers of the variable factors in exactly one way
through the completed module. -/
theorem existsUnique_lift (hD : D * m = C.index.natAbs) (hκ : ∀ ν, IsClassMap col r m (κ ν))
    {N : Type*} [AddCommGroup N] [Module QSeries N]
    (f : ∀ ν, KTheory.GradedK0 (grading C Q D (labels C w r) ν) →+ N)
    (hf : ∀ ν (a : ℤ) y, f ν ((LaurentPolynomial.T a : ℤ[T;T⁻¹]) • y) =
      QSeries.single (m * a) 1 • f ν y) :
    ∃! F : Completion col r →ₗ[QSeries] N, ∀ ν y, F (κ ν y) = f ν y := by
  obtain ⟨J, _, b, b', hb⟩ := exists_basis_classMap hD hκ
  let F : Completion col r →ₗ[QSeries] N :=
    b'.constr QSeries fun j => DirectSum.toAddMonoid f (b j)
  have hF z : F (DirectSum.toAddMonoid κ z) = DirectSum.toAddMonoid f z := by
    have hz : z ∈ Submodule.span ℤ[T;T⁻¹] (Set.range b) := b.span_eq ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      rw [← hb]
      exact b'.constr_basis QSeries _ j
    | zero => rw [map_zero, map_zero, map_zero]
    | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, map_add]
    | smul p z _ hz =>
      rw [toAddMonoid_smul (fun ν => (hκ ν).map_T_smul), map_smul, hz, toAddMonoid_smul hf]
  refine ⟨F, fun ν y => ?_, fun G hG => b'.ext fun j => ?_⟩
  · have h1 := hF (DirectSum.of (fun ν => KTheory.GradedK0 (grading C Q D (labels C w r) ν)) ν y)
    rwa [DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of] at h1
  · have hG' : (G.toAddMonoidHom.comp (DirectSum.toAddMonoid κ)) = DirectSum.toAddMonoid f :=
      DirectSum.addHom_ext fun ν y => by
        rw [DirectSum.toAddMonoid_of]
        exact (congrArg G (DirectSum.toAddMonoid_of κ ν y)).trans (hG ν y)
    rw [hb, hF]
    exact DFunLike.congr_fun hG' (b j)

end FurtherNotions.WebsterClass

end
