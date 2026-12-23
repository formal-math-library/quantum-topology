/-
The centre of the quantised quiver algebra.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Azumaya
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.FrobeniusInjective
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.PowerDegree

/-!
# The centre of the quantised quiver algebra

Suppose that `D_q(Mat(Q, d))°` maps onto the matrices of size `ℓ ^ (Σ_e d_s d_t)` over the points of
the big cell.  Then the products of the monomials in the central elements and of the sorted
monomials with exponents below `ℓ` are a basis of `D_q(Mat(Q, d))`: they are linearly independent in
the localisation, and there are as many of each degree as sorted monomials.  So `D_q(Mat(Q, d))`
embeds into its localisation, its centre is the polynomial ring in the central elements, and it is
finite over it.

## Main results

* `FurtherTheory.QuiverAzumaya.HasMatrixFibres.nonempty_center_equiv`: the centre.
* `FurtherTheory.QuiverAzumaya.HasMatrixFibres.finite_center`: finiteness over the centre.
-/

noncomputable section

universe u v

namespace FurtherTheory.QuiverAzumaya

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver ShortProofs.QuiverFinite

section Count

variable {k A E : Type*} [Field k] [AddCommGroup A] [Module k A] [Fintype E]

/-- A subspace spanned by as many elements as it has independent ones is spanned by the latter:
here both are indexed by the exponents of degree at most `n`. -/
theorem le_span_of_linearIndependent {F : Submodule k A} {s u : (E → ℕ) → A} {n : ℕ}
    (hF : F ≤ Submodule.span k {a | ∃ M : E → ℕ, ∑ e, M e ≤ n ∧ s M = a})
    (hu : ∀ M : E → ℕ, ∑ e, M e ≤ n → u M ∈ F) (hind : LinearIndependent k u) :
    F ≤ Submodule.span k (Set.range u) := by
  classical
  let I := {M : E → ℕ // ∑ e, M e ≤ n}
  have : Finite I := Set.Finite.subset (Set.finite_Iic fun _ : E => n) fun M hM e =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans hM
  have := Fintype.ofFinite I
  let s' : I → A := fun M => s M
  let u' : I → A := fun M => u M
  have hs' : {a | ∃ M : E → ℕ, ∑ e, M e ≤ n ∧ s M = a} = Set.range s' := by
    ext a
    simp [s', I]
  rw [hs'] at hF
  have huF : Submodule.span k (Set.range u') ≤ F :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun M => hu M M.2)
  have := FiniteDimensional.span_of_finite k (Set.finite_range s')
  have h := Submodule.eq_of_le_of_finrank_le (huF.trans hF) ((finrank_range_le_card s').trans
    (finrank_span_eq_card (hind.comp _ Subtype.val_injective)).ge)
  exact hF.trans (h.ge.trans (Submodule.span_mono (Set.range_subset_iff.2 fun M => ⟨M, rfl⟩)))

end Count

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ}

variable (q Q d) in
/-- The homomorphism from the quantised quiver algebra to its localisation. -/
def toDetLocalized : QuantumQuiverAlgebra q Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d :=
  quiverLift _ DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen.toIsQuiverFamily

omit [Fintype Q.I₁] in
/-- It takes the generators to the generators. -/
theorem map_gen_toDetLocalized :
    (fun x => (QuantumQuiverAlgebra.gen q Q d x).map (toDetLocalized Q d q)) =
      DetLocalizedQuantumQuiverAlgebra.gen q Q d :=
  funext fun x => Matrix.ext fun i j => quiverLift_gen _ _ x i j

section Span

variable (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
  (hc : ∀ (z : FramedCoordinateRing ℂ Q d) (a : DetLocalizedQuantumQuiverAlgebra q Q d),
    frobeniusEmbedding Q d hℓ hℓ1 hq z * a = a * frobeniusEmbedding Q d hℓ hℓ1 hq z)

/-- The sorted monomials with exponents below `ℓ` span the localised algebra over the coordinate
ring. -/
theorem span_monomial_frobenius :
    letI := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
    Submodule.span (FramedCoordinateRing ℂ Q d) (Set.range fun m : Q.Entry d → Fin ℓ =>
      monomial (DetLocalizedQuantumQuiverAlgebra.gen q Q d) fun e => (m e : ℕ)) = ⊤ := by
  let := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
  let L := DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d
  let ψ := L.symm.toAlgHom.comp (frobeniusEmbedding Q d hℓ hℓ1 hq)
  have hψ : ∀ z a, ψ z * a = a * ψ z := fun z a => by
    obtain ⟨a, rfl⟩ := L.symm.surjective a
    simpa [ψ] using congrArg L.symm (hc z a)
  let : Algebra (FramedCoordinateRing ℂ Q d) (LocalizedQuantumQuiverAlgebra q Q d) :=
    ψ.toRingHom.toAlgebra' hψ
  have : IsScalarTower ℂ (FramedCoordinateRing ℂ Q d) (LocalizedQuantumQuiverAlgebra q Q d) :=
    IsScalarTower.of_algebraMap_eq fun r => (ψ.commutes r).symm
  let E : LocalizedQuantumQuiverAlgebra q Q d ≃ₗ[FramedCoordinateRing ℂ Q d]
      DetLocalizedQuantumQuiverAlgebra q Q d :=
    { L with
      map_smul' := fun z a => by
        rw [Algebra.smul_def, Algebra.smul_def]
        exact (map_mul L _ a).trans (congrArg (· * L a) (L.apply_symm_apply _)) }
  have h := congrArg (Submodule.map E.toLinearMap) (span_monomial
    (G := FramedCoordinateRing.gen ℂ Q d) (k := ℂ) (fun x i j => by
      show L.symm (frobeniusEmbedding Q d hℓ hℓ1 hq _) = _
      rw [frobeniusEmbedding_gen]
      exact L.symm_apply_apply _) hℓ hℓ1 hq isUnit_framedFactors)
  rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range, ← Set.range_comp] at h
  rw [← h]
  congr 2
  funext m
  have hL : (fun x => (LocalizedQuantumQuiverAlgebra.gen q Q d x).map L.toAlgHom) =
      DetLocalizedQuantumQuiverAlgebra.gen q Q d := funext fun x => Matrix.ext fun i j =>
    DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q Q d x i j
  rw [← hL]
  exact (map_monomial L.toAlgHom _ _).symm

/-- The Frobenius embedding on the polynomials in the coordinate functions. -/
def polynomialEmbedding :
    MvPolynomial (Q.Entry d) ℂ →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d :=
  (frobeniusEmbedding Q d hℓ hℓ1 hq).comp toFramed

/-- The image of a monomial of degree `n` in the coordinate functions is a word of length
`ℓ n`. -/
theorem polynomialEmbedding_monomial_mem (a : Q.Entry d →₀ ℕ) :
    polynomialEmbedding hℓ hℓ1 hq (MvPolynomial.monomial a 1) ∈
      wordSpan ℂ (DetLocalizedQuantumQuiverAlgebra.gen q Q d) (ℓ * ∑ e, a e) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [MvPolynomial.monomial_zero', map_one, map_one]
    exact one_mem_wordSpan _ _
  | add a b ha hb =>
    rw [← one_mul (1 : ℂ), ← MvPolynomial.monomial_mul, map_mul]
    have := Submodule.mul_mem_mul ha hb
    rw [wordSpan, wordSpan, ← pow_add, ← mul_add, ← Finset.sum_add_distrib] at this
    exact this
  | single e n =>
    have hX : polynomialEmbedding hℓ hℓ1 hq (MvPolynomial.X e) ∈
        wordSpan ℂ (DetLocalizedQuantumQuiverAlgebra.gen q Q d) ℓ := by
      let L := DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d
      have hL : (fun x => (LocalizedQuantumQuiverAlgebra.gen q Q d x).map L.toAlgHom) =
          DetLocalizedQuantumQuiverAlgebra.gen q Q d := funext fun x => Matrix.ext fun i j =>
        DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q Q d x i j
      rw [← hL, ← map_wordSpan]
      exact ⟨_, frobMatrix_mem_wordSpan e.1 e.2.1 e.2.2,
        (frobeniusEmbedding_gen hℓ hℓ1 hq e.1 e.2.1 e.2.2).symm⟩
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
    have := Submodule.pow_mem_pow _ hX n
    rw [wordSpan, ← pow_mul] at this
    simpa [wordSpan, Finsupp.single_apply] using this

/-- The product of a polynomial in the central elements and a monomial with exponents below `ℓ`
that has the given exponents. -/
def fullMonomial (M : Q.Entry d → ℕ) : DetLocalizedQuantumQuiverAlgebra q Q d :=
  polynomialEmbedding hℓ hℓ1 hq
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun e => M e / ℓ) 1) *
    monomial (DetLocalizedQuantumQuiverAlgebra.gen q Q d) fun e => M e % ℓ

/-- It is a word of its degree. -/
theorem fullMonomial_mem (M : Q.Entry d → ℕ) : fullMonomial hℓ hℓ1 hq M ∈
    wordSpan ℂ (DetLocalizedQuantumQuiverAlgebra.gen q Q d) (∑ e, M e) := by
  have h := Submodule.mul_mem_mul (polynomialEmbedding_monomial_mem hℓ hℓ1 hq
      (Finsupp.equivFunOnFinite.symm fun e => M e / ℓ))
    (monomial_mem_wordSpan (k := ℂ) (DetLocalizedQuantumQuiverAlgebra.gen q Q d) fun e => M e % ℓ)
  rw [wordSpan, wordSpan, ← pow_add, Finset.mul_sum, ← Finset.sum_add_distrib] at h
  simpa only [Finsupp.equivFunOnFinite_symm_apply_apply, Nat.div_add_mod, fullMonomial,
    wordSpan] using h

end Span

omit [LinearOrder Q.I₁] in
/-- The coordinate ring of the quantised locus contains the polynomials. -/
theorem toFramed_injective :
    Function.Injective (toFramed : QuiverCoordinateRing ℂ Q d →ₐ[ℂ] FramedCoordinateRing ℂ Q d) :=
  IsLocalization.injective (R := MvPolynomial (Q.Entry d) ℂ)
    (Localization.Away (framedDeterminant ℂ Q d)) (powers_framedDeterminant_le (Q := Q) (d := d))

section Centre

variable [Fintype Q.I₀] {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ}
  {hc : ∀ (z : FramedCoordinateRing ℂ Q d) (a : DetLocalizedQuantumQuiverAlgebra q Q d),
    frobeniusEmbedding Q d hℓ hℓ1 hq z * a = a * frobeniusEmbedding Q d hℓ hℓ1 hq z}
  (H : HasMatrixFibres hℓ hℓ1 hq hc)

include H

/-- The sorted monomials with exponents below `ℓ` are linearly independent over the coordinate
ring. -/
theorem HasMatrixFibres.linearIndependent_monomial :
    letI := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
    LinearIndependent (FramedCoordinateRing ℂ Q d) fun m : Q.Entry d → Fin ℓ =>
      monomial (DetLocalizedQuantumQuiverAlgebra.gen q Q d) fun e => (m e : ℕ) := by
  let := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
  exact linearIndependent_of_hasMatrixPoint (K := ℂ) (span_monomial_frobenius hℓ hℓ1 hq hc)
    (card_exponents ℓ) momentMinors_ne_zero H.hasMatrixPoint

set_option backward.isDefEq.respectTransparency false in
/-- The full monomials are linearly independent. -/
theorem HasMatrixFibres.linearIndependent_fullMonomial :
    LinearIndependent ℂ (fullMonomial (Q := Q) (d := d) hℓ hℓ1 hq) := by
  let := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
  have : IsScalarTower ℂ (FramedCoordinateRing ℂ Q d) (DetLocalizedQuantumQuiverAlgebra q Q d) :=
    IsScalarTower.of_algebraMap_eq fun r => ((frobeniusEmbedding Q d hℓ hℓ1 hq).commutes r).symm
  have hb : LinearIndependent ℂ fun a : Q.Entry d →₀ ℕ =>
      (toFramed (MvPolynomial.monomial a 1 : MvPolynomial _ ℂ) : FramedCoordinateRing ℂ Q d) := by
    have h := (MvPolynomial.basisMonomials (Q.Entry d) ℂ).linearIndependent.map'
      (toFramed : QuiverCoordinateRing ℂ Q d →ₐ[ℂ] FramedCoordinateRing ℂ Q d).toLinearMap
      (LinearMap.ker_eq_bot.2 toFramed_injective)
    rwa [MvPolynomial.coe_basisMonomials] at h
  refine (linearIndependent_smul hb H.linearIndependent_monomial).comp (fun M : Q.Entry d → ℕ =>
    (Finsupp.equivFunOnFinite.symm fun e => M e / ℓ,
      fun e => ⟨M e % ℓ, Nat.mod_lt _ hℓ.pos⟩)) fun M M' h => ?_
  rw [Prod.mk.injEq] at h
  funext e
  have h1 := DFunLike.congr_fun h.1 e
  have h2 := congrArg Fin.val (congrFun h.2 e)
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at h1 h2
  rw [← Nat.div_add_mod (M e) ℓ, h1, h2, Nat.div_add_mod]

set_option backward.isDefEq.respectTransparency false in
/-- The full monomials come from elements that span the quantised quiver algebra. -/
theorem HasMatrixFibres.exists_lift : ∃ w : (Q.Entry d → ℕ) → QuantumQuiverAlgebra q Q d,
    (∀ M, toDetLocalized Q d q (w M) = fullMonomial hℓ hℓ1 hq M) ∧
      Submodule.span ℂ (Set.range w) = ⊤ := by
  have h : ∀ M : Q.Entry d → ℕ, ∃ a ∈ wordSpan ℂ (QuantumQuiverAlgebra.gen q Q d) (∑ e, M e),
      toDetLocalized Q d q a = fullMonomial hℓ hℓ1 hq M := fun M => by
    have h := fullMonomial_mem hℓ hℓ1 hq M
    rwa [← map_gen_toDetLocalized, ← map_wordSpan] at h
  choose w hw hw' using h
  have hind : LinearIndependent ℂ w :=
    .of_comp (toDetLocalized Q d q).toLinearMap (by
      convert H.linearIndependent_fullMonomial using 1
      exact funext hw')
  refine ⟨w, hw', eq_top_iff.2 fun a _ => ?_⟩
  obtain ⟨n, hn⟩ := exists_mem_wordSpan (k := ℂ) a
  exact le_span_of_linearIndependent (wordSpan_le isQuiverFamily_gen n)
    (fun M hM => wordSpan_mono _ hM (hw M)) hind hn

/-- **The quantised quiver algebra embeds into its localisation.** -/
theorem HasMatrixFibres.toDetLocalized_injective :
    Function.Injective (toDetLocalized Q d q) := by
  obtain ⟨w, hw, htop⟩ := H.exists_lift
  refine Function.Injective.of_comp_right (g := Finsupp.linearCombination ℂ w) ?_ ?_
  · have h : ⇑(toDetLocalized Q d q) ∘ ⇑(Finsupp.linearCombination ℂ w) =
        Finsupp.linearCombination ℂ (fullMonomial (Q := Q) (d := d) hℓ hℓ1 hq) := by
      ext x
      simp [Finsupp.linearCombination_apply, Finsupp.sum, hw]
    rw [h]
    exact H.linearIndependent_fullMonomial
  · rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, htop]

/-- The first coordinate of an element of the quantised quiver algebra is a polynomial. -/
theorem HasMatrixFibres.exists_toFramed_smul (a : QuantumQuiverAlgebra q Q d) :
    letI := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
    ∃ P : QuiverCoordinateRing ℂ Q d, (Module.Basis.mk H.linearIndependent_monomial
      (span_monomial_frobenius hℓ hℓ1 hq hc).ge).coord (fun _ => ⟨0, hℓ.pos⟩)
        (toDetLocalized Q d q a) = toFramed P := by
  let := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
  set b := Module.Basis.mk H.linearIndependent_monomial (span_monomial_frobenius hℓ hℓ1 hq hc).ge
  have : IsScalarTower ℂ (FramedCoordinateRing ℂ Q d) (DetLocalizedQuantumQuiverAlgebra q Q d) :=
    IsScalarTower.of_algebraMap_eq fun r => ((frobeniusEmbedding Q d hℓ hℓ1 hq).commutes r).symm
  obtain ⟨w, hw, htop⟩ := H.exists_lift
  have ha : a ∈ Submodule.span ℂ (Set.range w) := htop ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨M, rfl⟩ := ha
    let m : Q.Entry d → Fin ℓ := fun e => ⟨M e % ℓ, Nat.mod_lt _ hℓ.pos⟩
    let P : QuiverCoordinateRing ℂ Q d :=
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun e => M e / ℓ) 1 : MvPolynomial _ ℂ)
    have h : toDetLocalized Q d q (w M) = (toFramed P : FramedCoordinateRing ℂ Q d) • b m := by
      rw [hw, Module.Basis.mk_apply]
      rfl
    rw [h, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · exact ⟨P, by rw [smul_eq_mul, mul_one]⟩
    · exact ⟨0, by rw [smul_zero, map_zero]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx
    obtain ⟨R, hR⟩ := hy
    exact ⟨P + R, by rw [map_add, map_add, hP, hR, map_add]⟩
  | smul r x _ hx =>
    obtain ⟨P, hP⟩ := hx
    refine ⟨r • P, ?_⟩
    rw [map_smul, LinearMap.map_smul_of_tower, hP, map_smul]

/-- A central element of the quantised quiver algebra is the same as a polynomial in the central
elements. -/
theorem HasMatrixFibres.map_center :
    (Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d)).map (toDetLocalized Q d q) =
      (polynomialEmbedding (Q := Q) (d := d) hℓ hℓ1 hq).range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    let := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
    let L := DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d
    have hcen : toDetLocalized Q d q a ∈ (frobeniusEmbedding Q d hℓ hℓ1 hq).range := by
      rw [H.range_eq_center, Subalgebra.mem_center_iff]
      intro b
      obtain ⟨b, rfl⟩ := L.surjective b
      refine (commute_apply_of_gen L.toAlgHom (fun x i j => ?_) b).symm.eq
      have h := congrArg (toDetLocalized Q d q)
        (Subalgebra.mem_center_iff.1 ha (QuantumQuiverAlgebra.gen q Q d x i j))
      rw [map_mul, map_mul, show toDetLocalized Q d q (QuantumQuiverAlgebra.gen q Q d x i j) = _
        from quiverLift_gen _ _ x i j,
        ← DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen] at h
      exact h.symm
    obtain ⟨z, hz⟩ := hcen
    obtain ⟨P, hP⟩ := H.exists_toFramed_smul a
    refine ⟨P, ?_⟩
    have hz' : z = toFramed P := by
      have h0 : monomial (DetLocalizedQuantumQuiverAlgebra.gen q Q d) (fun _ => 0) = 1 :=
        monomial_zero _
      have h1 : toDetLocalized Q d q a = z • Module.Basis.mk H.linearIndependent_monomial
          (span_monomial_frobenius hℓ hℓ1 hq hc).ge fun _ => ⟨0, hℓ.pos⟩ := by
        rw [Module.Basis.mk_apply, h0, Algebra.smul_def, mul_one]
        exact hz.symm
      rw [← hP, h1, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    exact (congrArg (frobeniusEmbedding Q d hℓ hℓ1 hq) hz'.symm).trans hz
  · rintro _ ⟨P, rfl⟩
    have hP : polynomialEmbedding hℓ hℓ1 hq P ∈ (toDetLocalized Q d q).range := by
      induction P using MvPolynomial.induction_on with
      | C r =>
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        exact Subalgebra.algebraMap_mem _ r
      | add P R hP hR => rw [map_add]; exact add_mem hP hR
      | mul_X P e hP =>
        rw [map_mul]
        refine mul_mem hP ?_
        have h := polynomialEmbedding_monomial_mem hℓ hℓ1 hq (Finsupp.single e 1)
        rw [← map_gen_toDetLocalized, ← map_wordSpan] at h
        obtain ⟨a, -, ha⟩ := h
        exact ⟨a, ha⟩
    obtain ⟨a, ha⟩ := hP
    refine ⟨a, Subalgebra.mem_center_iff.2 fun b => H.toDetLocalized_injective ?_, ha⟩
    rw [map_mul, map_mul]
    have ha' : toDetLocalized Q d q a = frobeniusEmbedding Q d hℓ hℓ1 hq (toFramed P) := ha
    rw [ha', hc]

/-- **The centre of the quantised quiver algebra is the coordinate ring of the representations.** -/
theorem HasMatrixFibres.nonempty_center_equiv :
    Nonempty (Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d) ≃ₐ[ℂ] QuiverCoordinateRing ℂ Q d) :=
  ⟨((Subalgebra.equivMapOfInjective _ _ H.toDetLocalized_injective).trans
    (Subalgebra.equivOfEq _ _ H.map_center)).trans (AlgEquiv.ofInjective
      (polynomialEmbedding (Q := Q) (d := d) hℓ hℓ1 hq)
      ((frobeniusEmbedding_injective hℓ hℓ1 hq).comp toFramed_injective)).symm⟩

/-- **The quantised quiver algebra is finite over its centre.** -/
theorem HasMatrixFibres.finite_center :
    Module.Finite (Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d))
      (QuantumQuiverAlgebra q Q d) := by
  obtain ⟨w, hw, htop⟩ := H.exists_lift
  refine ⟨⟨(Set.finite_range fun m : Q.Entry d → Fin ℓ =>
    monomial (QuantumQuiverAlgebra.gen q Q d) fun e => (m e : ℕ)).toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset, eq_top_iff]
  intro a _
  have ha : a ∈ Submodule.span ℂ (Set.range w) := htop ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨M, rfl⟩ := ha
    obtain ⟨c, hc, hcM⟩ : polynomialEmbedding hℓ hℓ1 hq (MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun e => M e / ℓ) 1) ∈
          (Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d)).map (toDetLocalized Q d q) := by
      rw [H.map_center]
      exact ⟨_, rfl⟩
    have h : w M = (⟨c, hc⟩ : Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d)) •
        monomial (QuantumQuiverAlgebra.gen q Q d) fun e => M e % ℓ := by
      refine H.toDetLocalized_injective ?_
      rw [hw, fullMonomial, ← hcM, ← map_gen_toDetLocalized, ← map_monomial]
      exact (map_mul (toDetLocalized Q d q) _ _).symm
    rw [h]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨fun e => ⟨M e % ℓ, Nat.mod_lt _ hℓ.pos⟩, rfl⟩)
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem (hx Submodule.mem_top) (hy Submodule.mem_top)
  | smul r x _ hx => exact Submodule.smul_of_tower_mem _ r (hx Submodule.mem_top)

end Centre

end FurtherTheory.QuiverAzumaya

end
