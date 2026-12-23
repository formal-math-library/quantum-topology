import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Classes
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.SeqPart
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.QuiverAlgebras
import Canon.Lemmas.QuantumGroup.IdempotentedLeadingTerm

/-!
# Self-dual projective modules and the canonical basis

The dimensions of the components of a self-dual indecomposable projective module over the algebra
`R(N)` of a quiver are the coefficients of Lusztig's form on an element of the canonical basis and
the words. They determine the module.

* `KLRAlgebra.coeff_pairing_word`: the components as values of the pairing on `K₀(R)`.
* `FurtherTheorems.CanonicalBasis.exists_canonicalBasis_of_isSelfDual`: the element.
* `FurtherTheorems.CanonicalBasis.nonempty_iso_of_finrank_seqPart_eq`: the module is determined.
-/

open CategoryTheory
open scoped DirectSum LaurentPolynomial RatFunc

namespace KLRAlgebra

open KTheory KTheory.GradedK0 IdemModule GradedModuleCatB

variable {I : Type} {c : I → I → ℤ} {Q : I → I → MvPolynomial (Fin 2) ℝ}
  [Fact (IsHomogeneous c Q)] {N : Multiset I} {X : GradedModuleCatB (grading c Q N)}

/-- The pairing of `[R(N) 1_s]` with the class of a module is the graded dimension of `1_s X`. -/
theorem coeff_pairing_idem [DecidableEq I]
    {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ} (hB : K0.IsGdimPairing c Q B)
    (hX : isFGProjective _ X) (s : Seq N) (n : ℤ) :
    (B (DirectSum.of (K₀ c Q) N (ofMatrix (fun _ : Unit => 0)
          (Matrix.of fun _ _ : Unit => idem Q s) (single_mul_single (KLRAlgebra.idem_mul_idem Q s))
          (IsHomog.single (idem_mem_grading c Q N s) 0)))
        (DirectSum.of (K₀ c Q) N (GradedK0.of X hX))).coeff n =
      Module.finrank ℝ (seqPart X s n) := by
  obtain ⟨m, P, ⟨e⟩⟩ := Datum.exists_iso_module ⟨X, hX⟩
  rw [GradedK0.of_eq_of_iso e hX P.isFGProjective_module]
  refine ((hB.2.2 N _ _ _ _ _ _ P.shift P.matrix P.idem P.homog n).2).trans
    (congrArg Nat.cast (LinearEquiv.finrank_eq ?_).symm)
  let f : X ≃ₗ[KLRAlgebra Q N] IdemModule.carrier P.matrix := linearEquivOfIso e
  have hf : ∀ n x, x ∈ X.deg n ↔ f x ∈ piece (grading c Q N) P.shift P.matrix n :=
    linearEquivOfIso_mem_deg e
  have hmem : ∀ u : Matrix Unit (Fin m) (KLRAlgebra Q N),
      u ∈ pairSpace c Q N (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q s)
        P.shift P.matrix n ↔ idem Q s • u () = u () ∧ u () ∈ IdemModule.carrier P.matrix ∧
          ∀ j, u () j ∈ grading c Q N (n - P.shift j) := fun u => by
    have h1 : (Matrix.of fun _ _ : Unit => psi Q N (idem Q s)) * u = fun _ => idem Q s • u () := by
      ext i j
      simp [Matrix.mul_apply, psi_idem]
    have h2 : (Matrix.of fun _ _ : Unit => psi Q N (idem Q s)) * u * P.matrix = u ↔
        idem Q s • u () = u () ∧ u () ∈ IdemModule.carrier P.matrix := by
      rw [h1]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h3 : Matrix.vecMul (idem Q s • u ()) P.matrix = u () := congrFun h ()
        constructor
        · rw [← h3, Matrix.smul_vecMul, smul_smul, KLRAlgebra.idem_mul_idem]
        · rw [← h3, mem_carrier, Matrix.vecMul_vecMul, P.idem]
      · rw [h.1]
        exact funext fun _ => h.2
    rw [← and_assoc]
    refine and_congr h2 ⟨fun h j => ?_, fun h _ j => ?_⟩
    · have := h () j
      rwa [sub_zero] at this
    · rw [sub_zero]
      exact h j
  exact
    { toFun x := ⟨Matrix.of fun _ => (f x).1, (hmem _).2 ⟨by
          change ((idem Q s • f x : IdemModule.carrier P.matrix) : Fin m → KLRAlgebra Q N) = _
          rw [← map_smul, x.2.2]
          rfl, (f x).2, (hf _ _).1 x.2.1⟩⟩
      invFun u := ⟨f.symm ⟨u.1 (), ((hmem _).1 u.2).2.1⟩, (hf _ _).2 (by
          rw [LinearEquiv.apply_symm_apply]
          exact ((hmem _).1 u.2).2.2), by
        rw [← map_smul]
        exact congrArg f.symm (Subtype.ext ((hmem _).1 u.2).1)⟩
      map_add' x y := Subtype.ext (funext fun _ => congrArg Subtype.val (map_add f x.1 y.1))
      map_smul' r x := Subtype.ext (funext fun _ => (congrArg Subtype.val
        (map_smul f (algebraMap ℝ (KLRAlgebra Q N) r) x.1)).trans
          (funext fun _ => (Algebra.smul_def _ _).symm))
      left_inv x := Subtype.ext (f.symm_apply_apply x.1)
      right_inv u := Subtype.ext (funext fun _ => congrArg Subtype.val (f.apply_symm_apply _)) }

variable [DecidableEq I] [Fact (∀ i j, c i j = c j i)] [Fact (∀ i, c i i = 2)]

/-- The class of a word is the class of `R(ν) 1_s` for its content `ν` and the sequence `s` of its
letters. -/
theorem exists_seq_divClass_word (w : List I) :
    ∃ (ν : Multiset I) (s : Seq ν), (w : Multiset I) = ν ∧ List.ofFn s.1 = w ∧
      K0.divClass c Q (simpleWord w) = DirectSum.of (K₀ c Q) ν (ofMatrix (fun _ : Unit => 0)
        (Matrix.of fun _ _ : Unit => idem Q s) (single_mul_single (KLRAlgebra.idem_mul_idem Q s))
        (IsHomog.single (idem_mem_grading c Q ν s) 0)) := by
  obtain ⟨ν, s, h, hs, e⟩ := K0.exists_seq_divClass_simpleWord c Q w.get
  rw [List.ofFn_get] at e
  have hw : List.ofFn s.1 = w := by
    rw [List.ofFn_congr h]
    exact (congrArg List.ofFn (funext fun a => hs _)).trans (List.ofFn_get w)
  refine ⟨ν, s, ?_, hw, e⟩
  rw [← s.2, Fin.univ_val_map, hw]

variable {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ} (hB : K0.IsGdimPairing c Q B)

include hB

/-- The pairing of a word of content `N` with the class of a module is the graded dimension of a
component of the module. -/
theorem coeff_pairing_word (hX : isFGProjective _ X) (s : Seq N) (n : ℤ) :
    (B (K0.divClass c Q (simpleWord (List.ofFn s.1)))
      (DirectSum.of (K₀ c Q) N (GradedK0.of X hX))).coeff n = Module.finrank ℝ (seqPart X s n) := by
  obtain ⟨ν, s', h, hs, e⟩ := exists_seq_divClass_word (c := c) (Q := Q) (List.ofFn s.1)
  obtain rfl : ν = N := by rw [← h, ← Fin.univ_val_map, s.2]
  obtain rfl : s' = s := Subtype.ext (List.ofFn_injective hs)
  rw [e, coeff_pairing_idem hB hX]

/-- The pairing of a word of another content than `N` with the classes of `R(N)` is zero. -/
theorem pairing_word_eq_zero {w : List I} (hw : (w : Multiset I) ≠ N) (x : K₀ c Q N) :
    B (K0.divClass c Q (simpleWord w)) (DirectSum.of (K₀ c Q) N x) = 0 := by
  obtain ⟨ν, s, h, -, e⟩ := exists_seq_divClass_word (c := c) (Q := Q) w
  rw [e]
  exact hB.2.1 _ _ _ _ fun hν => hw (h.trans hν)

end KLRAlgebra

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup LusztigAlgebraB KLRAlgebra QuantumGroup.PositivityRoute KTheory

/-- The pairings of the words with the class of a self-dual indecomposable projective module are
the values of Lusztig's form on an element of the canonical basis and the words. -/
theorem exists_canonicalBasis_map_pairing {I k : Type*} [DecidableEq I] [Field k]
    (C : CartanDatum I) {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsHomogeneous C.pairing Q)]
    [Fact (∀ i, C.pairing i i = 2)]
    (hQ : ∀ i j, i ≠ j → Q i j ≠ 0 ∧ Q j i = MvPolynomial.rename (Equiv.swap 0 1) (Q i j))
    (h : ∀ ν : Multiset I, Submodule.HasPositiveFrame (grading C.pairing Q ν))
    {B : (⨁ ν, K₀ C.pairing Q ν) →+ (⨁ ν, K₀ C.pairing Q ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing C.pairing Q B) {P : IndecomposableProjective C.pairing Q}
    (hP : P.IsSelfDualShift 0) :
    ∃ b : canonicalBasis C, ∀ w, HahnSeries.mapRingHom (Int.castRingHom ℚ)
        (B (K0.divClass C.pairing Q (simpleWord w)) P.k0) =
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (form C b (mk C (LusztigFree.word w))) := by
  obtain ⟨γ, hγ, hγp, hγc⟩ := exists_ringEquiv_of_hasPositiveFrame C hQ h
  refine ⟨⟨γ.symm P.k0, (hγc _).2 ⟨P, hP, γ.apply_symm_apply _⟩⟩, fun w => ?_⟩
  have hword : ∀ w, γ.symm (K0.divClass _ _ (simpleWord w)) = integralWord C w := fun w => by
    induction w with
    | nil =>
      refine (congrArg γ.symm (K0.divClass_nil _ _)).trans ((map_one γ.symm).trans ?_)
      exact Subtype.ext (map_one (mk C)).symm
    | cons i w ih =>
      refine (congrArg γ.symm (K0.divClass_cons _ _ (i, 1) (simpleWord w))).trans
        ((map_mul γ.symm _ _).trans ?_)
      rw [ih, ← hγp, RingEquiv.symm_apply_apply]
      refine Subtype.ext ?_
      rw [coe_integralWord, LusztigFree.word_cons, map_mul, mk_ι]
      exact congrArg (· * _) (dividedPower_one _ _)
  have hsmul : ∀ (r : ℤ[T;T⁻¹]) z, γ.symm (r • z) = laurentEquiv r • γ.symm z := fun r z => by
    rw [RingEquiv.symm_apply_eq, hγ, RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply]
  let φ : integralForm C →+ LaurentSeries ℚ :=
    ((algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).toAddMonoidHom.comp
      ((form C).flip (mk C (LusztigFree.word w))).toAddMonoidHom).comp
        (integralForm C).val.toRingHom.toAddMonoidHom
  refine K0.eq_of_simpleWord _ _ ((HahnSeries.mapRingHom (Int.castRingHom ℚ)).toAddMonoidHom.comp
      (B (K0.divClass _ _ (simpleWord w)))) (φ.comp γ.symm.toRingHom.toAddMonoidHom)
    (fun r z => (hB.map_smul_expansion _ _ r _ z).2) (fun r z => ?_) (fun v => ?_) P.k0
  · refine (congrArg φ (hsmul r z)).trans ?_
    change algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (form C
      ((laurentEquiv r : RatFunc ℚ) • (γ.symm z : LusztigAlgebraB C)) _) = _
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul]
    rfl
  · refine (hB.map_apply_simpleWord_eq_form _ _ hQ C (fun _ _ => rfl) w v).trans
      (Eq.trans ?_ (congrArg φ (hword v)).symm)
    change _ = algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (form C (mk C (LusztigFree.word v))
      (mk C (LusztigFree.word w)))
    rw [form_symm, form_mk]

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) {Γ : Quiver I}
  (hΓ : ∀ x y, x ≠ y → Nat.card (Γ.Hom x y) = arrows C x y) (hC : ∀ x, C.pairing x x = 2)
  [Fact (IsHomogeneous C.pairing (orientedDatum (k := ℝ) Γ))] {N : Multiset I}
  {X Y : GradedModuleCatB (grading C.pairing (orientedDatum (k := ℝ) Γ) N)}
  (hX : GradedModuleCatB.isFGProjective _ X) (hXi : Indecomposable X)
  (hXd : IsSelfDual C.pairing _ N X)

include hΓ hC hX hXi hXd

/-- **The element of the canonical basis of a self-dual indecomposable projective module.** -/
theorem exists_canonicalBasis_of_isSelfDual :
    ∃ b : canonicalBasis C,
      (b : LusztigAlgebraB C) ∈ weightSpace C (Finsupp.equivFunOnFinite.symm (seqWeight N)) ∧
      ∀ (s : Seq N) (n : ℤ), (Module.finrank ℝ (seqPart X s n) : ℚ) =
        (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
          (form C b (mk C (LusztigFree.word (seqWord s).1)))).coeff n := by
  have : Fact (∀ i, C.pairing i i = 2) := ⟨hC⟩
  obtain ⟨B, hB⟩ := K0.exists_isGdimPairing_of_pos C.pairing (orientedDatum (k := ℝ) Γ)
    fun i => by rw [hC]; exact two_pos
  obtain ⟨b, hb⟩ := exists_canonicalBasis_map_pairing C (fun i j hij => ⟨fun h => by
      have h1 := coeff_single_orientedDatum (k := ℝ) Γ hij
      rw [h, MvPolynomial.coeff_zero] at h1
      exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero) h1.symm, orientedDatum_swap Γ i j⟩)
    (fun ν => hasPositiveFrame_real (ν := ν) Γ C hΓ hC C.pairing fun _ _ => rfl) hB
    (P := ⟨N, X, hX, hXi⟩)
    (IsSelfDual.of_iso _ _ _ hXd (GradedModuleCatB.shiftZeroIso X).symm)
  refine ⟨b, ?_, fun s n => ?_⟩
  · obtain ⟨ν, hν⟩ := exists_mem_weightSpace_of_mem_globalBasis
      (IntegrableModule.RootForm.loopOutput C) (globalInv C) (mem_globalBasis b)
    obtain ⟨w, rfl, h0⟩ : ∃ w, LusztigFree.weight w = ν ∧
        form C b (mk C (LusztigFree.word w)) ≠ 0 := by
      by_contra! h
      have h1 : weightSpace C ν ≤ LinearMap.ker (form C b) := Submodule.span_le.2 (by
        rintro _ ⟨w, hw, rfl⟩
        exact h w hw)
      exact form_self_ne_zero_of_mem_canonicalBasis C b.2 (h1 hν)
    obtain rfl : (w : Multiset I) = N := by
      by_contra h
      refine h0 ((algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective ?_)
      rw [← hb, map_zero]
      exact (congrArg _ (pairing_word_eq_zero hB h _)).trans (map_zero _)
    rwa [show seqWeight (w : Multiset I) = fun i => w.count i from
      funext fun i => Multiset.coe_count i w, ← weight_eq_count]
  · refine Eq.trans ?_ (congrArg (fun f : LaurentSeries ℚ => f.coeff n) (hb (seqWord s).1))
    exact congrArg (Int.cast (R := ℚ)) (coeff_pairing_word hB hX s n).symm

/-- A self-dual indecomposable projective module is determined by the dimensions of its
components. -/
theorem nonempty_iso_of_finrank_seqPart_eq (hY : GradedModuleCatB.isFGProjective _ Y)
    (hYi : Indecomposable Y) (hYd : IsSelfDual C.pairing _ N Y)
    (h : ∀ s n, Module.finrank ℝ (seqPart X s n) = Module.finrank ℝ (seqPart Y s n)) :
    Nonempty (X ≅ Y) := by
  have : Fact (∀ i, C.pairing i i = 2) := ⟨hC⟩
  obtain ⟨B, hB⟩ := K0.exists_isGdimPairing_of_pos C.pairing (orientedDatum (k := ℝ) Γ)
    fun i => by rw [hC]; exact two_pos
  have hframe := hasPositiveFrame_real (ν := N) Γ C hΓ hC C.pairing fun _ _ => rfl
  have h1 : ∀ w, B (K0.divClass _ _ (simpleWord w)) (DirectSum.of _ N (GradedK0.of X hX)) =
      B (K0.divClass _ _ (simpleWord w)) (DirectSum.of _ N (GradedK0.of Y hY)) := fun w => by
    by_cases hw : (w : Multiset I) = N
    · obtain ⟨ν, s, rfl, hs, -⟩ :=
        exists_seq_divClass_word (c := C.pairing) (Q := orientedDatum (k := ℝ) Γ) w
      subst hw
      refine HahnSeries.ext (funext fun n => ?_)
      have h2 := coeff_pairing_word hB hX s n
      have h3 := coeff_pairing_word hB hY s n
      rw [hs] at h2 h3
      rw [h2, h3, h]
    · rw [pairing_word_eq_zero hB hw, pairing_word_eq_zero hB hw]
  let ψ := HahnSeries.mapRingHom (Γ := ℤ) (Int.castRingHom ℚ)
  have h2 := K0.eq_of_simpleWord _ _
    (ψ.toAddMonoidHom.comp (B.flip (DirectSum.of _ N (GradedK0.of X hX))))
    (ψ.toAddMonoidHom.comp (B.flip (DirectSum.of _ N (GradedK0.of Y hY))))
    (fun r x => (hB.map_smul_expansion _ _ r x _).1)
    (fun r x => (hB.map_smul_expansion _ _ r x _).1)
    (fun w => congrArg ψ (h1 w)) (DirectSum.of _ N (GradedK0.of X hX))
  have h3 : ((_ : ℤ) : ℚ) = ((_ : ℤ) : ℚ) := congrArg (fun f : LaurentSeries ℚ => f.coeff 0) h2
  have h4 := (coeff_pairing_of_isSelfDual hframe hB hX hX hXi hXi hXd hXd).2.2 ⟨Iso.refl _⟩
  exact (coeff_pairing_of_isSelfDual hframe hB hX hY hXi hYi hXd hYd).2.1 fun h0 =>
    one_ne_zero (h4.symm.trans ((Int.cast_injective h3).trans h0))

end FurtherTheorems.CanonicalBasis
