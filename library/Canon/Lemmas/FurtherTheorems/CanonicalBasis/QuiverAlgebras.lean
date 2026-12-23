import Canon.Lemmas.KLR.K0.Pairing
import Canon.Lemmas.KLR.Positivity.OrientedParameters
import Canon.Lemmas.KLR.Positivity.QuiverFrame
import Canon.Lemmas.KLR.Positivity.SelfDual
import Canon.Lemmas.KacMoody.Canonical.Gamma.CanonicalClasses
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Realisation

/-!
# The canonical basis and the algebras of a quiver

Let `I` carry a symmetric Cartan datum, `i · i = 2`, and a quiver with `-i · j` arrows between
different vertices `i` and `j` that go upwards in an order; there is one for every such datum, and
`I` may be infinite. Over a field of characteristic zero the Grothendieck ring of the algebras
`R(ν)` of the quiver is the integral form of Lusztig's algebra `f`, and the classes of the self-dual
indecomposable projective modules are its canonical basis. That `R(ν)` is the algebra of extensions
of Lusztig's complexes on the representations of the quiver is a theorem of Rouquier and of
Varagnolo and Vasserot, which is not used here.

## Main results

* `FurtherTheorems.CanonicalBasis.exists_ringEquiv_of_quiver`: the isomorphism and the basis.
* `FurtherTheorems.CanonicalBasis.exists_quiver`: the quiver.
-/

universe u v w

open scoped DirectSum LaurentPolynomial

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup LusztigAlgebraB KLRAlgebra LaurentPolynomial

variable {I : Type u} (C : CartanDatum I)

/-- The form of a Cartan datum is symmetric. -/
instance fact_pairing_symm : Fact (∀ i j, C.pairing i j = C.pairing j i) := ⟨C.symm⟩

variable [DecidableEq I] {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsHomogeneous C.pairing Q)] [hd : Fact (∀ i, C.pairing i i = 2)]

/-- If the algebras `R(ν)` of a symmetric matrix `Q` have positive frames, their Grothendieck ring
is the integral form of `f`, and its canonical basis is the set of classes of self-dual
indecomposable projective modules. -/
theorem exists_ringEquiv_of_hasPositiveFrame
    (hQ : ∀ i j, i ≠ j → Q i j ≠ 0 ∧ Q j i = MvPolynomial.rename (Equiv.swap 0 1) (Q i j))
    (h : ∀ ν : Multiset I, Submodule.HasPositiveFrame (grading C.pairing Q ν)) :
    ∃ γ : integralForm C ≃+* grothendieckAlgebra C.pairing Q,
      (∀ (s : laurentSubalgebra ℤ ℚ) (x), γ (s • x) = laurentEquiv.symm s • γ x) ∧
      (∀ p, γ (dividedPower C p) = K0.divClass C.pairing Q [p]) ∧
      ∀ x : integralForm C, (x : LusztigAlgebraB C) ∈ canonicalBasis C ↔
        ∃ P : IndecomposableProjective C.pairing Q, P.IsSelfDualShift 0 ∧ γ x = P.k0 := by
  classical
  obtain ⟨B, hB⟩ := K0.exists_isGdimPairing_of_pos C.pairing Q fun i => by
    rw [hd.out i]
    norm_num
  have hd1 : ∀ i, C.d i = 1 := fun i => by
    have h : (C.d i : ℤ) * C.cartan i i = 2 := hd.out i
    rw [C.cartan_diag] at h
    omega
  let S : Set (⨁ ν, K₀ C.pairing Q ν) :=
    {p | ∃ P : IndecomposableProjective C.pairing Q, P.IsSelfDualShift 0 ∧ p = P.k0}
  have heff : ∀ u ∈ K0.effective C.pairing Q, u ∈ AddSubmonoid.closure
      {v | ∃ n : ℤ, ∃ p ∈ S, v = (T n : ℤ[T;T⁻¹]) • p} := by
    refine AddSubmonoid.closure_mono ?_
    rintro _ ⟨P, rfl⟩
    obtain ⟨s, hs, -⟩ := existsUnique_isSelfDualShift_of_hasPositiveFrame h P
    obtain ⟨P', hP', e⟩ := exists_isSelfDualShift_zero P hs
    exact ⟨-s, _, ⟨P', hP', rfl⟩, e⟩
  have hdiv : ∀ w, K0.divClass C.pairing Q w ∈ K0.effective C.pairing Q := fun w =>
    K0.of_mem_effective C.pairing Q _ _
  refine exists_ringEquiv_canonicalBasis (C := C) (K := ⨁ ν, K₀ C.pairing Q ν)
    (B := B) (b := { K0.bar C.pairing Q with
      map_one' := K0.bar_one _ _
      map_mul' := K0.bar_mul _ _ })
    (D := fun p => K0.divClass C.pairing Q [p]) (P := S)
    (fun n x y => K0.IsGdimPairing.map_T_smul_left _ _ hB n x y)
    (fun n x y => K0.IsGdimPairing.map_T_smul_right _ _ hB n x y)
    (fun f x => K0.bar_smul _ _ f x)
    (fun i n => ?_) (eq_top_iff.2 fun x _ => ?_) (fun u v => ?_) (fun p => K0.bar_divClass _ _ _)
    ?_ (eq_top_iff.2 fun x _ => ?_) ?_ ?_ ?_
  · rw [hd1, pow_one]
    exact K0.qFactorial_smul_divClass C.pairing Q i n
  · have hx : x ∈ Submodule.span ℤ[T;T⁻¹] (Set.range (K0.divClass C.pairing Q)) :=
      K0.span_divClass C.pairing Q ▸ trivial
    refine (Submodule.span_le (p := Subalgebra.toSubmodule (Algebra.adjoin ℤ[T;T⁻¹]
      (Set.range fun p => K0.divClass C.pairing Q [p])))).2 ?_ hx
    rintro _ ⟨w, rfl⟩
    rw [K0.divClass_eq_prod]
    refine Subalgebra.list_prod_mem _ fun y hy => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hy
    exact Algebra.subset_adjoin ⟨p, rfl⟩
  · have hw : ∀ u : List I, (u.map fun i => K0.divClass C.pairing Q [(i, 1)]).prod =
        K0.divClass C.pairing Q (simpleWord u) := fun u => by
      rw [K0.divClass_eq_prod C.pairing Q (simpleWord u), simpleWord, List.map_map]
      rfl
    rw [hw, hw]
    exact hB.map_apply_simpleWord_eq_form _ _ hQ C (fun _ _ => rfl) u v
  · rintro _ ⟨P, hP, rfl⟩
    exact IsSelfDual.bar_of _ _ P.ν (isSelfDual_of_isSelfDualShift_zero hP) P.isFGProjective
  · have hx : x ∈ Submodule.span ℤ[T;T⁻¹] (Set.range (K0.divClass C.pairing Q)) :=
      K0.span_divClass C.pairing Q ▸ trivial
    refine Submodule.span_le.2 ?_ hx
    rintro _ ⟨w, rfl⟩
    refine (AddSubmonoid.closure_le (S := (Submodule.span ℤ[T;T⁻¹] S).toAddSubmonoid)).2 ?_
      (heff _ (hdiv w))
    rintro _ ⟨n, p, hp, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span hp)
  · rintro _ ⟨P, hP, rfl⟩ _ ⟨P', hP', rfl⟩
    exact coeff_pairing_of_isSelfDualShift h hB P P' hP hP'
  · exact K0.divClass_nil C.pairing Q ▸ heff _ (hdiv [])
  · rintro q _ ⟨P, hP, rfl⟩
    exact heff _ (K0.mul_mem_effective _ _ (hdiv [q]) (AddSubmonoid.subset_closure ⟨P, rfl⟩))

/-- **The canonical basis of a symmetric Cartan datum is a set of classes of modules**: for a quiver
whose arrows increase a function `r` to an ordered set, with `-i · j` arrows between different
vertices `i` and `j`, and a field of characteristic zero, the integral form of `f` is the
Grothendieck ring of the algebras `R(ν)` of the quiver, and its canonical basis is the set of
classes of self-dual indecomposable projective modules. -/
theorem exists_ringEquiv_of_quiver {O : Type*} [LinearOrder O] [CharZero k] (Γ : Quiver.{w} I)
    (r : I → O)
    (hr : ∀ i j, i ≠ j → Nat.card (Γ.Hom i j) ≠ 0 → r i < r j)
    (hΓ : ∀ i j, i ≠ j →
      C.pairing i j = -((Nat.card (Γ.Hom i j) + Nat.card (Γ.Hom j i) : ℕ) : ℤ))
    [Fact (IsHomogeneous C.pairing (orientedDatum (k := k) Γ))] :
    ∃ γ : integralForm C ≃+* grothendieckAlgebra C.pairing (orientedDatum (k := k) Γ),
      (∀ (s : laurentSubalgebra ℤ ℚ) (x), γ (s • x) = laurentEquiv.symm s • γ x) ∧
      (∀ p, γ (dividedPower C p) = K0.divClass C.pairing (orientedDatum Γ) [p]) ∧
      ∀ x : integralForm C, (x : LusztigAlgebraB C) ∈ canonicalBasis C ↔
        ∃ P : IndecomposableProjective C.pairing (orientedDatum (k := k) Γ),
          P.IsSelfDualShift 0 ∧ γ x = P.k0 := by
  refine exists_ringEquiv_of_hasPositiveFrame C (fun i j hij => ⟨fun h => ?_,
    orientedDatum_swap Γ i j⟩) (hasPositiveFrame_orientedDatum Γ r hr C.pairing hd.out hΓ k)
  have h1 := coeff_single_orientedDatum (k := k) Γ hij
  rw [h, MvPolynomial.coeff_zero] at h1
  exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero) h1.symm

omit [DecidableEq I] hd in
/-- For every order of the vertices a symmetric Cartan datum has a quiver with `-i · j` arrows
between different vertices `i` and `j` whose arrows go upwards. -/
theorem exists_quiver [LinearOrder I] :
    ∃ Γ : Quiver.{0} I, (∀ i j, i ≠ j → Nat.card (Γ.Hom i j) ≠ 0 → i < j) ∧
      ∀ i j, i ≠ j →
        C.pairing i j = -((Nat.card (Γ.Hom i j) + Nat.card (Γ.Hom j i) : ℕ) : ℤ) := by
  have hcard : ∀ i j, Nat.card (Fin (if i < j then (-C.pairing i j).toNat else 0)) =
      if i < j then (-C.pairing i j).toNat else 0 := fun _ _ => Nat.card_fin _
  refine ⟨⟨fun i j => Fin (if i < j then (-C.pairing i j).toNat else 0)⟩,
    fun i j _ h => by_contra fun hlt => h ((hcard i j).trans (if_neg hlt)), fun i j hij => ?_⟩
  have h0 : C.pairing i j ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (C.cartan_nonpos i j hij)
  refine Eq.trans ?_ (congrArg (fun n : ℕ => -(n : ℤ))
    (congrArg₂ (· + ·) (hcard i j) (hcard j i)).symm)
  rcases lt_or_gt_of_ne hij with h | h
  · rw [if_pos h, if_neg h.not_gt]
    omega
  · have hs : C.pairing i j = C.pairing j i := C.symm i j
    rw [if_neg h.not_gt, if_pos h, ← hs]
    omega

end FurtherTheorems.CanonicalBasis
