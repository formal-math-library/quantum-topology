/-
The homomorphism `γ` of Khovanov and Lauda takes Lusztig's form to the pairing of `K₀(R)`.
-/
import Canon.Lemmas.GroupRing.Basic
import Canon.Lemmas.KLR.Gamma.Comul
import Canon.Lemmas.KLR.Gamma.PairingWords
import Canon.Lemmas.KLR.RestrictionWord

/-!
# The homomorphism `γ` and the bilinear forms

Let `γ` be a ring homomorphism from Lusztig's integral form `A_f` of the algebra `f` of a graph
to the Grothendieck ring `K₀(R) = ⨁_ν K₀(R(ν))` with the property `KLRAlgebra.IsGamma`, and let
`B` be the pairing of `K₀(R)` (`KLRAlgebra.K0.IsGdimPairing`), with values in `ℤ((q))`.  Then
`(γ x, γ y)` is the expansion in `ℚ((q))` of Lusztig's form `(x, y)` in `ℚ(q)`.  On the
monomials `x = θ_u`, `y = θ_v` the homomorphism `γ` takes the values `[P_u]`, `[P_v]`, the
classes of the words, and the two sides are given by the same sum over the permutations that
carry `u` to `v` (`QuantumGroup.LusztigAlgebraB.form_mk_word_ofFn` and
`KLRAlgebra.K0.IsGdimPairing.apply_divClass_simpleWord`).

The reduction to the monomials is a statement on Lusztig's algebra alone: a biadditive map on
`A_f` which is linear for the multiplication by `q` in both variables and agrees with the form
on the monomials is the form, because every element of `A_f` has a nonzero multiple in the span
over `ℤ[q, q⁻¹]` of the monomials.

## Main definitions and results

* `HahnSeries.mapRingHom`: the ring homomorphism of Hahn series given by a ring homomorphism of
  the coefficients.
* `QuantumGroup.LusztigAlgebraB.apply_eq_form_of_integralWord`: the reduction to the monomials.
* `KLRAlgebra.K0.IsGdimPairing.map_apply_simpleWord_eq_form`: the pairing of the classes of two
  words is the form of the monomials.
* `KLRAlgebra.IsGamma.form_eq`: `γ` takes Lusztig's form to the pairing.
-/

universe u v

open scoped DirectSum RatFunc

/-! ### Hahn series: the coefficientwise map of a ring homomorphism -/

namespace HahnSeries

variable {Γ R S : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [NonAssocSemiring R] [NonAssocSemiring S]

/-- The ring homomorphism of Hahn series which applies a ring homomorphism to every
coefficient. -/
noncomputable def mapRingHom (f : R →+* S) : R⟦Γ⟧ →+* S⟦Γ⟧ where
  toFun x := x.map f
  map_one' := by
    ext a
    simp [HahnSeries.coeff_one]
  map_mul' x y := by
    have e : ∀ z : R⟦Γ⟧, z.map f.toNonUnitalRingHom = z.map f := fun z => rfl
    have h := HahnSeries.map_mul (Γ := Γ) f.toNonUnitalRingHom (x := x) (y := y)
    rw [e, e, e] at h
    exact h
  map_zero' := by
    ext a
    simp
  map_add' x y := by
    ext a
    simp

/-- The coefficients of the image are the images of the coefficients. -/
@[simp]
theorem mapRingHom_coeff (f : R →+* S) (x : R⟦Γ⟧) (a : Γ) :
    (mapRingHom f x).coeff a = f (x.coeff a) :=
  rfl

/-- The image of a series with one term. -/
@[simp]
theorem mapRingHom_single (f : R →+* S) (a : Γ) (r : R) :
    mapRingHom f (single a r) = single a (f r) := by
  ext b
  by_cases h : b = a
  · subst h
    simp
  · simp [coeff_single_of_ne h]

end HahnSeries

/-! ### Reduction of Lusztig's form to the monomials -/

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I) {L : Type*} [CommRing L]

/-- An additive map `ψ` from Lusztig's integral form to a ring `L` with a homomorphism
`ι : ℚ(q) → L` such that `ψ (q x) = ι (q) ψ (x)` is semilinear: `ψ (s x) = ι (s) ψ (x)` for
every `s` in `ℤ[q, q⁻¹]`. -/
theorem map_laurentSubalgebra_smul_of_map_X_smul (ι : RatFunc ℚ →+* L)
    (ψ : integralForm C →+ L)
    (hψ : ∀ x x' : integralForm C, (x' : LusztigAlgebraB C) =
      (RatFunc.X : RatFunc ℚ) • (x : LusztigAlgebraB C) → ψ x' = ι RatFunc.X * ψ x)
    (s : laurentSubalgebra ℤ ℚ) (x : integralForm C) : ψ (s • x) = ι s * ψ x := by
  let _ : Module (LaurentPolynomial ℤ) L := Module.compHom L
    ((ι.comp (laurentSubalgebra ℤ ℚ).val.toRingHom).comp
      (KLRAlgebra.laurentEquiv : LaurentPolynomial ℤ →+* laurentSubalgebra ℤ ℚ))
  have h := map_laurent_smul_of_map_X_smul ψ (fun x y hxy => by
    rw [hψ x y hxy, ← zpow_one (RatFunc.X : RatFunc ℚ), ← KLRAlgebra.coe_laurentEquiv_T 1]
    rfl) (KLRAlgebra.laurentEquiv.symm s) x
  rw [RingEquiv.apply_symm_apply] at h
  rw [h]
  show ι ((KLRAlgebra.laurentEquiv (KLRAlgebra.laurentEquiv.symm s) :
    laurentSubalgebra ℤ ℚ) : RatFunc ℚ) * ψ x = _
  rw [RingEquiv.apply_symm_apply]

variable [IsDomain L]

/-- **Reduction to monomials.**  A biadditive map `Ψ` on Lusztig's integral form with values in
a domain `L` with a homomorphism `ι : ℚ(q) → L`, which is linear for the multiplication by `q`
in both variables and agrees with `ι` of Lusztig's form on the monomials `θ_w`, is `ι` of
Lusztig's form. -/
theorem apply_eq_form_of_integralWord (ι : RatFunc ℚ →+* L)
    (Ψ : integralForm C →+ integralForm C →+ L)
    (hl : ∀ x x' y : integralForm C, (x' : LusztigAlgebraB C) =
      (RatFunc.X : RatFunc ℚ) • (x : LusztigAlgebraB C) → Ψ x' y = ι RatFunc.X * Ψ x y)
    (hr : ∀ x y y' : integralForm C, (y' : LusztigAlgebraB C) =
      (RatFunc.X : RatFunc ℚ) • (y : LusztigAlgebraB C) → Ψ x y' = ι RatFunc.X * Ψ x y)
    (hw : ∀ u v : List I, Ψ (integralWord C u) (integralWord C v) =
      ι (form C (mk C (LusztigFree.word u)) (mk C (LusztigFree.word v))))
    (x y : integralForm C) :
    Ψ x y = ι (form C (x : LusztigAlgebraB C) (y : LusztigAlgebraB C)) := by
  have hsl : ∀ (s : laurentSubalgebra ℤ ℚ) (x y : integralForm C),
      Ψ (s • x) y = ι s * Ψ x y := fun s x y =>
    map_laurentSubalgebra_smul_of_map_X_smul C ι (Ψ.flip y) (fun x x' h => hl x x' y h) s x
  have hsr : ∀ (s : laurentSubalgebra ℤ ℚ) (x y : integralForm C),
      Ψ x (s • y) = ι s * Ψ x y := fun s x y =>
    map_laurentSubalgebra_smul_of_map_X_smul C ι (Ψ x) (fun y y' h => hr x y y' h) s y
  have hfl : ∀ (s : laurentSubalgebra ℤ ℚ) (x y : integralForm C),
      form C ((s • x : integralForm C) : LusztigAlgebraB C) (y : LusztigAlgebraB C) =
        (s : RatFunc ℚ) * form C (x : LusztigAlgebraB C) (y : LusztigAlgebraB C) := fun s x y => by
    show form C ((s : RatFunc ℚ) • (x : LusztigAlgebraB C)) (y : LusztigAlgebraB C) = _
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hfr : ∀ (s : laurentSubalgebra ℤ ℚ) (x y : integralForm C),
      form C (x : LusztigAlgebraB C) ((s • y : integralForm C) : LusztigAlgebraB C) =
        (s : RatFunc ℚ) * form C (x : LusztigAlgebraB C) (y : LusztigAlgebraB C) := fun s x y => by
    show form C (x : LusztigAlgebraB C) ((s : RatFunc ℚ) • (y : LusztigAlgebraB C)) = _
    rw [map_smul, smul_eq_mul]
  -- the two sides agree on the span of the monomials
  have hspan : ∀ x ∈ Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range (integralWord C)),
      ∀ y ∈ Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range (integralWord C)),
      Ψ x y = ι (form C (x : LusztigAlgebraB C) (y : LusztigAlgebraB C)) := by
    intro x hx y hy
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem x y hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact hw u v
    | zero_left y hy => simp
    | zero_right x hx => simp
    | add_left x x' y hx hx' hy h h' =>
      rw [map_add, AddMonoidHom.add_apply, h, h', Subalgebra.coe_add, map_add,
        LinearMap.add_apply, map_add]
    | add_right x y y' hx hy hy' h h' =>
      rw [map_add, h, h', Subalgebra.coe_add, map_add, map_add]
    | smul_left r x y hx hy h => rw [hsl, h, hfl, map_mul]
    | smul_right r x y hx hy h => rw [hsr, h, hfr, map_mul]
  obtain ⟨s, hs, hsx⟩ := exists_smul_mem_span_integralWord C x
  obtain ⟨t, ht, hty⟩ := exists_smul_mem_span_integralWord C y
  have h := hspan _ hsx _ hty
  rw [hsl, hsr, hfl, hfr, map_mul, map_mul] at h
  have hι : ∀ r : laurentSubalgebra ℤ ℚ, r ≠ 0 → ι r ≠ 0 := fun r hr =>
    (map_ne_zero ι).2 fun h0 => hr (Subtype.ext h0)
  exact mul_left_cancel₀ (hι t ht) (mul_left_cancel₀ (hι s hs) h)

end LusztigAlgebraB

end QuantumGroup

/-! ### The homomorphism `γ` -/

namespace KLRAlgebra

open QuantumGroup

variable {I : Type u} [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k]

/-- **The pairing on the classes of two words is Lusztig's form on the two monomials**, for a
symmetric form with `i · i = 2` and a symmetric matrix `Q` with nonzero entries off the diagonal:
the pairing, a Laurent series with integer coefficients, is the expansion of the rational
function `(θ_u, θ_v)`. -/
theorem K0.IsGdimPairing.map_apply_simpleWord_eq_form {I : Type u} [DecidableEq I] {k : Type v}
    [Field k] (c : I → I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]
    [Fact (∀ i j, c i j = c j i)] [hd2 : Fact (∀ i, c i i = 2)]
    (hQ : ∀ i j, i ≠ j → Q i j ≠ 0 ∧ Q j i = MvPolynomial.rename (Equiv.swap 0 1) (Q i j))
    (C : CartanDatum I) (hC : ∀ i j, C.pairing i j = c i j)
    {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing c Q B) (u v : List I) :
    HahnSeries.mapRingHom (Int.castRingHom ℚ)
        (B (K0.divClass c Q (simpleWord u)) (K0.divClass c Q (simpleWord v))) =
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (LusztigFree.form C (LusztigFree.word u) (LusztigFree.word v)) := by
  obtain ⟨qL, hq⟩ : ∃ qL : (LaurentSeries ℤ)ˣ, (qL : LaurentSeries ℤ) = HahnSeries.single 1 1 :=
    ⟨⟨HahnSeries.single 1 1, HahnSeries.single (-1) 1, by
      rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
      rfl, by
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
      rfl⟩, rfl⟩
  obtain ⟨d, hd⟩ := (GroupRing.isUnit_one_sub_single (R := ℤ) (2 : ℤ) two_pos).exists_right_inv
  let φ : LaurentSeries ℤ →+* LaurentSeries ℚ := HahnSeries.mapRingHom (Int.castRingHom ℚ)
  have hX : algebraMap (RatFunc ℚ) (LaurentSeries ℚ) RatFunc.X = HahnSeries.single 1 1 :=
    RatFunc.coe_X
  have hsq : (HahnSeries.single 1 1 : LaurentSeries ℚ) ^ 2 = HahnSeries.single 2 1 := by
    rw [HahnSeries.single_pow]
    norm_num
  have hφd : (1 - HahnSeries.single 2 1) * φ d = 1 := by
    have h := congrArg φ hd
    have h2 : φ (HahnSeries.single 2 1) = HahnSeries.single 2 1 := by
      simp [φ]
    rwa [map_mul, map_sub, map_one, h2] at h
  have hφz : ∀ z : ℤ, φ ((qL ^ z : (LaurentSeries ℤ)ˣ) : LaurentSeries ℤ) =
      (HahnSeries.single 1 1 : LaurentSeries ℚ) ^ z := by
    intro z
    rw [LaurentSeries.coe_zpow_eq_single hq, ← RatFunc.single_zpow]
    simp [φ]
  have hd1 : ∀ i, C.d i = 1 := fun i => by
    have h := hC i i
    rw [hd2.out i, CartanDatum.pairing, C.cartan_diag] at h
    omega
  by_cases h : u.length = v.length
  · -- two words of the same length: the two sums over the permutations
    obtain ⟨m, i, j, rfl, rfl⟩ : ∃ (m : ℕ) (i j : Fin m → I),
        u = List.ofFn i ∧ v = List.ofFn j :=
      ⟨u.length, u.get, fun a => v.get (Fin.cast h a), (List.ofFn_get u).symm,
        (List.ofFn_get v).symm.trans (List.ofFn_congr h.symm v.get)⟩
    show φ _ = _
    rw [hB.apply_divClass_simpleWord_of_symm c Q hQ C hC qL hq d hd i j,
      LusztigFree.form_word_ofFn, map_mul, map_mul, map_pow, map_sum, map_sum, map_prod]
    congr 1
    · have h1 : ∀ a : Fin m, algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
          (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d (i a)) ^ 2)⁻¹ = φ d := by
        intro a
        rw [hd1, pow_one, map_inv₀, map_sub, map_one, map_pow, hX, hsq]
        exact (eq_inv_of_mul_eq_one_right hφd).symm
      rw [Finset.prod_congr rfl fun a _ => h1 a, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    · refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases hσ : ∀ a, j (σ a) = i a
      · rw [if_pos hσ, if_pos hσ, hφz, map_zpow₀, hX]
      · rw [if_neg hσ, if_neg hσ, map_zero, map_zero]
  · -- two words of different lengths: both sides vanish
    rw [LusztigFree.form_word_eq_zero_of_length_ne _ u v h, map_zero]
    have hne : divContent (simpleWord u) ≠ divContent (simpleWord v) := by
      rw [divContent_simpleWord, divContent_simpleWord]
      intro heq
      exact h (by simpa using congrArg Multiset.card heq)
    have h0 : B (K0.divClass c Q (simpleWord u)) (K0.divClass c Q (simpleWord v)) = 0 :=
      hB.2.1 _ _ _ _ hne
    rw [h0, map_zero]

/-- **The homomorphism `γ` takes Lusztig's form to the pairing** (Khovanov–Lauda I,
Proposition 3.4): the pairing `(γ x, γ y)` of `K₀(R)`, a Laurent series with integer
coefficients, is the expansion of Lusztig's form `(x, y)`, a rational function of `q`. -/
theorem IsGamma.form_eq {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ)
    {B : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+
      (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing (graphForm G) (graphDatum (k := k) G) B)
    (x y : LusztigAlgebraB.integralForm (graphCartanDatum G)) (N : ℤ) :
    (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (LusztigAlgebraB.form (graphCartanDatum G)
        (x : LusztigAlgebraB (graphCartanDatum G))
        (y : LusztigAlgebraB (graphCartanDatum G)))).coeff N = ((B (γ x) (γ y)).coeff N : ℚ) := by
  -- the pairing with coefficients in `ℚ`, as a biadditive map on the integral form
  let φ : LaurentSeries ℤ →+* LaurentSeries ℚ := HahnSeries.mapRingHom (Int.castRingHom ℚ)
  let Ψ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+
      LusztigAlgebraB.integralForm (graphCartanDatum G) →+ LaurentSeries ℚ :=
    ((B.comp γ.toAddMonoidHom).compl₂ γ.toAddMonoidHom).compr₂ φ.toAddMonoidHom
  have hΨ : ∀ x y, Ψ x y = φ (B (γ x) (γ y)) := fun x y => rfl
  have hX : algebraMap (RatFunc ℚ) (LaurentSeries ℚ) RatFunc.X = HahnSeries.single 1 1 :=
    RatFunc.coe_X
  have hφq : φ (HahnSeries.single 1 1) = HahnSeries.single 1 1 := by
    simp [φ]
  have key := LusztigAlgebraB.apply_eq_form_of_integralWord (graphCartanDatum G)
    (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)) Ψ
    (fun x x' y h => by
      rw [hΨ, hΨ, hγ.1 x x' h, (hB.1 _ _).1, map_mul, hφq, hX])
    (fun x y y' h => by
      rw [hΨ, hΨ, hγ.1 y y' h, (hB.1 _ _).2, map_mul, hφq, hX])
    (fun u v => by
      rw [hΨ, hγ.apply_integralWord, hγ.apply_integralWord, LusztigAlgebraB.form_mk]
      exact hB.map_apply_simpleWord_eq_form _ _ (graphDatum_ne_zero_and_symm G) (graphCartanDatum G)
        (fun i j => by simp [CartanDatum.pairing, graphCartanDatum]) u v) x y
  rw [← key]
  rfl

end KLRAlgebra
