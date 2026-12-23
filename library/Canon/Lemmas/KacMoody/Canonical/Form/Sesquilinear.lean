/-
Pairings of the integral form of the idempotented quantum group with the adjunctions of Hom spaces.
-/
import Canon.QuantumGroup.IdempotentedForm
import Canon.QuantumGroup.IdempotentedBar
import Canon.Lemmas.QuantumGroup.IdempotentedBarIntegral
import Canon.Lemmas.QuantumGroup.IdempotentedFormExists
import Canon.Lemmas.QuantumGroup.IntegerLaurent
import Canon.Lemmas.QuantumGroup.IntegralFormBaseChange

/-!
# Pairings on `AU̇` with the adjunctions of graded dimensions of Hom spaces

A biadditive pairing `G` of the weight spaces of `AU̇` with values in a field containing
`ℚ((q))` (through `ι`; for Hom spaces over a field `k` of characteristic zero this field is
`k((q))`) that turns the variable `T` in the first place into `q⁻¹` and in the second place into
`q`, exchanges `E_i` and `F_i` as the form does, and agrees with Lusztig's form on the products of
the `F_i`, is `G x y = (ψ x, y)`, the form of `U̇` twisted by the bar involution in the first
place.

The proof is that of uniqueness of the form: the sorted words span `AU̇` up to nonzero factors in
`ℤ[q, q⁻¹]`, the adjunctions move every `E` to an `F` in the other place, and the values of the
pairing lie in a domain.

## Main results

* `QuantumGroup.AUdot.IsHomPairing.eq_form`: `G x y` is the expansion of `(ψ x, y)`.
* `QuantumGroup.AUdot.IsHomPairing.eq_form_of_bar_eq`: on a bar invariant `x` it is `(x, y)`.
-/

open scoped RatFunc

namespace QuantumGroup

namespace AUdot

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ) {K : Type*} [Field K] (ι : LaurentSeries ℚ →+* K)

/-- The expansion of Laurent polynomials in `ℚ((q))`, `T ↦ q`. -/
noncomputable def laurentExpansion : LaurentPolynomial ℤ →+* LaurentSeries ℚ :=
  (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).comp
    (UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate)

/-- The expansion of Laurent polynomials is injective. -/
theorem laurentExpansion_injective : Function.Injective laurentExpansion :=
  (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective.comp
    UdotOver.ratFunc_laurentEval_injective

/-- The expansion of `a T ^ n`. -/
theorem laurentExpansion_C_mul_T (a : ℤ) (n : ℤ) :
    laurentExpansion (LaurentPolynomial.C a * LaurentPolynomial.T n) =
      (a : LaurentSeries ℚ) * HahnSeries.single n 1 := by
  rw [map_mul, eq_intCast LaurentPolynomial.C a, map_intCast, laurentExpansion,
    RingHom.comp_apply, UdotOver.laurentEval_T, Units.val_zpow_eq_zpow_val]
  exact congrArg _ (algebraMap_X_zpow n)

/-- A Laurent polynomial with `T⁻¹` for `T`, expanded. -/
theorem laurentExpansion_invert_C_mul_T (a : ℤ) (n : ℤ) :
    laurentExpansion (LaurentPolynomial.invert (LaurentPolynomial.C a * LaurentPolynomial.T n)) =
      (a : LaurentSeries ℚ) * HahnSeries.single (-n) 1 := by
  rw [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, laurentExpansion_C_mul_T]

/-- A pairing of the weight spaces of `AU̇` with the properties of the graded dimension of
Hom spaces between objects with the classes `x` and `y`: `T` is `q⁻¹` in the first place and `q`
in the second, `(E_{e i} x, y) = q_i ^ (-1 - e ⟨h_i, mu⟩) (x, E_{-e i} y)`, and the values on
products of the `F_i` are those of Lusztig's form. -/
structure IsHomPairing
    (G : ∀ lam mu : X, Hom C α h lam mu →+ Hom C α h lam mu →+ K) : Prop where
  /-- `T` in the first place is `q⁻¹`. -/
  T_left : ∀ (lam mu : X) (n : ℤ) (x y : Hom C α h lam mu),
    G lam mu ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • x) y =
      ι (HahnSeries.single (-n) 1) * G lam mu x y
  /-- `T` in the second place is `q`. -/
  T_right : ∀ (lam mu : X) (n : ℤ) (x y : Hom C α h lam mu),
    G lam mu x ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • y) =
      ι (HahnSeries.single n 1) * G lam mu x y
  /-- The adjunction of `E_{e i}` and `E_{-e i}`. -/
  adjoint : ∀ (e : ℤˣ) (i : I) (lam mu mu' : X)
    (hs : mu + Udot.wtDiv α [(e, i, 1)] = mu') (hs' : mu' + Udot.wtDiv α [(-e, i, 1)] = mu)
    (x : Hom C α h lam mu) (y : Hom C α h lam mu'),
    G lam mu' (comp C α h lam mu mu' (divWord C α h [(e, i, 1)] mu mu' hs) x) y =
      ι (HahnSeries.single (-(C.d i : ℤ) * (1 + (e : ℤ) * h i mu)) 1) *
        G lam mu x (comp C α h lam mu' mu (divWord C α h [(-e, i, 1)] mu' mu hs') y)
  /-- The values on the products of the `F_i`. -/
  restrict : ∀ (lam mu : X) (w w' : List I)
    (hw : lam + Udot.wtDiv α (w.map fun i => ((-1 : ℤˣ), i, 1)) = mu)
    (hw' : lam + Udot.wtDiv α (w'.map fun i => ((-1 : ℤˣ), i, 1)) = mu),
    G lam mu (divWord C α h (w.map fun i => ((-1 : ℤˣ), i, 1)) lam mu hw)
        (divWord C α h (w'.map fun i => ((-1 : ℤˣ), i, 1)) lam mu hw') =
      ι (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (LusztigFree.form C (LusztigFree.word w) (LusztigFree.word w')))

/-- The weight of a word with all exponents `1`. -/
theorem wtDiv_map_one (w : List (ℤˣ × I)) :
    Udot.wtDiv α (w.map fun s : ℤˣ × I => (s.1, s.2, 1)) = UdotOver.wt α w := by
  simp [Udot.wtDiv, UdotOver.wt, Function.comp_def]

/-- A product of divided powers with exponents `1` is the class of the word. -/
theorem coe_divWord_map_one (lam mu : X) (w : List (ℤˣ × I))
    (hw : lam + Udot.wtDiv α (w.map fun s : ℤˣ × I => (s.1, s.2, 1)) = mu)
    (hw' : lam + UdotOver.wt α w = mu) :
    (divWord C α h (w.map fun s : ℤˣ × I => (s.1, s.2, 1)) lam mu hw).1 =
      Udot.wordClass C α h lam mu w hw' := by
  apply Subtype.ext
  change UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam
      (UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate
        (w.map fun s : ℤˣ × I => (s.1, s.2, 1))) =
    UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam (UdotOver.word (RatFunc ℚ) w)
  congr 1
  simp [UdotOver.divWordFree, UdotOver.word, Function.comp_def]

/-- The element of a signed sequence that begins with the letter `s` is the product of `s` and
the rest. -/
theorem divWord_cons (lam mu mu' : X) (s : ℤˣ × I × ℕ) (w : List (ℤˣ × I × ℕ))
    (hw : lam + Udot.wtDiv α w = mu) (hs : mu + Udot.wtDiv α [s] = mu')
    (hsw : lam + Udot.wtDiv α (s :: w) = mu') :
    divWord C α h (s :: w) lam mu' hsw =
      comp C α h lam mu mu' (divWord C α h [s] mu mu' hs) (divWord C α h w lam mu hw) :=
  (AUdotOver.comp_divWord' C α h (RatFunc ℚ) Udot.indeterminate lam mu mu' [s] w hs hw hsw).symm

/-- The element of a signed sequence depends only on the sequence. -/
theorem divWord_congr (lam mu : X) {w w' : List (ℤˣ × I × ℕ)} (hww' : w = w')
    (hw : lam + Udot.wtDiv α w = mu) (hw' : lam + Udot.wtDiv α w' = mu) :
    divWord C α h w lam mu hw = divWord C α h w' lam mu hw' := by
  subst hww'
  rfl

/-- Every element of `ℚ(q)` is a quotient of two Laurent polynomials with integer coefficients. -/
theorem exists_laurentEval_mul_eq (c : RatFunc ℚ) :
    ∃ p r : LaurentPolynomial ℤ, p ≠ 0 ∧
      UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate p * c =
        UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate r := by
  obtain ⟨d, hd, e, he⟩ := exists_mul_mem_laurentSubalgebra ℤ ℚ c
  have hrange : ∀ z : RatFunc ℚ, z ∈ laurentSubalgebra ℤ ℚ →
      ∃ p : LaurentPolynomial ℤ, UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate p = z := by
    intro z hz
    rw [laurentSubalgebra, ← range_laurentAEval] at hz
    obtain ⟨p, rfl⟩ := hz
    refine ⟨p, ?_⟩
    change LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) _ p =
      LaurentPolynomial.eval₂ (algebraMap ℤ (RatFunc ℚ)) _ p
    rw [RingHom.ext_int (algebraMap ℤ (RatFunc ℚ)) (Int.castRingHom (RatFunc ℚ))]
    rfl
  obtain ⟨p, hp⟩ := hrange d.1 d.2
  obtain ⟨r, hr⟩ := hrange e.1 e.2
  refine ⟨p, r, ?_, ?_⟩
  · rintro rfl
    exact hd (hp.symm.trans (map_zero _))
  · rw [hp, hr]
    exact he.symm

/-- Every element of `AU̇` has a nonzero multiple in the span over `ℤ[q, q⁻¹]` of the sorted
words `E ⋯ E F ⋯ F 1_lam`. -/
theorem exists_smul_mem_span_sortedWord (lam mu : X) (x : Hom C α h lam mu) :
    ∃ p : LaurentPolynomial ℤ, p ≠ 0 ∧ p • x ∈ Submodule.span (LaurentPolynomial ℤ)
      {z : Hom C α h lam mu | ∃ (u v : List I) (hw : lam + Udot.wtDiv α
        ((UdotOver.sortedWord 1 u v).map fun s : ℤˣ × I => (s.1, s.2, 1)) = mu),
        z = divWord C α h ((UdotOver.sortedWord 1 u v).map fun s : ℤˣ × I => (s.1, s.2, 1))
          lam mu hw} := by
  set S := {z : Hom C α h lam mu | ∃ (u v : List I) (hw : lam + Udot.wtDiv α
        ((UdotOver.sortedWord 1 u v).map fun s : ℤˣ × I => (s.1, s.2, 1)) = mu),
        z = divWord C α h ((UdotOver.sortedWord 1 u v).map fun s : ℤˣ × I => (s.1, s.2, 1))
          lam mu hw}
  have key : ∀ y : Udot.Hom C α h lam mu, ∃ p : LaurentPolynomial ℤ, p ≠ 0 ∧
      ∃ z ∈ Submodule.span (LaurentPolynomial ℤ) S, z.1 = p • y := by
    intro y
    have hy : y ∈ Submodule.span (RatFunc ℚ) {y : Udot.Hom C α h lam mu | ∃ (u v : List I)
        (hw : lam + UdotOver.wt α (UdotOver.sortedWord 1 u v) = mu),
          y = Udot.wordClass C α h lam mu (UdotOver.sortedWord 1 u v) hw} :=
      (Udot.span_wordClass_sortedWord C α h lam mu 1).symm ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, v, hw, rfl⟩ := hy
      have hw' := (congrArg (lam + ·) (wtDiv_map_one α (UdotOver.sortedWord 1 u v))).trans hw
      exact ⟨1, one_ne_zero, _, Submodule.subset_span ⟨u, v, hw', rfl⟩,
        (coe_divWord_map_one C α h lam mu _ hw' hw).trans (one_smul _ _).symm⟩
    | zero => exact ⟨1, one_ne_zero, 0, Submodule.zero_mem _, (smul_zero _).symm⟩
    | add a b _ _ ha hb =>
      obtain ⟨p, hp, z, hz, hza⟩ := ha
      obtain ⟨p', hp', z', hz', hzb⟩ := hb
      refine ⟨p * p', mul_ne_zero hp hp', p' • z + p • z',
        add_mem (Submodule.smul_mem _ _ hz) (Submodule.smul_mem _ _ hz'), ?_⟩
      have e1 : ∀ za zb : Udot.Hom C α h lam mu, za = p • a → zb = p' • b →
          p' • za + p • zb = (p * p') • (a + b) := by
        rintro za zb rfl rfl
        rw [smul_add, smul_smul, smul_smul, mul_comm p' p]
      exact e1 z.1 z'.1 hza hzb
    | smul c a _ ha =>
      obtain ⟨p, hp, z, hz, hza⟩ := ha
      obtain ⟨d, r, hd, hdr⟩ := exists_laurentEval_mul_eq c
      refine ⟨d * p, mul_ne_zero hd hp, r • z, Submodule.smul_mem _ _ hz, ?_⟩
      have e1 : ∀ za : Udot.Hom C α h lam mu, za = p • a → r • za = (d * p) • (c • a) := by
        rintro za rfl
        change UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate r •
            UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate p • a =
          UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate (d * p) • c • a
        rw [smul_smul, smul_smul, map_mul, ← hdr]
        congr 1
        ring
      exact e1 z.1 hza
  obtain ⟨p, hp, z, hz, hzx⟩ := key x.1
  refine ⟨p, hp, ?_⟩
  rwa [show p • x = z from Subtype.ext hzx.symm]

namespace IsHomPairing

variable {C α h ι}
variable {G G' : ∀ lam mu : X, Hom C α h lam mu →+ Hom C α h lam mu →+ K}

/-- In the second place the pairing is linear over `ℤ[q, q⁻¹]`. -/
theorem map_smul_right (hG : IsHomPairing C α h ι G) (lam mu : X) (c : LaurentPolynomial ℤ)
    (x y : Hom C α h lam mu) :
    G lam mu x (c • y) = ι (laurentExpansion c) * G lam mu x y := by
  induction c using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, map_add, add_mul]
  | C_mul_T n a =>
    rw [mul_smul, eq_intCast LaurentPolynomial.C a, Int.cast_smul_eq_zsmul, map_zsmul,
      hG.T_right, zsmul_eq_mul, ← eq_intCast LaurentPolynomial.C a, laurentExpansion_C_mul_T,
      map_mul, map_intCast, mul_assoc]

/-- In the first place the pairing is semilinear along `T ↦ T⁻¹`. -/
theorem map_smul_left (hG : IsHomPairing C α h ι G) (lam mu : X) (c : LaurentPolynomial ℤ)
    (x y : Hom C α h lam mu) :
    G lam mu (c • x) y = ι (laurentExpansion (LaurentPolynomial.invert c)) * G lam mu x y := by
  change (G lam mu).flip y (c • x) = _
  induction c using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, map_add, map_add, add_mul]
  | C_mul_T n a =>
    rw [mul_smul, eq_intCast LaurentPolynomial.C a, Int.cast_smul_eq_zsmul, map_zsmul,
      AddMonoidHom.flip_apply, hG.T_left, zsmul_eq_mul, ← eq_intCast LaurentPolynomial.C a,
      laurentExpansion_invert_C_mul_T, map_mul, map_intCast, mul_assoc]

/-- Two pairings agree on a product of `F`s against a sorted word. -/
theorem eq_on_negWord (hG : IsHomPairing C α h ι G) (hG' : IsHomPairing C α h ι G') :
    ∀ (b : List I) (lam mu : X) (v a : List I)
      (hv : lam + Udot.wtDiv α (v.map fun i => ((-1 : ℤˣ), i, 1)) = mu)
      (hba : lam + Udot.wtDiv α
        ((UdotOver.sortedWord 1 b a).map fun s : ℤˣ × I => (s.1, s.2, 1)) = mu),
      G lam mu (divWord C α h (v.map fun i => ((-1 : ℤˣ), i, 1)) lam mu hv)
          (divWord C α h ((UdotOver.sortedWord 1 b a).map fun s : ℤˣ × I => (s.1, s.2, 1))
            lam mu hba) =
        G' lam mu (divWord C α h (v.map fun i => ((-1 : ℤˣ), i, 1)) lam mu hv)
          (divWord C α h ((UdotOver.sortedWord 1 b a).map fun s : ℤˣ × I => (s.1, s.2, 1))
            lam mu hba) := by
  intro b
  induction b with
  | nil =>
    intro lam mu v a hv hba
    have ha : (UdotOver.sortedWord 1 [] a).map (fun s : ℤˣ × I => (s.1, s.2, 1)) =
        a.map fun i => ((-1 : ℤˣ), i, 1) := by
      simp [UdotOver.sortedWord]
    have hba' : lam + Udot.wtDiv α (a.map fun i => ((-1 : ℤˣ), i, 1)) = mu := ha ▸ hba
    rw [divWord_congr C α h lam mu ha hba hba', hG.restrict, hG'.restrict]
  | cons i b ih =>
    intro lam mu v a hv hba
    have hba' : lam + (α i + Udot.wtDiv α
        ((UdotOver.sortedWord 1 b a).map fun s : ℤˣ × I => (s.1, s.2, 1))) = mu := by
      simpa [UdotOver.sortedWord_cons, Udot.wtDiv] using hba
    have hrest : lam + Udot.wtDiv α
        ((UdotOver.sortedWord 1 b a).map fun s : ℤˣ × I => (s.1, s.2, 1)) = mu - α i := by
      rw [← hba']; abel
    have hF : (mu - α i) + Udot.wtDiv α [((1 : ℤˣ), i, 1)] = mu := by simp [Udot.wtDiv]
    have hE : mu + Udot.wtDiv α [((-1 : ℤˣ), i, 1)] = mu - α i := by
        simp [Udot.wtDiv, sub_eq_add_neg]
    have hiv : lam + Udot.wtDiv α ((i :: v).map fun i => ((-1 : ℤˣ), i, 1)) = mu - α i := by
      rw [← hv]
      simp [Udot.wtDiv]
      abel
    have h3 := ih lam (mu - α i) (i :: v) a hiv hrest
    have hword := divWord_cons C α h lam (mu - α i) mu ((1 : ℤˣ), i, 1)
      ((UdotOver.sortedWord 1 b a).map fun s : ℤˣ × I => (s.1, s.2, 1)) hrest hF hba
    have hEv : divWord C α h ((i :: v).map fun i => ((-1 : ℤˣ), i, 1)) lam (mu - α i) hiv =
        comp C α h lam mu (mu - α i) (divWord C α h [((-1 : ℤˣ), i, 1)] mu (mu - α i) hE)
          (divWord C α h (v.map fun i => ((-1 : ℤˣ), i, 1)) lam mu hv) :=
      divWord_cons C α h lam mu (mu - α i) ((-1 : ℤˣ), i, 1)
        (v.map fun i => ((-1 : ℤˣ), i, 1)) hv hE hiv
    rw [hEv, hG.adjoint (-1) i lam mu (mu - α i) hE hF,
      hG'.adjoint (-1) i lam mu (mu - α i) hE hF] at h3
    simp only [neg_neg, ← hword] at h3
    exact mul_left_cancel₀ ((map_ne_zero ι).2 (HahnSeries.single_ne_zero one_ne_zero)) h3

/-- A pairing with the properties of `IsHomPairing` is unique. -/
theorem eq (hG : IsHomPairing C α h ι G) (hG' : IsHomPairing C α h ι G') (lam mu : X)
    (x y : Hom C α h lam mu) : G lam mu x y = G' lam mu x y := by
  have step1 : ∀ (lam mu : X) (v : List I)
      (hv : lam + Udot.wtDiv α (v.map fun i => ((-1 : ℤˣ), i, 1)) = mu) (y : Hom C α h lam mu),
      G lam mu (divWord C α h (v.map fun i => ((-1 : ℤˣ), i, 1)) lam mu hv) y =
        G' lam mu (divWord C α h (v.map fun i => ((-1 : ℤˣ), i, 1)) lam mu hv) y := by
    intro lam mu v hv y
    obtain ⟨p, hp, hy⟩ := exists_smul_mem_span_sortedWord C α h lam mu y
    have h1 : G lam mu (divWord C α h (v.map fun i => ((-1 : ℤˣ), i, 1)) lam mu hv) (p • y) =
        G' lam mu (divWord C α h (v.map fun i => ((-1 : ℤˣ), i, 1)) lam mu hv) (p • y) := by
      generalize p • y = z at hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨b, a, hba, rfl⟩ := hz
        exact hG.eq_on_negWord hG' b lam mu v a hv hba
      | zero => rw [map_zero, map_zero]
      | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
      | smul c a _ ha => rw [hG.map_smul_right, hG'.map_smul_right, ha]
    rw [hG.map_smul_right, hG'.map_smul_right] at h1
    exact mul_left_cancel₀
      ((map_ne_zero ι).2 ((map_ne_zero_iff _ laurentExpansion_injective).2 hp)) h1
  have step2 : ∀ (u : List I) (lam mu : X) (v : List I)
      (huv : lam + Udot.wtDiv α
        ((UdotOver.sortedWord 1 u v).map fun s : ℤˣ × I => (s.1, s.2, 1)) = mu)
          (y : Hom C α h lam mu),
      G lam mu (divWord C α h ((UdotOver.sortedWord 1 u v).map fun s : ℤˣ × I => (s.1, s.2, 1))
          lam mu huv) y =
        G' lam mu (divWord C α h ((UdotOver.sortedWord 1 u v).map fun s : ℤˣ × I => (s.1, s.2, 1))
          lam mu huv) y := by
    intro u
    induction u with
    | nil =>
      intro lam mu v huv y
      have hv : (UdotOver.sortedWord 1 [] v).map (fun s : ℤˣ × I => (s.1, s.2, 1)) =
          v.map fun i => ((-1 : ℤˣ), i, 1) := by
        simp [UdotOver.sortedWord]
      have huv' : lam + Udot.wtDiv α (v.map fun i => ((-1 : ℤˣ), i, 1)) = mu := hv ▸ huv
      rw [divWord_congr C α h lam mu hv huv huv']
      exact step1 lam mu v huv' y
    | cons i u ih =>
      intro lam mu v huv y
      have huv' : lam + (α i + Udot.wtDiv α
          ((UdotOver.sortedWord 1 u v).map fun s : ℤˣ × I => (s.1, s.2, 1))) = mu := by
        simpa [UdotOver.sortedWord_cons, Udot.wtDiv] using huv
      have hrest : lam + Udot.wtDiv α
          ((UdotOver.sortedWord 1 u v).map fun s : ℤˣ × I => (s.1, s.2, 1)) = mu - α i := by
        rw [← huv']; abel
      have hF : (mu - α i) + Udot.wtDiv α [((1 : ℤˣ), i, 1)] = mu := by simp [Udot.wtDiv]
      have hE : mu + Udot.wtDiv α [(-(1 : ℤˣ), i, 1)] = mu - α i := by
          simp [Udot.wtDiv, sub_eq_add_neg]
      have hword := divWord_cons C α h lam (mu - α i) mu ((1 : ℤˣ), i, 1)
        ((UdotOver.sortedWord 1 u v).map fun s : ℤˣ × I => (s.1, s.2, 1)) hrest hF huv
      change G lam mu (divWord C α h
          (((1 : ℤˣ), i, 1) :: (UdotOver.sortedWord 1 u v).map fun s : ℤˣ × I => (s.1, s.2, 1))
            lam mu huv) y =
        G' lam mu (divWord C α h
          (((1 : ℤˣ), i, 1) :: (UdotOver.sortedWord 1 u v).map fun s : ℤˣ × I => (s.1, s.2, 1))
            lam mu huv) y
      rw [hword, hG.adjoint 1 i lam (mu - α i) mu hF hE,
        hG'.adjoint 1 i lam (mu - α i) mu hF hE, ih lam (mu - α i) v hrest]
  obtain ⟨p, hp, hx⟩ := exists_smul_mem_span_sortedWord C α h lam mu x
  have h1 : G lam mu (p • x) y = G' lam mu (p • x) y := by
    generalize p • x = z at hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨u, v, huv, rfl⟩ := hz
      exact step2 u lam mu v huv y
    | zero => rw [map_zero, map_zero]
    | add a b _ _ ha hb =>
      rw [map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, ha, hb]
    | smul c a _ ha => rw [hG.map_smul_left, hG'.map_smul_left, ha]
  rw [hG.map_smul_left, hG'.map_smul_left] at h1
  exact mul_left_cancel₀ ((map_ne_zero ι).2 ((map_ne_zero_iff _ laurentExpansion_injective).2
    ((map_ne_zero_iff _ LaurentPolynomial.invert.injective).2 hp))) h1

end IsHomPairing

/-- Lusztig's form, twisted by the bar involution in the first place and expanded in `q`. -/
noncomputable def formPairing (lam mu : X) :
    Hom C α h lam mu →+ Hom C α h lam mu →+ LaurentSeries ℚ :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
    (Udot.form C α h lam mu (Udot.bar C α h lam mu x.1) y.1))
    fun y y' => by
      change algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (Udot.form C α h lam mu (Udot.bar C α h lam mu x.1) (y.1 + y'.1)) = _
      exact (congrArg (algebraMap (RatFunc ℚ) (LaurentSeries ℚ))
        (map_add (Udot.form C α h lam mu (Udot.bar C α h lam mu x.1)) y.1 y'.1)).trans
          (map_add _ _ _))
    fun x x' => AddMonoidHom.ext fun y => by
      change algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
          (Udot.form C α h lam mu (Udot.bar C α h lam mu (x.1 + x'.1)) y.1) =
        algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
            (Udot.form C α h lam mu (Udot.bar C α h lam mu x.1) y.1) +
          algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
            (Udot.form C α h lam mu (Udot.bar C α h lam mu x'.1) y.1)
      rw [← map_add]
      congr 1
      exact (congrArg (fun z => Udot.form C α h lam mu z y.1) (map_add _ _ _)).trans
        (LinearMap.map_add₂ _ _ _ _)

/-- Lusztig's form twisted by the bar involution has the properties of `IsHomPairing`. -/
theorem isHomPairing_formPairing (hα : ∀ i j, h i (α j) = C.cartan i j) :
    IsHomPairing C α h (RingHom.id (LaurentSeries ℚ)) (formPairing C α h) where
  T_left lam mu n x y := by
    change algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (Udot.form C α h lam mu
        (Udot.bar C α h lam mu ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • x).1) y.1) =
      HahnSeries.single (-n) 1 * algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (Udot.form C α h lam mu (Udot.bar C α h lam mu x.1) y.1)
    rw [bar_val_smul, LaurentPolynomial.invert_T, ← algebraMap_X_zpow, ← map_mul]
    congr 1
    refine (LinearMap.map_smul₂ _ (UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate
      (LaurentPolynomial.T (-n))) _ _).trans ?_
    rw [smul_eq_mul, UdotOver.laurentEval_T, Units.val_zpow_eq_zpow_val]
    rfl
  T_right lam mu n x y := by
    change algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (Udot.form C α h lam mu
        (Udot.bar C α h lam mu x.1)
          (UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate (LaurentPolynomial.T n) •
            (show Udot.Hom C α h lam mu from y.1))) =
      HahnSeries.single n 1 * algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (Udot.form C α h lam mu (Udot.bar C α h lam mu x.1) y.1)
    rw [map_smul, smul_eq_mul, UdotOver.laurentEval_T, Units.val_zpow_eq_zpow_val, map_mul]
    exact congrArg (· * _) (algebraMap_X_zpow n)
  adjoint e i lam mu mu' hs hs' x y := by
    have hs₀ := (congrArg (mu + ·) (wtDiv_map_one α [(e, i)]).symm).trans hs
    have hs₀' := (congrArg (mu' + ·) (wtDiv_map_one α [(-e, i)]).symm).trans hs'
    change algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (Udot.form C α h lam mu'
        (Udot.bar C α h lam mu' (comp C α h lam mu mu' (divWord C α h [(e, i, 1)] mu mu' hs) x).1)
          y.1) =
      _ * algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (Udot.form C α h lam mu
        (Udot.bar C α h lam mu x.1)
        (UdotOver.comp C α h (RatFunc ℚ) Udot.indeterminate lam mu' mu
          (divWord C α h [(-e, i, 1)] mu' mu hs').1 y.1))
    rw [RingHom.id_apply, bar_val_comp, bar_val_divWord, ← algebraMap_X_zpow, ← map_mul]
    congr 1
    have h1 := (Udot.isLusztigForm_form hα).1 e i lam mu mu' hs₀ hs₀'
      (Udot.bar C α h lam mu x.1) y.1
    rw [← coe_divWord_map_one C α h mu mu' [(e, i)] hs hs₀,
      ← coe_divWord_map_one C α h mu' mu [(-e, i)] hs' hs₀'] at h1
    exact h1
  restrict lam mu w w' hw hw' := by
    have hmap : ∀ w : List I, (w.map fun i => ((-1 : ℤˣ), i)).map
        (fun s : ℤˣ × I => (s.1, s.2, 1)) =
        w.map fun i => ((-1 : ℤˣ), i, 1) := fun w => by simp
    have key : ∀ (w : List I) (hw : lam + Udot.wtDiv α (w.map fun i => ((-1 : ℤˣ), i, 1)) = mu),
        ∃ hw₀ : lam + UdotOver.wt α (w.map fun i => ((-1 : ℤˣ), i)) = mu,
          (divWord C α h (w.map fun i => ((-1 : ℤˣ), i, 1)) lam mu hw).1 =
            Udot.wordClass C α h lam mu (w.map fun i => ((-1 : ℤˣ), i)) hw₀ := by
      intro w hw
      have hw₁ : lam + Udot.wtDiv α ((w.map fun i => ((-1 : ℤˣ), i)).map
          fun s : ℤˣ × I => (s.1, s.2, 1)) = mu := by rw [hmap]; exact hw
      have hw₀ : lam + UdotOver.wt α (w.map fun i => ((-1 : ℤˣ), i)) = mu := by
        rwa [wtDiv_map_one] at hw₁
      refine ⟨hw₀, ?_⟩
      rw [← divWord_congr C α h lam mu (hmap w) hw₁ hw]
      exact coe_divWord_map_one C α h lam mu _ hw₁ hw₀
    obtain ⟨hv, hv'⟩ := key w hw
    obtain ⟨hu, hu'⟩ := key w' hw'
    change algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (Udot.form C α h lam mu
      (Udot.bar C α h lam mu (divWord C α h (w.map fun i => ((-1 : ℤˣ), i, 1)) lam mu hw).1)
      (divWord C α h (w'.map fun i => ((-1 : ℤˣ), i, 1)) lam mu hw').1) = _
    rw [bar_val_divWord, hv', hu']
    exact congrArg _ ((Udot.isLusztigForm_form hα).F_words hα lam mu w w' hv hu)

namespace IsHomPairing

/-- The conditions pass to the composite with an extension of the coefficients. -/
theorem map {G : ∀ lam mu : X, Hom C α h lam mu →+ Hom C α h lam mu →+ LaurentSeries ℚ}
    (hG : IsHomPairing C α h (RingHom.id (LaurentSeries ℚ)) G) :
    IsHomPairing C α h ι fun lam mu =>
      (AddMonoidHom.compHom (ι : LaurentSeries ℚ →+ K)).comp (G lam mu) where
  T_left lam mu n x y := (congrArg ι (hG.T_left lam mu n x y)).trans (map_mul ι _ _)
  T_right lam mu n x y := (congrArg ι (hG.T_right lam mu n x y)).trans (map_mul ι _ _)
  adjoint e i lam mu mu' hs hs' x y :=
    (congrArg ι (hG.adjoint e i lam mu mu' hs hs' x y)).trans (map_mul ι _ _)
  restrict lam mu w w' hw hw' := congrArg ι (hG.restrict lam mu w w' hw hw')

variable {C α h ι}
variable {G : ∀ lam mu : X, Hom C α h lam mu →+ Hom C α h lam mu →+ K}

/-- A pairing with the properties of `IsHomPairing` is Lusztig's form, twisted by the bar
involution in the first place. -/
theorem eq_form (hG : IsHomPairing C α h ι G) (hα : ∀ i j, h i (α j) = C.cartan i j) (lam mu : X)
    (x y : Hom C α h lam mu) :
    G lam mu x y = ι (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
      (Udot.form C α h lam mu (Udot.bar C α h lam mu x.1) y.1)) :=
  hG.eq (IsHomPairing.map C α h ι (isHomPairing_formPairing C α h hα)) lam mu x y

/-- On an element fixed by the bar involution the pairing is Lusztig's form. -/
theorem eq_form_of_bar_eq (hG : IsHomPairing C α h ι G) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (lam mu : X) {x : Hom C α h lam mu} (hx : Udot.bar C α h lam mu x.1 = x.1)
    (y : Hom C α h lam mu) :
    G lam mu x y = ι (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
      (Udot.form C α h lam mu x.1 y.1)) := by
  rw [hG.eq_form hα, hx]

end IsHomPairing

end AUdot

end QuantumGroup
