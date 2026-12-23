import Canon.GarsideBaxter.BirationalAgreement
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Birational self-maps of a torus and automorphisms of its function field

A birational self-map over `ℚ` of a torus with finitely many coordinates is the same as an
automorphism over `ℚ` of the field of rational functions: the automorphism takes the coordinates
to the rational functions that give the map.

## Main results

* `GarsideBaxter.isBirationalSelfMap_iff_existsUnique`: a map given on points is a birational
  self-map exactly when it is given by an automorphism of the function field, which is unique.
* `GarsideBaxter.existsUnique_givesMap_of_isBirationallyEqual`: a correspondence on a moduli problem
  that is birational in a chart is one such automorphism.
-/

open MvPolynomial

namespace GarsideBaxter

variable {I : Type*}

/-- The torus has a point over a field of characteristic zero whose coordinates satisfy no
polynomial equation over `ℚ`. -/
theorem exists_generic_point (I : Type*) [Finite I] :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (x : I → K), (∀ i, x i ≠ 0) ∧
      Function.Injective (aeval (R := ℚ) x) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  have hinj := IsFractionRing.injective (MvPolynomial (Fin n) ℚ)
    (FractionRing (MvPolynomial (Fin n) ℚ))
  have : CharZero (FractionRing (MvPolynomial (Fin n) ℚ)) :=
    charZero_of_injective_ringHom
      (f := (algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))).comp C)
      (hinj.comp (C_injective _ ℚ))
  refine ⟨_, inferInstance, this, fun i => algebraMap (MvPolynomial (Fin n) ℚ) _ (X (e i)),
    fun i h => X_ne_zero (e i) (hinj (h.trans (map_zero _).symm)), ?_⟩
  have key : ((aeval fun i => algebraMap (MvPolynomial (Fin n) ℚ)
        (FractionRing (MvPolynomial (Fin n) ℚ)) (X (e i))).toRingHom :
        MvPolynomial I ℚ →+* FractionRing (MvPolynomial (Fin n) ℚ)) =
      (algebraMap (MvPolynomial (Fin n) ℚ) _).comp (rename e).toRingHom :=
    MvPolynomial.ringHom_ext' (RingHom.ext_rat _ _) fun i => by simp
  exact fun p p' hp => hinj.comp (rename_injective e e.injective)
    ((RingHom.congr_fun key p).symm.trans (hp.trans (RingHom.congr_fun key p')))

/-- A polynomial in quotients of polynomials is a quotient of polynomials, in the function field
and at all points at which the given denominators are not zero. -/
theorem exists_aeval_quotient {N D : I → MvPolynomial I ℚ} (hD : ∀ i, D i ≠ 0)
    (p : MvPolynomial I ℚ) :
    ∃ A B : MvPolynomial I ℚ, B ≠ 0 ∧
      aeval (fun i => algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ)) (N i) /
        algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ)) (D i)) p =
          algebraMap _ (FractionRing (MvPolynomial I ℚ)) A / algebraMap _ _ B ∧
      ∀ (K : Type) [Field K] [CharZero K] (x y : I → K),
        (∀ i, aeval x (D i) ≠ 0 ∧ y i = aeval x (N i) / aeval x (D i)) →
          aeval x B ≠ 0 ∧ aeval y p = aeval x A / aeval x B := by
  have hinj := IsFractionRing.injective (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ))
  have hne : ∀ {b : MvPolynomial I ℚ}, b ≠ 0 →
      algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ)) b ≠ 0 := fun hb =>
    (map_ne_zero_iff _ hinj).mpr hb
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C a, 1, one_ne_zero, ?_, fun K _ _ x y _ => by simp⟩
    rw [map_one, div_one, aeval_C]
    exact RingHom.congr_fun (RingHom.ext_rat _ ((algebraMap (MvPolynomial I ℚ) _).comp C)) a
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨A, B, hB, hF, h⟩ := h₁
    obtain ⟨A', B', hB', hF', h'⟩ := h₂
    refine ⟨A * B' + B * A', B * B', mul_ne_zero hB hB', ?_, fun K _ _ x y hy => ?_⟩
    · rw [map_add, hF, hF', div_add_div _ _ (hne hB) (hne hB'), map_add, map_mul, map_mul, map_mul]
    · obtain ⟨hB, hA⟩ := h K x y hy
      obtain ⟨hB', hA'⟩ := h' K x y hy
      simp only [map_add, map_mul, hA, hA']
      exact ⟨mul_ne_zero hB hB', div_add_div _ _ hB hB'⟩
  | mul_X p₁ j h₁ =>
    obtain ⟨A, B, hB, hF, h⟩ := h₁
    refine ⟨A * N j, B * D j, mul_ne_zero hB (hD j), ?_, fun K _ _ x y hy => ?_⟩
    · rw [map_mul, hF, aeval_X, div_mul_div_comm, map_mul, map_mul]
    · obtain ⟨hB, hA⟩ := h K x y hy
      simp only [map_mul, aeval_X, hA, (hy j).2]
      exact ⟨mul_ne_zero hB (hy j).1, div_mul_div_comm _ _ _ _⟩

/-- The automorphism `φ` of the field of rational functions of the torus **gives** the map `f` of
its points: on a dense open subset over `ℚ` the coordinates of `f x` are the values at `x` of the
images under `φ` of the coordinate functions. -/
def GivesMap (φ : FractionRing (MvPolynomial I ℚ) ≃+* FractionRing (MvPolynomial I ℚ))
    (f : ∀ (K : Type) [Field K], (I → K) → I → K) : Prop :=
  ∃ (q : MvPolynomial I ℚ) (N D : I → MvPolynomial I ℚ), q ≠ 0 ∧
    (∀ i, φ (algebraMap (MvPolynomial I ℚ) _ (X i)) =
      algebraMap (MvPolynomial I ℚ) _ (N i) / algebraMap (MvPolynomial I ℚ) _ (D i)) ∧
    ∀ (K : Type) [Field K] [CharZero K] (x : I → K), (∀ i, x i ≠ 0) → aeval x q ≠ 0 →
      ∀ i, aeval x (D i) ≠ 0 ∧ f K x i = aeval x (N i) / aeval x (D i)

/-- **Birational self-maps of a torus are automorphisms of its function field.** A map given on the
points of a torus with finitely many coordinates over the fields of characteristic zero is a
birational self-map defined over `ℚ` exactly when an automorphism of the field of rational functions
gives it on a dense open subset; and there is only one such automorphism. -/
theorem isBirationalSelfMap_iff_existsUnique [Finite I]
    {f : ∀ (K : Type) [Field K], (I → K) → I → K} :
    IsBirationalSelfMap f ↔
      ∃! φ : FractionRing (MvPolynomial I ℚ) ≃+* FractionRing (MvPolynomial I ℚ), GivesMap φ f := by
  have hinj := IsFractionRing.injective (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ))
  have hne : ∀ {b : MvPolynomial I ℚ}, b ≠ 0 →
      algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ)) b ≠ 0 := fun hb =>
    (map_ne_zero_iff _ hinj).mpr hb
  obtain ⟨K₀, _, _, x, hx, hgen⟩ := exists_generic_point I
  have hgen₀ : ∀ {b : MvPolynomial I ℚ}, b ≠ 0 → aeval x b ≠ 0 := fun hb =>
    (map_ne_zero_iff _ hgen).mpr hb
  constructor
  · rintro ⟨hdom, q, N, D, N', D', hq, hf⟩
    have hfx := hf K₀ x hx (hgen₀ hq)
    have hD : ∀ i, D i ≠ 0 := fun i h => (hfx i).1.1 (by rw [h, map_zero])
    have hy : ∀ i, aeval x (D i) ≠ 0 ∧ f K₀ x i = aeval x (N i) / aeval x (D i) := fun i =>
      ⟨(hfx i).1.1, (hfx i).1.2.2⟩
    set r : I → FractionRing (MvPolynomial I ℚ) := fun i =>
      algebraMap (MvPolynomial I ℚ) _ (N i) / algebraMap (MvPolynomial I ℚ) _ (D i) with hr
    have hφ : Function.Injective (aeval (R := ℚ) r) := by
      refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
      by_contra hp0
      obtain ⟨A, B, hB, hF, h⟩ := exists_aeval_quotient hD p (N := N)
      obtain ⟨q', hq', h'⟩ := hdom p hp0
      refine h' K₀ x hx (hgen₀ hq') ?_
      rw [hp] at hF
      have hA : A = 0 :=
        hinj (((div_eq_zero_iff.mp hF.symm).resolve_right (hne hB)).trans (map_zero _).symm)
      rw [(h K₀ x _ hy).2, hA, map_zero, zero_div]
    let φ : FractionRing (MvPolynomial I ℚ) →+* FractionRing (MvPolynomial I ℚ) :=
      IsFractionRing.lift (g := (aeval (R := ℚ) r).toRingHom) hφ
    have hφr : ∀ p : MvPolynomial I ℚ, φ (algebraMap _ _ p) = aeval r p := fun p =>
      IsFractionRing.lift_algebraMap (g := (aeval (R := ℚ) r).toRingHom) hφ p
    have hX : ∀ i, φ (algebraMap _ _ (N' i) / algebraMap _ _ (D' i)) =
        algebraMap (MvPolynomial I ℚ) _ (X i) := fun i => by
      obtain ⟨A, B, hB, hF, h⟩ := exists_aeval_quotient hD (N' i) (N := N)
      obtain ⟨A', B', hB', hF', h'⟩ := exists_aeval_quotient hD (D' i) (N := N)
      obtain ⟨hBx, hv⟩ := h K₀ x _ hy
      obtain ⟨hBx', hv'⟩ := h' K₀ x _ hy
      obtain ⟨hd, he⟩ := (hfx i).2
      have hA' : A' ≠ 0 := fun h0 => hd (by rw [hv', h0, map_zero, zero_div])
      have hpol : A * B' = X i * (A' * B) := hgen (by
        rw [div_eq_iff hd, hv, hv', div_eq_iff hBx] at he
        simp only [map_mul, aeval_X, he]
        field_simp)
      rw [map_div₀, hφr, hφr, hF, hF', div_div_div_eq, ← map_mul, ← map_mul, hpol, map_mul,
        mul_comm B, mul_div_assoc, div_self (hne (mul_ne_zero hA' hB)), mul_one]
    have hsurj : Function.Surjective φ := fun z => by
      have ha : ∀ a : MvPolynomial I ℚ, φ (aeval (fun i => algebraMap (MvPolynomial I ℚ) _ (N' i) /
          algebraMap (MvPolynomial I ℚ) _ (D' i)) a) = algebraMap _ _ a := fun a =>
        RingHom.congr_fun (MvPolynomial.ringHom_ext' (f := φ.comp (aeval _).toRingHom)
          (RingHom.ext_rat _ _) fun i => by simpa using hX i) a
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial I ℚ) z
      exact ⟨_, (map_div₀ φ _ _).trans (congrArg₂ _ (ha a) (ha b))⟩
    refine ⟨RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩,
      ⟨q, N, D, hq, fun i => ?_, fun K _ _ x hx hxq i =>
        ⟨(hf K x hx hxq i).1.1, (hf K x hx hxq i).1.2.2⟩⟩, ?_⟩
    · exact (hφr _).trans (aeval_X _ i)
    · rintro ψ ⟨q₂, N₂, D₂, hq₂, hψ, hf₂⟩
      have hψφ : ∀ i, ψ (algebraMap _ _ (X i)) = φ (algebraMap (MvPolynomial I ℚ) _ (X i)) :=
        fun i => by
          obtain ⟨hd, he⟩ := hf₂ K₀ x hx (hgen₀ hq₂) i
          have hD₂ : D₂ i ≠ 0 := fun h => hd (by rw [h, map_zero])
          have hpol : N₂ i * D i = N i * D₂ i := hgen (by
            rw [map_mul, map_mul]
            exact (div_eq_div_iff hd (hy i).1).mp (he.symm.trans (hy i).2))
          rw [hψ, hφr, aeval_X, hr, div_eq_div_iff (hne hD₂) (hne (hD i)), ← map_mul, hpol, map_mul]
      exact RingEquiv.ext fun z => RingHom.congr_fun (f := ψ.toRingHom) (g := φ)
        (IsFractionRing.ringHom_ext (A := MvPolynomial I ℚ) fun p => RingHom.congr_fun
          (MvPolynomial.ringHom_ext' (f := ψ.toRingHom.comp (algebraMap (MvPolynomial I ℚ) _))
            (g := φ.comp (algebraMap (MvPolynomial I ℚ) _)) (RingHom.ext_rat _ _) hψφ) p) z
  · rintro ⟨φ, ⟨q, N, D, hq, hφ, hf⟩, -⟩
    have hfx := hf K₀ x hx (hgen₀ hq)
    have hD : ∀ i, D i ≠ 0 := fun i h => (hfx i).1 (by rw [h, map_zero])
    have hφr : ∀ p : MvPolynomial I ℚ, φ (algebraMap _ _ p) = aeval (fun i =>
        algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ)) (N i) /
          algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ)) (D i)) p := fun p =>
      RingHom.congr_fun (MvPolynomial.ringHom_ext'
        (f := φ.toRingHom.comp (algebraMap (MvPolynomial I ℚ) _)) (g := (aeval _).toRingHom)
        (RingHom.ext_rat _ _) fun i => by simpa using hφ i) p
    have hA₀ : ∀ {p A B : MvPolynomial I ℚ}, p ≠ 0 →
        φ (algebraMap _ _ p) = algebraMap _ _ A / algebraMap _ _ B → A ≠ 0 := fun hp h h0 => by
      rw [h0, map_zero, zero_div] at h
      exact hne hp (φ.injective (h.trans (map_zero _).symm))
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨A, B, hB, hF, h⟩ := exists_aeval_quotient hD p (N := N)
      refine ⟨q * A, mul_ne_zero hq (hA₀ hp ((hφr p).trans hF)), fun K _ _ x hx hxq => ?_⟩
      rw [map_mul, mul_ne_zero_iff] at hxq
      obtain ⟨hBx, hv⟩ := h K x _ (hf K x hx hxq.1)
      rw [hv]
      exact div_ne_zero hxq.2 hBx
    · have := Fintype.ofFinite I
      have hinv : ∀ i, ∃ N' D' A' : MvPolynomial I ℚ, A' ≠ 0 ∧
          ∀ (K : Type) [Field K] [CharZero K] (x : I → K), (∀ i, x i ≠ 0) → aeval x q ≠ 0 →
            aeval x A' ≠ 0 → aeval (f K x) D' ≠ 0 ∧ aeval (f K x) N' / aeval (f K x) D' = x i := by
        intro i
        obtain ⟨N', D', hD', h₀⟩ := IsFractionRing.div_surjective (MvPolynomial I ℚ)
          (φ.symm (algebraMap (MvPolynomial I ℚ) _ (X i)))
        have hD'₀ : D' ≠ 0 := nonZeroDivisors.ne_zero hD'
        obtain ⟨A, B, hB, hF, h⟩ := exists_aeval_quotient hD N' (N := N)
        obtain ⟨A', B', hB', hF', h'⟩ := exists_aeval_quotient hD D' (N := N)
        have hA' := hA₀ hD'₀ ((hφr D').trans hF')
        have hpol : A * B' = X i * (A' * B) := hinj (by
          have h₁ := congrArg φ h₀
          rw [map_div₀, φ.apply_symm_apply, hφr, hφr, hF, hF', div_div_div_eq,
            div_eq_iff (mul_ne_zero (hne hB) (hne hA')), ← map_mul, ← map_mul, ← map_mul] at h₁
          rw [h₁, mul_comm A'])
        refine ⟨N', D', A', hA', fun K _ _ x hx hxq hxA => ?_⟩
        obtain ⟨hBx, hv⟩ := h K x _ (hf K x hx hxq)
        obtain ⟨hBx', hv'⟩ := h' K x _ (hf K x hx hxq)
        rw [hv, hv', div_div_div_eq, ← map_mul, ← map_mul, hpol, mul_comm B, map_mul, aeval_X,
          mul_div_assoc, div_self (by rw [map_mul]; exact mul_ne_zero hxA hBx), mul_one]
        exact ⟨div_ne_zero hxA hBx', rfl⟩
      choose N' D' A' hA' h' using hinv
      have hN : ∀ i, N i ≠ 0 := fun i => hA₀ (X_ne_zero i) (hφ i)
      refine ⟨q * ∏ i, N i * A' i, N, D, N', D', mul_ne_zero hq (Finset.prod_ne_zero_iff.mpr
        fun i _ => mul_ne_zero (hN i) (hA' i)), fun K _ _ x hx hxq i => ?_⟩
      rw [map_mul, mul_ne_zero_iff, map_prod, Finset.prod_ne_zero_iff] at hxq
      have hi := hxq.2 i (Finset.mem_univ i)
      rw [map_mul, mul_ne_zero_iff] at hi
      obtain ⟨hd, he⟩ := hf K x hx hxq.1 i
      exact ⟨⟨hd, by rw [he]; exact div_ne_zero hi.1 hd, he⟩, h' i K x hx hxq.1 hi.2⟩

/-- Two maps of coordinates that are equal, as birational maps, to the same correspondence on a
moduli problem agree on a dense open subset of the torus. -/
theorem IsBirationallyEqual.exists_forall_eq {Obj : ∀ (K : Type) [Field K], Type*}
    {iso : ∀ (K : Type) [Field K], Obj K → Obj K → Prop}
    {coord : ∀ (K : Type) [Field K], Obj K → (I → K) → Prop}
    {R : ∀ (K : Type) [Field K], Obj K → Obj K → Prop}
    {f g : ∀ (K : Type) [Field K], (I → K) → I → K}
    (hf : IsBirationallyEqual iso coord R f) (hg : IsBirationallyEqual iso coord R g) :
    ∃ q : MvPolynomial I ℚ, q ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (x : I → K),
      (∀ i, x i ≠ 0) → aeval x q ≠ 0 → f K x = g K x := by
  obtain ⟨⟨hdom, q₀, _, _, _, _, hq₀, hf₀⟩, q, hq, hf⟩ := hf
  obtain ⟨-, q', hq', hg⟩ := hg
  obtain ⟨q₁, hq₁, hdom⟩ := hdom q hq
  refine ⟨q₀ * q₁ * (q * q'), mul_ne_zero (mul_ne_zero hq₀ hq₁) (mul_ne_zero hq hq'),
    fun K _ _ x hx h => ?_⟩
  simp only [map_mul, mul_ne_zero_iff] at h
  obtain ⟨⟨a, ha⟩, -, hR⟩ := hf K x hx h.2.1
  obtain ⟨b, hb⟩ := (hR a ha).1
  have hbf := (hR a ha).2.1 b hb
  have hbg := ((hg K x hx h.2.2).2.2 a ha).2.1 b hb
  have hiso := (hf K _ (fun i => (hf₀ K x hx h.1.1 i).1.2.1) (hdom K x hx h.1.2)).2.1 b b
  exact ((hiso _ hbf hbg).mp ((hiso _ hbf hbf).mpr rfl)).symm

/-- **A correspondence that is birational in a chart is one automorphism of the function field.**
If a correspondence on a moduli problem is equal, as a birational map, to some map of coordinates of
a torus of finite dimension, exactly one automorphism of the field of rational functions gives all
the maps to which it is equal. -/
theorem existsUnique_givesMap_of_isBirationallyEqual [Finite I]
    {Obj : ∀ (K : Type) [Field K], Type*}
    {iso : ∀ (K : Type) [Field K], Obj K → Obj K → Prop}
    {coord : ∀ (K : Type) [Field K], Obj K → (I → K) → Prop}
    {R : ∀ (K : Type) [Field K], Obj K → Obj K → Prop}
    (h : ∃ f : ∀ (K : Type) [Field K], (I → K) → I → K, IsBirationallyEqual iso coord R f) :
    ∃! φ : FractionRing (MvPolynomial I ℚ) ≃+* FractionRing (MvPolynomial I ℚ),
      ∀ f : ∀ (K : Type) [Field K], (I → K) → I → K, IsBirationallyEqual iso coord R f →
        GivesMap φ f := by
  obtain ⟨f₀, h₀⟩ := h
  obtain ⟨φ, ⟨q, N, D, hq, hφ, hf₀⟩, huniq⟩ := isBirationalSelfMap_iff_existsUnique.mp h₀.1
  refine ⟨φ, fun f hf => ?_, fun ψ hψ => huniq ψ (hψ f₀ h₀)⟩
  obtain ⟨q', hq', h'⟩ := hf.exists_forall_eq h₀
  refine ⟨q * q', N, D, mul_ne_zero hq hq', hφ, fun K _ _ x hx hxq i => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hxq
  rw [h' K x hx hxq.2]
  exact hf₀ K x hx hxq.1 i

end GarsideBaxter
