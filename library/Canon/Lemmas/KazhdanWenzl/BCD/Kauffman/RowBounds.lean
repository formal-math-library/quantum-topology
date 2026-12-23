/-
Models with two bounds for the fusion rules of one row.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.BoundModel
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.QuotientCategory
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.RowCases

/-!
# The fusion rules of the symplectic categories of rank one

For `r = -q ^ 3` the other bound is determined by the order `l` of `q ^ 2`: it is symplectic for
`l` even and orthogonal for `l` odd. A category with the ring of such a quotient is a quotient for
an `a` with `(a ^ 2) ^ 2` of the order of `(q ^ 2) ^ 2`, and its twist along the parity changes the
sign of `(a ^ 2) ^ 3`, so one of the two has the same `l`.

* `TubaWenzl.IsRowChain.hasBoundModel`: a category with the fusion rule of one row has a model
  with each admissible second bound.
* `TubaWenzl.hasBoundModel_symplecticOne`: so does a category with the ring of such a quotient.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat KazhdanWenzl groupCohomology
open Module (finrank)

namespace TubaWenzl

universe v u

/-- Two roots of unity whose squares have order `K` and which have the same `K`th power have the
same order. -/
theorem isPrimitiveRoot_of_pow_eq {x y : ℂ} {K l : ℕ} (hx2 : IsPrimitiveRoot (x ^ 2) K)
    (hy2 : IsPrimitiveRoot (y ^ 2) K) (h : x ^ K = y ^ K) (hx : IsPrimitiveRoot x l) :
    IsPrimitiveRoot y l := by
  have key : ∀ {x y : ℂ}, IsPrimitiveRoot (x ^ 2) K → x ^ K = y ^ K → ∀ m, x ^ m = 1 → y ^ m = 1 :=
    fun {x y} hx2 h m hm => by
      obtain ⟨j, rfl⟩ := hx2.dvd_of_pow_eq_one m (by rw [← pow_mul, mul_comm, pow_mul, hm, one_pow])
      rwa [pow_mul, ← h, ← pow_mul]
  exact ⟨key hx2 h l hx.pow_eq_one, fun m hm => hx.dvd_of_pow_eq_one m (key hy2 h.symm m hm)⟩

/-- A root of unity whose square has even order `K` has `K`th power `-1`. -/
theorem pow_eq_neg_one_of_even {x : ℂ} {K : ℕ} (hx : IsPrimitiveRoot (x ^ 2) K) (hK : 0 < K)
    (he : Even K) : x ^ K = -1 := by
  refine ((sq_eq_one_iff.1 (show (x ^ K) ^ 2 = 1 by
    rw [← pow_mul, mul_comm, pow_mul, hx.pow_eq_one])).resolve_left fun e => ?_)
  obtain ⟨j, rfl⟩ := he
  have := hx.pow_ne_one_of_pos_of_lt (l := j) (by omega) (by omega)
  exact this (by rw [← pow_mul, two_mul, e])

/-- The second bound of `r = -q ^ 3` depends only on the order of `q ^ 2`. -/
theorem bound_symplecticOne {o : Bool} {l N : ℕ} {q a : ℂ} (hq : IsPrimitiveRoot (q ^ 2) l)
    (ha : IsPrimitiveRoot (a ^ 2) l) (hl : 3 < l)
    (h : Bound o l N q (-(-q ^ 3)⁻¹)) : Bound o l N a (-(-a ^ 3)⁻¹) := by
  have hle : l = 3 + exponent o N := order_eq_exponent_add (o := false) (N := 1) hq ⟨hl, rfl⟩ h
  have hsign : ∀ {x : ℂ}, IsPrimitiveRoot (x ^ 2) l →
      -(-x ^ 3)⁻¹ = x ^ l * x ^ exponent o N := fun {x} hx => by
    rw [inv_neg, neg_neg]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [mul_left_comm, ← pow_add, ← hle, ← pow_add, ← two_mul, pow_mul, hx.pow_eq_one]
  have hval : a ^ l = 1 ∨ a ^ l = -1 := sq_eq_one_iff.1 (by
    rw [← pow_mul, mul_comm, pow_mul, ha.pow_eq_one])
  rw [hsign ha]
  rw [hsign hq] at h
  cases o
  · obtain ⟨h1, -⟩ := h
    have he : Even l := ⟨N + 2, by simp only [exponent] at hle; omega⟩
    exact ⟨h1, by rw [pow_eq_neg_one_of_even ha (by omega) he, neg_one_mul]; rfl⟩
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, h2, ?_⟩
    rcases Nat.even_or_odd N with hN | hN
    · exfalso
      have he : Even l := by
        obtain ⟨j, hj⟩ := hN
        exact ⟨j + 1, by simp only [exponent] at hle; omega⟩
      rw [pow_eq_neg_one_of_even hq (by omega) he, neg_one_mul] at h3
      rcases h3 with h3 | ⟨h4, -⟩
      · have hq0 : q ^ (N - 1) ≠ 0 := pow_ne_zero _ fun h0 => by
          have := pow_eq_neg_one_of_even hq (by omega) he
          rw [h0, zero_pow (by omega)] at this
          norm_num at this
        exact hq0 (CharZero.neg_eq_self_iff.1 h3)
      · exact Nat.not_even_iff_odd.2 h4 hN
    · rcases hval with e | e
      · exact Or.inl (by rw [e, one_mul]; rfl)
      · exact Or.inr ⟨hN, by rw [e, neg_one_mul]; rfl⟩

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [IsSemisimple C] [IsTensor ℂ C]

/-- **A category with the fusion rule of one row** has a model with the second bound of every
`q` with `(q ^ 2) ^ 2` of order `M + 2`. -/
theorem IsRowChain.hasBoundModel {S : ℕ → C} {M : ℕ} (h : IsRowChain S M) {q : ℂ} {l N : ℕ}
    {o : Bool} (hl : IsPrimitiveRoot (q ^ 2) l) (hl3 : 3 < l)
    (hq : IsPrimitiveRoot ((q ^ 2) ^ 2) (M + 2)) (hb : Bound o l N q (-(-q ^ 3)⁻¹)) :
    HasBoundModel C false o 1 N := by
  obtain ⟨a, hprim, ha2, hd, hK⟩ := h.exists_isKauffmanQuotient (k := ℂ)
  by_cases hs : (q ^ 2) ^ (M + 2) = (a ^ 2) ^ (M + 2)
  · have hla := isPrimitiveRoot_of_pow_eq hq hprim hs hl
    exact .of_quotient hla ⟨hl3, rfl⟩ (bound_symplecticOne hl hla hl3 hb) hd hK
  -- otherwise the twist has the order of `q ^ 2`
  have hodd : Odd (M + 2) := Nat.not_even_iff_odd.1 fun he => hs (by
    rw [pow_eq_neg_one_of_even hq (by omega) he, pow_eq_neg_one_of_even hprim (by omega) he])
  obtain ⟨γ, hγ1, hγ⟩ := hK.exists_parity
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) two_pos
  let ξ : ℂˣ := Units.mk0 z fun e => by simp [e] at hz
  have hξ : ξ ^ 4 = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Units.val_mk0, hz]
    norm_num)
  have hω := (isAbelianMulCocycle₃_cyclic (n := 2) ξ hξ hξ).1
  let : Abelian (ParityTwist γ ξ hξ).1 := inferInstanceAs (Abelian C)
  have : IsTensor ℂ (ParityTwist γ ξ hξ).1 :=
    Grading.Twist.isTensor γ (cyclicAssoc (n := 2) ξ) hω
  have : IsSemisimple (ParityTwist γ ξ hξ).1 :=
    Grading.Twist.isSemisimple γ (cyclicAssoc (n := 2) ξ) hω
  have h' : IsRowChain (C := (ParityTwist γ ξ hξ).1) S M :=
    ⟨h.two_le, h.unit, h.simple, h.eq_of_iso, h.exists_iso, h.mk_mul, h.mk_mul_last⟩
  obtain ⟨b, hprim', hb2, hd', hK'⟩ := h'.exists_isKauffmanQuotient (k := ℂ)
  obtain ⟨p, -, hk, -, hloop, -⟩ := hK.exists_pairing_span
  obtain ⟨p', -, hk', -, hloop', -⟩ := hK'.exists_pairing_span
  -- the kink of the twist
  have : Simple (𝟙_ C) := TensorCat.simple_unit ℂ
  have hne : ∀ {d : ℂ} (_ : d ≠ 0) {f : 𝟙_ C ⟶ S 1 ⊗ S 1} {g : S 1 ⊗ S 1 ⟶ 𝟙_ C},
      f ≫ g = d • 𝟙 (𝟙_ C) → f ≠ 0 := fun {d} hd0 {f g} e h0 => id_nonzero (𝟙_ C) <| by
    rw [h0, zero_comp] at e
    exact (smul_eq_zero.1 e.symm).resolve_left hd0
  have hη := hne hd hloop
  have h1 : finrank ℂ (𝟙_ C ⟶ S 1 ⊗ S 1) = 1 := by
    obtain ⟨e⟩ := h.unit
    have h2 := h.two_le
    rw [(Linear.homCongr ℂ e.symm (Iso.refl (S 1 ⊗ S 1))).finrank_eq,
      h.finrank_hom_mul (k := ℂ) (S 0) (by omega), if_neg one_ne_zero, if_neg (by omega),
      h.finrank_hom (k := ℂ) (Nat.zero_le _) (Nat.zero_le _), if_pos rfl,
      h.finrank_hom (k := ℂ) (Nat.zero_le _) h2, if_neg (by omega)]
  have key : ∀ f : 𝟙_ C ⟶ S 1 ⊗ S 1, f ≠ 0 → f ≫ ((ξ : ℂ) • (β_ (S 1) (S 1)).hom) =
      (-b ^ 3)⁻¹ • f → (ξ : ℂ) * (-a ^ 3)⁻¹ = (-b ^ 3)⁻¹ := by
    intro f hf e
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' p.coevaluation' hη).1 h1 f
    refine smul_left_injective ℂ hf ?_
    show ((ξ : ℂ) * (-a ^ 3)⁻¹) • (c • p.coevaluation') = (-b ^ 3)⁻¹ • (c • p.coevaluation')
    rw [← e, Linear.smul_comp, Linear.comp_smul, hk, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  have hkink : (ξ : ℂ) * (-a ^ 3)⁻¹ = (-b ^ 3)⁻¹ := by
    refine key p'.coevaluation' (hne hd' hloop') ?_
    have e : (γ.twistBraiding (cyclicBraid ξ) (S 1) (S 1)).hom =
        (ξ : ℂ) • (β_ (S 1) (S 1)).hom := by
      rw [Grading.twistBraiding_hom_of_mem γ _ hγ1 hγ1]
      congr 1
      exact congrArg Units.val (pow_one ξ)
    rw [← e]
    exact hk'
  have hb6 : (a ^ 2) ^ 3 = -(b ^ 2) ^ 3 := by
    have e : ((-b ^ 3) ^ 2)⁻¹ = -((-a ^ 3) ^ 2)⁻¹ := by
      rw [← inv_pow, ← hkink, mul_pow, Units.val_mk0, hz, neg_one_mul, inv_pow]
    rw [← inv_neg] at e
    have e' := inv_injective e
    rw [neg_sq, neg_sq, ← pow_mul, ← pow_mul] at e'
    rw [← pow_mul, ← pow_mul]
    linear_combination e'
  have hs' : (q ^ 2) ^ (M + 2) = (b ^ 2) ^ (M + 2) := by
    have hsq : ∀ {x : ℂ}, IsPrimitiveRoot ((x ^ 2) ^ 2) (M + 2) →
        ((x ^ 2) ^ (M + 2)) ^ 2 = 1 := fun {x} hx => by
      rw [← pow_mul, mul_comm, pow_mul, hx.pow_eq_one]
    have e : ((a ^ 2) ^ (M + 2)) ^ 3 = -((b ^ 2) ^ (M + 2)) ^ 3 := by
      rw [pow_right_comm, hb6, hodd.neg_pow, pow_right_comm]
    rw [pow_succ _ 2, pow_succ _ 2, hsq hprim, hsq hprim', one_mul, one_mul] at e
    rcases sq_eq_one_iff.1 (hsq hq) with e1 | e1 <;>
      rcases sq_eq_one_iff.1 (hsq hprim) with e2 | e2 <;>
      first
        | exact absurd (e1.trans e2.symm) hs
        | linear_combination e1 - e + e2
  have hlb := isPrimitiveRoot_of_pow_eq hq hprim' hs' hl
  exact .of_twist γ hγ ξ hξ hz hlb ⟨hl3, rfl⟩ (bound_symplecticOne hl hlb hl3 hb) hd' hK'

/-- **A category with the ring of a quotient of `Sp(2)` type has a model with its two bounds.** -/
theorem hasBoundModel_symplecticOne {D₀ : Type u} [Category.{v} D₀] [Abelian D₀] [Linear ℂ D₀]
    [MonoidalCategory D₀] [MonoidalPreadditive D₀] [MonoidalLinear ℂ D₀] [BraidedCategory D₀]
    [IsSemisimple D₀] [IsTensor ℂ D₀] {V₀ : D₀} {q r : ℂ} {l N : ℕ} {o : Bool}
    (hl : IsPrimitiveRoot (q ^ 2) l) (hb : Bound false l 1 q r) (hb2 : Bound o l N q (-r⁻¹))
    (hd0 : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0)
    (hK : IsKauffmanQuotient ℂ V₀ (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)))
    (hfin : (GrothendieckRing.simpleClasses D₀).Finite)
    (i : GrothendieckRing D₀ ≃+* GrothendieckRing C)
    (hi : i '' GrothendieckRing.simpleClasses D₀ = GrothendieckRing.simpleClasses C) :
    HasBoundModel C false o 1 N := by
  obtain ⟨hl3, hr3⟩ := hb
  obtain rfl : r = -q ^ 3 := hr3
  have := IsLocallyFinite.hasKernels ℂ D₀
  have hq : q ≠ 0 := fun h0 => by
    have h := hl.pow_eq_one
    rw [h0, zero_pow two_ne_zero, zero_pow (by omega)] at h
    exact zero_ne_one h
  obtain ⟨p, hsk, hk1, hk2, hloop, hspan⟩ := hK.exists_pairing_span
  set d := 1 + (-q ^ 3 - (-q ^ 3)⁻¹) / (q - q⁻¹) with hddef
  have hdval : d = -(q ^ 2 + q⁻¹ ^ 2) := by
    have hsq : q ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (hl.ne_one (by omega))
    rw [hddef, inv_neg]
    field_simp
    ring
  let := p
  have h : SelfDual.CrossingData (k := ℂ) V₀ q (-q⁻¹) (-q ^ 3)⁻¹ d :=
    IsKauffmanQuotient.crossingData p hq (neg_ne_zero.2 (pow_ne_zero 3 hq)) hK.loop_relation hsk
      hk1 hk2 hloop
  have hγ : ((1 : ℂˣ) : ℂ) ^ 2 = -(q * -q⁻¹) := by
    rw [mul_neg, neg_neg, mul_inv_cancel₀ hq, Units.val_one, one_pow]
  have hT : (h.tower hd0 hγ).IsPowerTower p 1 := by
    simpa using h.isPowerTower_tower hd0 hγ
  have hgen := hT.genHom_surjective_of_span one_ne_zero fun n => hspan n n
  have hPq : ((h.param hd0 hγ).q : ℂ) = q := by simp [SelfDual.CrossingData.param]
  have hPr : ((h.param hd0 hγ).r : ℂ) = -q ^ 3 := by
    simp [SelfDual.CrossingData.param, SelfDual.CrossingData.coe_rParam, inv_neg]
  have hPd : (h.param hd0 hγ).d = d := by simp [SelfDual.CrossingData.param]
  have hbr := hT.braiding_eq_bracket ((h.trace_tower_nondegenerate hd0 hγ).2 2) (hgen 2)
    (by rw [hPr, hPq]) (by rw [hPd, hPq, hdval])
  have htop := hT.isScalarTop hgen hbr
  have hpar : ∀ n m, ¬ n ≡ m [MOD 2] → ∀ f : BraidRep.tensorPow V₀ n ⟶ BraidRep.tensorPow V₀ m,
      f = 0 :=
    fun n m hnm f => by
      have hz0 : Submodule.span ℂ {f | IsTangleValue p n m f} = ⊥ :=
        Submodule.span_eq_bot.2 fun f hf => absurd (IsTangleValue.modEq hf) hnm
      exact (Submodule.mem_bot ℂ).1 (hz0 ▸ (hspan n m).symm ▸ Submodule.mem_top)
  have hret : ∀ Z : D₀, Simple Z → ∃ n, ∃ f : Z ⟶ BraidRep.tensorPow V₀ n, f ≠ 0 := fun Z hZ => by
    obtain ⟨m, e, ι, π, hsum⟩ := hK.exists_retract Z
    obtain ⟨j, hj⟩ : ∃ j, ι j ≠ 0 := by
      by_contra hne
      push Not at hne
      refine id_nonzero Z ?_
      rw [← hsum]
      exact Finset.sum_eq_zero fun j _ => by rw [hne j, zero_comp]
    exact ⟨e j, ι j, hj⟩
  rcases htop.exists_isRowChain p hloop hd0 hpar hret hfin with hVV | ⟨S, M, hS, ⟨e₁⟩⟩
  · -- the generator is invertible
    obtain ⟨X, -, hX2, hX, hall⟩ := hK.exists_rankOne_of_iso hVV i hi
    have : Simple (𝟙_ D₀) := TensorCat.simple_unit ℂ
    obtain ⟨-, c, hc4, hc, -, -⟩ := exists_rankOne_scalars (k := ℂ) hVV
    have hη : p.coevaluation' ≠ 0 := fun h0 => id_nonzero (𝟙_ D₀) <| by
      have h' := hloop
      rw [h0, zero_comp] at h'
      exact (smul_eq_zero.1 h'.symm).resolve_left hd0
    have hcq : (-q ^ 3)⁻¹ = c := by
      refine smul_left_injective ℂ hη ?_
      show (-q ^ 3)⁻¹ • p.coevaluation' = c • p.coevaluation'
      rw [← hk1, hc, Linear.comp_smul, Category.comp_id]
    have hc2 : c ^ 2 = -1 := by
      refine (sq_eq_one_iff.1 (show (c ^ 2) ^ 2 = 1 by rw [← pow_mul]; exact hc4)).resolve_left
        fun e => ?_
      have h6 : (q ^ 2) ^ 3 = 1 := by
        rw [← hcq, inv_pow, inv_eq_one, neg_sq] at e
        rw [← pow_mul, ← e, ← pow_mul]
      have := Nat.le_of_dvd (by norm_num) ((hl.pow_eq_one_iff_dvd 3).1 h6)
      omega
    obtain ⟨D, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, V, b, hb, -, hDK, hDiso, hDeq⟩ :=
      exists_rankOne_model hX2 hX hall (s := (-1 : ℂ)) (by norm_num)
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (3 : ℂ) two_pos
    let a := (b + w) / 2
    have ha : a * a = b * a + 1 := by
      simp only [a]
      linear_combination (1 / 4 : ℂ) * hw - (1 / 4 : ℂ) * hb
    have ha0 : a ≠ 0 := fun h0 => by simp [h0] at ha
    have hbinv : b⁻¹ = -b := inv_eq_of_mul_eq_one_right (by linear_combination -hb)
    have haz : a - a⁻¹ = b := by
      field_simp
      linear_combination ha
    have ha3 : a ^ 3 = b := by linear_combination (a + b) * ha + a * hb
    have ha4 : (a ^ 2) ^ 2 = a ^ 2 - 1 := by
      linear_combination (a ^ 2 + b * a - 1) * ha + a ^ 2 * hb
    have hl' : IsPrimitiveRoot (a ^ 2) 6 := by
      refine (IsPrimitiveRoot.iff (by norm_num)).2 ⟨?_, fun m hm0 hm => ?_⟩
      · linear_combination ((a ^ 2) ^ 4 + (a ^ 2) ^ 3 - a ^ 2 - 1) * ha4
      · interval_cases m
        · intro e; rw [pow_one] at e; rw [e] at ha4; norm_num at ha4
        · intro e; rw [ha4] at e
          have e' : a ^ 2 = 2 := by linear_combination e
          rw [e'] at ha4; norm_num at ha4
        · intro e
          have : (1 : ℂ) = -1 := by linear_combination (a ^ 2 + 1) * ha4 - e
          norm_num at this
        · intro e
          have e' : a ^ 2 = -1 := by linear_combination ((a ^ 2) ^ 2 + a ^ 2) * ha4 - e
          rw [e'] at ha4; norm_num at ha4
        · intro e
          have e' : a ^ 2 = 1 := by
            have h6 : (a ^ 2) ^ 6 = 1 := by
              linear_combination ((a ^ 2) ^ 4 + (a ^ 2) ^ 3 - a ^ 2 - 1) * ha4
            linear_combination h6 - a ^ 2 * e
          rw [e'] at ha4; norm_num at ha4
    have hr : -a ^ 3 = b⁻¹ := by rw [hbinv, ha3]
    have hd1 : 1 + (-a ^ 3 - (-a ^ 3)⁻¹) / (a - a⁻¹) = -1 := by
      have hb0 : b ≠ 0 := fun h0 => by simp [h0] at hb
      rw [hr, inv_inv, haz, hbinv]
      field_simp
      ring
    obtain rfl : l = 6 := by
      have h12 : (q ^ 2) ^ 6 = 1 := by
        have e : ((q ^ 2) ^ 3)⁻¹ = -1 := by
          rw [← hc2, ← hcq, inv_pow, neg_sq, ← pow_mul, ← pow_mul]
        rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, inv_eq_iff_eq_inv.1 e]
        norm_num
      have hdvd := hl.dvd_of_pow_eq_one _ h12
      have := Nat.le_of_dvd (by norm_num) hdvd
      interval_cases l <;> first | rfl | norm_num at hdvd
    refine ⟨D, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, V, a, -a ^ 3, 6, hl', ⟨hl3, rfl⟩,
      bound_symplecticOne hl hl' hl3 hb2, by rw [hd1]; norm_num, ?_, hDiso, hDeq⟩
    rw [hd1, hr, haz]
    exact hDK b (by rw [hbinv]; ring)
  · obtain ⟨T, hTc⟩ := hS.exists_transport i hi
    refine hTc.hasBoundModel hl hl3 ?_ hb2
    refine hS.isPrimitiveRoot (p := exactPairingCongr e₁ e₁) (pow_ne_zero 2 hq) ?_
    rw [← inv_pow, ← hdval, ← hloop]
    show ((η_ V₀ V₀ ≫ V₀ ◁ e₁.inv) ≫ e₁.inv ▷ S 1) ≫
      S 1 ◁ e₁.hom ≫ e₁.hom ▷ V₀ ≫ ε_ V₀ V₀ = η_ V₀ V₀ ≫ ε_ V₀ V₀
    simp [← whisker_exchange_assoc]

end TubaWenzl
