/-
Multiplicities of products of divided powers in gl_m without unbounded weights.
-/
import Canon.Lemmas.FoamCategories.Invariance.KilledWords
import Canon.Lemmas.FoamCategories.Invariance.RungSlide
import Canon.Lemmas.FoamCategories.Invariance.ShiftComposite

/-!
# Multiplicities of products of divided powers

In a triangular family the multiplicity of the shifts of a product of divided powers is determined
by that of its plain word: it is the latter divided by the quantum factorials of the exponents.

## Main results

* `FoamCat.nonempty_toKilled_divPow_comp`: composites of shifted products of divided powers.
* `FoamCat.HasMultiplicity.map`: multiplicities under additive functors that move the levels.
* `FoamCat.exists_multiplicity_glDivPow`: the multiplicity of a product of divided powers.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup
  LaurentPolynomial Idempotents

noncomputable section

namespace FoamCat

section Bottom

/-- The Laurent polynomial has its lowest term at `d`, with coefficient one. -/
def HasBottom (P : LaurentPolynomial ℤ) (d : ℤ) : Prop :=
  ∃ p : Polynomial ℤ, p.coeff 0 = 1 ∧ P = T d * Polynomial.toLaurent p

/-- The coefficients of a polynomial moved by a power of `T`. -/
theorem coeff_T_mul_toLaurent (d : ℤ) (p : Polynomial ℤ) (j : ℕ) :
    (T d * Polynomial.toLaurent p).coeff (d + j) = p.coeff j := by
  rw [T, AddMonoidAlgebra.coeff_single_mul_add, one_mul, coeff_toLaurent]
  exact Finsupp.mapDomain_apply Nat.cast_injective _ _

/-- A polynomial moved by a power of `T` has nothing below it. -/
theorem coeff_T_mul_toLaurent_eq_zero (d : ℤ) (p : Polynomial ℤ) {t : ℤ} (ht : t < d) :
    (T d * Polynomial.toLaurent p).coeff t = 0 := by
  rw [T, show t = d + (t - d) by ring, AddMonoidAlgebra.coeff_single_mul_add, one_mul]
  by_contra h
  have h' := Finsupp.mem_support_iff.2 h
  rw [support_coeff_toLaurent] at h'
  simp at h'
  omega

namespace HasBottom

variable {P Q : LaurentPolynomial ℤ} {a b : ℤ}

/-- The coefficient at the lowest term is one. -/
theorem coeff_self (h : HasBottom P a) : P.coeff a = 1 := by
  obtain ⟨p, hp, rfl⟩ := h
  simpa [hp] using coeff_T_mul_toLaurent a p 0

/-- There is nothing below the lowest term. -/
theorem coeff_eq_zero (h : HasBottom P a) {t : ℤ} (ht : t < a) : P.coeff t = 0 := by
  obtain ⟨p, -, rfl⟩ := h
  exact coeff_T_mul_toLaurent_eq_zero a p ht

/-- Powers of `T`. -/
theorem T' (t : ℤ) : HasBottom (LaurentPolynomial.T t) t := ⟨1, by simp, by simp⟩

/-- Lowest terms multiply. -/
theorem mul (hP : HasBottom P a) (hQ : HasBottom Q b) : HasBottom (P * Q) (a + b) := by
  obtain ⟨p, hp, rfl⟩ := hP
  obtain ⟨q, hq, rfl⟩ := hQ
  refine ⟨p * q, by rw [Polynomial.mul_coeff_zero, hp, hq, one_mul], ?_⟩
  rw [map_mul, T_add]
  ring

/-- Lowest terms of products. -/
theorem prod {ι : Type*} (s : Finset ι) {f : ι → LaurentPolynomial ℤ} {d : ι → ℤ}
    (h : ∀ i ∈ s, HasBottom (f i) (d i)) : HasBottom (∏ i ∈ s, f i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    simpa using T' 0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The lowest term of a quotient. -/
theorem of_mul (hQ : HasBottom Q b) (hPQ : HasBottom (P * Q) a) : HasBottom P (a - b) := by
  obtain ⟨q, hq, rfl⟩ := hQ
  obtain ⟨r, hr, hPQ⟩ := hPQ
  obtain ⟨N, p, hp⟩ := exists_T_pow P
  have key : Polynomial.toLaurent (p * q) = T (a - b + N) * Polynomial.toLaurent r := by
    rw [map_mul, hp, T_add, T_sub]
    calc P * T (N : ℤ) * Polynomial.toLaurent q
        = P * (T b * Polynomial.toLaurent q) * T (-b) * T (N : ℤ) := by
          have : T b * T (-b) = (1 : LaurentPolynomial ℤ) := by rw [← T_add, add_neg_cancel, T_zero]
          linear_combination (-(P * T (N : ℤ) * Polynomial.toLaurent q)) * this
      _ = _ := by rw [hPQ]; ring
  obtain ⟨j, hj⟩ : ∃ j : ℕ, a - b + N = j := by
    refine ⟨(a - b + N).toNat, (Int.toNat_of_nonneg ?_).symm⟩
    by_contra hneg
    have h₁ := congrArg (fun f => f.coeff (a - b + N)) key
    simp only [HasBottom.coeff_self ⟨r, hr, rfl⟩] at h₁
    have h₂ : (Polynomial.toLaurent (p * q)).coeff (a - b + N) = 0 := by
      have := coeff_T_mul_toLaurent_eq_zero 0 (p * q) (t := a - b + N) (by omega)
      simpa using this
    omega
  rw [hj, ← Polynomial.toLaurent_X_pow, ← map_mul, Polynomial.toLaurent_inj] at key
  have hdvd : Polynomial.X ^ j ∣ p := by
    refine (Polynomial.X_pow_dvd_iff).2 fun d hd => ?_
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      have h₁ := congrArg (fun f => Polynomial.coeff f d) key
      simp only [Polynomial.coeff_X_pow_mul', if_neg (not_le.2 hd)] at h₁
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (d, 0)] at h₁
      · simpa [hq] using h₁
      · intro x hx hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [ih x.1 (by
          rcases x with ⟨x₁, x₂⟩
          simp only [ne_eq, Prod.mk.injEq] at hne hx ⊢
          omega) (by omega), zero_mul]
      · intro h
        simp at h
  obtain ⟨p₁, rfl⟩ := hdvd
  rw [mul_assoc] at key
  have key' := mul_left_cancel₀ (pow_ne_zero j Polynomial.X_ne_zero) key
  refine ⟨p₁, ?_, ?_⟩
  · have := congrArg (fun f => Polynomial.coeff f 0) key'
    simpa [Polynomial.mul_coeff_zero, hq, hr] using this
  · rw [map_mul, Polynomial.toLaurent_X_pow] at hp
    calc P = P * T (N : ℤ) * T (-(N : ℤ)) := by
          rw [mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
      _ = T (j : ℤ) * Polynomial.toLaurent p₁ * T (-(N : ℤ)) := by rw [hp]
      _ = T ((j : ℤ) + -(N : ℤ)) * Polynomial.toLaurent p₁ := by rw [T_add]; ring
      _ = _ := by rw [show (j : ℤ) + -(N : ℤ) = a - b by omega]

/-- The lowest term of a quantum integer. -/
theorem qInt {r : ℤ} (hr : 0 < r) :
    HasBottom (QuantumGroup.qInt ((isUnit_T 1).unit ^ 1 : (LaurentPolynomial ℤ)ˣ) r) (1 - r) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, r = (d + 1 : ℕ) := ⟨(r - 1).toNat, by omega⟩
  refine ⟨∑ i ∈ Finset.range (d + 1), Polynomial.X ^ (2 * i), ?_, ?_⟩
  · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0] <;> simp
  · rw [qInt_T_pow_natCast, ← Finset.sum_range_reflect, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Polynomial.toLaurent_X_pow, ← T_add]
    have := Finset.mem_range.1 hi
    congr 1
    push_cast [Nat.cast_sub (show i ≤ d by omega), Nat.add_sub_cancel]
    ring

/-- The lowest term of a quantum factorial. -/
theorem qFactorial (r : ℕ) :
    HasBottom (QuantumGroup.qFactorial ((isUnit_T 1).unit ^ 1 : (LaurentPolynomial ℤ)ˣ) r)
      (-(r.choose 2 : ℤ)) := by
  have e : ∑ j ∈ Finset.range r, (1 - ((j : ℤ) + 1)) = -(r.choose 2 : ℤ) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', Nat.choose_one_right]
      push_cast
      ring
  rw [← e]
  exact prod (Finset.range r) (d := fun j : ℕ => 1 - ((j : ℤ) + 1))
    fun j _ => qInt (r := (j : ℤ) + 1) (by omega)

end HasBottom

end Bottom

variable {k : Type u} [Field k] {n m : ℕ}

/-- The composite of two shifted products of divided powers is that of the concatenated word. -/
theorem nonempty_toKilled_divPow_comp (w v : List (ℤˣ × Fin (m - 1) × ℕ))
    (lam mu nu : Fin m → ℤ) (hw : lam + Udot.wtDiv (glRoot m) w = mu)
    (hv : mu + Udot.wtDiv (glRoot m) v = nu) (hvw : lam + Udot.wtDiv (glRoot m) (v ++ w) = nu)
    (t s : ℤ) :
    Nonempty ((toKilled (k := k) n lam mu).obj (glDivPowObj (k := k) w lam mu hw t) ≫
        (toKilled n mu nu).obj (glDivPowObj (k := k) v mu nu hv s) ≅
      (toKilled (k := k) n lam nu).obj (glDivPowObj (k := k) (v ++ w) lam nu hvw (t + s))) := by
  let _ := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) (glCartan m)
    (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  have e : karoubiHComp (glDivPowObj (k := k) w lam mu hw t) (glDivPowObj (k := k) v mu nu hv s) =
      karComp (glDivPowObj (k := k) w lam mu hw t) (glDivPowObj (k := k) v mu nu hv s) :=
    Karoubi.ext rfl ((Category.comp_id _).trans ((hcomp₂_eq_matCompMap _ _).trans
      (Category.id_comp _).symm))
  obtain ⟨i⟩ := Shifted.nonempty_karComp_idem_iso (B := U k (glRoot m)
      (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m))
    (divHom_append v w lam mu nu hw hv hvw)
    (show divShift (glCartan m) (v ++ w) + (t + s) =
      divShift (glCartan m) w + t + (divShift (glCartan m) v + s) by simp [divShift]; ring)
    (divIdem_append v w lam mu nu hw hv hvw)
    (U.divIdem_comp_self k _ _ _ _ (fun i => glQ_self k i) w lam mu hw)
    (U.divIdem_mem_deg k _ _ _ _ _ _ (fun i => glQ_self k i)
        (glQ_isWeightedHomogeneous k) w lam mu hw)
    (U.divIdem_comp_self k _ _ _ _ (fun i => glQ_self k i) v mu nu hv)
    (U.divIdem_mem_deg k _ _ _ _ _ _ (fun i => glQ_self k i)
        (glQ_isWeightedHomogeneous k) v mu nu hv)
    (U.divIdem_comp_self k _ _ _ _ (fun i => glQ_self k i) (v ++ w) lam nu hvw)
    (U.divIdem_mem_deg k _ _ _ _ _ _ (fun i => glQ_self k i) (glQ_isWeightedHomogeneous k)
        (v ++ w) lam nu hvw)
  exact ⟨(toKilled (k := k) n lam nu).mapIso (eqToIso e ≪≫ i)⟩

/-- The quantum shift of a product of divided powers. -/
theorem nonempty_killedShift_divPow (w : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu : Fin m → ℤ)
    (hw : lam + Udot.wtDiv (glRoot m) w = mu) (t a : ℤ) :
    Nonempty ((killedShiftFunctor (k := k) n lam mu a).obj
        ((toKilled (k := k) n lam mu).obj (glDivPowObj (k := k) w lam mu hw t)) ≅
      (toKilled (k := k) n lam mu).obj (glDivPowObj (k := k) w lam mu hw (a + t))) := by
  let _ := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) (glCartan m)
    (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  exact ⟨eqToIso (congrArg (fun x => (toKilled (k := k) n lam mu).obj
    (Shifted.idemObj (U.word k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
      w lam mu hw) x (U.divIdem k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
      w lam mu hw) (U.divIdem_comp_self k _ _ _ _ (fun i => glQ_self k i) w lam mu hw)
      (U.divIdem_mem_deg k _ _ _ _ _ _ (fun i => glQ_self k i) (glQ_isWeightedHomogeneous k) w lam
        mu hw))) (show divShift (glCartan m) w + t + a = divShift (glCartan m) w + (a + t) by
            ring))⟩

/-- Multiplicities are moved by additive functors that move the levels. -/
theorem HasMultiplicity.map {C D : Type*} [Category C] [Preadditive C] [Category D]
    [Preadditive D] {Y : ℤ → C} {Y' : ℤ → D} {X : C} {P : LaurentPolynomial ℤ}
    (hX : HasMultiplicity Y X P) (F : C ⥤ D) [F.Additive] {a : ℤ}
    (eY : ∀ b, F.obj (Y b) ≅ Y' (a + b)) : HasMultiplicity Y' (F.obj X) (T a * P) := by
  obtain ⟨M, _, _, d, ⟨D'⟩, rfl⟩ := hX
  exact ⟨M, inferInstance, inferInstance, fun j => a + d j,
    ⟨(D'.mapId F).congrObj fun j => eY (d j)⟩, by simp only [Finset.mul_sum, ← T_add]⟩

variable (k n) in
/-- The shifted words without the unbounded weights. -/
abbrev glKilledWords (lam mu : Fin m → ℤ) :
    letI := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
        (glCartan m)
      (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
      (glQ_isWeightedHomogeneous k)
    ((Shifted.mk (U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) lam) :
        Shifted (U k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m))) ⟶
      Shifted.mk (U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) mu)) ⥤
      (killedWeight (k := k) n lam ⟶ killedWeight n mu) :=
  letI := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) (glCartan m)
    (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  idKaroubi
      (Shifted.mk (U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) lam) :
        Shifted (U k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)))
      (Shifted.mk (U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) mu)) ⋙
    toKilled n lam mu

/-- The plain word of `w` has the multiplicity `P` in the family. -/
abbrev PlainMultiplicity {lam mu : Fin m → ℤ}
    (Y : ℤ → (killedWeight (k := k) n lam ⟶ killedWeight n mu))
    (w : List (Letter (Fin (m - 1)))) (P : LaurentPolynomial ℤ) : Prop :=
  letI := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) (glCartan m)
    (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  WordMultiplicityIn (glKilledWords k n lam mu) Y w P

/-- **The multiplicity of a product of divided powers** is that of its plain word divided by the
factorials of the exponents. -/
theorem exists_multiplicity_glDivPow {lam mu : Fin m → ℤ}
    {Y : ℤ → (killedWeight (k := k) n lam ⟶ killedWeight n mu)} (tri : IsTriangular k Y)
    (h0 : ∀ t, 𝟙 (Y t) ≠ 0)
    (eY : ∀ a b, Nonempty ((killedShiftFunctor (k := k) n lam mu a).obj (Y b) ≅ Y (a + b)))
    (w : List (ℤˣ × Fin (m - 1) × ℕ)) (hw : lam + Udot.wtDiv (glRoot m) w = mu)
    {P : LaurentPolynomial ℤ} (hP : PlainMultiplicity Y (plainWord w) P) :
    ∃ P₀, P₀ * (w.map fun l => qFactorial (colourVar (glCartan m) l.2.1) l.2.2).prod = P ∧
      ∀ t, HasMultiplicity Y ((toKilled (k := k) n lam mu).obj (glDivPowObj w lam mu hw t))
        (T t * P₀) := by
  let _ := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) (glCartan m)
    (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  let Z : ℤ → (killedWeight (k := k) n lam ⟶ killedWeight n mu) := fun t =>
    (toKilled (k := k) n lam mu).obj (glDivPowObj (k := k) w lam mu hw t)
  have hx : wordAct (act (glRoot m)) (plainWord w) lam = mu :=
    (wordAct_plainWord (glRoot m) w lam).trans hw
  have hplain := hP hx 0
  obtain ⟨M, _, _, d, ⟨Δ⟩, hd⟩ := wordMultiplicityIn_plainWord (C := glCartan m)
    (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j) (hQ0 := fun i => glQ_self k i)
    (hQ := glQ_isWeightedHomogeneous k) (killedFunctor (k := k) (α := glRoot m)
      (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m) (c := glBubble k m)
      {nu | ¬ IsBounded n nu} lam mu) w hw hx 0
  rw [T_zero, one_mul] at hd hplain
  obtain ⟨j⟩ : Nonempty M := by
    by_contra hM
    have := not_nonempty_iff.1 hM
    rw [Fintype.sum_empty] at hd
    exact prod_qFactorial_ne_zero w hd.symm
  obtain ⟨P₁, hP₁⟩ := HasMultiplicity.exists_of_retract tri hplain (Δ.incl j) (Δ.proj j)
    (Δ.incl_proj_self j (Finset.mem_univ j))
  have hZ : ∀ t, HasMultiplicity Y (Z t) (T t * (T (-d j) * P₁)) := fun t => by
    obtain ⟨e⟩ := nonempty_killedShift_divPow (k := k) (n := n) w lam mu hw (d j) (t - d j)
    rw [← mul_assoc, ← T_add, ← sub_eq_add_neg]
    exact HasMultiplicity.of_iso (eqToIso (congrArg Z (sub_add_cancel t (d j)).symm) ≪≫ e.symm)
      (hP₁.map _ fun b => (eY _ b).some)
  refine ⟨T (-d j) * P₁, ?_, hZ⟩
  have := HasMultiplicity.of_decomposition Δ fun i => hZ (d i)
  rw [← Finset.sum_mul] at this
  rw [← hd, mul_comm]
  exact HasMultiplicity.unique tri h0 this hplain

end FoamCat

end
