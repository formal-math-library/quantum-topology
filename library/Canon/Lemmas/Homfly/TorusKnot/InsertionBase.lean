/-
The parts of a displaced vertex operator applied to `1`.
-/
import Canon.Lemmas.Homfly.TorusKnot.FramingOperator
import Canon.Lemmas.Homfly.TorusKnot.Insertion
import Canon.Lemmas.Homfly.TorusKnot.Weight
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The insertion at the empty product

At a positive index the displaced operator applied to `1` is the framing of the operator with
argument `u`, which is the substitution `ħ ↦ u ħ` of the operator with argument `1`.  Its parts
of degree at most `1` in `u` are thus read off from the lowest powers of the coupling in the
vertex series, which are those of `exp (ħ ∑ p_k y^k)`.

## Main definitions

* `Homfly.TorusKnot.HasLeading d G g`: `g` holds the lowest powers of `G` of weight `d`.

## Main results

* `Homfly.TorusKnot.mapCoeff_framing`: the framing commutes with a map of coefficients.
* `Homfly.TorusKnot.isInsertionBase`: the parts of `shifted f m []`.
-/

noncomputable section

namespace Homfly.TorusKnot

open SymmetricFunction Finset

/-! ### Lowest powers -/

section Leading

variable {R : Type*} [CommRing R] {d e : ℤ}

/-- The lowest power of a product is the product of the lowest powers. -/
theorem HasPowersFrom.coeff_mul_lowest {c c' : LaurentSeries R} (hc : HasPowersFrom d c)
    (hc' : HasPowersFrom e c') : (c * c').coeff (d + e) = c.coeff d * c'.coeff e := by
  rw [HahnSeries.coeff_mul, Finset.sum_eq_single (d, e)]
  · intro x hx hne
    by_contra h
    obtain ⟨k, hk⟩ := hc x.1 (left_ne_zero_of_mul h)
    obtain ⟨k', hk'⟩ := hc' x.2 (right_ne_zero_of_mul h)
    have := (Finset.mem_antidiagonal.1 hx).2.2
    exact hne (Prod.ext (by omega) (by omega))
  · intro hn
    by_contra h
    exact hn (Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h, rfl⟩)

/-- The function `G` has weight `d` and `g` holds its lowest powers. -/
def HasLeading (d : ℤ) (G : MvPolynomial ℕ (LaurentSeries R)) (g : MvPolynomial ℕ R) : Prop :=
  HasWeight d G ∧
    ∀ ν, (MvPolynomial.coeff ν G).coeff (d + Finsupp.degree ν) = MvPolynomial.coeff ν g

/-- Lowest powers add. -/
theorem HasLeading.add {G H : MvPolynomial ℕ (LaurentSeries R)} {g h : MvPolynomial ℕ R}
    (hG : HasLeading d G g) (hH : HasLeading d H h) : HasLeading d (G + H) (g + h) :=
  ⟨hG.1.add hH.1, fun ν => by
    rw [MvPolynomial.coeff_add, HahnSeries.coeff_add, MvPolynomial.coeff_add, hG.2, hH.2]⟩

/-- Lowest powers multiply. -/
theorem HasLeading.mul {G H : MvPolynomial ℕ (LaurentSeries R)} {g h : MvPolynomial ℕ R}
    (hG : HasLeading d G g) (hH : HasLeading e H h) : HasLeading (d + e) (G * H) (g * h) := by
  classical
  refine ⟨hG.1.mul hH.1, fun ν => ?_⟩
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hG.2, ← hH.2, ← HasPowersFrom.coeff_mul_lowest (hG.1 x.1) (hH.1 x.2), ← hx, map_add]
  congr 1
  push_cast
  ring

/-- The lowest power of a constant. -/
theorem HasLeading.C {c : LaurentSeries R} (hc : HasPowersFrom d c) :
    HasLeading d (MvPolynomial.C c) (MvPolynomial.C (c.coeff d)) := by
  classical
  refine ⟨HasWeight.C hc, fun ν => ?_⟩
  rw [MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs with h
  · subst h
    simp
  · simp

/-- The lowest power of a power sum. -/
theorem HasLeading.X (j : ℕ) :
    HasLeading (-1) (MvPolynomial.X j : MvPolynomial ℕ (LaurentSeries R)) (MvPolynomial.X j) := by
  classical
  refine ⟨HasWeight.X j, fun ν => ?_⟩
  rw [MvPolynomial.coeff_X, MvPolynomial.coeff_X]
  split_ifs with h
  · subst h
    simp
  · simp

/-- The lowest powers of `0`. -/
theorem HasLeading.zero : HasLeading d (0 : MvPolynomial ℕ (LaurentSeries R)) 0 :=
  ⟨.zero, fun ν => by simp⟩

/-- Lowest powers add over finite sums. -/
theorem HasLeading.sum {ι : Type*} {s : Finset ι} {G : ι → MvPolynomial ℕ (LaurentSeries R)}
    {g : ι → MvPolynomial ℕ R} (h : ∀ i ∈ s, HasLeading d (G i) (g i)) :
    HasLeading d (∑ i ∈ s, G i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using HasLeading.zero (R := R) (d := d)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [Algebra ℚ R]

/-- The lowest powers of a rational multiple. -/
theorem HasLeading.smul_rat {G : MvPolynomial ℕ (LaurentSeries R)} {g : MvPolynomial ℕ R}
    (q : ℚ) (hG : HasLeading d G g) : HasLeading d (q • G) (q • g) := by
  have h := (HasLeading.C (HasPowersFrom.C (algebraMap ℚ R q))).mul hG
  rw [zero_add, show (HahnSeries.C (algebraMap ℚ R q) : LaurentSeries R).coeff 0 = algebraMap ℚ R q
    from HahnSeries.coeff_single_same _ _] at h
  rw [Algebra.smul_def, MvPolynomial.algebraMap_apply, Algebra.smul_def,
    MvPolynomial.algebraMap_apply,
    show algebraMap ℚ (LaurentSeries R) q = HahnSeries.C (algebraMap ℚ R q) from
      RingHom.congr_fun (Subsingleton.elim _
        ((HahnSeries.C : R →+* LaurentSeries R).comp (algebraMap ℚ R))) q]
  exact h

/-- The coefficient of `ħ` in `ς(a)` is `a`. -/
theorem HasLeading.varsigma (a : R) :
    HasLeading 1 (MvPolynomial.C (varsigma a)) (MvPolynomial.C a) := by
  have h := HasLeading.C (HasPowersFrom.varsigma a)
  rwa [show (Homfly.TorusKnot.varsigma a).coeff 1 = a by simpa using coeff_varsigma_one a] at h

/-- The lowest powers of the vertex series are those of `exp (ħ ∑ p_k y^k)`. -/
theorem hasLeading_vertexCoeff (a : R) (n : ℕ) :
    HasLeading 0 (vertexCoeff a n)
      (completeOfPowerSum (fun k => MvPolynomial.C ((k : R) * a) * MvPolynomial.X (k - 1)) n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [vertexCoeff, completeOfPowerSum, completeOfPowerSum]
      simpa using HasLeading.C (HasPowersFrom.one (R := R))
    | succ n =>
      rw [vertexCoeff, completeOfPowerSum, completeOfPowerSum]
      refine HasLeading.smul_rat _ ?_
      refine HasLeading.sum fun i _ => ?_
      exact ((HasLeading.varsigma _).mul (HasLeading.X _)).mul (ih (n - i) (by omega))

end Leading

/-- A map of coefficients passes to the complete functions of weighted variables. -/
theorem map_completeOfPowerSum_C_mul_X {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B]
    [Algebra ℚ B] (φ : A →+* B) (c : ℕ → A) (n : ℕ) :
    MvPolynomial.map φ (completeOfPowerSum (fun k => MvPolynomial.C (c k) *
        (MvPolynomial.X (k - 1) : MvPolynomial ℕ A)) n) =
      completeOfPowerSum (fun k => MvPolynomial.C (φ (c k)) *
        (MvPolynomial.X (k - 1) : MvPolynomial ℕ B)) n := by
  rw [ringHom_completeOfPowerSum]
  simp

/-- Without variables the complete functions of weighted variables are trivial. -/
theorem constantCoeff_completeOfPowerSum_C_mul_X {A : Type*} [CommRing A] [Algebra ℚ A]
    (c : ℕ → A) (n : ℕ) :
    MvPolynomial.constantCoeff (completeOfPowerSum (fun k => MvPolynomial.C (c k) *
        (MvPolynomial.X (k - 1) : MvPolynomial ℕ A)) n) = if n = 0 then 1 else 0 := by
  rw [ringHom_completeOfPowerSum]
  simp [completeOfPowerSum_zero_fun]

/-! ### The parts of degree one and two of `exp (∑ p_k y^k)` -/

/-- The degree is lowered by one in the cofactor of a variable. -/
theorem homogeneousComponent_succ_X_mul {σ R : Type*} [CommRing R] (i : σ) (r : ℕ)
    (G : MvPolynomial σ R) :
    MvPolynomial.homogeneousComponent (r + 1) (MvPolynomial.X i * G) =
      MvPolynomial.X i * MvPolynomial.homogeneousComponent r G := by
  classical
  refine MvPolynomial.ext _ _ fun ν => ?_
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_mul']
  split_ifs with h1 h2 h2
  · rw [MvPolynomial.coeff_homogeneousComponent, if_pos]
    have hle : Finsupp.single i 1 ≤ ν := Finsupp.single_le_iff.2 (by
      simp only [Finsupp.mem_support_iff] at h2; omega)
    have h := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single, h1] at h
    omega
  · rfl
  · rw [MvPolynomial.coeff_homogeneousComponent, if_neg]
    intro h
    have hle : Finsupp.single i 1 ≤ ν := Finsupp.single_le_iff.2 (by
      simp only [Finsupp.mem_support_iff] at h2; omega)
    have h' := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single, h] at h'
    exact h1 h'.symm
  · rfl

/-- The complete functions with `k p_k` for `p_k`. -/
def expSum (n : ℕ) : MvPolynomial ℕ ℂ :=
  completeOfPowerSum (fun k => MvPolynomial.C ((k : ℂ) * 1) * MvPolynomial.X (k - 1)) n

/-- The constant term of the exponential series. -/
theorem homogeneousComponent_zero_expSum (n : ℕ) :
    MvPolynomial.homogeneousComponent 0 (expSum n) = if n = 0 then 1 else 0 := by
  rw [MvPolynomial.homogeneousComponent_zero, ← MvPolynomial.constantCoeff_eq, expSum,
    constantCoeff_completeOfPowerSum_C_mul_X]
  split_ifs <;> simp

/-- The recursion for the parts of given degree. -/
theorem homogeneousComponent_succ_expSum (r n : ℕ) :
    MvPolynomial.homogeneousComponent (r + 1) (expSum (n + 1)) =
      ((n : ℚ) + 1)⁻¹ • ∑ i : Fin (n + 1), MvPolynomial.C (((i : ℕ) + 1 : ℕ) : ℂ) *
        (MvPolynomial.X (i : ℕ) * MvPolynomial.homogeneousComponent r (expSum (n - i))) := by
  rw [show expSum (n + 1) = ((n : ℚ) + 1)⁻¹ • ∑ i : Fin (n + 1),
      MvPolynomial.C (((i : ℕ) + 1 : ℕ) : ℂ) * (MvPolynomial.X (i : ℕ) * expSum (n - i)) by
    rw [expSum, completeOfPowerSum]
    simp [expSum, mul_assoc]]
  rw [map_rat_smul, map_sum]
  simp only [MvPolynomial.homogeneousComponent_C_mul, homogeneousComponent_succ_X_mul]

/-- The part of degree `1` of the exponential series. -/
theorem homogeneousComponent_one_expSum (n : ℕ) :
    MvPolynomial.homogeneousComponent 1 (expSum (n + 1)) = MvPolynomial.X n := by
  rw [homogeneousComponent_succ_expSum 0, Finset.sum_eq_single (Fin.last n)]
  · rw [Fin.val_last, Nat.sub_self, homogeneousComponent_zero_expSum, if_pos rfl, mul_one,
      ← MvPolynomial.smul_eq_C_mul, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    push_cast
    rw [inv_mul_cancel₀ (by positivity), one_smul]
  · intro i _ hi
    have : (i : ℕ) ≠ n := fun h => hi (Fin.ext h)
    rw [homogeneousComponent_zero_expSum, if_neg (by omega), mul_zero, mul_zero]
  · simp

/-- The part of degree `2` of the exponential series. -/
theorem two_mul_homogeneousComponent_two_expSum (n : ℕ) :
    2 * MvPolynomial.homogeneousComponent 2 (expSum (n + 1)) =
      ∑ i ∈ range n, MvPolynomial.X i * MvPolynomial.X (n - 1 - i) := by
  set X : ℕ → MvPolynomial ℕ ℂ := MvPolynomial.X with hX
  set S : MvPolynomial ℕ ℂ := ∑ i ∈ range n, X i * X (n - 1 - i) with hS
  set T : MvPolynomial ℕ ℂ := ∑ i ∈ range n, MvPolynomial.C ((i + 1 : ℕ) : ℂ) *
    (X i * X (n - 1 - i)) with hT
  have hrec : MvPolynomial.homogeneousComponent 2 (expSum (n + 1)) = ((n : ℚ) + 1)⁻¹ • T := by
    rw [homogeneousComponent_succ_expSum 1]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => MvPolynomial.C (((i + 1 : ℕ) : ℂ)) *
      (X i * MvPolynomial.homogeneousComponent 1 (expSum (n - i)))) (n + 1),
      Finset.sum_range_succ, Nat.sub_self,
      show MvPolynomial.homogeneousComponent 1 (expSum 0) = 0 by
        rw [expSum, completeOfPowerSum, ← MvPolynomial.C_1,
          MvPolynomial.homogeneousComponent_eq_zero _ _ (by simp)],
      mul_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show n - i = n - 1 - i + 1 by omega, homogeneousComponent_one_expSum]
  have hrefl : T = ∑ i ∈ range n, MvPolynomial.C ((n - i : ℕ) : ℂ) * (X i * X (n - 1 - i)) := by
    rw [hT, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show n - 1 - (n - 1 - i) = i by omega, show n - 1 - i + 1 = n - i by omega, mul_comm (X _)]
  have h2 : 2 * T = ((n : ℚ) + 1) • S := by
    rw [two_mul]
    conv_lhs => arg 2; rw [hrefl]
    rw [hT, hS, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [← add_mul, ← map_add, ← Nat.cast_add, show i + 1 + (n - i) = n + 1 by omega,
      ← MvPolynomial.smul_eq_C_mul, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ,
      Nat.cast_succ]
  rw [hrec, mul_smul_comm, h2, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-! ### The substitution `ħ ↦ u ħ` -/

/-- The substitution carries a vertex series at `1` to one at `u`. -/
theorem map_diag_vertexCoeff (n : ℕ) :
    MvPolynomial.map diag (vertexCoeff (1 : ℂ) n) = vertexCoeff uVar n := by
  rw [vertexCoeff, vertexCoeff, map_completeOfPowerSum_C_mul_X]
  refine completeOfPowerSum_congr (fun k _ => ?_) _
  rw [diag_varsigma, mul_one, map_natCast]

/-- The parts after the substitution. -/
theorem coeff_uPart_map_diag (n : ℤ) (ν : ℕ →₀ ℕ) (E : MvPolynomial ℕ (LaurentSeries ℂ)) :
    MvPolynomial.coeff ν (uPart n (MvPolynomial.map diag E)) =
      HahnSeries.single n ((MvPolynomial.coeff ν E).coeff n) := by
  rw [coeff_uPart, MvPolynomial.coeff_map, lcoeff_diag]

/-- The vertex operator with argument `u`, at `1`. -/
theorem uPart_inv_varsigma_mul_vertexCoeff {n : ℤ} (hn : n ≤ 1) (k : ℕ) :
    uPart n (MvPolynomial.C (varsigma uVar)⁻¹ * vertexCoeff uVar (k + 1)) =
      if n < -1 then 0 else MvPolynomial.C (HahnSeries.single n 1) *
        MvPolynomial.map HahnSeries.C
          (MvPolynomial.homogeneousComponent (n + 1).toNat (expSum (k + 1))) := by
  have hE : MvPolynomial.C (varsigma uVar)⁻¹ * vertexCoeff uVar (k + 1) = MvPolynomial.map diag
      (MvPolynomial.C (varsigma (1 : ℂ))⁻¹ * vertexCoeff (1 : ℂ) (k + 1)) := by
    rw [map_mul, MvPolynomial.map_C, map_diag_vertexCoeff, map_inv₀, diag_varsigma, map_one,
      one_mul]
  have hy : ((varsigma (1 : ℂ))⁻¹).coeff (-1) = 1 := by
    have h := (HasPowersFrom.varsigma (1 : ℂ)).coeff_mul_lowest
      (hasPowersFrom_inv_varsigma (1 : ℂ))
    rwa [mul_inv_cancel₀ (varsigma_ne_zero one_ne_zero),
      show (Homfly.TorusKnot.varsigma (1 : ℂ)).coeff 1 = 1 by
        simpa using coeff_varsigma_one (1 : ℂ),
      one_mul, show (1 : ℤ) + -1 = 0 by rfl, HahnSeries.coeff_one, if_pos rfl, eq_comm] at h
  have hlead : HasLeading (-1 + 0) (MvPolynomial.C (varsigma (1 : ℂ))⁻¹ *
      vertexCoeff (1 : ℂ) (k + 1)) (expSum (k + 1)) := by
    have h := (HasLeading.C (hasPowersFrom_inv_varsigma (1 : ℂ))).mul
      (hasLeading_vertexCoeff (1 : ℂ) (k + 1))
    rwa [hy, map_one, one_mul] at h
  have h0 : MvPolynomial.coeff 0 (vertexCoeff (1 : ℂ) (k + 1)) = 0 := by
    rw [← MvPolynomial.constantCoeff_eq, vertexCoeff, constantCoeff_completeOfPowerSum_C_mul_X,
      if_neg (Nat.succ_ne_zero k)]
  rw [hE]
  set E := MvPolynomial.C (varsigma (1 : ℂ))⁻¹ * vertexCoeff (1 : ℂ) (k + 1) with hEdef
  have hcoeff : ∀ ν, (MvPolynomial.coeff ν E).coeff n =
      if n < -1 then 0 else MvPolynomial.coeff ν
        (MvPolynomial.homogeneousComponent (n + 1).toNat (expSum (k + 1))) := fun ν => by
    by_cases hd : Finsupp.degree ν = 0
    · rw [Finsupp.degree_eq_zero_iff] at hd
      subst hd
      rw [MvPolynomial.coeff_homogeneousComponent, hEdef, MvPolynomial.coeff_C_mul, h0, mul_zero,
        HahnSeries.coeff_zero, ← hlead.2 0, MvPolynomial.coeff_C_mul, h0]
      split_ifs <;> simp
    · rcases lt_trichotomy n (-1 + Finsupp.degree ν) with h | h | h
      · have hz : (MvPolynomial.coeff ν E).coeff n = 0 := by
          by_contra hne
          obtain ⟨j, hj⟩ := hlead.1 ν n hne
          omega
        rw [hz, MvPolynomial.coeff_homogeneousComponent]
        split_ifs <;> first | rfl | omega
      · rw [MvPolynomial.coeff_homogeneousComponent, if_neg (by omega), if_pos (by omega),
          ← hlead.2 ν, add_zero, h]
      · have hz : (MvPolynomial.coeff ν E).coeff n = 0 := by
          by_contra hne
          obtain ⟨j, hj⟩ := hlead.1 ν n hne
          omega
        rw [hz, MvPolynomial.coeff_homogeneousComponent]
        split_ifs <;> first | rfl | omega
  refine MvPolynomial.ext _ _ fun ν => ?_
  rw [coeff_uPart_map_diag, hcoeff]
  split_ifs
  · simp
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, HahnSeries.C_apply,
      HahnSeries.single_mul_single, add_zero, one_mul]

/-! ### The framing and a map of coefficients -/

variable {F E : Type*} [Field F] [Algebra ℚ F] [Field E] [Algebra ℚ E]

/-- A map of coefficients carries `q^a` to `q^a`. -/
theorem laurentMap_expPow (φ : F →+* E) (a : F) : laurentMap φ (expPow a) = expPow (φ a) := by
  refine HahnSeries.ext (funext fun n => ?_)
  change φ ((expPow a).coeff n) = _
  rcases lt_or_ge n 0 with hn | hn
  · rw [expPow, expPow, HahnSeries.ofPowerSeries_apply, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range, HahnSeries.embDomain_of_notMem_range, map_zero] <;>
    · rintro ⟨j, hj⟩
      simp at hj
      omega
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    simp only [coeff_expPow, map_mul, map_pow, eq_ratCast, map_ratCast]

/-- The framing commutes with a map of coefficients. -/
theorem mapCoeff_framing (φ : F →+* E) (f : F) (H : MvPolynomial ℕ (LaurentSeries F)) :
    mapCoeff φ (framing f H) = framing (φ f) (mapCoeff φ H) := by
  obtain ⟨H, rfl⟩ := (completeToPowerSum (LaurentSeries F)).surjective H
  rw [← (schurBasis (LaurentSeries F)).linearCombination_repr H,
    Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [map_sum, map_smul, schurBasis_apply, completeToPowerSum_schur]
  refine Finset.sum_congr rfl fun V _ => ?_
  have hs : mapCoeff φ (specializePowerSum
      (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ (LaurentSeries F))) (schur ℚ V)) =
      specializePowerSum
        (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ (LaurentSeries E))) (schur ℚ V) := by
    show ((mapCoeff φ).toRatAlgHom.comp (specializePowerSum _)) (schur ℚ V) = _
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun j => ?_) _
    simp only [AlgHom.comp_apply, specializePowerSum, MvPolynomial.aeval_X,
      RingHom.toRatAlgHom_apply]
    rw [ringHom_completeOfPowerSum]
    simp [mapCoeff]
  have hC : ∀ c, mapCoeff φ (MvPolynomial.C c) = MvPolynomial.C (laurentMap φ c) := fun c =>
    MvPolynomial.map_C _ c
  rw [framing_schur]
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, hC, hs, laurentMap_expPow, map_div₀, map_intCast,
    map_ofNat]
  rw [← MvPolynomial.smul_eq_C_mul _ (laurentMap φ _),
    ← MvPolynomial.smul_eq_C_mul _ (laurentMap φ _),
    map_smul, framing_schur]
  simp only [MvPolynomial.smul_eq_C_mul]

/-- Two invertible constants change sides. -/
theorem C_inv_mul_eq_of_C_mul_eq {K : Type*} [Field K] {A B : K} {U V : MvPolynomial ℕ K}
    (hA : A ≠ 0) (hB : B ≠ 0) (h : MvPolynomial.C A * U = MvPolynomial.C B * V) :
    MvPolynomial.C A⁻¹ * V = MvPolynomial.C B⁻¹ * U := by
  calc MvPolynomial.C A⁻¹ * V = MvPolynomial.C A⁻¹ * MvPolynomial.C B⁻¹ *
        (MvPolynomial.C B * V) := by
        rw [← mul_assoc, mul_assoc (MvPolynomial.C A⁻¹), ← map_mul, inv_mul_cancel₀ hB, map_one,
          mul_one]
    _ = MvPolynomial.C B⁻¹ * U := by
        rw [← h, mul_comm (MvPolynomial.C A⁻¹), ← mul_assoc, mul_assoc (MvPolynomial.C B⁻¹),
          ← map_mul, inv_mul_cancel₀ hA, map_one, mul_one]

/-- The vertex operator at `1`. -/
theorem vertexOp_apply_one {R : Type*} [CommRing R] [Algebra ℚ R] (a : R) (m : ℤ) :
    vertexOp a m 1 = vertexCoeffInt a m := by
  rw [vertexOp_apply, map_one, ← Polynomial.C_1,
    Polynomial.sum_C_index (by simp), Nat.cast_zero, add_zero, mul_one]

/-! ### The parts of the displaced operator -/

variable {f : ℂ}

/-- The parts of the framing are the framings of the parts. -/
theorem uPart_framing (f : ℂ) (n : ℤ) (X : MvPolynomial ℕ (LaurentSeries (LaurentSeries ℂ))) :
    uPart n (framing (uConst f) X) = framing f (uPart n X) :=
  uPart_eq_of_map (φ := (framing (uConst f)).toAddMonoidHom) (ψ := (framing f).toAddMonoidHom)
    (fun x H => by
      simp only [LinearMap.toAddMonoidHom_coe, ← MvPolynomial.smul_eq_C_mul, map_smul]
      rw [mapCoeff_framing])
    (fun c H => by simp only [LinearMap.toAddMonoidHom_coe, ← MvPolynomial.smul_eq_C_mul, map_smul])
    n X

/-- At a positive index the displaced operator at `1` is a framing. -/
theorem shifted_nil_natCast (f : ℂ) (k : ℕ) :
    shifted f ((k + 1 : ℕ) : ℤ) [] = framing (uConst f)
      (MvPolynomial.C (varsigma uVar)⁻¹ * vertexCoeff uVar (k + 1)) := by
  have hu : uVar ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have ha : uArg f ((k + 1 : ℕ) : ℤ) = uVar + uConst f * ((k + 1 : ℕ) : LaurentSeries ℂ) := by
    rw [uArg, map_mul, Int.cast_natCast, map_natCast, add_comm]
  have h := varsigma_mul_framing_vertexOp_one (uConst f) uVar (Nat.succ_pos k)
  rw [← ha, vertexOp_apply_one, vertexOp_apply_one, vertexCoeffInt_natCast,
    vertexCoeffInt_natCast] at h
  rw [shifted, toInts, List.map_nil, framedProduct_nil, opE_apply, vertexOp_apply_one,
    vertexCoeffInt_natCast, ← MvPolynomial.smul_eq_C_mul (vertexCoeff uVar _), map_smul,
    MvPolynomial.smul_eq_C_mul]
  exact C_inv_mul_eq_of_C_mul_eq (varsigma_ne_zero (uArg_ne_zero f _)) (varsigma_ne_zero hu) h

/-- The framing of one power sum. -/
theorem framing_X (hf : f ≠ 0) (k : ℕ+) :
    framing f (MvPolynomial.X ((k : ℕ) - 1)) = gPos f [k] := by
  have h := varsigma_mul_framing_X_mul f k.pos 1
  rw [mul_one, framing_one] at h
  rw [gPos_cons, gPos_nil, opE_apply, ← h, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (varsigma_ne_zero (mul_ne_zero hf (by exact_mod_cast k.pos.ne'))), map_one,
    one_mul]

/-- The framing of two power sums. -/
theorem framing_X_mul_X (hf : f ≠ 0) (i j : ℕ+) :
    framing f (MvPolynomial.X ((i : ℕ) - 1) * MvPolynomial.X ((j : ℕ) - 1)) = gPos f [i, j] := by
  have h := varsigma_mul_framing_X_mul f i.pos (MvPolynomial.X ((j : ℕ) - 1))
  rw [framing_X hf] at h
  rw [gPos_cons, opE_apply, ← h, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (varsigma_ne_zero (mul_ne_zero hf (by exact_mod_cast i.pos.ne'))), map_one,
    one_mul]

/-- The lowest powers of `1 / ς(1)`. -/
theorem coeff_inv_varsigma_one :
    ((varsigma (1 : ℂ))⁻¹).coeff (-1) = 1 ∧ ((varsigma (1 : ℂ))⁻¹).coeff 1 = -1 / 24 := by
  set s := sinhSeries (1 : ℂ) with hs
  have h0 : PowerSeries.constantCoeff s ≠ 0 := by simp [hs, constantCoeff_sinhSeries]
  have hinv : (varsigma (1 : ℂ))⁻¹ =
      HahnSeries.single (-1) 1 * HahnSeries.ofPowerSeries ℤ ℂ s⁻¹ := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [varsigma_eq, map_mul, HahnSeries.ofPowerSeries_X, mul_mul_mul_comm, ← map_mul, ← hs,
      PowerSeries.mul_inv_cancel _ h0, HahnSeries.single_mul_single, map_one]
    simp
  have hc : ∀ j : ℕ, ((varsigma (1 : ℂ))⁻¹).coeff ((j : ℤ) - 1) = PowerSeries.coeff j s⁻¹ :=
    fun j => by
      rw [hinv, sub_eq_add_neg, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add,
        neg_add_cancel_right, HahnSeries.ofPowerSeries_apply_coeff]
  have e0 : PowerSeries.coeff 0 s⁻¹ = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
      constantCoeff_sinhSeries, inv_one]
  have e2 : PowerSeries.coeff 2 s⁻¹ = -1 / 24 := by
    have c0 : PowerSeries.coeff 0 s = 1 := by
      rw [hs, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_sinhSeries]
    have c1 : PowerSeries.coeff 1 s = 0 := coeff_sinhSeries_of_odd (1 : ℂ) odd_one
    have c2 : PowerSeries.coeff 2 s = 1 / 24 := by
      rw [hs, sinhSeries, PowerSeries.coeff_mk]
      norm_num [Nat.factorial]
    have h := congrArg (PowerSeries.coeff 2) (PowerSeries.mul_inv_cancel s h0)
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, PowerSeries.coeff_one,
      if_neg (by omega)] at h
    simp only [Nat.sub_self, Nat.sub_zero, e0, c0, c1, c2] at h
    linear_combination h
  exact ⟨by simpa using (hc 0).trans e0, by simpa using (hc 2).trans e2⟩

/-- An insertion sum without exponents, simplified. -/
theorem insertion_simplify {K : Type*} [CommRing K] (A B : MvPolynomial ℕ K) :
    A + 2 * 0 + MvPolynomial.C 0 * 1 - B * 1 = A - B ∧ (0 : MvPolynomial ℕ K) - B = -B ∧
      A - 0 = A := by
  simp

/-- The insertion sum without exponents. -/
theorem insertionSum_nil (f : ℂ) (m : ℤ) :
    insertionSum f m [] = if m = 0 then MvPolynomial.C (HahnSeries.C (-1 / 12 : ℂ)) else
      ∑ i ∈ Finset.Icc 1 (m - 1), gPos f [posPart i, posPart (m - i)] := by
  simp only [insertionSum, splitSum_nil, gPos_nil, moveTerm, pairWeight]
  refine (insertion_simplify (K := LaurentSeries ℂ) _ _).1.trans ?_
  split_ifs with h
  · rw [h, Finset.Icc_eq_empty_of_lt (show (0 : ℤ) - 1 < 1 by omega), Finset.sum_empty]
    refine (insertion_simplify (K := LaurentSeries ℂ) 0 _).2.1.trans ?_
    rw [← map_neg, ← map_neg, neg_div]
  · exact (insertion_simplify (K := LaurentSeries ℂ) _ 0).2.2

/-- The parts at index `0`. -/
theorem uPart_shifted_zero_nil (f : ℂ) (n : ℤ) :
    uPart n (shifted f 0 []) =
      MvPolynomial.C (HahnSeries.single n (((varsigma (1 : ℂ))⁻¹).coeff n)) := by
  have ha : uArg f 0 = uConst 1 * uVar := by simp [uArg]
  rw [shifted, toInts, List.map_nil, framedProduct_nil, opE_apply, vertexOp_apply_one,
    ha, ← diag_varsigma, ← map_inv₀, vertexCoeffInt, if_pos le_rfl, Int.toNat_zero, vertexCoeff,
    completeOfPowerSum, mul_one, MvPolynomial.C_apply, uPart_monomial, lcoeff_diag]
  rfl

/-- The parts at a negative index. -/
theorem shifted_nil_of_neg (f : ℂ) {m : ℤ} (hm : m < 0) : shifted f m [] = 0 := by
  rw [shifted, toInts, List.map_nil, framedProduct_nil, opE_apply, vertexOp_apply_one,
    vertexCoeffInt_of_neg _ hm, mul_zero]

/-- The parts of degree at most `1` at a positive index. -/
theorem uPart_shifted_natCast_nil (f : ℂ) {n : ℤ} (hn : n ≤ 1) (k : ℕ) :
    uPart n (shifted f ((k + 1 : ℕ) : ℤ) []) = if n < -1 then 0 else
      MvPolynomial.C (HahnSeries.single n 1) * framing f (MvPolynomial.map HahnSeries.C
        (MvPolynomial.homogeneousComponent (n + 1).toNat (expSum (k + 1)))) := by
  rw [shifted_nil_natCast, uPart_framing, uPart_inv_varsigma_mul_vertexCoeff hn]
  split_ifs
  · exact map_zero _
  · rw [← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul]

/-- **The insertion at the empty product.** -/
theorem isInsertionBase (hf : f ≠ 0) : IsInsertionBase f := by
  obtain ⟨hy, hy1⟩ := coeff_inv_varsigma_one
  have hy' : ∀ n : ℤ, (((varsigma (1 : ℂ))⁻¹).coeff n ≠ 0) → ∃ k : ℕ, n = -1 + 2 * k :=
    hasPowersFrom_inv_varsigma (1 : ℂ)
  refine ⟨fun m n hn => ?_, fun m => ?_, fun m => ?_, fun m => ?_⟩
  · rcases lt_trichotomy m 0 with hm | rfl | hm
    · rw [shifted_nil_of_neg f hm, map_zero]
    · rw [uPart_shifted_zero_nil]
      by_contra h
      obtain ⟨j, hj⟩ := hy' n fun h0 => h (by simp [h0])
      omega
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = ((k + 1 : ℕ) : ℤ) := ⟨(m - 1).toNat, by omega⟩
      rw [uPart_shifted_natCast_nil f (by omega), if_pos hn]
  · rcases lt_trichotomy m 0 with hm | rfl | hm
    · rw [shifted_nil_of_neg f hm, map_zero, if_neg hm.ne]
    · rw [uPart_shifted_zero_nil, hy, if_pos rfl]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = ((k + 1 : ℕ) : ℤ) := ⟨(m - 1).toNat, by omega⟩
      rw [uPart_shifted_natCast_nil f (by omega), if_neg (by omega), if_neg (by omega),
        show ((-1 : ℤ) + 1).toNat = 0 from rfl, homogeneousComponent_zero_expSum]
      simp
  · rcases lt_trichotomy m 0 with hm | rfl | hm
    · rw [shifted_nil_of_neg f hm, map_zero, if_neg hm.not_gt]
    · rw [uPart_shifted_zero_nil, if_neg (lt_irrefl 0)]
      by_contra h
      obtain ⟨j, hj⟩ := hy' 0 fun h0 => h (by simp [h0])
      omega
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = ((k + 1 : ℕ) : ℤ) := ⟨(m - 1).toNat, by omega⟩
      rw [uPart_shifted_natCast_nil f (by omega), if_neg (by omega), if_pos hm,
        show ((0 : ℤ) + 1).toNat = 1 from rfl, homogeneousComponent_one_expSum,
        MvPolynomial.map_X, show posPart ((k + 1 : ℕ) : ℤ) = k.succPNat by
          rw [posPart, Int.toNat_natCast]; rfl,
        ← framing_X hf, show HahnSeries.single (0 : ℤ) (1 : ℂ) = 1 from rfl]
      simp
  · rcases lt_trichotomy m 0 with hm | rfl | hm
    · rw [shifted_nil_of_neg f hm]
      rw [map_zero, mul_zero, insertionSum_nil, if_neg hm.ne,
        Finset.Icc_eq_empty_of_lt (show m - 1 < 1 by omega), Finset.sum_empty, mul_zero]
    · rw [uPart_shifted_zero_nil, hy1, insertionSum_nil, if_pos rfl, two_mul, ← map_add,
        ← map_mul, HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero]
      congr 1
      ext e
      rw [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single]
      split_ifs <;> norm_num
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = ((k + 1 : ℕ) : ℤ) := ⟨(m - 1).toNat, by omega⟩
      rw [uPart_shifted_natCast_nil f le_rfl, if_neg (by omega), mul_left_comm,
        show ((1 : ℤ) + 1).toNat = 2 from rfl]
      refine congrArg _ ?_
      rw [two_mul, ← map_add, ← map_add, ← two_mul, two_mul_homogeneousComponent_two_expSum]
      rw [insertionSum_nil, if_neg hm.ne', map_sum, map_sum]
      simp only [map_mul, MvPolynomial.map_X]
      refine Finset.sum_nbij' (fun i => (i : ℤ) + 1) (fun z => (z - 1).toNat)
        (fun i hi => ?_) (fun z hz => ?_) (fun i _ => ?_) (fun z hz => ?_) fun i hi => ?_
      · simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
      · simp only [Finset.mem_range, Finset.mem_Icc] at hz ⊢; omega
      · omega
      · simp only [Finset.mem_Icc] at hz; omega
      rw [Finset.mem_range] at hi
      have e : ∀ j : ℕ, posPart ((j : ℤ) + 1) = j.succPNat := fun j => by
        rw [posPart, show ((j : ℤ) + 1).toNat = j + 1 by omega]
        rfl
      rw [e, show ((k + 1 : ℕ) : ℤ) - ((i : ℤ) + 1) = ((k - 1 - i : ℕ) : ℤ) + 1 by omega, e,
        ← framing_X_mul_X hf]
      simp

end Homfly.TorusKnot

end
