import Canon.Cluster.XMutation
import Canon.Lemmas.Cluster.CoefficientTransfer.BoundarySeed
import Canon.Lemmas.Cluster.LocalValue
import Canon.Lemmas.Cluster.QuantumDouble
import Canon.Lemmas.QuantumTorus.FractionField

/-!
# The values of rational functions on a quantum torus at `q = 1`

At `q = 1` the quantum torus algebra of a feed is the algebra of functions on a torus.  The rational
functions on the quantum torus that are defined at a point of this torus form a subring, on which
the value at the point is a ring homomorphism.

## Main results

* `FurtherTheorems.QuantumDouble.exists_hasValue`: the subring and the homomorphism.
* `FurtherTheorems.QuantumDouble.hasValue_mutationImage`: the values of the right-hand sides of the
  quantum mutation formula.
-/

noncomputable section

namespace FurtherTheorems.QuantumDouble

open Cluster Cluster.Feed Skein Skein.QuantumTorus LaurentPolynomial

section Residue

variable {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ} {K : Type*} [Field K]
  [CharZero K]

variable (K) in
/-- The value of a Laurent polynomial at `T = 1`. -/
def atOne : ℚ[T;T⁻¹] →+* K :=
  eval₂ (Rat.castHom K) 1

/-- The Laurent polynomial `T - 1` is not zero. -/
theorem T_sub_one_ne_zero : (T 1 - 1 : ℚ[T;T⁻¹]) ≠ 0 := fun h => by
  have h1 := congrArg (fun r : ℚ[T;T⁻¹] => r.coeff 1) ((sub_eq_zero.1 h).trans T_zero.symm)
  simp only [T_apply] at h1
  norm_num at h1

/-- The value of `T` at `1`. -/
theorem atOne_T (n : ℤ) : atOne K (T n) = 1 := by
  rw [atOne, eval₂_T, one_zpow, Units.val_one]

/-- A nonzero Laurent polynomial is a power of `T - 1` times one that does not vanish at `1`. -/
theorem exists_eq_pow_mul {r : ℚ[T;T⁻¹]} (hr : r ≠ 0) :
    ∃ (n : ℕ) (s : ℚ[T;T⁻¹]), atOne K s ≠ 0 ∧ r = (T 1 - 1) ^ n * s := by
  obtain ⟨m, p, hp⟩ := exists_T_pow r
  have hp0 : p ≠ 0 := fun h => hr (by
    rw [h, map_zero] at hp
    exact (isUnit_T (m : ℤ)).mul_left_eq_zero.1 hp.symm)
  obtain ⟨g, hg, hdvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp0 1
  refine ⟨p.rootMultiplicity 1, Polynomial.toLaurent g * T (-m), ?_, ?_⟩
  · rw [map_mul, atOne_T, mul_one, atOne, eval₂_toLaurent, Units.val_one]
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def] at hdvd
    have h : Polynomial.eval₂ (Rat.castHom K) 1 g = Rat.castHom K (g.eval 1) := by
      rw [← map_one (Rat.castHom K), Polynomial.eval₂_hom]
    rw [h]
    exact (map_ne_zero _).2 hdvd
  · have h : r = Polynomial.toLaurent p * T (-m) := by
      rw [hp, mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
    rw [h, ← mul_assoc]
    congr 1
    conv_lhs => rw [hg]
    simp [Polynomial.toLaurent_X]

/-- The value at `1` is a rational number. -/
theorem atOne_eq_ratCast (r : ℚ[T;T⁻¹]) : atOne K r = (atOne ℚ r : ℚ) := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Rat.cast_add]
  | C_mul_T n a =>
    rw [map_mul, map_mul, atOne_T, atOne_T, mul_one, mul_one, atOne, atOne, eval₂_C, eval₂_C]
    simp

/-- A Laurent polynomial that vanishes at `1` is a multiple of `T - 1`. -/
theorem exists_eq_mul_of_atOne {r : ℚ[T;T⁻¹]} (hr : atOne K r = 0) : ∃ s, r = (T 1 - 1) * s := by
  rcases eq_or_ne r 0 with rfl | h0
  · exact ⟨0, (mul_zero _).symm⟩
  · obtain ⟨n, s, hs, rfl⟩ := exists_eq_pow_mul (K := K) h0
    rcases n with _ | n
    · exact absurd (by simpa using hr) hs
    · exact ⟨(T 1 - 1) ^ n * s, by rw [pow_succ', mul_assoc]⟩

omit [UniqueSums Λ] in
/-- The values of the elements of a quantum torus at `q = 1` and at a point. -/
theorem exists_value (ω : Λ →+ Λ →+ ℤ) (χ : Multiplicative Λ →* K) :
    ∃ v : QuantumTorus ℚ[T;T⁻¹] laurentRoot ω →+* K,
      (∀ r y, v (r • y) = atOne K r * v y) ∧
        ∀ a, v (e laurentRoot ω a) = χ (Multiplicative.ofAdd a) := by
  let : Algebra ℚ[T;T⁻¹] K := (atOne K).toAlgebra
  have h1 : ∀ n : ℤ, atOne K ((laurentRoot ^ n : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) = 1 := fun n => by
    have h : Units.map (atOne K : ℚ[T;T⁻¹] →* K) laurentRoot = 1 := Units.ext (atOne_T 1)
    have h' := congrArg Units.val (map_zpow (Units.map (atOne K : ℚ[T;T⁻¹] →* K)) laurentRoot n)
    rw [h, one_zpow] at h'
    exact h'
  let φ : QuantumTorus ℚ[T;T⁻¹] laurentRoot ω →ₐ[ℚ[T;T⁻¹]] K :=
    QuantumTorus.lift (fun a => χ (Multiplicative.ofAdd a))
      (fun a b => by
        rw [← map_mul, ← ofAdd_add]
        exact (((congrArg (· * _) (h1 (ω a b))).trans (one_mul _))).symm) (map_one χ)
  exact ⟨φ, fun r y => map_smul φ r y, fun a => QuantumTorus.lift_e ..⟩

variable {v : QuantumTorus ℚ[T;T⁻¹] laurentRoot ω →+* K}
  (hv : ∀ r y, v (r • y) = atOne K r * v y)
  (hind : LinearIndependent ℚ fun a : Λ => v (e laurentRoot ω a))
include hv hind

omit [UniqueSums Λ] in
/-- At a generic point, an element that vanishes for `q = 1` is a multiple of `T - 1`. -/
theorem exists_eq_smul {y : QuantumTorus ℚ[T;T⁻¹] laurentRoot ω} (hy : v y = 0) :
    ∃ z, y = (T 1 - 1 : ℚ[T;T⁻¹]) • z := by
  set b := basis (R := ℚ[T;T⁻¹]) laurentRoot ω
  have hsum : ∑ a ∈ (b.repr y).support, b.repr y a • e laurentRoot ω a = y := by
    conv_rhs => rw [← b.linearCombination_repr y]
    exact Finset.sum_congr rfl fun a _ => congrArg (b.repr y a • ·) (basis_apply a).symm
  have h0 : ∀ a ∈ (b.repr y).support, atOne ℚ (b.repr y a) = 0 := by
    refine linearIndependent_iff'.1 hind _ _ ?_
    rw [← hy]
    conv_rhs => rw [← hsum, map_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [hv, atOne_eq_ratCast (K := K), Rat.smul_def]
  choose! s hs using fun a ha => exists_eq_mul_of_atOne (h0 a ha)
  refine ⟨∑ a ∈ (b.repr y).support, s a • e laurentRoot ω a, ?_⟩
  conv_lhs => rw [← hsum]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [smul_smul, ← hs a ha]

omit [UniqueSums Λ] in
/-- At a generic point, every element is a power of `T - 1` times one that does not vanish for
`q = 1`. -/
theorem exists_eq_pow_smul {y : QuantumTorus ℚ[T;T⁻¹] laurentRoot ω} (hy : y ≠ 0) :
    ∃ (n : ℕ) (z : _), v z ≠ 0 ∧ y = (T 1 - 1 : ℚ[T;T⁻¹]) ^ n • z := by
  set b := basis (R := ℚ[T;T⁻¹]) laurentRoot ω
  obtain ⟨a, ha⟩ : ∃ a, b.repr y a ≠ 0 := by
    by_contra! h
    exact hy (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  obtain ⟨n, s, hs, hn⟩ := exists_eq_pow_mul (K := K) ha
  clear ha hy
  induction n generalizing y with
  | zero =>
    refine ⟨0, y, fun h => hs ?_, by rw [pow_zero, one_smul]⟩
    obtain ⟨z, rfl⟩ := exists_eq_smul hv hind h
    rw [pow_zero, one_mul, map_smul, Finsupp.smul_apply, smul_eq_mul] at hn
    rw [← hn, map_mul, map_sub, atOne_T, map_one, sub_self, zero_mul]
  | succ n ih =>
    by_cases h : v y = 0
    · obtain ⟨z, rfl⟩ := exists_eq_smul hv hind h
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, pow_succ', mul_assoc] at hn
      obtain ⟨m, w, hw, hz⟩ := ih (mul_left_cancel₀ T_sub_one_ne_zero hn)
      exact ⟨m + 1, w, hw, by rw [hz, smul_smul, pow_succ']⟩
    · exact ⟨0, y, h, by rw [pow_zero, one_smul]⟩

/-- Denominators that do not vanish for `q = 1` can be made common. -/
theorem exists_mul_eq_mul (a : QuantumTorus ℚ[T;T⁻¹] laurentRoot ω)
    {s : QuantumTorus ℚ[T;T⁻¹] laurentRoot ω} (hs : v s ≠ 0) :
    ∃ u w, v w ≠ 0 ∧ a * w = s * u := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [zero_mul, mul_zero]⟩
  have hs0 : s ≠ 0 := fun h => hs (by rw [h, map_zero])
  obtain ⟨w₀, u, hw₀, -, h⟩ := exists_right_common_multiple ha hs0
  obtain ⟨n, w, hw, rfl⟩ := exists_eq_pow_smul hv hind hw₀
  clear hw₀
  have := (basis (R := ℚ[T;T⁻¹]) laurentRoot ω).isTorsionFree
  induction n generalizing u with
  | zero => exact ⟨u, w, hw, by rwa [pow_zero, one_smul] at h⟩
  | succ n ih =>
    have hu : v u = 0 := by
      have h1 := congrArg v h
      rw [map_mul, map_mul, hv, map_pow, map_sub, atOne_T, map_one, sub_self, pow_succ, mul_zero,
        zero_mul, mul_zero] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left hs
    obtain ⟨u, rfl⟩ := exists_eq_smul hv hind hu
    refine ih u (smul_right_injective _ T_sub_one_ne_zero ?_)
    change (T 1 - 1 : ℚ[T;T⁻¹]) • (a * (T 1 - 1 : ℚ[T;T⁻¹]) ^ n • w) =
      (T 1 - 1 : ℚ[T;T⁻¹]) • (s * u)
    rw [← mul_smul_comm, smul_smul, ← pow_succ', h, mul_smul_comm]

/-- The elements of the skew field that are defined at the point for `q = 1`, and their values. -/
theorem exists_residue :
    ∃ (S : Subring (FractionField ℚ[T;T⁻¹] laurentRoot ω)) (θ : S →+* K),
      (∀ a, HasValue θ (toFractionField laurentRoot ω a) (v a)) ∧
        ∀ z r, HasValue θ z r → r ≠ 0 → HasValue θ z⁻¹ r⁻¹ := by
  let ι := toFractionField (R := ℚ[T;T⁻¹]) laurentRoot ω
  let P : FractionField ℚ[T;T⁻¹] laurentRoot ω → K → Prop := fun y r =>
    ∃ a b, v b ≠ 0 ∧ y * ι b = ι a ∧ r * v b = v a
  have hmk : ∀ a, P (ι a) (v a) := fun a =>
    ⟨a, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, mul_one], by rw [map_one, mul_one]⟩
  have huniq : ∀ {y r r'}, P y r → P y r' → r = r' := by
    rintro y r r' ⟨a, b, hb, h1, h2⟩ ⟨a', b', hb', h1', h2'⟩
    obtain ⟨u, w, hw, h⟩ := exists_mul_eq_mul hv hind b hb'
    have h3 : a * w = a' * u := toFractionField_injective (by
      rw [map_mul, map_mul]
      change ι a * ι w = ι a' * ι u
      rw [← h1, ← h1', mul_assoc, mul_assoc, ← map_mul, ← map_mul, h])
    have h4 := congrArg v h3
    have h5 := congrArg v h
    rw [map_mul, map_mul] at h4 h5
    rw [← h2, ← h2', mul_assoc, mul_assoc, ← h5] at h4
    exact mul_right_cancel₀ (mul_ne_zero hb hw) h4
  have hadd : ∀ {y y' r r'}, P y r → P y' r' → P (y + y') (r + r') := by
    rintro y y' r r' ⟨a, b, hb, h1, h2⟩ ⟨a', b', hb', h1', h2'⟩
    obtain ⟨u, w, hw, h⟩ := exists_mul_eq_mul hv hind b hb'
    refine ⟨a * w + a' * u, b * w, ?_, ?_, ?_⟩
    · rw [map_mul]
      exact mul_ne_zero hb hw
    · rw [add_mul]
      conv_lhs => rw [show y' * ι (b * w) = y' * ι (b' * u) by rw [h]]
      rw [map_mul, map_mul, map_add, map_mul, map_mul, ← mul_assoc, ← mul_assoc, h1, h1']
    · rw [add_mul]
      conv_lhs => rw [show r' * v (b * w) = r' * v (b' * u) by rw [h]]
      rw [map_mul, map_mul, map_add, map_mul, map_mul, ← mul_assoc, ← mul_assoc, h2, h2']
  have hmul : ∀ {y y' r r'}, P y r → P y' r' → P (y * y') (r * r') := by
    rintro y y' r r' ⟨a, b, hb, h1, h2⟩ ⟨a', b', hb', h1', h2'⟩
    obtain ⟨u, w, hw, h⟩ := exists_mul_eq_mul hv hind a' hb
    refine ⟨a * u, b' * w, ?_, ?_, ?_⟩
    · rw [map_mul]
      exact mul_ne_zero hb' hw
    · rw [map_mul, map_mul, mul_assoc, ← mul_assoc y', h1', ← h1, mul_assoc, ← map_mul, ← map_mul,
        h]
    · rw [map_mul, map_mul, mul_assoc, ← mul_assoc r', h2', ← h2, mul_assoc, ← map_mul, ← map_mul,
        h]
  let S : Subring (FractionField ℚ[T;T⁻¹] laurentRoot ω) :=
    { carrier := {y | ∃ r, P y r}
      mul_mem' := fun ⟨r, hr⟩ ⟨r', hr'⟩ => ⟨_, hmul hr hr'⟩
      one_mem' := ⟨v 1, by simpa using hmk 1⟩
      add_mem' := fun ⟨r, hr⟩ ⟨r', hr'⟩ => ⟨_, hadd hr hr'⟩
      zero_mem' := ⟨v 0, by simpa using hmk 0⟩
      neg_mem' := fun {y} ⟨r, hr⟩ => ⟨v (-1) * r, by simpa using hmul (hmk (-1)) hr⟩ }
  choose f hf using fun y : S => y.2
  let θ : S →+* K :=
    { toFun := f
      map_one' := (huniq (hf 1) (by simpa using hmk 1)).trans (map_one v)
      map_mul' := fun y y' => huniq (hf _) (hmul (hf y) (hf y'))
      map_zero' := (huniq (hf 0) (by simpa using hmk 0)).trans (map_zero v)
      map_add' := fun y y' => huniq (hf _) (hadd (hf y) (hf y')) }
  have hθ : ∀ {y r}, P y r → HasValue θ y r := fun h => ⟨⟨_, h⟩, huniq (hf _) h⟩
  refine ⟨S, θ, fun a => hθ (hmk a), ?_⟩
  rintro z r ⟨hz, rfl⟩ hr
  obtain ⟨a, b, hb, h1, h2⟩ := hf ⟨z, hz⟩
  have ha : v a ≠ 0 := h2 ▸ mul_ne_zero hr hb
  refine hθ ⟨b, a, ha, ?_, ?_⟩
  · have hz0 : z ≠ 0 := by
      rintro rfl
      refine ha ((congrArg v (toFractionField_injective ?_)).trans (map_zero v))
      rw [map_zero]
      exact h1.symm.trans (zero_mul _)
    exact (congrArg (z⁻¹ * ·) h1).symm.trans (inv_mul_cancel_left₀ hz0 _)
  · rw [← h2]
    exact inv_mul_cancel_left₀ hr _

end Residue

section Feeds

/-- Values in a field in which there are values again have composite values. -/
theorem exists_hasValue_comp {D F K : Type*} [Ring D] [Ring F] [Ring K] {S₁ : Subring D}
    {S₂ : Subring F} (θ₁ : S₁ →+* F) (θ₂ : S₂ →+* K) :
    ∃ (S : Subring D) (θ : S →+* K), ∀ z r,
      HasValue θ z r ↔ ∃ c, HasValue θ₁ z c ∧ HasValue θ₂ c r := by
  let S : Subring D :=
    { carrier := {z | ∃ h : z ∈ S₁, θ₁ ⟨z, h⟩ ∈ S₂}
      mul_mem' := fun ⟨h, hz⟩ ⟨h', hz'⟩ => ⟨S₁.mul_mem h h', by
        simpa using (map_mul θ₁ ⟨_, h⟩ ⟨_, h'⟩).symm ▸ S₂.mul_mem hz hz'⟩
      one_mem' := ⟨S₁.one_mem, (map_one θ₁).symm ▸ S₂.one_mem⟩
      add_mem' := fun ⟨h, hz⟩ ⟨h', hz'⟩ => ⟨S₁.add_mem h h', by
        simpa using (map_add θ₁ ⟨_, h⟩ ⟨_, h'⟩).symm ▸ S₂.add_mem hz hz'⟩
      zero_mem' := ⟨S₁.zero_mem, (map_zero θ₁).symm ▸ S₂.zero_mem⟩
      neg_mem' := fun ⟨h, hz⟩ => ⟨S₁.neg_mem h, by
        simpa using (map_neg θ₁ ⟨_, h⟩).symm ▸ S₂.neg_mem hz⟩ }
  have hS : S ≤ S₁ := fun _ h => Exists.fst h
  let φ : S →+* S₂ := (θ₁.comp (Subring.inclusion hS)).codRestrict S₂ fun z => Exists.snd z.2
  refine ⟨S, θ₂.comp φ, fun z r => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨h, h'⟩, hr⟩
    exact ⟨_, ⟨h, rfl⟩, h', hr⟩
  · rintro ⟨_, ⟨h, rfl⟩, h', hr⟩
    exact ⟨⟨h, h'⟩, hr⟩

open MvPolynomial in
/-- The Laurent monomials are independent in the field of rational functions. -/
theorem linearIndependent_prod_zpow_X (I : Type*) [Fintype I] (F : Type*) [Field F]
    [Algebra (MvPolynomial I ℤ) F] [IsFractionRing (MvPolynomial I ℤ) F] :
    LinearIndependent ℤ fun a : I → ℤ => ∏ l, algebraMap (MvPolynomial I ℤ) F (X l) ^ a l :=
  linearIndependent_prod_zpow ((algebraicIndependent_X I ℤ).map'
    (f := IsScalarTower.toAlgHom ℤ (MvPolynomial I ℤ) F) (IsFractionRing.injective _ _))

open MvPolynomial in
/-- At every point of the torus the rational functions on the quantum torus of a feed that are
defined there for `q = 1` form a local ring, on which the value is a ring homomorphism. -/
theorem exists_hasValue {I : Type*} [Finite I] (f : Feed I) {K : Type*} [Field K] (x : I → K) :
    ∃ (S : Subring f.SkewField) (θ : S →+* K), HasValue θ (SkewField.qRoot f) 1 ∧
      (∀ j, HasValue θ (SkewField.X f j) (x j)) ∧
        ∀ z r, HasValue θ z r → r ≠ 0 → HasValue θ z⁻¹ r⁻¹ := by
  classical
  have : Fintype I := Fintype.ofFinite I
  let F := FractionRing (MvPolynomial I ℤ)
  have hinj : Function.Injective (algebraMap (MvPolynomial I ℤ) F) := IsFractionRing.injective _ _
  have : CharZero F := charZero_of_injective_algebraMap hinj
  let w : I → F := fun j => algebraMap (MvPolynomial I ℤ) F (X j)
  have hw : ∀ j, w j ≠ 0 := fun j => (map_ne_zero_iff _ hinj).2 (X_ne_zero j)
  let χ : Multiplicative (I → ℤ) →* F :=
    { toFun := fun a => ∏ l, w l ^ a.toAdd l
      map_one' := by simp
      map_mul' := fun a b => by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun l _ => zpow_add₀ (hw l) _ _ }
  obtain ⟨v, hv, hχ⟩ := exists_value f.torusForm χ
  have hind : LinearIndependent ℚ fun a => v (e laurentRoot f.torusForm a) := by
    rw [← LinearIndependent.iff_fractionRing ℤ ℚ, funext hχ]
    exact linearIndependent_prod_zpow_X I F
  obtain ⟨S₁, θ₁, h1, h1'⟩ := exists_residue hv hind
  obtain ⟨S₂, θ₂, h2, h2'⟩ := exists_hasValue_local x
  obtain ⟨S, θ, h⟩ := exists_hasValue_comp θ₁ θ₂
  refine ⟨S, θ, (h _ _).2 ⟨1, ?_, HasValue.one⟩, fun j => (h _ _).2 ⟨w j, ?_, h2 j⟩,
    fun z r hz hr => ?_⟩
  · have h := h1 (algebraMap ℚ[T;T⁻¹] _ (LaurentPolynomial.T 1))
    rwa [Algebra.algebraMap_eq_smul_one, hv, atOne_T, map_one, mul_one,
      ← Algebra.algebraMap_eq_smul_one, AlgHom.commutes] at h
  · have h := h1 (e laurentRoot f.torusForm
      (@Pi.single I (fun _ => ℤ) _ (fun a b => Classical.propDecidable (a = b)) j 1))
    rw [hχ] at h
    have h' : χ (Multiplicative.ofAdd
        (@Pi.single I (fun _ => ℤ) _ (fun a b => Classical.propDecidable (a = b)) j 1)) = w j := by
      refine (Finset.prod_eq_single j (fun l _ hl => ?_) (by simp)).trans ?_
      · rw [toAdd_ofAdd, Pi.single_eq_of_ne hl, zpow_zero]
      · rw [toAdd_ofAdd, Pi.single_eq_same, zpow_one]
    rwa [h'] at h
  · obtain ⟨c, hc, hr'⟩ := (h z r).1 hz
    have hc0 : c ≠ 0 := hr'.ne_zero hr
    exact (h _ _).2 ⟨c⁻¹, h1' z c hc hc0, h2' c r hr' hr⟩

end Feeds

section Mutation

open IsQuantumXVariety

variable {D K : Type*} [DivisionRing D] [Field K] {S : Subring D} {θ : S →+* K}

/-- The value of a product is the product of the values. -/
theorem hasValue_prod_map {α : Type*} {g : α → D} {r : α → K} (h : ∀ a, HasValue θ (g a) (r a))
    (l : List α) : HasValue θ (l.map g).prod (l.map r).prod := by
  induction l with
  | nil => exact HasValue.one
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact (h a).mul ih

variable (hloc : ∀ z r, HasValue θ z r → r ≠ 0 → HasValue θ z⁻¹ r⁻¹)
include hloc

/-- The value of a power is the power of the value. -/
theorem hasValue_zpow {z : D} {r : K} (h : HasValue θ z r) (hr : r ≠ 0) (n : ℤ) :
    HasValue θ (z ^ n) (r ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using h.pow m
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact hloc _ _ (h.pow m) (pow_ne_zero m hr)

/-- **For `q = 1` the quantum mutation formula is that of the cluster `X`-variety**, in positive
coordinates. -/
theorem hasValue_mutationImage [LinearOrder K] [IsStrictOrderedRing K] {I : Type*} [Finite I]
    [DecidableEq I] (f : Feed I) {t : D} {X : I → D} {x : I → K} (ht : HasValue θ t 1)
    (hX : ∀ j, HasValue θ (X j) (x j)) (hx : ∀ j, 0 < x j) (k j : I) :
    HasValue θ (mutationImage f t X k j) (xMutationValue f.ε k x j) := by
  unfold mutationImage xMutationValue
  split_ifs with h
  · exact hloc _ _ (hX k) (hx k).ne'
  · refine (hX j).mul ?_
    have hpos : 0 < 1 + x k ^ (-(f.ε j k).sign) := add_pos one_pos (zpow_pos (hx k) _)
    have h1 : (1 + x k ^ (-(f.ε j k).sign)) ^ (-f.ε j k) =
        ((List.range' 1 (f.ε j k).natAbs).map fun _ : ℕ =>
          (1 + x k ^ (-(f.ε j k).sign)) ^ (-(f.ε j k).sign)).prod := by
      rw [List.map_const', List.prod_replicate, List.length_range', ← zpow_natCast, ← zpow_mul,
        neg_mul, Int.sign_mul_natAbs]
    rw [h1]
    refine hasValue_prod_map (fun a => hasValue_zpow hloc (HasValue.one.add ?_) hpos.ne' _) _
    have h2 := ((ht.pow (Feed.QuantumTorus.lcmD f / f.d k)).pow (2 * a - 1)).mul
      (hasValue_zpow hloc (hX k) (hx k).ne' (-(f.ε j k).sign))
    rwa [one_pow, one_pow, one_mul] at h2

end Mutation

open IsQuantumDouble in
/-- For `q = 1` the monomials in the generators `B` have the values of the monomials. -/
theorem hasValue_monomialB {K I : Type*} [Field K] [Fintype I] {f : Feed I}
    {S : Subring (doubleFeed f).SkewField} {θ : S →+* K}
    (hloc : ∀ z r, HasValue θ z r → r ≠ 0 → HasValue θ z⁻¹ r⁻¹) {b : I → K} (hb : ∀ j, b j ≠ 0)
    (hB : ∀ j, HasValue θ (B f j) (b j)) (a : I → ℤ) :
    HasValue θ (monomialB f a) (∏ l, b l ^ a l) := by
  classical
  have key : ∀ s : Finset I, HasValue θ (monomialB f (∑ l ∈ s, a l • Pi.single l 1))
      (∏ l ∈ s, b l ^ a l) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, monomialB_zero, Finset.prod_empty]
      exact HasValue.one
    | insert l s hl ih =>
      rw [Finset.sum_insert hl, Finset.prod_insert hl, monomialB_add, monomialB_zsmul,
        monomialB_single]
      exact (hasValue_zpow hloc (hB l) (hb l) _).mul ih
  have h := key Finset.univ
  rwa [← pi_eq_sum_univ' a] at h

end FurtherTheorems.QuantumDouble
