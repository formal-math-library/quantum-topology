import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Characterisation
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.IntegralForm
import Mathlib.Algebra.Ring.Divisibility.Lemmas

/-!
# Monomials and the canonical basis

For a vertex `i`, let `n` be the greatest number such that an element `b` of the canonical basis is
a multiple `θ_i^n y`. The coefficient of `b` in the products `θ_i^(n) y` is that of a second element
`b'` in `y`, and `b'` and `n` determine `b`. The same holds for a word of pairwise orthogonal
letters at which `b` has a common length `n`; this is so for the elements fixed by a permutation of
the vertices that has the word as an orbit.

Hence the monomials in the divided powers of such words are unitriangular for the fixed elements.

## Main results

* `FurtherTheorems.CanonicalBasis.basis`: the canonical basis as a basis over `ℚ(q)`.
* `FurtherTheorems.CanonicalBasis.exists_coord_dividedPower_mul`: the next element of a string.
* `FurtherTheorems.CanonicalBasis.exists_string`: the monomials.
-/

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The canonical basis spans `f` over `ℚ(q)`. -/
theorem span_canonicalBasis : Submodule.span (RatFunc ℚ) (canonicalBasis C) = ⊤ := by
  rw [canonicalBasis_eq_globalBasis (IntegrableModule.RootForm.loopOutput C) (globalInv C)]
  exact (global_basis_of_globalInv (IntegrableModule.RootForm.loopOutput C)
    (toSubmodule_rationalForm_le_iSup C) (globalInv C)).2.2.2.2.2

/-- The canonical basis as a basis over `ℚ(q)`. -/
noncomputable def basis : Module.Basis (canonicalBasis C) (RatFunc ℚ) (LusztigAlgebraB C) :=
  Module.Basis.mk (isCanonicalBasisUpToSign_canonicalBasis C).2.2.2.linearIndependent
    (by rw [Subtype.range_coe, span_canonicalBasis])

variable {C}

/-- The elements of the basis are those of the canonical basis. -/
theorem basis_apply (b : canonicalBasis C) : basis C b = b :=
  Module.Basis.mk_apply _ _ b

/-- The canonical basis is the global basis. -/
theorem mem_globalBasis (b : canonicalBasis C) : (b : LusztigAlgebraB C) ∈ globalBasis C :=
  (canonicalBasis_eq_globalBasis (IntegrableModule.RootForm.loopOutput C) (globalInv C)).le b.2

/-- The coefficient of an element of the canonical basis in itself. -/
theorem coord_self (b : canonicalBasis C) : (basis C).coord b (b : LusztigAlgebraB C) = 1 := by
  rw [← basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- An element of the canonical basis occurs in no other one. -/
theorem eq_of_coord_ne_zero {b c : canonicalBasis C}
    (h : (basis C).coord b (c : LusztigAlgebraB C) ≠ 0) : c = b := by
  contrapose! h
  rw [← basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_of_ne h.symm]

/-- An element of the canonical basis outside a set occurs in no combination of elements of the
global basis in the set. -/
theorem span_globalBasis_inter_le_ker_coord {b : canonicalBasis C} {S : Set (LusztigAlgebraB C)}
    (hb : (b : LusztigAlgebraB C) ∉ S) :
    Submodule.span (laurentSubalgebra ℚ ℚ) (globalBasis C ∩ S) ≤
      (LinearMap.ker ((basis C).coord b)).restrictScalars (laurentSubalgebra ℚ ℚ) := by
  refine Submodule.span_le.2 ?_
  rintro c ⟨hc, hcS⟩
  rw [← canonicalBasis_eq_globalBasis (IntegrableModule.RootForm.loopOutput C) (globalInv C)] at hc
  by_contra h
  exact hb (eq_of_coord_ne_zero (c := ⟨c, hc⟩) h ▸ hcS)

/-- An element of the canonical basis that occurs in a multiple `θ_i^n y` is such a multiple. -/
theorem theta_pow_dvd_of_coord_ne_zero {i : I} {n : ℕ} {b : canonicalBasis C}
    {x : LusztigAlgebraB C} (hx : theta C i ^ n ∣ x) (hb : (basis C).coord b x ≠ 0) :
    theta C i ^ n ∣ (b : LusztigAlgebraB C) := by
  contrapose! hb
  obtain ⟨y, rfl⟩ := hx
  have hpos : 1 ≤ n := Nat.one_le_iff_ne_zero.2 fun h => hb (by rw [h, pow_zero]; exact one_dvd _)
  have h1 := (lowerForm_le_span_globalBasis_inter C i hpos).trans
    (span_globalBasis_inter_le_ker_coord fun h =>
      hb (exists_eq_theta_pow_mul_of_mem_lowerForm C i n h))
  have h2 : ⊤ ≤ (LinearMap.ker ((basis C).coord b)).comap
      (LinearMap.mulLeft _ (theta C i ^ n)) := by
    refine (span_canonicalBasis C).ge.trans (Submodule.span_le.2 fun c hc => ?_)
    have h3 := h1 (dividedPower_mul_mem_lowerForm C i le_rfl (mem_globalBasis ⟨c, hc⟩).1)
    change (basis C).coord b (theta C i ^ n * c) = 0
    rw [theta_pow_eq_smul_dividedPower, smul_mul_assoc, map_smul,
      show (basis C).coord b _ = 0 from h3, smul_zero]
  exact h2 (show y ∈ ⊤ from trivial)

/-- The elements `θ_i^n y` are the values of `f̃_i^n`. -/
theorem theta_pow_dvd_iff {i : I} {n : ℕ} {x : LusztigAlgebraB C} :
    theta C i ^ n ∣ x ↔ ∃ y, (kashiwaraF C i ^ n) y = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, kashiwaraF_pow_kashiwaraE_pow_theta_pow_mul C i n y⟩
  · rintro ⟨y, rfl⟩
    induction y using kashiwara_induction C i with
    | h0 => rw [map_zero]; exact dvd_zero _
    | hadd x y hx hy => rw [map_add]; exact dvd_add hx hy
    | hstr k u hu =>
      rw [← kashiwaraF_pow_apply_of_der_eq_zero C i k hu, ← Module.End.mul_apply, ← pow_add,
        kashiwaraF_pow_apply_of_der_eq_zero C i (n + k) hu, dividedPowerB, smul_mul_assoc, pow_add,
        mul_assoc, ← mul_smul_comm]
      exact dvd_mul_right _ _

/-- If `θ_i^n x` is a multiple `θ_i^(n+1) y`, then `x` is a multiple `θ_i y`. -/
theorem theta_dvd_of_theta_pow_succ_dvd {i : I} {n : ℕ} {x : LusztigAlgebraB C}
    (h : theta C i ^ (n + 1) ∣ theta C i ^ n * x) : theta C i ∣ x := by
  have h1 := der_sub_kashiwaraF_kashiwaraE C i x
  have h2 : theta C i ∣ kashiwaraF C i (kashiwaraE C i x) := by
    simpa using (theta_pow_dvd_iff (n := 1)).2 ⟨kashiwaraE C i x, rfl⟩
  set u := x - kashiwaraF C i (kashiwaraE C i x) with hu
  have h3 : theta C i ^ (n + 1) ∣ theta C i ^ n * u := by
    rw [hu, mul_sub]
    refine dvd_sub h ?_
    rw [pow_succ]
    exact mul_dvd_mul_left _ h2
  obtain ⟨y, hy⟩ := theta_pow_dvd_iff.1 h3
  rw [theta_pow_eq_smul_dividedPower, smul_mul_assoc,
    ← kashiwaraF_pow_apply_of_der_eq_zero C i n h1] at hy
  have h4 := congrArg (kashiwaraE C i ^ (n + 1)) hy
  rw [kashiwaraE_pow_kashiwaraF_pow_apply, map_smul, pow_succ', Module.End.mul_apply,
    kashiwaraE_pow_kashiwaraF_pow_apply, kashiwaraE_apply_of_der_eq_zero C i h1, smul_zero] at h4
  rw [h4, map_zero, eq_comm, smul_eq_zero_iff_right (qFactorial_X_pow_ne_zero (C.d_pos i) n)] at hy
  have h5 := kashiwaraE_pow_kashiwaraF_pow_apply C i n u
  rw [hy, map_zero] at h5
  rwa [sub_eq_zero.1 (hu.symm.trans h5.symm)]

/-- A multiple `θ_i^n y` is a multiple of the divided power. -/
theorem dividedPower_dvd {i : I} {n : ℕ} {x : LusztigAlgebraB C} (h : theta C i ^ n ∣ x) :
    (dividedPower C (i, n) : LusztigAlgebraB C) ∣ x := by
  obtain ⟨y, rfl⟩ := h
  rw [theta_pow_eq_smul_dividedPower, smul_mul_assoc, ← mul_smul_comm]
  exact dvd_mul_right _ _

/-- **The next element of a string.** Let `n` be the greatest number such that the element `b` of
the canonical basis is a multiple `θ_i^n y`. The coefficient of `b` in `θ_i^(n) y` is that of a
second element `b'` in `y`. -/
theorem exists_coord_dividedPower_mul {i : I} {n : ℕ} {b : canonicalBasis C}
    (h : theta C i ^ n ∣ (b : LusztigAlgebraB C))
    (h' : ¬ theta C i ^ (n + 1) ∣ (b : LusztigAlgebraB C)) :
    ∃ b' : canonicalBasis C, ∀ y, (basis C).coord b (dividedPower C (i, n) * y) =
      (basis C).coord b' y := by
  have hn : ∀ y, theta C i ^ (n + 1) ∣ dividedPower C (i, n) * y ↔ theta C i ∣ y := fun y => by
    have hpow := theta_pow_eq_smul_dividedPower C i n
    have h0 := qFactorial_X_pow_ne_zero (C.d_pos i) n
    constructor
    · intro hy
      refine theta_dvd_of_theta_pow_succ_dvd (n := n) ?_
      rw [hpow, smul_mul_assoc]
      exact dvd_smul_of_dvd _ hy
    · intro hy
      have h1 := mul_dvd_mul_left (theta C i ^ n) hy
      rw [← pow_succ, hpow, smul_mul_assoc] at h1
      have h2 := dvd_smul_of_dvd (qFactorial
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) n)⁻¹ h1
      rwa [inv_smul_smul₀ h0] at h2
  have hz : ∀ x, theta C i ^ (n + 1) ∣ x → (basis C).coord b x = 0 := fun x hx =>
    not_not.1 fun hx' => h' (theta_pow_dvd_of_coord_ne_zero hx hx')
  -- elements `c` for which `b` occurs in `θ_i^(n) c`
  have key : ∀ c : canonicalBasis C, (basis C).coord b (dividedPower C (i, n) * c) ≠ 0 →
      ¬ theta C i ∣ (c : LusztigAlgebraB C) ∧
      theta C i ^ (n + 1) ∣ (b : LusztigAlgebraB C) - dividedPower C (i, n) * c := by
    intro c hc
    have hc' : ¬ theta C i ∣ (c : LusztigAlgebraB C) := fun h => hc (hz _ ((hn _).2 h))
    obtain ⟨g, ⟨hg, hg'⟩, -⟩ := existsUnique_mem_canonicalBasis_sub_eq i n c.2 hc'
    refine ⟨hc', ?_⟩
    have h1 := hz _ hg'
    rw [map_sub, sub_eq_zero] at h1
    obtain rfl := eq_of_coord_ne_zero (c := ⟨g, hg⟩) (h1.trans_ne hc)
    exact hg'
  obtain ⟨y, hy⟩ := dividedPower_dvd h
  obtain ⟨b', hb'⟩ : ∃ c : canonicalBasis C,
      (basis C).coord b (dividedPower C (i, n) * c) ≠ 0 := by
    by_contra! hc
    have h1 : (basis C).coord b ∘ₗ LinearMap.mulLeft _ (dividedPower C (i, n) : LusztigAlgebraB C) =
        0 := (basis C).ext fun c => by rw [basis_apply]; exact hc c
    have h2 := LinearMap.congr_fun h1 y
    change (basis C).coord b (_ * _) = 0 at h2
    rw [← hy, coord_self] at h2
    exact one_ne_zero h2
  refine ⟨b', LinearMap.congr_fun (f := (basis C).coord b ∘ₗ
    LinearMap.mulLeft _ (dividedPower C (i, n) : LusztigAlgebraB C)) ((basis C).ext fun c => ?_)⟩
  rw [basis_apply]
  change (basis C).coord b (_ * _) = _
  by_cases hc : c = b'
  · have h1 := hz _ (key b' hb').2
    rw [map_sub, coord_self, sub_eq_zero] at h1
    rw [hc, coord_self, ← h1]
  · rw [not_not.1 (mt eq_of_coord_ne_zero hc)]
    by_contra hc'
    have h1 := dvd_sub (key b' hb').2 (key c hc').2
    rw [sub_sub_sub_cancel_left, ← mul_sub, hn, ← pow_one (theta C i)] at h1
    refine (key c hc').1 ((pow_one (theta C i)).symm ▸ theta_pow_dvd_of_coord_ne_zero h1 ?_)
    rw [map_sub, coord_self, not_not.1 (mt eq_of_coord_ne_zero (Ne.symm hc)), sub_zero]
    exact one_ne_zero

/-- The generators `θ_u` and `θ_v` of orthogonal vertices commute. -/
theorem commute_theta {u v : I} (huv : u ≠ v) (h : C.pairing u v = 0) :
    Commute (theta C u) (theta C v) := by
  refine sub_eq_zero.1 (eq_zero_of_der_eq_zero C ?_ fun k => ?_)
  · rw [map_sub, form_one_theta_mul, form_one_theta_mul, sub_zero]
  · rw [map_sub, der_theta_mul, der_theta_mul, der_theta, der_theta]
    by_cases hu : u = k
    · simp [← hu, huv.symm, h]
    · by_cases hv : v = k
      · simp [← hv, huv, show C.pairing v u = 0 from (C.symm v u).trans h]
      · simp [hu, hv]

/-- For orthogonal vertices `u` and `v`, Kashiwara's operators at `v` commute with the left
multiplication by `θ_u`. -/
theorem commute_mulLeft_theta {u v : I} (huv : u ≠ v) (h : C.pairing u v = 0) :
    Commute (LinearMap.mulLeft (RatFunc ℚ) (theta C u)) (kashiwaraF C v) ∧
      Commute (LinearMap.mulLeft (RatFunc ℚ) (theta C u)) (kashiwaraE C v) := by
  have hder : ∀ y, der C v y = 0 → der C v (theta C u * y) = 0 := fun y hy => by
    rw [der_theta_mul, if_neg huv, hy, mul_zero, smul_zero, add_zero]
  have hcom : ∀ (n : ℕ) (y : LusztigAlgebraB C),
      theta C u * (dividedPower C (v, n) * y) = dividedPower C (v, n) * (theta C u * y) :=
    fun n y => by
      have h1 := (((commute_theta huv h).pow_right n).smul_right (Ring.inverse (qFactorial
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d v) n))).eq
      rw [← mul_assoc, ← mul_assoc]
      exact congrArg (· * y) h1
  constructor
  all_goals
    refine LinearMap.ext fun x => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
      LinearMap.mulLeft_apply]
    induction x using kashiwara_induction C v with
    | h0 => simp
    | hadd x y hx hy => simp only [mul_add, map_add, hx, hy]
    | hstr n y hy => ?_
  · exact (congrArg _ (kashiwaraF_dividedPower_mul C v n hy)).trans ((hcom _ _).trans
      ((kashiwaraF_dividedPower_mul C v n (hder y hy)).symm.trans (congrArg _ (hcom _ _).symm)))
  · rcases n with _ | n
    · rw [dividedPower_theta_zero, one_mul, kashiwaraE_apply_of_der_eq_zero C v hy,
        kashiwaraE_apply_of_der_eq_zero C v (hder y hy), mul_zero]
    · exact (congrArg _ (kashiwaraE_dividedPower_succ_mul C v n hy)).trans ((hcom _ _).trans
        ((kashiwaraE_dividedPower_succ_mul C v n (hder y hy)).symm.trans
          (congrArg _ (hcom _ _).symm)))

/-- For orthogonal vertices `u` and `v`, an element that is a multiple of `θ_u^m` and of `θ_v^n` is
one of their product. -/
theorem theta_pow_mul_theta_pow_dvd {u v : I} (huv : u ≠ v) (h : C.pairing u v = 0) {m n : ℕ}
    {x : LusztigAlgebraB C} (hu : theta C u ^ m ∣ x) (hv : theta C v ^ n ∣ x) :
    theta C v ^ n * theta C u ^ m ∣ x := by
  have hFE := (((commute_mulLeft_theta huv h).1.pow_pow m n).mul_right
    ((commute_mulLeft_theta huv h).2.pow_pow m n)).eq
  rw [LinearMap.pow_mulLeft] at hFE
  obtain ⟨y, rfl⟩ := hu
  obtain ⟨z, hz⟩ := hv
  have h1 := kashiwaraF_pow_kashiwaraE_pow_theta_pow_mul C v n z
  rw [← hz] at h1
  have h2 := LinearMap.congr_fun hFE y
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
    LinearMap.mulLeft_apply, Module.End.mul_apply, h1] at h2
  rw [← h2, ← ((commute_theta huv h).pow_pow m n).eq]
  exact mul_dvd_mul_left _ (theta_pow_dvd_iff.2 ⟨_, rfl⟩)

/-- The step of a string at `v` does not change the length of the string at an orthogonal vertex
`u`. -/
theorem theta_pow_dvd_iff_of_orthogonal {u v : I} (huv : u ≠ v) (h : C.pairing u v = 0) {m n : ℕ}
    {b b' : canonicalBasis C} (hv : theta C v ^ n ∣ (b : LusztigAlgebraB C))
    (hb : ∀ y, (basis C).coord b (dividedPower C (v, n) * y) = (basis C).coord b' y) :
    theta C u ^ m ∣ (b' : LusztigAlgebraB C) ↔ theta C u ^ m ∣ (b : LusztigAlgebraB C) := by
  constructor
  · rintro ⟨y, hy⟩
    refine theta_pow_dvd_of_coord_ne_zero ⟨dividedPower C (v, n) * y, ?_⟩
      (((hb b').trans (coord_self b')).trans_ne one_ne_zero)
    have h1 : Commute (theta C u ^ m) (dividedPower C (v, n) : LusztigAlgebraB C) :=
      ((commute_theta huv h).pow_pow m n).smul_right _
    rw [hy, ← mul_assoc, ← mul_assoc, h1.eq]
  · intro hu
    obtain ⟨y, hy⟩ := theta_pow_mul_theta_pow_dvd huv h hu hv
    rw [theta_pow_eq_smul_dividedPower C v, mul_assoc, smul_mul_assoc, ← mul_smul_comm,
      ← mul_smul_comm] at hy
    have h1 := hb (theta C u ^ m * qFactorial
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d v) n • y)
    rw [show dividedPower C (v, n) * _ = (b : LusztigAlgebraB C) from hy.symm, coord_self] at h1
    exact theta_pow_dvd_of_coord_ne_zero (dvd_mul_right _ _) (h1.symm.trans_ne one_ne_zero)

variable (C) in
/-- The product of the divided powers `θ_i^(n)` of the letters of a word. -/
noncomputable def wordPower (w : List I) (n : ℕ) : LusztigAlgebraB C :=
  (w.map fun i => (dividedPower C (i, n) : LusztigAlgebraB C)).prod

/-- The element `b` of the canonical basis is a multiple `θ_v^n y`, and `n` is the greatest such
number, for all letters `v` of a word. -/
def HasLength (w : List I) (n : ℕ) (b : canonicalBasis C) : Prop :=
  ∀ v ∈ w, theta C v ^ n ∣ (b : LusztigAlgebraB C) ∧ ¬ theta C v ^ (n + 1) ∣ (b : LusztigAlgebraB C)

/-- **The next element of a string for a word of orthogonal letters.** If `n` is the length of the
string of `b` at all letters, the coefficient of `b` in the products with the divided powers of the
letters is that of a second element `b'`, which determines `b`. -/
theorem exists_coord_wordPower_mul {w : List I}
    (hw : w.Pairwise fun u v => u ≠ v ∧ C.pairing u v = 0) {n : ℕ} {b : canonicalBasis C}
    (hb : HasLength w n b) :
    ∃ b' : canonicalBasis C,
      (∀ y, (basis C).coord b (wordPower C w n * y) = (basis C).coord b' y) ∧
      ∀ c, HasLength w n c → (∀ y, (basis C).coord c (wordPower C w n * y) = (basis C).coord b' y) →
        c = b := by
  induction w generalizing b with
  | nil =>
    refine ⟨b, fun y => by rw [wordPower, List.map_nil, List.prod_nil, one_mul], fun c _ hc => ?_⟩
    have h1 := hc b
    rw [wordPower, List.map_nil, List.prod_nil, one_mul, coord_self] at h1
    exact (eq_of_coord_ne_zero (h1.trans_ne one_ne_zero)).symm
  | cons v w ih =>
    obtain ⟨hv, hw⟩ := List.pairwise_cons.1 hw
    have hmul : ∀ y, wordPower C (v :: w) n * y = dividedPower C (v, n) * (wordPower C w n * y) :=
      fun y => by rw [wordPower, List.map_cons, List.prod_cons, mul_assoc]; rfl
    have hstep : ∀ c, HasLength (v :: w) n c → ∃ c₁, HasLength w n c₁ ∧
        ∀ y, (basis C).coord c (dividedPower C (v, n) * y) = (basis C).coord c₁ y := by
      intro c hc
      obtain ⟨h1, h2⟩ := hc v List.mem_cons_self
      obtain ⟨c₁, hc₁⟩ := exists_coord_dividedPower_mul h1 h2
      refine ⟨c₁, fun u hu => ?_, hc₁⟩
      have huv := hv u hu
      have h3 := fun m => theta_pow_dvd_iff_of_orthogonal (m := m) huv.1.symm
        ((C.symm u v).trans huv.2) h1 hc₁
      rw [h3, h3]
      exact hc u (List.mem_cons_of_mem v hu)
    obtain ⟨b₁, hb₁, h1⟩ := hstep b hb
    obtain ⟨b', hb', h2⟩ := ih hw hb₁
    refine ⟨b', fun y => by rw [hmul, h1, hb'], fun c hc hc' => ?_⟩
    obtain ⟨c₁, hc₁, h3⟩ := hstep c hc
    obtain rfl := h2 c₁ hc₁ fun y => by rw [← h3, ← hmul, hc']
    obtain ⟨y, hy⟩ := dividedPower_dvd (hb v List.mem_cons_self).1
    have h4 := (h3 y).trans (h1 y).symm
    rw [← hy, coord_self] at h4
    exact (eq_of_coord_ne_zero (h4.trans_ne one_ne_zero)).symm

variable (C) in
/-- An element of the canonical basis is fixed by a permutation of the vertices if its coefficients
in the words do not change under it. -/
def IsFixed (ρ : Equiv.Perm I) (b : canonicalBasis C) : Prop :=
  ∀ u : List I, (basis C).coord b (mk C (LusztigFree.word (u.map ρ))) =
    (basis C).coord b (mk C (LusztigFree.word u))

/-- If an element of the canonical basis occurs in no product `x * y` with a word `y`, it occurs in
no multiple of `x`. -/
theorem coord_mul_eq_zero {b : canonicalBasis C} {x : LusztigAlgebraB C}
    (h : ∀ u, (basis C).coord b (x * mk C (LusztigFree.word u)) = 0) (y : LusztigAlgebraB C) :
    (basis C).coord b (x * y) = 0 := by
  induction y using LusztigAlgebraB.induction_on with
  | h a =>
    induction a using LusztigFree.induction_word with
    | hw w => exact h w
    | hadd a a' ha ha' => rw [map_add, mul_add, map_add, ha, ha', add_zero]
    | hsmul c a ha => rw [map_smul, mul_smul_comm, map_smul, ha, smul_zero]

variable {ρ : Equiv.Perm I}

/-- A fixed element that is a multiple `θ_v^n y` is such a multiple at all vertices of the orbit of
`v`. -/
theorem IsFixed.theta_pow_dvd {b : canonicalBasis C} (hb : IsFixed C ρ b) {v : I} {n : ℕ}
    (h : theta C v ^ n ∣ (b : LusztigAlgebraB C)) (k : ℕ) :
    theta C ((ρ ^ k) v) ^ n ∣ (b : LusztigAlgebraB C) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    generalize (ρ ^ k) v = v at ih
    by_contra hn
    obtain ⟨y, hy⟩ := ih
    refine one_ne_zero ((coord_self b).symm.trans (hy ▸ coord_mul_eq_zero (fun u => ?_) y))
    have h1 := hb (List.replicate n v ++ u)
    simp only [List.map_append, List.map_replicate, LusztigFree.word_append, map_mul,
      mk_word_eq_prod, List.prod_replicate] at h1
    rw [mk_word_eq_prod, ← h1]
    exact not_not.1 fun h => hn (theta_pow_dvd_of_coord_ne_zero (dvd_mul_right _ _) h)

/-- The strings of a fixed element at the letters of an orbit have a common length. -/
theorem IsFixed.exists_hasLength {b : canonicalBasis C} (hb : IsFixed C ρ b) {w : List I}
    (hne : w ≠ []) (htrans : ∀ u ∈ w, ∀ v ∈ w, ∃ k : ℕ, (ρ ^ k) u = v) :
    ∃ n, HasLength w n b := by
  classical
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil w hne
  have hex : ∃ n, ¬ theta C v ^ (n + 1) ∣ (b : LusztigAlgebraB C) := by
    obtain ⟨M, hM⟩ := exists_kashiwaraE_pow_eq_zero C v b
    refine ⟨M, fun ⟨y, hy⟩ => ?_⟩
    have h1 := kashiwaraF_pow_kashiwaraE_pow_theta_pow_mul C v (M + 1) y
    rw [← hy, hM _ M.le_succ, map_zero] at h1
    have h2 := coord_self b
    rw [← h1, map_zero] at h2
    exact zero_ne_one h2
  have h1 : theta C v ^ Nat.find hex ∣ (b : LusztigAlgebraB C) := by
    rcases hn : Nat.find hex with _ | k
    · rw [pow_zero]
      exact one_dvd _
    · exact not_not.1 (Nat.find_min hex (by omega))
  refine ⟨Nat.find hex, fun u hu => ⟨?_, fun h => Nat.find_spec hex ?_⟩⟩
  · obtain ⟨k, rfl⟩ := htrans v hv u hu
    exact hb.theta_pow_dvd h1 k
  · obtain ⟨k, rfl⟩ := htrans u hu v hv
    exact hb.theta_pow_dvd h k

/-- The next element of the string of a fixed element is fixed. -/
theorem IsFixed.of_coord {b b' : canonicalBasis C} (hb : IsFixed C ρ b) {w : List I} {n : ℕ}
    (hw : w.Pairwise fun u v => u ≠ v ∧ C.pairing u v = 0) (hperm : (w.map ρ).Perm w)
    (h : ∀ y, (basis C).coord b (wordPower C w n * y) = (basis C).coord b' y) : IsFixed C ρ b' := by
  have hword : ∀ w : List I, mk C (LusztigFree.word (w.flatMap (List.replicate n))) =
      (w.map fun i => theta C i ^ n).prod := fun w => by
    induction w with
    | nil => rw [List.flatMap_nil, LusztigFree.word_nil, map_one, List.map_nil, List.prod_nil]
    | cons v w ih =>
      rw [List.flatMap_cons, LusztigFree.word_append, map_mul, ih, mk_word_eq_prod,
        List.map_replicate, List.prod_replicate, List.map_cons, List.prod_cons]
  obtain ⟨c, hc⟩ : ∃ c : RatFunc ℚ,
      wordPower C w n = c • mk C (LusztigFree.word (w.flatMap (List.replicate n))) := by
    rw [hword]
    clear hw hperm h
    induction w with
    | nil => exact ⟨1, (one_smul _ _).symm⟩
    | cons v w ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨Ring.inverse (qFactorial
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d v) n) * c, ?_⟩
      rw [wordPower, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        ← smul_mul_smul_comm, ← hc]
      rfl
  have hρ : mk C (LusztigFree.word (w.flatMap (List.replicate n))) =
      mk C (LusztigFree.word ((w.flatMap (List.replicate n)).map ρ)) := by
    have h1 : (w.flatMap (List.replicate n)).map ρ = (w.map ρ).flatMap (List.replicate n) := by
      simp [List.map_flatMap, List.flatMap_map]
    rw [h1, hword, hword]
    refine (hperm.symm.map _).prod_eq' (List.pairwise_map.2 (hw.imp fun h => ?_))
    exact (commute_theta h.1 h.2).pow_pow n n
  intro u
  rw [← h, ← h, hc, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul]
  congr 1
  conv_lhs => rw [hρ]
  rw [← map_mul, ← LusztigFree.word_append, ← List.map_append, hb, LusztigFree.word_append, map_mul]

/-- An element of the canonical basis that occurs in an element of a weight space lies in it. -/
theorem mem_weightSpace_of_coord_ne_zero {ν : I →₀ ℕ} {b : canonicalBasis C}
    {x : LusztigAlgebraB C} (hx : x ∈ weightSpace C ν) (hb : (basis C).coord b x ≠ 0) :
    (b : LusztigAlgebraB C) ∈ weightSpace C ν := by
  contrapose! hb
  have h : weightSpace C ν ≤ LinearMap.ker ((basis C).coord b) := Submodule.span_le.2 (by
    rintro _ ⟨w, hw, rfl⟩
    exact span_globalBasis_inter_le_ker_coord hb ((globalInv C ν.degree).span ν le_rfl _
      (mk_word_mem_integralForm C _ w) (hw ▸ mk_word_mem_weightSpace C w)))
  exact h hx

/-- The degree of the next element of a string. -/
theorem exists_degree_eq {w : List I} {n : ℕ} {b b' : canonicalBasis C} {ν : I →₀ ℕ}
    (hν : (b : LusztigAlgebraB C) ∈ weightSpace C ν)
    (h : ∀ y, (basis C).coord b (wordPower C w n * y) = (basis C).coord b' y) :
    ∃ ν' : I →₀ ℕ, (b' : LusztigAlgebraB C) ∈ weightSpace C ν' ∧
      ν.degree = n * w.length + ν'.degree := by
  obtain ⟨ν', hν'⟩ := exists_mem_weightSpace_of_mem_globalBasis
    (IntegrableModule.RootForm.loopOutput C) (globalInv C) (mem_globalBasis b')
  obtain ⟨μ, hμ, hμ'⟩ : ∃ μ, wordPower C w n ∈ weightSpace C μ ∧ μ.degree = n * w.length := by
    clear h
    induction w with
    | nil => exact ⟨0, one_mem_weightSpace C, by simp⟩
    | cons v w ih =>
      obtain ⟨μ, hμ, hμ'⟩ := ih
      exact ⟨_, mul_mem_weightSpace C (dividedPower_theta_mem_weightSpace C _ v n) hμ, by
        rw [map_add, Finsupp.degree_single, hμ', List.length_cons]; ring⟩
  refine ⟨ν', hν', ?_⟩
  have h1 := mem_weightSpace_of_coord_ne_zero (mul_mem_weightSpace C hμ hν')
    ((h b').trans_ne (by rw [coord_self]; exact one_ne_zero))
  rw [← hμ', ← map_add]
  congr 1
  by_contra hne
  have h2 : (b : LusztigAlgebraB C) = 0 :=
    ((LusztigAlgebraB.iSupIndep_weightSpace C).pairwiseDisjoint hne).le_bot ⟨hν, h1⟩
  have h3 := coord_self b
  rw [h2, map_zero] at h3
  exact zero_ne_one h3

variable {J : Type*}

variable (C) in
/-- The product of the divided powers of a list of words, with the exponents `s`. -/
noncomputable def monomial (w : J → List I) (l : List J) (s : List ℕ) : LusztigAlgebraB C :=
  ((l.zip s).map fun p => wordPower C (w p.1) p.2).prod

variable (J) in
/-- All members of a finite type in a fixed order, `m` times. -/
noncomputable def rounds [Fintype J] (m : ℕ) : List J :=
  (List.replicate m (Finset.univ : Finset J).toList).flatten

/-- Strings for a list of words exist for the elements of a set `S`: they determine the elements,
and the monomial of the string of `b` contains `b` with coefficient `1`, while `b` occurs in no
monomial with greater exponents. -/
def HasStrings (w : J → List I) (l : List J) (S : Set (canonicalBasis C)) : Prop :=
  ∃ str : canonicalBasis C → List ℕ, S.InjOn str ∧ ∀ b ∈ S, (str b).length = l.length ∧
    (basis C).coord b (monomial C w l (str b)) = 1 ∧
    ∀ s : List ℕ, s.length = l.length → (basis C).coord b (monomial C w l s) ≠ 0 → s ≤ str b

/-- A list of words can be extended by a word. -/
theorem HasStrings.cons {w : J → List I} {l : List J} {S S' : Set (canonicalBasis C)}
    (h : HasStrings w l S) {j : J} (hj : w j ≠ [])
    (horth : (w j).Pairwise fun u v => u ≠ v ∧ C.pairing u v = 0)
    (hS : ∀ b ∈ S', ∃ n, HasLength (w j) n b ∧ ∀ b' : canonicalBasis C,
      (∀ y, (basis C).coord b (wordPower C (w j) n * y) = (basis C).coord b' y) → b' ∈ S) :
    HasStrings w (j :: l) S' := by
  classical
  obtain ⟨str, hinj, hstr⟩ := h
  choose! n hn hS using hS
  have hex : ∀ b ∈ S', _ := fun b hb => exists_coord_wordPower_mul horth (hn b hb)
  choose! r hr hr' using hex
  have hmon : ∀ (a : ℕ) (s : List ℕ), monomial C w (j :: l) (a :: s) =
      wordPower C (w j) a * monomial C w l s := fun a s => by
    rw [monomial, List.zip_cons_cons, List.map_cons, List.prod_cons]
    rfl
  refine ⟨fun b => n b :: str (r b), fun b hb c hc hbc => ?_, fun b hb => ?_⟩
  · obtain ⟨h1, h2⟩ := List.cons.inj hbc
    have h3 := hinj (hS b hb _ (hr b hb)) (hS c hc _ (hr c hc)) h2
    exact (hr' b hb c (h1 ▸ hn c hc) fun y => by rw [h1, hr c hc, h3]).symm
  · have hrb := hS b hb _ (hr b hb)
    obtain ⟨h1, h2, h3⟩ := hstr _ hrb
    refine ⟨by rw [List.length_cons, List.length_cons, h1], by rw [hmon, hr b hb, h2],
      fun s hs hs' => ?_⟩
    rcases s with _ | ⟨a, s⟩
    · exact absurd hs.symm (Nat.succ_ne_zero _)
    rw [hmon] at hs'
    obtain ⟨v, u, hv⟩ := List.exists_cons_of_ne_nil hj
    have hdvd : theta C v ^ a ∣ wordPower C (w j) a * monomial C w l s := by
      rw [wordPower, hv, List.map_cons, List.prod_cons, mul_assoc]
      exact ⟨_, (smul_mul_assoc _ _ _).trans (mul_smul_comm _ _ _).symm⟩
    have hle : a ≤ n b := by
      by_contra hlt
      have h4 := (pow_dvd_pow (theta C v) (Nat.lt_of_not_le hlt)).trans
        (theta_pow_dvd_of_coord_ne_zero hdvd hs')
      exact (hn b hb v (hv ▸ List.mem_cons_self)).2 h4
    rcases hle.lt_or_eq with h4 | rfl
    · exact le_of_lt (List.Lex.rel h4)
    · rw [hr b hb] at hs'
      exact List.cons_le_cons _ (h3 s (Nat.succ_injective hs) hs')

/-- An element of the canonical basis of nonzero weight is a multiple of a generator. -/
theorem exists_theta_dvd {b : canonicalBasis C} {ν : I →₀ ℕ} (hν : ν ≠ 0)
    (hb : (b : LusztigAlgebraB C) ∈ weightSpace C ν) :
    ∃ v, theta C v ∣ (b : LusztigAlgebraB C) := by
  by_contra! h
  have h1 : weightSpace C ν ≤ LinearMap.ker ((basis C).coord b) := Submodule.span_le.2 (by
    rintro _ ⟨w, hw, rfl⟩
    rcases w with _ | ⟨v, w⟩
    · exact absurd hw.symm hν
    · refine not_not.1 fun hne => h v ?_
      have h2 := theta_pow_dvd_of_coord_ne_zero (i := v) (n := 1) (by
        rw [LusztigFree.word_cons, map_mul, mk_ι, pow_one]; exact dvd_mul_right _ _) hne
      rwa [pow_one] at h2)
  exact one_ne_zero ((coord_self b).symm.trans (h1 hb))

/-- Strings for a set are strings for a subset. -/
theorem HasStrings.mono {w : J → List I} {l : List J} {S S' : Set (canonicalBasis C)}
    (h : HasStrings w l S) (hS : S' ⊆ S) : HasStrings w l S' := by
  obtain ⟨str, hinj, hstr⟩ := h
  exact ⟨str, hinj.mono hS, fun b hb => hstr b (hS hb)⟩

/-- The fixed elements of degree at most `m` have strings for `m` rounds. -/
theorem hasStrings_rounds [Fintype J] {w : J → List I} (hne : ∀ j, w j ≠ [])
    (horth : ∀ j, (w j).Pairwise fun u v => u ≠ v ∧ C.pairing u v = 0)
    (hperm : ∀ j, ((w j).map ρ).Perm (w j))
    (htrans : ∀ j, ∀ u ∈ w j, ∀ v ∈ w j, ∃ k : ℕ, (ρ ^ k) u = v) (hcover : ∀ i, ∃ j, i ∈ w j)
    (m : ℕ) : HasStrings w (rounds J m) {b | IsFixed C ρ b ∧
      ∃ ν : I →₀ ℕ, (b : LusztigAlgebraB C) ∈ weightSpace C ν ∧ ν.degree ≤ m} := by
  induction m with
  | zero =>
    have hone : ∀ b : canonicalBasis C, (∃ ν : I →₀ ℕ, (b : LusztigAlgebraB C) ∈ weightSpace C ν ∧
        ν.degree ≤ 0) → (b : LusztigAlgebraB C) = 1 := by
      rintro b ⟨ν, hν, h0⟩
      obtain rfl := (Finsupp.degree_eq_zero_iff ν).1 (Nat.le_zero.1 h0)
      exact eq_one_of_mem_globalBasis_of_mem_weightSpace_zero (mem_globalBasis b) hν
    refine ⟨fun _ => [], fun b hb c hc _ => Subtype.ext ((hone b hb.2).trans (hone c hc.2).symm),
      fun b hb => ⟨rfl, ?_, fun s hs _ => (List.length_eq_zero_iff.1 hs).le⟩⟩
    exact (congrArg _ (hone b hb.2).symm).trans (coord_self b)
  | succ m ih =>
    have hstep : ∀ l : List J, HasStrings w (l ++ rounds J m) {b | IsFixed C ρ b ∧
        ∃ ν : I →₀ ℕ, (b : LusztigAlgebraB C) ∈ weightSpace C ν ∧ (ν.degree ≤ m ∨
          ν.degree ≤ m + 1 ∧ ∃ j ∈ l, ∃ v ∈ w j, theta C v ∣ (b : LusztigAlgebraB C))} := by
      intro l
      induction l with
      | nil => simpa using ih
      | cons j l ihl =>
        refine ihl.cons (hne j) (horth j) ?_
        rintro b ⟨hb, ν, hν, hdeg⟩
        obtain ⟨n, hn⟩ := hb.exists_hasLength (hne j) (htrans j)
        refine ⟨n, hn, fun b' hb' => ?_⟩
        obtain ⟨ν', hν', hdeg'⟩ := exists_degree_eq hν hb'
        refine ⟨hb.of_coord (horth j) (hperm j) hb', ν', hν', ?_⟩
        rcases n.eq_zero_or_pos with rfl | hpos
        · obtain rfl : b' = b := by
            have h1 : wordPower C (w j) 0 = 1 := List.prod_eq_one fun x hx => by
              obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
              exact dividedPower_theta_zero C i
            have h2 := hb' b
            rw [h1, one_mul, coord_self] at h2
            exact (eq_of_coord_ne_zero (h2.symm.trans_ne one_ne_zero)).symm
          rcases hdeg with h1 | ⟨h1, i, hi, v, hv, hdvd⟩
          · exact Or.inl (by omega)
          · rcases List.mem_cons.1 hi with rfl | hi
            · exact absurd ((pow_one (theta C v)).symm ▸ hdvd) (hn v hv).2
            · exact Or.inr ⟨by omega, i, hi, v, hv, hdvd⟩
        · have := Nat.mul_pos hpos (List.length_pos_of_ne_nil (hne j))
          left
          omega
    have hrounds : rounds J (m + 1) = (Finset.univ : Finset J).toList ++ rounds J m := by
      rw [rounds, List.replicate_succ, List.flatten_cons, rounds]
    rw [hrounds]
    refine (hstep _).mono ?_
    rintro b ⟨hb, ν, hν, hdeg⟩
    refine ⟨hb, ν, hν, ?_⟩
    rcases eq_or_ne ν 0 with rfl | h0
    · simp
    · obtain ⟨v, hv⟩ := exists_theta_dvd h0 hν
      obtain ⟨j, hj⟩ := hcover v
      exact Or.inr ⟨hdeg, j, by simp, v, hj, hv⟩

/-- **Monomials are unitriangular.** Let `w j` be words of pairwise orthogonal letters that cover
the vertices, each an orbit of the permutation `ρ`. Every fixed element `b` of the canonical basis
has a string, which determines it: `b` occurs with coefficient `1` in the monomial of its string,
and in no monomial with greater exponents, for the lexicographic order. -/
theorem exists_string (C : CartanDatum I) [Fintype J] {w : J → List I} {ρ : Equiv.Perm I}
    (hne : ∀ j, w j ≠ [])
    (horth : ∀ j, (w j).Pairwise fun u v => u ≠ v ∧ C.pairing u v = 0)
    (hperm : ∀ j, ((w j).map ρ).Perm (w j))
    (htrans : ∀ j, ∀ u ∈ w j, ∀ v ∈ w j, ∃ k : ℕ, (ρ ^ k) u = v) (hcover : ∀ i, ∃ j, i ∈ w j)
    (m : ℕ) :
    ∃ str : canonicalBasis C → List ℕ,
      (∀ b, IsFixed C ρ b → ∀ ν : I →₀ ℕ, ν.degree ≤ m → (b : LusztigAlgebraB C) ∈ weightSpace C ν →
        (str b).length = (rounds J m).length ∧
        (basis C).coord b (monomial C w (rounds J m) (str b)) = 1 ∧
        ∀ s : List ℕ, s.length = (rounds J m).length →
          (basis C).coord b (monomial C w (rounds J m) s) ≠ 0 → s ≤ str b) ∧
      ∀ b b', IsFixed C ρ b → IsFixed C ρ b' → ∀ ν : I →₀ ℕ, ν.degree ≤ m →
        (b : LusztigAlgebraB C) ∈ weightSpace C ν → (b' : LusztigAlgebraB C) ∈ weightSpace C ν →
          str b = str b' → b = b' := by
  obtain ⟨str, hinj, hstr⟩ := hasStrings_rounds hne horth hperm htrans hcover m
  exact ⟨str, fun b hb ν hν hbν => hstr b ⟨hb, ν, hbν, hν⟩, fun b b' hb hb' ν hν hbν hbν' h =>
    hinj ⟨hb, ν, hbν, hν⟩ ⟨hb', ν, hbν', hν⟩ h⟩

end FurtherTheorems.CanonicalBasis
