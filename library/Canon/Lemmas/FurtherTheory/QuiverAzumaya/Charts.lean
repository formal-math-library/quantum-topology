/-
Azumaya algebras from representations in codimension one.
-/
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Azumaya.Matrix
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Basis.MulOpposite
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Azumaya algebras from representations in codimension one

Let `A` be an algebra over a domain `Z` of finite type over an algebraically closed field, spanned
over `Z` by `m ^ 2` elements.  If `A` maps onto the `m × m` matrices over every point where one of
two coprime functions `f` and `g` does not vanish, then the elements are a basis, and `A` is an
Azumaya algebra over `Z`.
-/

namespace FurtherTheory.QuiverAzumaya

open scoped TensorProduct

section Determinant

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] [Fintype ι] [DecidableEq ι]

/-- The matrix of the map `a ⊗ b ↦ (x ↦ a * x * b)` in the bases that come from a basis of the
algebra. -/
noncomputable def sandwichMatrix (b : Module.Basis ι R A) : Matrix (ι × ι) (ι × ι) R :=
  LinearMap.toMatrix (b.tensorProduct b.mulOpposite) b.end (AlgHom.mulLeftRight R A).toLinearMap

/-- The entries of the matrix are the coordinates of the products of three basis elements. -/
theorem sandwichMatrix_apply (b : Module.Basis ι R A) (p r : ι × ι) :
    sandwichMatrix b p r = b.repr (b r.1 * b p.2 * b r.2) p.1 := by
  have h : ∀ M : Matrix ι ι R, (Matrix.stdBasis R ι ι).repr M p = M p.1 p.2 := fun M => rfl
  simp [sandwichMatrix, LinearMap.toMatrix_apply, h, Module.Basis.tensorProduct_apply']

/-- A finite free algebra of positive rank is an Azumaya algebra if and only if the determinant of
its matrix of products of three elements is a unit. -/
theorem isAzumaya_iff_isUnit_det [Nonempty ι] (b : Module.Basis ι R A) :
    IsAzumaya R A ↔ IsUnit (sandwichMatrix b).det := by
  constructor
  · intro h
    exact (LinearEquiv.ofBijective (AlgHom.mulLeftRight R A).toLinearMap h.bij).isUnit_det
      (b.tensorProduct b.mulOpposite) b.end
  · intro h
    have := Module.Free.of_basis b
    have := Module.Finite.of_basis b
    have hf : FaithfulSMul R A := by
      refine ⟨fun {r s} hrs => ?_⟩
      obtain ⟨i⟩ := ‹Nonempty ι›
      have := congrArg (fun x => b.repr x i) (hrs (b i))
      simpa using this
    exact { bij := (LinearEquiv.ofIsUnitDet h).bijective }

omit [DecidableEq ι] in
/-- The coordinates of the image of an element under a homomorphism that takes a basis to a
basis. -/
theorem repr_map {S B : Type*} [CommRing S] [Ring B] [Algebra S B] (f : R →+* S) (g : A →+* B)
    (hg : ∀ r, g (algebraMap R A r) = algebraMap S B (f r)) (b : Module.Basis ι R A)
    (c : Module.Basis ι S B) (hc : ∀ i, g (b i) = c i) (x : A) (i : ι) :
    c.repr (g x) i = f (b.repr x i) := by
  have h : g x = ∑ j, f (b.repr x j) • c j := by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Algebra.smul_def, map_mul, hg, hc, Algebra.smul_def]
  rw [h, c.repr_sum_self]

/-- The matrix of products of three elements is compatible with homomorphisms that take a basis to
a basis. -/
theorem sandwichMatrix_map {S B : Type*} [CommRing S] [Ring B] [Algebra S B] (f : R →+* S)
    (g : A →+* B) (hg : ∀ r, g (algebraMap R A r) = algebraMap S B (f r)) (b : Module.Basis ι R A)
    (c : Module.Basis ι S B) (hc : ∀ i, g (b i) = c i) :
    sandwichMatrix c = (sandwichMatrix b).map f := by
  ext p r
  rw [Matrix.map_apply, sandwichMatrix_apply, sandwichMatrix_apply, ← repr_map f g hg b c hc]
  simp [hc]

/-- Where the determinant is a unit, the algebra is an Azumaya algebra. -/
theorem isAzumaya_tensor_of_isUnit [Nonempty ι] (b : Module.Basis ι R A) (S : Type*) [CommRing S]
    [Algebra R S] (h : IsUnit (algebraMap R S (sandwichMatrix b).det)) :
    IsAzumaya S (S ⊗[R] A) := by
  rw [isAzumaya_iff_isUnit_det (Algebra.TensorProduct.basis S b),
    sandwichMatrix_map (algebraMap R S)
      (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom
      (fun r => by simp [Algebra.TensorProduct.algebraMap_apply]) b _ (fun i => by simp)]
  rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det]

end Determinant

section Points

/-- Over an algebraically closed field, a function on an affine variety that vanishes only where a
second one vanishes divides a power of the second one. -/
theorem exists_dvd_pow {K Z : Type*} [Field K] [IsAlgClosed K] [CommRing Z] [Algebra K Z]
    [Algebra.FiniteType K Z] {d h : Z} (H : ∀ x : Z →ₐ[K] K, x d = 0 → x h = 0) :
    ∃ n, d ∣ h ^ n := by
  have : IsJacobsonRing Z := isJacobsonRing_of_finiteType (A := K)
  have hrad : h ∈ (Ideal.span {d}).radical := by
    rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
    rintro m ⟨hdm, hm⟩
    let _ := Ideal.Quotient.field m
    have := finite_of_finite_type_of_isJacobsonRing K (Z ⧸ m)
    let e := AlgEquiv.ofBijective (Algebra.ofId K (Z ⧸ m))
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    have hx := H ((e.symm : Z ⧸ m →ₐ[K] K).comp (Ideal.Quotient.mkₐ K m))
    have hd : Ideal.Quotient.mk m d = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hdm (Ideal.mem_span_singleton_self d))
    simpa [hd, Ideal.Quotient.eq_zero_iff_mem] using hx
  obtain ⟨n, hn⟩ := hrad
  exact ⟨n, Ideal.mem_span_singleton.mp hn⟩

/-- If `f` divides `a` as soon as it divides `g * a`, then the same holds for the powers. -/
theorem pow_dvd_of_pow_dvd_pow_mul {Z : Type*} [CommRing Z] [IsDomain Z] {f g : Z} (hf : f ≠ 0)
    (hfg : ∀ a, f ∣ g * a → f ∣ a) (n m : ℕ) (a : Z) (h : f ^ n ∣ g ^ m * a) : f ^ n ∣ a := by
  have h1 : ∀ m a, f ∣ g ^ m * a → f ∣ a := by
    intro m
    induction m with
    | zero => intro a h; simpa using h
    | succ m ih => intro a h; exact ih a (hfg _ (by rwa [pow_succ', mul_assoc] at h))
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    obtain ⟨b, rfl⟩ := h1 m a ((dvd_pow_self f n.succ_ne_zero).trans h)
    rw [pow_succ', mul_left_comm] at h
    rw [pow_succ']
    exact mul_dvd_mul_left f (ih b ((mul_dvd_mul_iff_left hf).mp h))

/-- A function that divides powers of `h * f` and `h * g`, for coprime `f` and `g`, divides a power
of `h`. -/
theorem exists_dvd_pow_of_coprime {Z : Type*} [CommRing Z] [IsDomain Z] {d h f g : Z} (hf : f ≠ 0)
    (hfg : ∀ a, f ∣ g * a → f ∣ a) (h1 : ∃ n, d ∣ (h * f) ^ n) (h2 : ∃ n, d ∣ (h * g) ^ n) :
    ∃ n, d ∣ h ^ n := by
  by_cases hh : h = 0
  · exact ⟨1, by simp [hh]⟩
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  obtain ⟨u, hu⟩ := hn.trans (pow_dvd_pow _ (Nat.le_add_right n m))
  obtain ⟨v, hv⟩ := hm.trans (pow_dvd_pow _ (Nat.le_add_left m n))
  have hd : d ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hu
    exact pow_ne_zero _ (mul_ne_zero hh hf) hu
  have key : g ^ (n + m) * u = f ^ (n + m) * v := by
    refine mul_left_cancel₀ hd ?_
    rw [mul_left_comm, ← hu, mul_left_comm, ← hv]
    ring
  obtain ⟨w, rfl⟩ := pow_dvd_of_pow_dvd_pow_mul hf hfg _ _ u ⟨v, key⟩
  refine ⟨n + m, w, mul_left_cancel₀ (pow_ne_zero (n + m) hf) ?_⟩
  rw [mul_left_comm, ← hu]
  ring

variable {K Z A n ι : Type*} [Field K] [CommRing Z] [Ring A] [Algebra Z A] [Fintype n]
  [DecidableEq n]

variable (A n) in
/-- An algebra over a commutative ring maps onto the matrices over a point of the ring. -/
def HasMatrixPoint (x : Z →+* K) : Prop :=
  ∃ ρ : A →+* Matrix n n K, Function.Surjective ρ ∧
    ∀ z, ρ (algebraMap Z A z) = Matrix.scalar n (x z)

variable [Fintype ι] {a : ι → A} (ha : Submodule.span Z (Set.range a) = ⊤)
  (hcard : Fintype.card ι = Fintype.card n ^ 2)

include ha hcard

/-- A spanning family of the right number of elements becomes a basis of the matrices. -/
theorem exists_basis_matrix {x : Z →+* K} {ρ : A →+* Matrix n n K} (hρ : Function.Surjective ρ)
    (hx : ∀ z, ρ (algebraMap Z A z) = Matrix.scalar n (x z)) :
    ∃ c : Module.Basis ι K (Matrix n n K), ∀ i, ρ (a i) = c i := by
  refine ⟨basisOfTopLeSpanOfCardEqFinrank (fun i => ρ (a i)) ?_ ?_, fun i => by
    rw [coe_basisOfTopLeSpanOfCardEqFinrank]⟩
  · rintro y -
    obtain ⟨y, rfl⟩ := hρ y
    have hy : y ∈ Submodule.span Z (Set.range a) := ha ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy =>
      rw [Algebra.smul_def, map_mul, hx, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
      exact Submodule.smul_mem _ _ hy
  · rw [hcard, Module.finrank_matrix, Module.finrank_self, mul_one, sq]

variable [IsAlgClosed K] [IsDomain Z] [Algebra K Z] [Algebra.FiniteType K Z]

/-- If the algebra maps onto the matrices at the points where one function does not vanish, then a
spanning family of the right number of elements is a basis. -/
theorem linearIndependent_of_hasMatrixPoint {h : Z} (hh : h ≠ 0)
    (H : ∀ x : Z →ₐ[K] K, x h ≠ 0 → HasMatrixPoint A n (x : Z →+* K)) :
    LinearIndependent Z a := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hdvd := exists_dvd_pow (K := K) (d := 0) (h := c i * h) fun x _ => by
    by_cases hx : x h = 0
    · rw [map_mul, hx, mul_zero]
    obtain ⟨ρ, hρ, hρx⟩ := H x hx
    obtain ⟨b, hb⟩ := exists_basis_matrix ha hcard hρ hρx
    have h0 : ∑ j, x (c j) • b j = 0 := by
      rw [← map_zero ρ, ← hc, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def (c j), map_mul, hρx, hb, Matrix.scalar_apply,
        ← Matrix.smul_eq_diagonal_mul]
      rfl
    rw [map_mul, Fintype.linearIndependent_iff.mp b.linearIndependent _ h0 i, zero_mul]
  obtain ⟨m, hm⟩ := hdvd
  by_contra hi
  exact pow_ne_zero m (mul_ne_zero hi hh) (zero_dvd_iff.mp hm)

omit [IsDomain Z] in
/-- If the algebra maps onto the matrices at the points where one function does not vanish, then
the determinant of the products of three basis elements divides a power of this function. -/
theorem det_dvd_pow_of_hasMatrixPoint [Nonempty n] [DecidableEq ι] (b : Module.Basis ι Z A)
    (hb : ∀ i, b i = a i) {h : Z}
    (H : ∀ x : Z →ₐ[K] K, x h ≠ 0 → HasMatrixPoint A n (x : Z →+* K)) :
    ∃ m, (sandwichMatrix b).det ∣ h ^ m := by
  refine exists_dvd_pow (K := K) fun x hx => by_contra fun hxh => ?_
  obtain ⟨ρ, hρ, hρx⟩ := H x hxh
  obtain ⟨c, hc⟩ := exists_basis_matrix ha hcard hρ hρx
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (hcard ▸ pow_pos Fintype.card_pos 2)
  have hdet := (isAzumaya_iff_isUnit_det c).mp (IsAzumaya.matrix K n)
  rw [sandwichMatrix_map (x : Z →+* K) ρ hρx b c fun i => by rw [hb, hc]] at hdet
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
  exact hdet.ne_zero hx

/-- **Azumaya algebras from representations in codimension one.**  Let an algebra over a domain of
finite type over an algebraically closed field be spanned by `m ^ 2` elements and map onto the
`m × m` matrices at the points where `h` and one of two coprime functions do not vanish.  Then it is
an Azumaya algebra wherever `h` is a unit. -/
theorem isAzumaya_tensor_of_hasMatrixPoint [Nonempty n] {h f g : Z} (hh : h ≠ 0) (hf : f ≠ 0)
    (hfg : ∀ c, f ∣ g * c → f ∣ c)
    (H : ∀ x : Z →ₐ[K] K, x h ≠ 0 → x f ≠ 0 ∨ x g ≠ 0 → HasMatrixPoint A n (x : Z →+* K))
    (S : Type*) [CommRing S] [Algebra Z S] (hS : IsUnit (algebraMap Z S h)) :
    IsAzumaya S (S ⊗[Z] A) := by
  classical
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (hcard ▸ pow_pos Fintype.card_pos 2)
  have H1 : ∀ x : Z →ₐ[K] K, x (h * f) ≠ 0 → HasMatrixPoint A n (x : Z →+* K) := fun x hx => by
    rw [map_mul] at hx
    exact H x (left_ne_zero_of_mul hx) (.inl (right_ne_zero_of_mul hx))
  have H2 : ∀ x : Z →ₐ[K] K, x (h * g) ≠ 0 → HasMatrixPoint A n (x : Z →+* K) := fun x hx => by
    rw [map_mul] at hx
    exact H x (left_ne_zero_of_mul hx) (.inr (right_ne_zero_of_mul hx))
  let b : Module.Basis ι Z A :=
    .mk (linearIndependent_of_hasMatrixPoint ha hcard (mul_ne_zero hh hf) H1) ha.ge
  have hb : ∀ i, b i = a i := fun i => by simp [b]
  obtain ⟨m, hm⟩ := exists_dvd_pow_of_coprime hf hfg
    (det_dvd_pow_of_hasMatrixPoint ha hcard b hb H1)
    (det_dvd_pow_of_hasMatrixPoint ha hcard b hb H2)
  refine isAzumaya_tensor_of_isUnit b S (isUnit_of_dvd_unit (map_dvd _ hm) ?_)
  rw [map_pow]
  exact hS.pow m

/-- If an algebra over an integrally closed domain of finite type over an algebraically closed field
is spanned by `m ^ 2` elements and maps onto the `m × m` matrices at the points where one function
does not vanish, then its centre is the domain. -/
theorem mem_range_algebraMap_of_hasMatrixPoint [Nonempty n] [IsIntegrallyClosed Z] {h : Z}
    (hh : h ≠ 0) (H : ∀ x : Z →ₐ[K] K, x h ≠ 0 → HasMatrixPoint A n (x : Z →+* K)) {c : A}
    (hc : ∀ y, y * c = c * y) : c ∈ Set.range (algebraMap Z A) := by
  classical
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (hcard ▸ pow_pos Fintype.card_pos 2)
  let b : Module.Basis ι Z A := .mk (linearIndependent_of_hasMatrixPoint ha hcard hh H) ha.ge
  have hb : ∀ i, b i = a i := fun i => by simp [b]
  obtain ⟨m, hm⟩ := det_dvd_pow_of_hasMatrixPoint ha hcard b hb H
  have hA : IsAzumaya (FractionRing Z) (FractionRing Z ⊗[Z] A) := by
    refine isAzumaya_tensor_of_isUnit b _ (isUnit_of_dvd_unit (map_dvd _ hm) ?_)
    rw [map_pow]
    exact (IsUnit.mk0 _ (by simpa using hh)).pow m
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have hcen : (1 : FractionRing Z) ⊗ₜ[Z] c ∈
      Subalgebra.center (FractionRing Z) (FractionRing Z ⊗[Z] A) := by
    rw [Subalgebra.mem_center_iff]
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul r y => simp [hc]
    | add y z hy hz => rw [add_mul, mul_add, hy, hz]
  obtain ⟨q, hq⟩ := Algebra.IsCentral.mem_center_iff _ |>.mp hcen
  have hint : IsIntegral Z q := by
    have h1 : IsIntegral Z ((1 : FractionRing Z) ⊗ₜ[Z] c) :=
      (Algebra.IsIntegral.isIntegral (R := Z) c).map
        (Algebra.TensorProduct.includeRight : A →ₐ[Z] FractionRing Z ⊗[Z] A)
    rw [hq] at h1
    exact (isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective _ _)).mp h1
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨z, b.repr.injective (Finsupp.ext fun i => ?_)⟩
  have hi : algebraMap Z (FractionRing Z) (b.repr c i) =
      algebraMap Z (FractionRing Z) (z * b.repr 1 i) := by
    simpa [Algebra.TensorProduct.algebraMap_apply, Algebra.smul_def] using
      congrArg (fun y => (Algebra.TensorProduct.basis (FractionRing Z) b).repr y i) hq
  rw [IsFractionRing.injective Z (FractionRing Z) hi, Algebra.algebraMap_eq_smul_one, map_smul]
  rfl

end Points

end FurtherTheory.QuiverAzumaya
