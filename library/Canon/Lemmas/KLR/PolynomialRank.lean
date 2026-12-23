import Canon.Lemmas.GradedModule.HomogeneousBasis
import Canon.Lemmas.KLR.GrothendieckRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The graded rank over a polynomial ring of modules over `R(ν)`

Let `Φ : k[x_s] → R(ν)` be a homomorphism from a polynomial ring over a field `k` that sends the
variables to elements of one positive degree `w`, such that `R(ν)` is free of finite rank as a
module over the polynomial ring through left multiplication (as for `R(i) = k[x]`, and for
`R(2i)`, which is free of rank two over the polynomials in the two dots). Then a finitely
generated graded projective module `X` over `R(ν)` is finitely generated and projective over the
polynomial ring, and so has a finite basis of homogeneous elements over it
(`KLRAlgebra.exists_isPolyBasis`): every element is `∑ⱼ Φ(zⱼ) bⱼ` for exactly one family of
polynomials `z`. The number of basis elements of each degree does not depend on the basis
(`KLRAlgebra.IsPolyBasis.sum_T_eq`), so the graded rank `∑ⱼ q ^ (deg bⱼ)` is an invariant of
`X`; it is additive and compatible with shifts, and induces a linear map
`KLRAlgebra.K0.polyRank : K₀(R(ν)) → ℤ[q, q⁻¹]`.
-/

universe u v

open scoped TensorProduct DirectSum

open GradedModuleCatB KTheory KTheory.GradedK0 LaurentPolynomial

namespace KLRAlgebra

section PolyAction

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] {ν : Multiset I}
  {σ : Type} (Φ : MvPolynomial σ k →ₐ[k] KLRAlgebra Q ν) {w : ℤ}

attribute [local instance] MvPolynomial.gradedAlgebra

omit [Fact (IsHomogeneous c Q)] in
/-- A homomorphism from a polynomial ring that sends the variables to elements of degree `w`
sends a monomial of degree `e` to an element of degree `e * w`. -/
theorem map_monomial_mem_grading (hΦ : ∀ s, Φ (MvPolynomial.X s) ∈ grading c Q ν w)
    (d : σ →₀ ℕ) : Φ (MvPolynomial.monomial d 1) ∈ grading c Q ν (Finsupp.degree d * w) := by
  induction d using Finsupp.induction with
  | zero =>
    rw [map_zero, Nat.cast_zero, zero_mul]
    exact (map_one Φ).symm ▸ one_mem_grading c Q ν
  | single_add s e d _ _ ih =>
    rw [MvPolynomial.monomial_single_add, map_mul, map_pow, map_add, Finsupp.degree_single,
      Nat.cast_add, add_mul]
    refine mul_mem_grading c Q ν ?_ ih
    have h := SetLike.pow_mem_graded e (hΦ s)
    rwa [nsmul_eq_mul] at h

omit [Fact (IsHomogeneous c Q)] in
/-- A homomorphism from a polynomial ring that sends the variables to elements of degree `w`
sends a homogeneous polynomial of degree `e` to an element of degree `e * w`. -/
theorem map_mem_grading_of_isHomogeneous (hΦ : ∀ s, Φ (MvPolynomial.X s) ∈ grading c Q ν w)
    {p : MvPolynomial σ k} {e : ℕ} (hp : p.IsHomogeneous e) : Φ p ∈ grading c Q ν (e * w) := by
  rw [← MvPolynomial.support_sum_monomial_coeff p, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have h1 : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
      MvPolynomial.coeff d p • MvPolynomial.monomial d (1 : k) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have h2 : Finsupp.degree d = e := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.1 hd) (hp.coeff_eq_zero h)
  rw [h1, map_smul, ← h2]
  exact Submodule.smul_mem _ _ (map_monomial_mem_grading c Q Φ hΦ d)

/-- A homogeneous polynomial of degree `e` raises the degree of an element of a graded module by
`e * w`, when the variables act through elements of degree `w`. -/
theorem map_smul_mem_deg (hΦ : ∀ s, Φ (MvPolynomial.X s) ∈ grading c Q ν w)
    (X : GradedModuleCatB (grading c Q ν)) (e : ℕ) (n : ℤ) (p : MvPolynomial σ k) (x : X)
    (hp : p ∈ MvPolynomial.homogeneousSubmodule σ k e) (hx : x ∈ X.deg n) :
    Φ p • x ∈ X.deg (n + e * w) := by
  have h := X.smul_mem (map_mem_grading_of_isHomogeneous c Q Φ hΦ
    ((MvPolynomial.mem_homogeneousSubmodule e p).1 hp)) hx
  rwa [add_comm] at h

omit [Fact (IsHomogeneous c Q)] in
/-- A homogeneous polynomial of degree `0` over a field is zero or a unit. -/
theorem eq_zero_or_isUnit_of_isHomogeneous_zero {p : MvPolynomial σ k}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule σ k 0) : p = 0 ∨ IsUnit p := by
  have h1 : p = MvPolynomial.C (MvPolynomial.coeff 0 p) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.1
      (Nat.le_zero.1 ((MvPolynomial.mem_homogeneousSubmodule 0 p).1 hp).totalDegree_le)
  by_cases h : MvPolynomial.coeff 0 p = 0
  · exact Or.inl (by rw [h1, h, map_zero])
  · exact Or.inr (h1 ▸ (IsUnit.mk0 _ h).map MvPolynomial.C)

omit [Fact (IsHomogeneous c Q)] in
/-- The constant coefficient of a homogeneous polynomial of positive degree vanishes. -/
theorem constantCoeff_eq_zero_of_isHomogeneous {p : MvPolynomial σ k} {e : ℕ} (he : 0 < e)
    (hp : p ∈ MvPolynomial.homogeneousSubmodule σ k e) : MvPolynomial.constantCoeff p = 0 :=
  ((MvPolynomial.mem_homogeneousSubmodule e p).1 hp).coeff_eq_zero (by
    rw [map_zero]
    exact he.ne)

/-- A finite family `b` of elements of a graded module over `R(ν)`, of the degrees `δ`, is a
homogeneous basis over the polynomial ring that acts through `Φ`: every element is
`∑ⱼ Φ(zⱼ) bⱼ` for exactly one family of polynomials `z`. -/
def IsPolyBasis (X : GradedModuleCatB (grading c Q ν)) {J : Type} [Fintype J] (b : J → X)
    (δ : J → ℤ) : Prop :=
  (∀ j, b j ∈ X.deg (δ j)) ∧
    Function.Bijective (fun z : J → MvPolynomial σ k => ∑ j, Φ (z j) • b j)

/-- If `R(ν)` is free of finite rank over a polynomial ring whose variables act through elements
of one positive degree, every finitely generated graded projective module over `R(ν)` has a
finite homogeneous basis over the polynomial ring. -/
theorem exists_isPolyBasis (hΦ : ∀ s, Φ (MvPolynomial.X s) ∈ grading c Q ν w) (hw : 0 < w)
    {m : ℕ} {u : Fin m → KLRAlgebra Q ν}
    (hu : Function.Bijective (fun z : Fin m → MvPolynomial σ k => ∑ l, Φ (z l) * u l))
    (X : GradedModuleCatB (grading c Q ν)) (hX : isFGProjective (grading c Q ν) X) :
    ∃ (n : ℕ) (b : Fin n → X) (δ : Fin n → ℤ), IsPolyBasis c Q Φ X b δ := by
  classical
  let _ : Module (MvPolynomial σ k) (KLRAlgebra Q ν) :=
    Module.compHom _ (Φ : MvPolynomial σ k →+* KLRAlgebra Q ν)
  let _ : Module (MvPolynomial σ k) X :=
    Module.compHom X (Φ : MvPolynomial σ k →+* KLRAlgebra Q ν)
  have hsmulR : ∀ (p : MvPolynomial σ k) (r : KLRAlgebra Q ν), p • r = Φ p * r := fun _ _ => rfl
  have : IsScalarTower (MvPolynomial σ k) (KLRAlgebra Q ν) (KLRAlgebra Q ν) :=
    ⟨fun p r r' => mul_assoc (Φ p) r r'⟩
  have : IsScalarTower (MvPolynomial σ k) (KLRAlgebra Q ν) X :=
    ⟨fun p r x => mul_smul (Φ p) r x⟩
  let L : (Fin m → MvPolynomial σ k) →ₗ[MvPolynomial σ k] KLRAlgebra Q ν :=
    { toFun := fun z => ∑ l, Φ (z l) * u l
      map_add' := fun z z' => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun p z => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, hsmulR,
          Finset.mul_sum, mul_assoc] }
  have : Module.Free (MvPolynomial σ k) (KLRAlgebra Q ν) :=
    Module.Free.of_equiv (LinearEquiv.ofBijective L hu)
  have : Module.Finite (MvPolynomial σ k) (KLRAlgebra Q ν) := Module.Finite.of_surjective L hu.2
  have := hX.1
  have := hX.2
  have : Module.Finite (MvPolynomial σ k) X := Module.Finite.trans (KLRAlgebra Q ν) X
  have : Module.Projective (MvPolynomial σ k) X := by
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' (KLRAlgebra Q ν) X
    obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
    exact Module.Projective.of_split (g.restrictScalars (MvPolynomial σ k))
      (f.restrictScalars (MvPolynomial σ k)) (LinearMap.ext fun x => DFunLike.congr_fun hg x)
  obtain ⟨n, b, δ, hb, hbij⟩ := GradedModule.exists_homogeneous_basis_of_projective
    (MvPolynomial.homogeneousSubmodule σ k) X.deg
    (fun p hp => eq_zero_or_isUnit_of_isHomogeneous_zero hp) X.isInternal hw
    (fun e n p x hp hx => map_smul_mem_deg c Q Φ hΦ X e n p x hp hx)
  exact ⟨n, b, δ, hb, hbij⟩

namespace IsPolyBasis

variable {c Q Φ}

/-- Two homogeneous bases of a graded module over the polynomial ring have the same number of
elements of each degree. -/
theorem sum_T_eq (hΦ : ∀ s, Φ (MvPolynomial.X s) ∈ grading c Q ν w) (hw : 0 < w)
    {X : GradedModuleCatB (grading c Q ν)} {J L : Type} [Fintype J] [Fintype L] {b : J → X}
    {δ : J → ℤ} {b' : L → X} {δ' : L → ℤ} (h : IsPolyBasis c Q Φ X b δ)
    (h' : IsPolyBasis c Q Φ X b' δ') : (∑ j, T (δ j) : ℤ[T;T⁻¹]) = ∑ l, T (δ' l) := by
  classical
  let _ : Module (MvPolynomial σ k) X :=
    Module.compHom X (Φ : MvPolynomial σ k →+* KLRAlgebra Q ν)
  refine LaurentPolynomial.ext fun N => ?_
  rw [coeff_sum_T, coeff_sum_T]
  exact congrArg _ (GradedModule.card_eq_of_homogeneous_bases
    (MvPolynomial.homogeneousSubmodule σ k) X.deg
    (MvPolynomial.constantCoeff : MvPolynomial σ k →+* k)
    (fun e he p hp => constantCoeff_eq_zero_of_isHomogeneous he hp) X.isInternal hw
    (fun e n p x hp hx => map_smul_mem_deg c Q Φ hΦ X e n p x hp hx) h.1 h.2 h'.1 h'.2 N)

/-- An isomorphism of graded modules carries a homogeneous basis to a homogeneous basis. -/
theorem of_iso {X Y : GradedModuleCatB (grading c Q ν)} (e : X ≅ Y) {J : Type} [Fintype J]
    {b : J → X} {δ : J → ℤ} (h : IsPolyBasis c Q Φ X b δ) :
    IsPolyBasis c Q Φ Y (fun j => e.hom.1 (b j)) δ := by
  refine ⟨fun j => hom_mem_deg e.hom (h.1 j), ?_⟩
  have h1 : (fun z : J → MvPolynomial σ k => ∑ j, Φ (z j) • e.hom.1 (b j)) =
      linearEquivOfIso e ∘ fun z : J → MvPolynomial σ k => ∑ j, Φ (z j) • b j := by
    funext z
    simp only [Function.comp_apply, map_sum, map_smul]
    rfl
  rw [h1]
  exact (linearEquivOfIso e).bijective.comp h.2

/-- Homogeneous bases of two graded modules give a homogeneous basis of their product. -/
theorem prod {X Y : GradedModuleCatB (grading c Q ν)} {J L : Type} [Fintype J] [Fintype L]
    {b : J → X} {δ : J → ℤ} {b' : L → Y} {δ' : L → ℤ} (h : IsPolyBasis c Q Φ X b δ)
    (h' : IsPolyBasis c Q Φ Y b' δ') :
    IsPolyBasis c Q Φ (X.prod Y)
      (Sum.elim (fun j => ((b j, 0) : X × Y)) (fun l => ((0, b' l) : X × Y)))
      (Sum.elim δ δ') := by
  have hval : ∀ z : J ⊕ L → MvPolynomial σ k,
      (∑ s, Φ (z s) • Sum.elim (fun j => ((b j, 0) : X × Y)) (fun l => ((0, b' l) : X × Y)) s :
        X × Y) = (∑ j, Φ (z (Sum.inl j)) • b j, ∑ l, Φ (z (Sum.inr l)) • b' l) := fun z => by
    rw [Fintype.sum_sum_type]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  refine ⟨?_, fun z z' hzz => ?_, fun x => ?_⟩
  · rintro (j | l)
    · exact ⟨h.1 j, (Y.deg _).zero_mem⟩
    · exact ⟨(X.deg _).zero_mem, h'.1 l⟩
  · have hzz' := (hval z).symm.trans (hzz.trans (hval z'))
    have h1 := h.2.1 (congrArg Prod.fst hzz')
    have h2 := h'.2.1 (congrArg Prod.snd hzz')
    funext s
    rcases s with j | l
    · exact congrFun h1 j
    · exact congrFun h2 l
  · obtain ⟨zx, hzx⟩ := h.2.2 x.1
    obtain ⟨zy, hzy⟩ := h'.2.2 x.2
    exact ⟨Sum.elim zx zy, (hval _).trans (Prod.ext hzx hzy)⟩

/-- A homogeneous basis of a graded module is one of its shift, with the degrees shifted. -/
theorem shift (a : ℤ) {X : GradedModuleCatB (grading c Q ν)} {J : Type} [Fintype J] {b : J → X}
    {δ : J → ℤ} (h : IsPolyBasis c Q Φ X b δ) :
    IsPolyBasis c Q Φ (X.shift a) b (fun j => δ j + a) :=
  ⟨fun j => by
    change b j ∈ X.deg (δ j + a - a)
    rw [add_sub_cancel_right]
    exact h.1 j, h.2⟩

end IsPolyBasis

section Rank

variable (hΦ : ∀ s, Φ (MvPolynomial.X s) ∈ grading c Q ν w) (hw : 0 < w) {m : ℕ}
  {u : Fin m → KLRAlgebra Q ν}
  (hu : Function.Bijective (fun z : Fin m → MvPolynomial σ k => ∑ l, Φ (z l) * u l))

/-- The graded rank over the polynomial ring of a finitely generated graded projective module
over `R(ν)`: the sum of `q ^ (deg bⱼ)` over a homogeneous basis. -/
noncomputable def polyRankOf (P : (isFGProjective (grading c Q ν)).FullSubcategory) :
    ℤ[T;T⁻¹] :=
  ∑ j, T ((exists_isPolyBasis c Q Φ hΦ hw hu P.obj P.property).choose_spec.choose_spec.choose j)

/-- The graded rank is `∑ⱼ q ^ (δ j)` for every homogeneous basis of degrees `δ`. -/
theorem polyRankOf_eq (P : (isFGProjective (grading c Q ν)).FullSubcategory) {J : Type}
    [Fintype J] {b : J → P.obj} {δ : J → ℤ} (h : IsPolyBasis c Q Φ P.obj b δ) :
    polyRankOf c Q Φ hΦ hw hu P = ∑ j, T (δ j) :=
  IsPolyBasis.sum_T_eq hΦ hw
    (exists_isPolyBasis c Q Φ hΦ hw hu P.obj P.property).choose_spec.choose_spec.choose_spec h

namespace K0

/-- The graded rank over the polynomial ring, as a homomorphism of groups on `K₀(R(ν))`. -/
noncomputable def polyRankHom : K₀ c Q ν →+ ℤ[T;T⁻¹] :=
  GradedK0.lift (polyRankOf c Q Φ hΦ hw hu)
    (fun P P' ⟨e⟩ => by
      obtain ⟨n, b, δ, hb⟩ := exists_isPolyBasis c Q Φ hΦ hw hu P.obj P.property
      rw [polyRankOf_eq c Q Φ hΦ hw hu P hb, polyRankOf_eq c Q Φ hΦ hw hu P' (hb.of_iso e)])
    (fun P P' => by
      obtain ⟨n, b, δ, hb⟩ := exists_isPolyBasis c Q Φ hΦ hw hu P.obj P.property
      obtain ⟨n', b', δ', hb'⟩ := exists_isPolyBasis c Q Φ hΦ hw hu P'.obj P'.property
      rw [polyRankOf_eq c Q Φ hΦ hw hu P hb, polyRankOf_eq c Q Φ hΦ hw hu P' hb',
        polyRankOf_eq c Q Φ hΦ hw hu (fgProd P P') (hb.prod hb'), Fintype.sum_sum_type]
      rfl)

theorem polyRankHom_of (P : (isFGProjective (grading c Q ν)).FullSubcategory) {J : Type}
    [Fintype J] {b : J → P.obj} {δ : J → ℤ} (h : IsPolyBasis c Q Φ P.obj b δ) :
    polyRankHom c Q Φ hΦ hw hu (SplitK0.of P) = ∑ j, T (δ j) :=
  (GradedK0.lift_of _ _ _ P).trans (polyRankOf_eq c Q Φ hΦ hw hu P h)

theorem polyRankHom_T_smul (a : ℤ) (x : K₀ c Q ν) :
    polyRankHom c Q Φ hΦ hw hu ((T a : ℤ[T;T⁻¹]) • x) = T a * polyRankHom c Q Φ hΦ hw hu x := by
  have h : (polyRankHom c Q Φ hΦ hw hu).comp
      (DistribSMul.toAddMonoidHom (K₀ c Q ν) (T a : ℤ[T;T⁻¹])) =
      (AddMonoidHom.mulLeft (T a)).comp (polyRankHom c Q Φ hΦ hw hu) :=
    GradedK0.hom_ext fun P => by
      obtain ⟨n, b, δ, hb⟩ := exists_isPolyBasis c Q Φ hΦ hw hu P.obj P.property
      change polyRankHom c Q Φ hΦ hw hu ((T a : ℤ[T;T⁻¹]) • SplitK0.of P) =
        T a * polyRankHom c Q Φ hΦ hw hu (SplitK0.of P)
      rw [T_smul_of, polyRankHom_of c Q Φ hΦ hw hu P hb,
        polyRankHom_of c Q Φ hΦ hw hu (fgShift a P) (hb.shift a), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_comm, T_add]
  exact DFunLike.congr_fun h x

/-- The graded rank over the polynomial ring, linear over `ℤ[q, q⁻¹]`: the class of a module
goes to `∑ⱼ q ^ (deg bⱼ)` for a homogeneous basis `b` of the module over the polynomial
ring. -/
noncomputable def polyRank : K₀ c Q ν →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  { polyRankHom c Q Φ hΦ hw hu with
    map_smul' := fun r x => by
      change polyRankHom c Q Φ hΦ hw hu (r • x) = r * polyRankHom c Q Φ hΦ hw hu x
      induction r using LaurentPolynomial.induction_on' with
      | add p q hp hq => rw [add_smul, map_add, hp, hq, add_mul]
      | C_mul_T n a =>
        rw [mul_smul, GradedK0.C_smul, map_zsmul, polyRankHom_T_smul, zsmul_eq_mul, mul_assoc]
        simp }

/-- The graded rank of the class of a module with a homogeneous basis of degrees `δ`. -/
theorem polyRank_of (X : GradedModuleCatB (grading c Q ν))
    (hX : isFGProjective (grading c Q ν) X) {J : Type} [Fintype J] {b : J → X} {δ : J → ℤ}
    (h : IsPolyBasis c Q Φ X b δ) :
    polyRank c Q Φ hΦ hw hu (GradedK0.of X hX) = ∑ j, T (δ j) :=
  polyRankHom_of c Q Φ hΦ hw hu ⟨X, hX⟩ h

end K0

end Rank

end PolyAction

end KLRAlgebra
