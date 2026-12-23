import Canon.Lemmas.Links.Proofs.MatrixFactorization.HomogeneousHomotopy
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.MatrixFactorization.Homotopy

/-!
# Homotopies of matrix factorizations

`MatrixFactorization.homotopic` relates maps of matrix factorizations `M⁰ ⇄ M¹` over a ring.
`Canon.LinkHomology.KhovanovRozansky.MatrixFactorization.homotopic` relates maps of graded matrix
factorizations over a ring of polynomials; there a factorization is one module with a grading by the
integers and one by parity, and a homotopy has to be homogeneous. The functor that takes such a
factorization to its even and its odd part preserves and reflects homotopy.

The graded factorizations themselves are those of `GradedMatrixFactorization`, for the grading in
which every variable has degree two: taking the even and the odd part is an equivalence of
categories, and it does not change the homotopies either.

## Main results

* `Published.Links.Factorization.split`: the functor that takes a graded factorization to its even
  and its odd part, an equivalence.
* `Published.Links.Factorization.homotopic_split_iff`: it identifies the homotopies of
  `GradedMatrixFactorization`.
* `Published.Links.Factorization.homotopic_iff`: the homotopies are those of `MatrixFactorization`.
-/

noncomputable section

open CategoryTheory
open Canon.LinkHomology.KhovanovRozansky (GradedFreeModule)
open Canon.LinkHomology.KhovanovRozansky.GradedFreeModule (IsHomogeneousMap)

namespace Published.Links.Factorization

variable {σ : Type}

section Parts

/-- The elements of parity `p` of a free module that is graded by parity. -/
def part (M : GradedFreeModule σ) (p : ZMod 2) : Submodule (MvPolynomial σ ℚ) M.Carrier :=
  (Finsupp.supported (MvPolynomial σ ℚ) (MvPolynomial σ ℚ) {i | M.parity i = p}).comap
    M.basis.repr.toLinearMap

variable {M N : GradedFreeModule σ} {p : ZMod 2}

/-- The coordinates of an element of parity `p` at the other basis vectors are zero. -/
theorem mem_part_iff {v : M.Carrier} :
    v ∈ part M p ↔ ∀ i, M.parity i ≠ p → M.basis.repr v i = 0 := by
  rw [part, Submodule.mem_comap, Finsupp.mem_supported']
  rfl

variable (M p) in
/-- The elements of parity `p` have a basis, the basis vectors of parity `p`. -/
def partBasis : Module.Basis {i // M.parity i = p} (MvPolynomial σ ℚ) (part M p) :=
  .ofRepr ((M.basis.repr.ofSubmodule' _).trans (Finsupp.supportedEquivFinsupp _))

/-- The coordinates of an element of parity `p`. -/
theorem partBasis_repr (v : part M p) (i : {i // M.parity i = p}) :
    (partBasis M p).repr v i = M.basis.repr v i :=
  rfl

/-- The basis vectors of the elements of parity `p`. -/
theorem partBasis_apply (i : {i // M.parity i = p}) :
    (partBasis M p i : M.Carrier) = M.basis i := by
  refine M.basis.repr.injective (Finsupp.ext fun j => ?_)
  classical
  by_cases hj : M.parity j = p
  · rw [← partBasis_repr (partBasis M p i) ⟨j, hj⟩, Module.Basis.repr_self, Module.Basis.repr_self,
      Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr Subtype.ext_iff rfl rfl
  · rw [mem_part_iff.1 (partBasis M p i).2 j hj, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne fun h : j = i => hj (h ▸ i.2)]

variable (M) in
/-- Every element is the sum of an even one and an odd one, in one way. -/
theorem isCompl_part : IsCompl (part M 0) (part M 1) := by
  have h : IsCompl {i | M.parity i = 0} {i | M.parity i = 1} := by
    have h01 : ∀ x : ZMod 2, x = 1 ↔ x ≠ 0 := by decide
    simp_rw [h01]
    exact isCompl_compl
  exact (Submodule.orderIsoMapComap M.basis.repr).symm.isCompl
    ⟨Finsupp.disjoint_supported_supported h.1, Finsupp.codisjoint_supported_supported h.2⟩

/-- A homogeneous map of parity `q` carries the elements of parity `p` to elements of parity
`p + q`. -/
theorem map_mem_part {f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier} {k : ℤ} {q r : ZMod 2}
    (hf : IsHomogeneousMap f k q) (hr : p + q = r) {v : M.Carrier} (hv : v ∈ part M p) :
    f v ∈ part N r := by
  suffices h : ∀ v : part M p, f v ∈ part N r from h ⟨v, hv⟩
  intro v
  induction v using free_induction (partBasis M p) with
  | h0 => exact (map_zero f).symm ▸ zero_mem _
  | hadd v v' hv hv' => exact (map_add f (v : M.Carrier) v').symm ▸ add_mem hv hv'
  | hsmul a i =>
    rw [Submodule.coe_smul, map_smul, partBasis_apply]
    refine Submodule.smul_mem _ a (mem_part_iff.2 fun j hj => MvPolynomial.ext _ _ fun m => ?_)
    by_contra h
    exact hj (((hf i j m h).1.trans (congrArg (· + q) i.2)).trans hr)

end Parts

section Degrees

variable (σ) in
/-- The polynomials of a given degree, when every variable has degree two. -/
abbrev evenGrading : ℤ → Submodule ℚ (MvPolynomial σ ℚ) :=
  MvPolynomial.positiveGrading ℚ fun _ => 2

variable (σ) in
/-- The polynomials form a graded ring in which every variable has degree two. -/
@[instance_reducible]
def evenGradedRing : GradedRing (evenGrading σ) :=
  MvPolynomial.weightedGradedAlgebra ℚ _

attribute [local instance] evenGradedRing

/-- A polynomial has degree `k` when its monomials have half that degree in the usual sense. -/
theorem mem_evenGrading_iff {k : ℤ} {a : MvPolynomial σ ℚ} :
    a ∈ evenGrading σ k ↔ ∀ m, a.coeff m ≠ 0 → 2 * (m.degree : ℤ) = k := by
  have h (m : σ →₀ ℕ) : Finsupp.weight (fun _ : σ => (((2 : ℕ+) : ℕ) : ℤ)) m = 2 * m.degree := by
    rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule, MvPolynomial.IsWeightedHomogeneous]
  simp_rw [h]

variable {M N : GradedFreeModule σ} {p q r : ZMod 2} {k : ℤ}

/-- The restriction of a homogeneous map to the elements of one parity is homogeneous. -/
theorem restrict_isHomogeneous {f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier}
    (hf : IsHomogeneousMap f k q) (hr : p + q = r) :
    (f.restrict fun _ => map_mem_part hf hr).IsHomogeneous (evenGrading σ) (partBasis M p)
      (fun i => M.degree i) (partBasis N r) (fun i => N.degree i) k := by
  refine (isHomogeneous_iff _).2 fun i j => mem_evenGrading_iff.2 fun m hm => ?_
  rw [partBasis_repr, LinearMap.coe_restrict_apply, partBasis_apply] at hm
  exact eq_sub_of_add_eq (hf i j m hm).2

/-- The linear map that two linear maps on the even and on the odd elements form. -/
def glue (φ₀ : part M 0 →ₗ[MvPolynomial σ ℚ] part N q)
    (φ₁ : part M 1 →ₗ[MvPolynomial σ ℚ] part N r) :
    M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier :=
  LinearMap.ofIsCompl (isCompl_part M) ((part N q).subtype ∘ₗ φ₀) ((part N r).subtype ∘ₗ φ₁)

/-- The map that two maps form, on the even elements. -/
theorem glue_even (φ₀ : part M 0 →ₗ[MvPolynomial σ ℚ] part N q)
    (φ₁ : part M 1 →ₗ[MvPolynomial σ ℚ] part N r) (v : part M 0) : glue φ₀ φ₁ v = φ₀ v :=
  LinearMap.ofIsCompl_apply_left ..

/-- The map that two maps form, on the odd elements. -/
theorem glue_odd (φ₀ : part M 0 →ₗ[MvPolynomial σ ℚ] part N q)
    (φ₁ : part M 1 →ₗ[MvPolynomial σ ℚ] part N r) (v : part M 1) : glue φ₀ φ₁ v = φ₁ v :=
  LinearMap.ofIsCompl_apply_right ..

/-- The matrix of a homogeneous map between the elements of given parities. -/
theorem parity_degree_of_coeff_ne_zero {φ : part M p →ₗ[MvPolynomial σ ℚ] part N q}
    (hφ : φ.IsHomogeneous (evenGrading σ) (partBasis M p) (fun i => M.degree i) (partBasis N q)
      (fun i => N.degree i) k) {i : M.Index} (hi : M.parity i = p) {j : N.Index} {m : σ →₀ ℕ}
    (hm : (N.basis.repr (φ (partBasis M p ⟨i, hi⟩)) j).coeff m ≠ 0) :
    N.parity j = q ∧ 2 * (m.degree : ℤ) + N.degree j = M.degree i + k := by
  have hj : N.parity j = q := by
    by_contra hj
    rw [mem_part_iff.1 (φ (partBasis M p ⟨i, hi⟩)).2 j hj] at hm
    exact hm (MvPolynomial.coeff_zero m)
  exact ⟨hj, add_eq_of_eq_sub
    (mem_evenGrading_iff.1 ((isHomogeneous_iff _).1 hφ ⟨i, hi⟩ ⟨j, hj⟩) m hm)⟩

/-- Homogeneous maps on the even and on the odd elements form a homogeneous map. -/
theorem glue_isHomogeneousMap {φ₀ : part M 0 →ₗ[MvPolynomial σ ℚ] part N q}
    {φ₁ : part M 1 →ₗ[MvPolynomial σ ℚ] part N r} (hr : 1 + q = r)
    (h₀ : φ₀.IsHomogeneous (evenGrading σ) (partBasis M 0) (fun i => M.degree i) (partBasis N q)
      (fun i => N.degree i) k)
    (h₁ : φ₁.IsHomogeneous (evenGrading σ) (partBasis M 1) (fun i => M.degree i) (partBasis N r)
      (fun i => N.degree i) k) :
    IsHomogeneousMap (glue φ₀ φ₁) k q := fun i j m hm => by
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  obtain hi | hi := h01 (M.parity i)
  · rw [← partBasis_apply ⟨i, hi⟩, glue_even] at hm
    rw [hi, zero_add]
    exact parity_degree_of_coeff_ne_zero h₀ hi hm
  · rw [← partBasis_apply ⟨i, hi⟩, glue_odd] at hm
    rw [hi, hr]
    exact parity_degree_of_coeff_ne_zero h₁ hi hm

end Degrees

section Functor

attribute [local instance] evenGradedRing

variable {n : ℕ} {w : MvPolynomial σ ℚ}

/-- The even and the odd part of a graded factorization, with the differential between them. -/
def splitObj (M : Canon.LinkHomology.KhovanovRozansky.MatrixFactorization n w) :
    GradedMatrixFactorization.{0} (evenGrading σ) (n + 1) w where
  X₀ := ModuleCat.of _ (part M.toGradedFreeModule 0)
  X₁ := ModuleCat.of _ (part M.toGradedFreeModule 1)
  d₀ := M.differential.restrict fun _ => map_mem_part M.differential_isHomogeneous (zero_add 1)
  d₁ := M.differential.restrict fun _ =>
    map_mem_part M.differential_isHomogeneous (CharTwo.add_self_eq_zero 1)
  d₁_comp_d₀ := LinearMap.ext fun v => Subtype.ext (M.differential_sq v)
  d₀_comp_d₁ := LinearMap.ext fun v => Subtype.ext (M.differential_sq v)
  ι₀ := {i // M.parity i = 0}
  ι₁ := {i // M.parity i = 1}
  basis₀ := partBasis M.toGradedFreeModule 0
  basis₁ := partBasis M.toGradedFreeModule 1
  deg₀ i := M.degree i
  deg₁ i := M.degree i
  d₀_isHomogeneous := restrict_isHomogeneous M.differential_isHomogeneous (zero_add 1)
  d₁_isHomogeneous :=
    restrict_isHomogeneous M.differential_isHomogeneous (CharTwo.add_self_eq_zero 1)

/-- The restrictions of a map of graded factorizations to the even and to the odd parts. -/
def splitMap {M N : Canon.LinkHomology.KhovanovRozansky.MatrixFactorization n w} (f : M ⟶ N) :
    splitObj M ⟶ splitObj N :=
  ⟨{ f₀ := f.1.restrict fun _ => map_mem_part f.2.1 (add_zero 0)
     f₁ := f.1.restrict fun _ => map_mem_part f.2.1 (add_zero 1)
     comm₀ := LinearMap.ext fun v : part M.toGradedFreeModule 0 =>
      Subtype.ext (LinearMap.congr_fun f.2.2 v).symm
     comm₁ := LinearMap.ext fun v : part M.toGradedFreeModule 1 =>
      Subtype.ext (LinearMap.congr_fun f.2.2 v).symm },
    restrict_isHomogeneous f.2.1 (add_zero 0), restrict_isHomogeneous f.2.1 (add_zero 1)⟩

variable (n w) in
/-- The functor that takes a graded factorization to its even and its odd part. -/
def split : Canon.LinkHomology.KhovanovRozansky.MatrixFactorization n w ⥤
    GradedMatrixFactorization.{0} (evenGrading σ) (n + 1) w where
  obj := splitObj
  map := splitMap

/-- A linear map is determined by its values on the even and on the odd elements. -/
theorem ext_part {M N : GradedFreeModule σ} {f g : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier}
    (h₀ : ∀ v : part M 0, f v = g v) (h₁ : ∀ v : part M 1, f v = g v) : f = g :=
  LinearMap.ext fun v => by
    obtain ⟨v₀, v₁, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl (isCompl_part M) v
    rw [map_add, map_add, h₀, h₁]

variable {M N : Canon.LinkHomology.KhovanovRozansky.MatrixFactorization n w}

instance : (split n w).Faithful where
  map_injective {M N f g} h := by
    have h₀ := congrArg (fun f : splitObj M ⟶ splitObj N => f.1.f₀) h
    have h₁ := congrArg (fun f : splitObj M ⟶ splitObj N => f.1.f₁) h
    exact Subtype.ext (ext_part (fun v => congrArg Subtype.val (LinearMap.congr_fun h₀ v))
      fun v => congrArg Subtype.val (LinearMap.congr_fun h₁ v))

instance : (split n w).Full where
  map_surjective {M N} f := by
    let φ₀ : part M.toGradedFreeModule 0 →ₗ[MvPolynomial σ ℚ] part N.toGradedFreeModule 0 := f.1.f₀
    let φ₁ : part M.toGradedFreeModule 1 →ₗ[MvPolynomial σ ℚ] part N.toGradedFreeModule 1 := f.1.f₁
    have hc₀ (v : part M.toGradedFreeModule 0) :
        N.differential (φ₀ v) = φ₁ ((splitObj M).d₀ v) :=
      congrArg Subtype.val (LinearMap.congr_fun f.1.comm₀ v).symm
    have hc₁ (v : part M.toGradedFreeModule 1) :
        N.differential (φ₁ v) = φ₀ ((splitObj M).d₁ v) :=
      congrArg Subtype.val (LinearMap.congr_fun f.1.comm₁ v).symm
    refine ⟨⟨glue φ₀ φ₁, glue_isHomogeneousMap (add_zero 1) f.2.1 f.2.2,
      ext_part (fun v => ?_) fun v => ?_⟩, Subtype.ext (Duplex.Hom.ext ?_ ?_)⟩
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, glue_even, hc₀]
      exact (glue_odd φ₀ φ₁ ((splitObj M).d₀ v)).symm
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, glue_odd, hc₁]
      exact (glue_even φ₀ φ₁ ((splitObj M).d₁ v)).symm
    · exact LinearMap.ext fun v => Subtype.ext (glue_even φ₀ φ₁ v)
    · exact LinearMap.ext fun v => Subtype.ext (glue_odd φ₀ φ₁ v)

/-- Two maps of graded factorizations are homotopic exactly when their restrictions to the even and
to the odd parts are homotopic in the sense of `GradedMatrixFactorization.homotopic`. -/
theorem homotopic_split_iff (f g : M ⟶ N) :
    GradedMatrixFactorization.homotopic ((split n w).map f) ((split n w).map g) ↔
      Canon.LinkHomology.KhovanovRozansky.MatrixFactorization.homotopic n w f g := by
  constructor
  · rintro ⟨h, hh₀, hh₁⟩
    let φ₀ : part M.toGradedFreeModule 0 →ₗ[MvPolynomial σ ℚ] part N.toGradedFreeModule 1 := h.h₀
    let φ₁ : part M.toGradedFreeModule 1 →ₗ[MvPolynomial σ ℚ] part N.toGradedFreeModule 0 := h.h₁
    refine ⟨glue φ₀ φ₁, glue_isHomogeneousMap (CharTwo.add_self_eq_zero 1) hh₀ hh₁,
      ext_part (fun v => ?_) fun v => ?_⟩
    · rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, glue_even, add_comm]
      refine (congrArg Subtype.val (LinearMap.congr_fun h.eq₀ v)).trans (congrArg (· + _) ?_)
      exact (glue_odd φ₀ φ₁ ((splitObj M).d₀ v)).symm
    · rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, glue_odd, add_comm]
      refine (congrArg Subtype.val (LinearMap.congr_fun h.eq₁ v)).trans (congrArg (· + _) ?_)
      exact (glue_even φ₀ φ₁ ((splitObj M).d₁ v)).symm
  · rintro ⟨h, hh, he⟩
    refine ⟨⟨h.restrict fun _ => map_mem_part hh (zero_add 1),
      h.restrict fun _ => map_mem_part hh (CharTwo.add_self_eq_zero 1), ?_, ?_⟩,
      restrict_isHomogeneous hh (zero_add 1),
      restrict_isHomogeneous hh (CharTwo.add_self_eq_zero 1)⟩
    · exact LinearMap.ext fun v : part M.toGradedFreeModule 0 =>
        Subtype.ext ((LinearMap.congr_fun he v).trans (add_comm _ _))
    · exact LinearMap.ext fun v : part M.toGradedFreeModule 1 =>
        Subtype.ext ((LinearMap.congr_fun he v).trans (add_comm _ _))

/-- **The two notions of homotopic maps of factorizations agree**: two maps of graded factorizations
are related by `Canon.LinkHomology.KhovanovRozansky.MatrixFactorization.homotopic` exactly when
their restrictions to the even and to the odd parts are related by
`MatrixFactorization.homotopic`. -/
theorem homotopic_iff (f g : M ⟶ N) :
    Canon.LinkHomology.KhovanovRozansky.MatrixFactorization.homotopic n w f g ↔
      MatrixFactorization.homotopic ((split n w ⋙ forget (evenGrading σ) (n + 1) w).map f)
        ((split n w ⋙ forget (evenGrading σ) (n + 1) w).map g) :=
  (homotopic_split_iff f g).symm.trans (homotopic_forget_iff _ _).symm

section EssSurj

variable (X : GradedMatrixFactorization.{0} (evenGrading σ) (n + 1) w)

/-- The direct sum of the two modules of a graded factorization, graded by parity. -/
def totalModule : GradedFreeModule σ where
  Carrier := X.X₀ × X.X₁
  Index := X.ι₀ ⊕ X.ι₁
  basis := X.basis₀.prod X.basis₁
  parity := Sum.elim (fun _ => 0) fun _ => 1
  degree := Sum.elim X.deg₀ X.deg₁

variable {X} in
/-- The coordinates of a pair at the basis vectors of the first summand. -/
theorem repr_inl (v : X.X₀ × X.X₁) (i : X.ι₀) :
    (totalModule X).basis.repr v (Sum.inl i) = X.basis₀.repr v.1 i :=
  rfl

variable {X} in
/-- The coordinates of a pair at the basis vectors of the second summand. -/
theorem repr_inr (v : X.X₀ × X.X₁) (i : X.ι₁) :
    (totalModule X).basis.repr v (Sum.inr i) = X.basis₁.repr v.2 i :=
  rfl

/-- The even elements of the direct sum are the elements of the first summand. -/
theorem mem_part_zero {v : X.X₀ × X.X₁} : v ∈ part (totalModule X) 0 ↔ v.2 = 0 := by
  refine mem_part_iff.trans ⟨fun h => X.basis₁.repr.injective (Finsupp.ext fun i => ?_),
    fun h i hi => ?_⟩
  · rw [← repr_inr v i, h (Sum.inr i) one_ne_zero, map_zero, Finsupp.zero_apply]
  · obtain i | i := i
    · exact absurd rfl hi
    · rw [repr_inr, h, map_zero, Finsupp.zero_apply]

/-- The odd elements of the direct sum are the elements of the second summand. -/
theorem mem_part_one {v : X.X₀ × X.X₁} : v ∈ part (totalModule X) 1 ↔ v.1 = 0 := by
  refine mem_part_iff.trans ⟨fun h => X.basis₀.repr.injective (Finsupp.ext fun i => ?_),
    fun h i hi => ?_⟩
  · rw [← repr_inl v i, h (Sum.inl i) zero_ne_one, map_zero, Finsupp.zero_apply]
  · obtain i | i := i
    · rw [repr_inl, h, map_zero, Finsupp.zero_apply]
    · exact absurd rfl hi

/-- The two differentials form a linear map of the direct sum that is homogeneous and odd. -/
theorem isHomogeneousMap_differential : IsHomogeneousMap (M := totalModule X) (N := totalModule X)
    ((X.d₁ ∘ₗ LinearMap.snd _ X.X₀ X.X₁).prod (X.d₀ ∘ₗ LinearMap.fst _ X.X₀ X.X₁)) (n + 1) 1 := by
  rintro (i | i) (j | j) m hm
  · change (X.basis₀.repr (X.d₁ ((X.basis₀.prod X.basis₁) (Sum.inl i)).2) j).coeff m ≠ 0 at hm
    rw [Module.Basis.prod_apply_inl_snd, map_zero, map_zero] at hm
    exact absurd (MvPolynomial.coeff_zero m) hm
  · change (X.basis₁.repr (X.d₀ ((X.basis₀.prod X.basis₁) (Sum.inl i)).1) j).coeff m ≠ 0 at hm
    rw [Module.Basis.prod_apply_inl_fst] at hm
    exact ⟨(zero_add 1).symm, add_eq_of_eq_sub
      (mem_evenGrading_iff.1 ((isHomogeneous_iff _).1 X.d₀_isHomogeneous i j) m hm)⟩
  · change (X.basis₀.repr (X.d₁ ((X.basis₀.prod X.basis₁) (Sum.inr i)).2) j).coeff m ≠ 0 at hm
    rw [Module.Basis.prod_apply_inr_snd] at hm
    exact ⟨(CharTwo.add_self_eq_zero 1).symm, add_eq_of_eq_sub
      (mem_evenGrading_iff.1 ((isHomogeneous_iff _).1 X.d₁_isHomogeneous i j) m hm)⟩
  · change (X.basis₁.repr (X.d₀ ((X.basis₀.prod X.basis₁) (Sum.inr i)).1) j).coeff m ≠ 0 at hm
    rw [Module.Basis.prod_apply_inr_fst, map_zero, map_zero] at hm
    exact absurd (MvPolynomial.coeff_zero m) hm

/-- The direct sum of the two modules of a graded factorization, with the two differentials. -/
def total : Canon.LinkHomology.KhovanovRozansky.MatrixFactorization n w where
  toGradedFreeModule := totalModule X
  differential := (X.d₁ ∘ₗ LinearMap.snd _ X.X₀ X.X₁).prod (X.d₀ ∘ₗ LinearMap.fst _ X.X₀ X.X₁)
  differential_sq v :=
    Prod.ext (LinearMap.congr_fun X.d₁_comp_d₀ v.1) (LinearMap.congr_fun X.d₀_comp_d₁ v.2)
  differential_isHomogeneous := isHomogeneousMap_differential X

/-- A graded factorization consists of the even and the odd part of its direct sum. -/
def splitTotal : (split n w).obj (total X) ≅ X where
  hom := ⟨{ f₀ := LinearMap.fst _ X.X₀ X.X₁ ∘ₗ (part (totalModule X) 0).subtype
            f₁ := LinearMap.snd _ X.X₀ X.X₁ ∘ₗ (part (totalModule X) 1).subtype
            comm₀ := rfl
            comm₁ := rfl },
    fun m v hv i => by rw [add_zero]; exact hv ⟨Sum.inl i, rfl⟩,
    fun m v hv i => by rw [add_zero]; exact hv ⟨Sum.inr i, rfl⟩⟩
  inv := ⟨{ f₀ := (LinearMap.inl _ X.X₀ X.X₁).codRestrict (part (totalModule X) 0)
              fun _ => (mem_part_zero X).2 rfl
            f₁ := (LinearMap.inr _ X.X₀ X.X₁).codRestrict (part (totalModule X) 1)
              fun _ => (mem_part_one X).2 rfl
            comm₀ := LinearMap.ext fun v => Subtype.ext (Prod.ext (map_zero X.d₁).symm rfl)
            comm₁ := LinearMap.ext fun v => Subtype.ext (Prod.ext rfl (map_zero X.d₀).symm) },
    fun m v hv => by
      rintro ⟨i | i, hi⟩
      · rw [add_zero]; exact hv i
      · exact absurd hi one_ne_zero,
    fun m v hv => by
      rintro ⟨i | i, hi⟩
      · exact absurd hi zero_ne_one
      · rw [add_zero]; exact hv i⟩
  hom_inv_id := Subtype.ext (Duplex.Hom.ext
    (LinearMap.ext fun v => Subtype.ext (Prod.ext rfl ((mem_part_zero X).1 v.2).symm))
    (LinearMap.ext fun v => Subtype.ext (Prod.ext ((mem_part_one X).1 v.2).symm rfl)))
  inv_hom_id := rfl

end EssSurj

instance : (split n w).EssSurj where
  mem_essImage X := ⟨total X, ⟨splitTotal X⟩⟩

/-- **The two notions of a graded matrix factorization agree**: taking the even and the odd part is
an equivalence from `Canon.LinkHomology.KhovanovRozansky.MatrixFactorization` to
`GradedMatrixFactorization`, where every variable has degree two and the differentials have degree
`n + 1`. -/
instance isEquivalence_split : (split n w).IsEquivalence where

end Functor

end Published.Links.Factorization
