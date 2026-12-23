import Canon.KLR.GrothendieckGroup
import Canon.Lemmas.GradedModule.Examples
import Canon.Lemmas.KLR.Juxtaposition
import Canon.Lemmas.KTheory.GradedProduct
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The laws of the product on the Grothendieck groups of the algebras `R(ν)`

The products `KLRAlgebra.K0.ind` induced by induction are the only biadditive maps with the
values that define them, they are bilinear over `ℤ[q, q⁻¹]`, and they make the groups
`K₀(R(ν))` a graded monoid with unit the class of `R(0)`: associativity and the unit laws hold
as equalities in `GradedMonoid (KLRAlgebra.K₀ c Q)`, that is up to the identifications
`R((ν + ν') + ν'') = R(ν + (ν' + ν''))` and `R(0 + ν) = R(ν) = R(ν + 0)`. The file also gives the
product of two classes cut out by idempotents, the isomorphism `P_{…ij…} ≅ P_{…ji…}` for
`i · j = 0` given by a crossing (`KLRAlgebra.K0.ofMatrix_idem_swap`), and the graded rank
`KLRAlgebra.K0.rankZero` on `K₀(R(0))`, which is multiplicative and shows that the classes
`[R(0){a}]` are different. For pairwise different colours, the augmentation
`KLRAlgebra.augment` of a sequence `s` sends `1_s` to `1` and the other generators to `0`; its
graded trace shows that `P_{ij}` and `P_{ji}` have different classes when `Q_{ij}` has no
constant term (`KLRAlgebra.K0.castHom_ofMatrix_idem_append_ne`).

Over a field, the graded modules over `R(0) = k` are graded vector spaces: a finitely generated
one has a basis of homogeneous elements, its graded dimension `KLRAlgebra.gdim` is
`∑ⱼ q ^ (deg bⱼ)` for any such basis, and two of them with the same graded dimension are
isomorphic. Hence `K₀(R(0))` is free of rank one over `ℤ[q, q⁻¹]` on the class of `R(0)`
(`KLRAlgebra.K0.gdim_smul_one`), and the map `KLRAlgebra.K0.resZero`,
`x ↦ gdim x • ([R(0)] ⊗ [R(0)])`, sends the class of a module to `∑ₐ [M a] ⊗ [N a]` for every
decomposition of the module into outer tensor products `M a ⊠ N a`
(`KLRAlgebra.K0.resZero_of`). A graded module over `R(ν + 0)` is the outer tensor product of
itself, as a module over `R(ν)`, and `R(0)`, and likewise over `R(0 + ν)`
(`KLRAlgebra.exists_restriction_decomposition_right`,
`KLRAlgebra.exists_restriction_decomposition_left`).
-/

universe u v

open scoped TensorProduct

namespace IdemModule

variable {A : Type*} [Ring A] {σ : Type*} [SetLike σ A] {𝒜 : ℤ → σ}

/-- The matrix of size one with an idempotent entry is idempotent. -/
theorem single_mul_single {e : A} (he : e * e = e) :
    (Matrix.of fun _ _ : Unit => e) * (Matrix.of fun _ _ : Unit => e) =
      Matrix.of fun _ _ : Unit => e :=
  Matrix.ext fun _ _ => by simp [Matrix.mul_apply, he]

omit [Ring A] in
/-- The matrix of size one with an entry of degree `0` is homogeneous, for any shift. -/
theorem IsHomog.single {e : A} (hdeg : e ∈ 𝒜 0) (a : ℤ) :
    IsHomog 𝒜 (fun _ : Unit => a) (fun _ : Unit => a) (Matrix.of fun _ _ : Unit => e) :=
  fun _ _ => by simpa [sub_self] using hdeg

omit [Ring A] in
/-- A homogeneous matrix stays homogeneous when all shifts are raised by `a`. -/
theorem IsHomog.add_right {ι ι' : Type*} {d : ι → ℤ} {d' : ι' → ℤ} {u : Matrix ι ι' A}
    (hu : IsHomog 𝒜 d d' u) (a : ℤ) :
    IsHomog 𝒜 (fun i => d i + a) (fun j => d' j + a) u := fun i j => by
  have h := hu i j
  rwa [← add_sub_add_right_eq_sub (d i) (d' j) a] at h

end IdemModule

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k)

section Augmentation

/-- The value of a polynomial at `x = y = 0` is its constant coefficient. -/
theorem evalTwo_zero_zero (p : MvPolynomial (Fin 2) k) (e : k) :
    evalTwo p e 0 0 = p.coeff 0 * e := by
  classical
  unfold evalTwo
  rw [Finset.sum_eq_single (0 : Fin 2 →₀ ℕ)]
  · simp
  · intro m _ hm
    have h : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
      by_contra h'
      rw [not_or, not_not, not_not] at h'
      refine hm (Finsupp.ext fun x => ?_)
      fin_cases x
      · exact h'.1
      · exact h'.2
    rcases h with h | h
    · rw [zero_pow h, mul_zero, zero_mul, smul_zero]
    · rw [zero_pow h, mul_zero, smul_zero]
  · intro h
    rw [MvPolynomial.notMem_support_iff.1 h, zero_smul]

variable {ν : Multiset I} (hν : ν.Nodup) (s : Seq ν)
  (hs : ∀ a, (Q (s (lo a)) (s (hi a))).coeff 0 = 0)

open Classical in
include hν hs in
theorem augment_rel ⦃p q : FreeAlgebra k (Gen ν)⦄ (h : Rel Q ν p q) :
    FreeAlgebra.lift k (genMap (fun t : Seq ν => if t = s then (1 : k) else 0)
      (fun _ => 0) (fun _ => 0)) p =
    FreeAlgebra.lift k (genMap (fun t : Seq ν => if t = s then (1 : k) else 0)
      (fun _ => 0) (fun _ => 0)) q := by
  have inj : ∀ (t : Seq ν) (a : Fin (Multiset.card ν - 1)), t (lo a) ≠ t (hi a) := fun t a h' =>
    lo_ne_hi a (Seq.injective_of_nodup hν t h')
  have := genMap_rel Q (fun t : Seq ν => if t = s then (1 : k) else 0)
    (fun _ => 0) (fun _ => 0) 1 (fun t => by split_ifs <;> simp)
    (fun t t' h' => by
      by_cases h1 : t = s
      · rw [if_neg (show ¬ t' = s from fun h2 => h' (h1.trans h2.symm)), mul_zero]
      · rw [if_neg h1, zero_mul])
    (by rw [Finset.sum_ite_eq' Finset.univ s (fun _ => (1 : k)), if_pos (Finset.mem_univ s)])
    (fun _ _ => by rw [zero_mul, mul_zero]) (fun _ _ => by rw [zero_mul, mul_zero])
    (fun _ _ _ => rfl) (fun a t h' => absurd h' (inj t a))
    (fun a t _ => by
      rw [evalTwo_zero_zero, zero_mul, zero_mul]
      by_cases h1 : t = s
      · rw [h1, hs a, zero_mul]
      · rw [if_neg h1, mul_zero])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun a t h' => absurd h' (inj t a)) (fun a t h' => absurd h' (inj t a))
    (fun _ _ _ _ _ => rfl)
    (fun a b t h' h1 _ => by
      exfalso
      have := Seq.injective_of_nodup hν t h1
      have := congrArg Fin.val this
      simp only [lo_val, hi_val] at this
      omega) h
  simpa using this

/-- The augmentation `R(ν) → k` of a sequence `s`, for pairwise different colours, when the
polynomials `Q` of the neighbouring entries of `s` have no constant term: it sends `1_s` to
`1`, and the other idempotents, the dots and the crossings to `0`. -/
noncomputable def augment : KLRAlgebra Q ν →ₐ[k] k :=
  lift Q _ (augment_rel Q hν s hs)

open Classical in
@[simp]
theorem augment_idem (t : Seq ν) : augment Q hν s hs (idem Q t) = if t = s then 1 else 0 := by
  simp [augment, genMap]

@[simp]
theorem augment_dot (a : Fin (Multiset.card ν)) (t : Seq ν) :
    augment Q hν s hs (dot Q a t) = 0 := by
  simp [augment, genMap]

@[simp]
theorem augment_cross (a : Fin (Multiset.card ν - 1)) (t : Seq ν) :
    augment Q hν s hs (cross Q a t) = 0 := by
  simp [augment, genMap]

/-- The augmentation vanishes on the homogeneous elements of nonzero degree. -/
theorem augment_eq_zero_of_mem_grading (m : ℤ) (x : KLRAlgebra Q ν) (hm : m ≠ 0)
    (hx : x ∈ grading c Q ν m) :
    (augment Q hν s hs : KLRAlgebra Q ν →+* k) x = 0 := by
  induction hx using Submodule.span_induction with
  | mem y h =>
    obtain ⟨l, hl, rfl⟩ := h
    have h1 : ∃ g ∈ l, genDegree c g ≠ 0 := by
      by_contra h'
      refine hm (hl.symm.trans (List.sum_eq_zero fun d hd => ?_))
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hd
      by_contra h2
      exact h' ⟨g, hg, h2⟩
    obtain ⟨g, hg, hg'⟩ := h1
    change augment Q hν s hs _ = 0
    rw [map_list_prod, List.map_map]
    refine List.prod_eq_zero (List.mem_map.2 ⟨g, hg, ?_⟩)
    rcases g with t | ⟨a, t⟩ | ⟨a, t⟩
    · exact absurd rfl hg'
    · exact augment_dot Q hν s hs a t
    · exact augment_cross Q hν s hs a t
  | zero => exact map_zero _
  | add x y _ _ ihx ihy => rw [map_add, ihx, ihy, add_zero]
  | smul r x _ ih =>
    change augment Q hν s hs (r • x) = 0
    rw [map_smul, show augment Q hν s hs x = 0 from ih, smul_zero]

end Augmentation

end KLRAlgebra

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

namespace K0

open KTheory.GradedK0 IdemModule

/-- The product `K0.ind` has the values that define it. -/
theorem isInd_ind (ν ν' : Multiset I) : IsInd c Q ν ν' (ind c Q ν ν') :=
  (Exists.choose_spec (existsUnique_isInd c Q ν ν')).1

/-- A biadditive map with the values that define the product `K0.ind` is equal to it, and to
the product of Grothendieck groups induced by the juxtaposition of diagrams. -/
theorem IsInd.eq_extProd {ν ν' : Multiset I} {B : K₀ c Q ν →+ K₀ c Q ν' →+ K₀ c Q (ν + ν')}
    (hB : IsInd c Q ν ν' B) :
    B = extProd (juxtHom Q ν ν') (juxtHom_mul Q ν ν') (juxtHom_mem_grading c Q ν ν') := by
  refine hom_ext_ofMatrix fun n d p hp hd => hom_ext_ofMatrix fun n' d' p' hp' hd' => ?_
  have h := hB.2.2 (Fin n) (Fin n') d p hp hd d' p' hp' hd'
    (IdemModule.kron (juxtHom Q ν ν') p p')
    (IdemModule.Datum.idem (IdemModule.Datum.kron (juxtHom Q ν ν') (juxtHom_mul Q ν ν')
      (juxtHom_mem_grading c Q ν ν') ⟨d, p, hp, hd⟩ ⟨d', p', hp', hd'⟩))
    (IdemModule.Datum.homog (IdemModule.Datum.kron (juxtHom Q ν ν') (juxtHom_mul Q ν ν')
      (juxtHom_mem_grading c Q ν ν') ⟨d, p, hp, hd⟩ ⟨d', p', hp', hd'⟩))
    (fun _ _ => rfl)
  exact h.trans (extProd_ofIdem (juxtHom Q ν ν') (juxtHom_mul Q ν ν')
    (juxtHom_mem_grading c Q ν ν') (P := ⟨d, p, hp, hd⟩) (P' := ⟨d', p', hp', hd'⟩)).symm

/-- The product `K0.ind` is the product of Grothendieck groups induced by the juxtaposition of
diagrams. -/
theorem ind_eq_extProd (ν ν' : Multiset I) :
    ind c Q ν ν' =
      extProd (juxtHom Q ν ν') (juxtHom_mul Q ν ν') (juxtHom_mem_grading c Q ν ν') :=
  (isInd_ind c Q ν ν').eq_extProd

/-- The product `K0.ind` is linear over `ℤ[q, q⁻¹]` in the first variable. -/
theorem ind_smul_left {ν ν' : Multiset I} (r : LaurentPolynomial ℤ) (x : K₀ c Q ν)
    (y : K₀ c Q ν') : ind c Q ν ν' (r • x) y = r • ind c Q ν ν' x y := by
  rw [ind_eq_extProd]
  exact extProd_smul_left _ _ _ r x y

/-- The product `K0.ind` is linear over `ℤ[q, q⁻¹]` in the second variable. -/
theorem ind_smul_right {ν ν' : Multiset I} (r : LaurentPolynomial ℤ) (x : K₀ c Q ν)
    (y : K₀ c Q ν') : ind c Q ν ν' x (r • y) = r • ind c Q ν ν' x y := by
  rw [ind_eq_extProd]
  exact extProd_smul_right _ _ _ r x y

/-- The product `K0.ind` is associative, up to the identification of `R((ν + ν') + ν'')` with
`R(ν + (ν' + ν''))`. -/
theorem mk_ind_assoc {ν ν' ν'' : Multiset I} (x : K₀ c Q ν) (y : K₀ c Q ν') (z : K₀ c Q ν'') :
    (GradedMonoid.mk (ν + ν' + ν'') (ind c Q (ν + ν') ν'' (ind c Q ν ν' x y) z) :
        GradedMonoid (K₀ c Q)) =
      GradedMonoid.mk (ν + (ν' + ν'')) (ind c Q ν (ν' + ν'') x (ind c Q ν' ν'' y z)) := by
  have h := extProd_assoc (fun ν : Multiset I => grading c Q ν) (fun ν ν' => juxtHom Q ν ν')
    (fun ν ν' => juxtHom_mul Q ν ν') (fun ν ν' => juxtHom_mem_grading c Q ν ν')
    (fun ν ν' ν'' a b d => by
      rw [cast_eq_congr]
      exact juxt_assoc Q a b d) x y z
  rw [← ind_eq_extProd, ← ind_eq_extProd, ← ind_eq_extProd, ← ind_eq_extProd] at h
  exact (mk_castHom (fun ν : Multiset I => grading c Q ν) (add_assoc ν ν' ν'') _).symm.trans
    (congrArg (GradedMonoid.mk (ν + (ν' + ν''))) h)

/-- The class of `R(0)` is a left unit for the product `K0.ind`, up to the identification of
`R(0 + ν)` with `R(ν)`. -/
theorem mk_one_ind {ν : Multiset I} (x : K₀ c Q ν) :
    (GradedMonoid.mk (0 + ν) (ind c Q 0 ν (one c Q) x) : GradedMonoid (K₀ c Q)) =
      GradedMonoid.mk ν x := by
  have h := unitClass_extProd (fun ν : Multiset I => grading c Q ν) (fun ν ν' => juxtHom Q ν ν')
    (fun ν ν' => juxtHom_mul Q ν ν') (fun ν ν' => juxtHom_mem_grading c Q ν ν')
    (fun ν b => by
      rw [cast_eq_congr]
      exact juxt_one_tmul Q b) x
  rw [← ind_eq_extProd] at h
  exact (mk_castHom (fun ν : Multiset I => grading c Q ν) (zero_add ν) _).symm.trans
    (congrArg (GradedMonoid.mk ν) h)

/-- The class of `R(0)` is a right unit for the product `K0.ind`, up to the identification of
`R(ν + 0)` with `R(ν)`. -/
theorem mk_ind_one {ν : Multiset I} (x : K₀ c Q ν) :
    (GradedMonoid.mk (ν + 0) (ind c Q ν 0 x (one c Q)) : GradedMonoid (K₀ c Q)) =
      GradedMonoid.mk ν x := by
  have h := extProd_unitClass (fun ν : Multiset I => grading c Q ν) (fun ν ν' => juxtHom Q ν ν')
    (fun ν ν' => juxtHom_mul Q ν ν') (fun ν ν' => juxtHom_mem_grading c Q ν ν')
    (fun ν a => by
      rw [cast_eq_congr]
      exact juxt_tmul_one Q a) x
  rw [← ind_eq_extProd] at h
  exact (mk_castHom (fun ν : Multiset I => grading c Q ν) (add_zero ν) _).symm.trans
    (congrArg (GradedMonoid.mk ν) h)

/-- Multiplying both sides of an equality of graded elements by a scalar. -/
theorem mk_smul_congr {ν μ : Multiset I} {x : K₀ c Q ν} {y : K₀ c Q μ}
    (h : (GradedMonoid.mk ν x : GradedMonoid (K₀ c Q)) = GradedMonoid.mk μ y)
    (r : LaurentPolynomial ℤ) :
    (GradedMonoid.mk ν (r • x) : GradedMonoid (K₀ c Q)) = GradedMonoid.mk μ (r • y) := by
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj h
  rw [eq_of_heq h']

/-- The product with a multiple of the class of `R(0)` on the left is the scalar
multiplication. -/
theorem mk_smul_one_ind (r : LaurentPolynomial ℤ) {ν : Multiset I} (x : K₀ c Q ν) :
    (GradedMonoid.mk (0 + ν) (ind c Q 0 ν (r • one c Q) x) : GradedMonoid (K₀ c Q)) =
      GradedMonoid.mk ν (r • x) := by
  rw [ind_smul_left]
  exact mk_smul_congr c Q (mk_one_ind c Q x) r

/-- The product with a multiple of the class of `R(0)` on the right is the scalar
multiplication. -/
theorem mk_ind_smul_one (r : LaurentPolynomial ℤ) {ν : Multiset I} (x : K₀ c Q ν) :
    (GradedMonoid.mk (ν + 0) (ind c Q ν 0 x (r • one c Q)) : GradedMonoid (K₀ c Q)) =
      GradedMonoid.mk ν (r • x) := by
  rw [ind_smul_right]
  exact mk_smul_congr c Q (mk_ind_one c Q x) r

/-- The products are compatible with the identification of `K₀(R(μ))` and `K₀(R(μ'))` for
`μ = μ'`, in the second variable. -/
theorem mk_ind_castHom_right {ν μ μ' : Multiset I} (h : μ = μ') (z : K₀ c Q ν) (w : K₀ c Q μ) :
    (GradedMonoid.mk (ν + μ') (ind c Q ν μ' z
        (castHom (fun ν : Multiset I => grading c Q ν) h w)) : GradedMonoid (K₀ c Q)) =
      GradedMonoid.mk (ν + μ) (ind c Q ν μ z w) := by
  subst h
  rfl

/-- The products are compatible with the identification of `K₀(R(ν))` and `K₀(R(ν'))` for
`ν = ν'`, in the first variable. -/
theorem mk_ind_castHom_left {ν ν' μ : Multiset I} (h : ν = ν') (w : K₀ c Q ν) (z : K₀ c Q μ) :
    (GradedMonoid.mk (ν' + μ) (ind c Q ν' μ
        (castHom (fun ν : Multiset I => grading c Q ν) h w) z) : GradedMonoid (K₀ c Q)) =
      GradedMonoid.mk (ν + μ) (ind c Q ν μ w z) := by
  subst h
  rfl

/-- The product of the classes of the modules `R(ν) e {a}` and `R(ν') e' {b}` cut out by
matrices of size one is the class of `R(ν + ν') ι_{ν,ν'}(e ⊗ e') {a + b}`. -/
theorem ind_ofMatrix_unit {ν ν' : Multiset I} (a b : ℤ) (e : KLRAlgebra Q ν)
    (e' : KLRAlgebra Q ν')
    (h₁ : (Matrix.of fun _ _ : Unit => e) * (Matrix.of fun _ _ : Unit => e) =
      Matrix.of fun _ _ : Unit => e)
    (h₂ : IsHomog (grading c Q ν) (fun _ : Unit => a) (fun _ : Unit => a)
      (Matrix.of fun _ _ : Unit => e))
    (h₁' : (Matrix.of fun _ _ : Unit => e') * (Matrix.of fun _ _ : Unit => e') =
      Matrix.of fun _ _ : Unit => e')
    (h₂' : IsHomog (grading c Q ν') (fun _ : Unit => b) (fun _ : Unit => b)
      (Matrix.of fun _ _ : Unit => e'))
    (h₃ : (Matrix.of fun _ _ : Unit => juxt Q ν ν' (e ⊗ₜ[k] e')) *
        (Matrix.of fun _ _ : Unit => juxt Q ν ν' (e ⊗ₜ[k] e')) =
      Matrix.of fun _ _ : Unit => juxt Q ν ν' (e ⊗ₜ[k] e'))
    (h₄ : IsHomog (grading c Q (ν + ν')) (fun _ : Unit => a + b) (fun _ : Unit => a + b)
      (Matrix.of fun _ _ : Unit => juxt Q ν ν' (e ⊗ₜ[k] e'))) :
    ind c Q ν ν' (ofMatrix (fun _ : Unit => a) (Matrix.of fun _ _ : Unit => e) h₁ h₂)
        (ofMatrix (fun _ : Unit => b) (Matrix.of fun _ _ : Unit => e') h₁' h₂') =
      ofMatrix (fun _ : Unit => a + b) (Matrix.of fun _ _ : Unit => juxt Q ν ν' (e ⊗ₜ[k] e'))
        h₃ h₄ := by
  have hr : (Matrix.of fun _ _ : Unit × Unit => juxt Q ν ν' (e ⊗ₜ[k] e')) *
      (Matrix.of fun _ _ : Unit × Unit => juxt Q ν ν' (e ⊗ₜ[k] e')) =
      Matrix.of fun _ _ : Unit × Unit => juxt Q ν ν' (e ⊗ₜ[k] e') := by
    ext x y
    have h := congrFun (congrFun h₃ ()) ()
    simpa [Matrix.mul_apply] using h
  have hdr : IsHomog (grading c Q (ν + ν')) (fun _ : Unit × Unit => a + b)
      (fun _ : Unit × Unit => a + b)
      (Matrix.of fun _ _ : Unit × Unit => juxt Q ν ν' (e ⊗ₜ[k] e')) := fun _ _ => h₄ () ()
  refine ((isInd_ind c Q ν ν').2.2 Unit Unit (fun _ => a) _ h₁ h₂ (fun _ => b) _ h₁' h₂'
    (Matrix.of fun _ _ : Unit × Unit => juxt Q ν ν' (e ⊗ₜ[k] e')) hr hdr
    (fun _ _ => rfl)).trans ?_
  exact ofIdem_eq_of_reindex (P := ⟨_, _, hr, hdr⟩) (Q := ⟨_, _, h₃, h₄⟩)
    (Equiv.prodPUnit Unit) rfl rfl

/-- Khovanov–Lauda, Proposition 2.13: for a sequence `i` whose entries at the neighbouring
positions `a`, `a + 1` are different vertices with `Q = 1` and `i_a · i_{a+1} = 0`, the
crossings of the strands `a`, `a + 1` are inverse isomorphisms of degree `0` between
`R(ν) 1_{s_a i}` and `R(ν) 1_i`, so that these modules have the same class. -/
theorem ofMatrix_idem_swap {ν : Multiset I} (a : Fin (Multiset.card ν - 1)) (s : Seq ν)
    (hne : s (lo a) ≠ s (hi a)) (hQ : Q (s (lo a)) (s (hi a)) = 1)
    (hQ' : Q (s (hi a)) (s (lo a)) = 1) (hc : c (s (lo a)) (s (hi a)) = 0)
    (hc' : c (s (hi a)) (s (lo a)) = 0) (m : ℤ) :
    (ofMatrix (fun _ : Unit => m) (Matrix.of fun _ _ : Unit => idem Q (s.swap a))
        (single_mul_single (idem_mul_idem Q (s.swap a)))
        (IsHomog.single (idem_mem_grading c Q ν (s.swap a)) m) : K₀ c Q ν) =
      ofMatrix (fun _ : Unit => m) (Matrix.of fun _ _ : Unit => idem Q s)
        (single_mul_single (idem_mul_idem Q s))
        (IsHomog.single (idem_mem_grading c Q ν s) m) := by
  have hne' : (s.swap a) (lo a) ≠ (s.swap a) (hi a) := by
    rw [Seq.swap_apply_lo, Seq.swap_apply_hi]
    exact hne.symm
  have h1 : cross Q a s * cross Q a (s.swap a) = idem Q (s.swap a) := by
    have h := cross_mul_cross_of_ne Q hne'
    rw [Seq.swap_swap, Seq.swap_apply_lo, Seq.swap_apply_hi, hQ', evalTwo_one] at h
    exact h
  have h2 : cross Q a (s.swap a) * cross Q a s = idem Q s := by
    have h := cross_mul_cross_of_ne Q hne
    rw [hQ, evalTwo_one] at h
    exact h
  have hd1 : cross Q a s ∈ grading c Q ν 0 := by
    have h := cross_mem_grading c Q ν a s
    rwa [hc, neg_zero] at h
  have hd2 : cross Q a (s.swap a) ∈ grading c Q ν 0 := by
    have h := cross_mem_grading c Q ν a (s.swap a)
    rwa [Seq.swap_apply_lo, Seq.swap_apply_hi, hc', neg_zero] at h
  refine ofIdem_eq_of_equivalent
    (P := ⟨fun _ : Unit => m, Matrix.of fun _ _ : Unit => idem Q (s.swap a),
      single_mul_single (idem_mul_idem Q (s.swap a)),
      IsHomog.single (idem_mem_grading c Q ν (s.swap a)) m⟩)
    (P' := ⟨fun _ : Unit => m, Matrix.of fun _ _ : Unit => idem Q s,
      single_mul_single (idem_mul_idem Q s), IsHomog.single (idem_mem_grading c Q ν s) m⟩)
    ⟨Matrix.of fun _ _ => cross Q a s, Matrix.of fun _ _ => cross Q a (s.swap a),
      IsHomog.single hd1 m, IsHomog.single hd2 m, ?_, ?_⟩
  · exact Matrix.ext fun _ _ => by simp [Matrix.mul_apply, h1]
  · exact Matrix.ext fun _ _ => by simp [Matrix.mul_apply, h2]

/-- The transport of the class of `R(ν) e {m}` along an equality `ν = μ` is the class of the
module cut out by the image of `e` in `R(μ)`. -/
theorem castHom_ofMatrix_single {ν μ : Multiset I} (h : ν = μ) {e : KLRAlgebra Q ν}
    (he : e * e = e) (hdeg : e ∈ grading c Q ν 0) (m : ℤ) :
    castHom (fun ν : Multiset I => grading c Q ν) h
        (ofMatrix (fun _ : Unit => m) (Matrix.of fun _ _ : Unit => e) (single_mul_single he)
          (IsHomog.single hdeg m)) =
      ofMatrix (fun _ : Unit => m) (Matrix.of fun _ _ : Unit => congr Q h e)
        (single_mul_single (by rw [← map_mul, he]))
        (IsHomog.single (congr_mem_grading Q c h hdeg) m) := by
  subst h
  rfl

/-- For sequences `i`, `j` with one entry each, different vertices with `Q = 1` and
`i · j = 0`, the class of `P_{ji}`, transported from `K₀(R(ν' + ν))` to `K₀(R(ν + ν'))`, is the
class of `P_{ij}`. -/
theorem castHom_ofMatrix_idem_append_comm {ν ν' : Multiset I} (hν : Multiset.card ν = 1)
    (hν' : Multiset.card ν' = 1) (s : Seq ν) (s' : Seq ν') {i j : I} (hs : ∀ a, s a = i)
    (hs' : ∀ b, s' b = j) (hij : i ≠ j) (hQ : Q i j = 1) (hQ' : Q j i = 1) (hc : c i j = 0)
    (hc' : c j i = 0) (m : ℤ) :
    castHom (fun ν : Multiset I => grading c Q ν) (add_comm ν' ν)
        (ofMatrix (fun _ : Unit => m) (Matrix.of fun _ _ : Unit => idem Q (s'.append s))
          (single_mul_single (idem_mul_idem Q (s'.append s)))
          (IsHomog.single (idem_mem_grading c Q (ν' + ν) (s'.append s)) m)) =
      ofMatrix (fun _ : Unit => m) (Matrix.of fun _ _ : Unit => idem Q (s.append s'))
        (single_mul_single (idem_mul_idem Q (s.append s')))
        (IsHomog.single (idem_mem_grading c Q (ν + ν') (s.append s')) m) := by
  have hcard : Multiset.card (ν + ν') = 2 := by rw [Multiset.card_add, hν, hν']
  let a₀ : Fin (Multiset.card (ν + ν') - 1) := ⟨0, by omega⟩
  have hlo : lo a₀ = posLeft ν ν' ⟨0, by omega⟩ := Fin.ext rfl
  have hhi : hi a₀ = posRight ν ν' ⟨0, by omega⟩ := Fin.ext (by simp [hi, a₀, hν])
  have hlo' : (s.append s') (lo a₀) = i := by rw [hlo, Seq.append_posLeft, hs]
  have hhi' : (s.append s') (hi a₀) = j := by rw [hhi, Seq.append_posRight, hs']
  have key : (s'.append s).cast (add_comm ν' ν) = (s.append s').swap a₀ := by
    refine Seq.ext fun b => ?_
    rw [Seq.cast_apply, Seq.swap_apply]
    rcases pos_cases b with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · have ha' : a' = ⟨0, by omega⟩ := Fin.ext (by have := a'.2; simp only; omega)
      subst ha'
      have h1 : Fin.cast (congrArg Multiset.card (add_comm ν' ν).symm)
          (posLeft ν ν' ⟨0, by omega⟩) = posLeft ν' ν ⟨0, by omega⟩ := Fin.ext rfl
      rw [h1, Seq.append_posLeft, hs', ← hlo, Equiv.swap_apply_left, hhi']
    · have hb' : b' = ⟨0, by omega⟩ := Fin.ext (by have := b'.2; simp only; omega)
      subst hb'
      have h1 : Fin.cast (congrArg Multiset.card (add_comm ν' ν).symm)
          (posRight ν ν' ⟨0, by omega⟩) = posRight ν' ν ⟨0, by omega⟩ :=
        Fin.ext (by simp [hν, hν'])
      rw [h1, Seq.append_posRight, hs, ← hhi, Equiv.swap_apply_right, hlo']
  rw [castHom_ofMatrix_single c Q (add_comm ν' ν) (idem_mul_idem Q (s'.append s))
    (idem_mem_grading c Q (ν' + ν) (s'.append s)) m]
  refine (ofMatrix_congr rfl (by rw [congr_idem, key]) _ _ _ _).trans
    (ofMatrix_idem_swap c Q a₀ (s.append s') ?_ ?_ ?_ ?_ ?_ m)
  · rw [hlo', hhi']; exact hij
  · rw [hlo', hhi']; exact hQ
  · rw [hlo', hhi']; exact hQ'
  · rw [hlo', hhi']; exact hc
  · rw [hlo', hhi']; exact hc'

open Classical in
/-- The graded trace of the augmentation of a sequence `s` on the class of `P_t{m}`: it is
`T ^ m` for `t = s`, and `0` otherwise. -/
theorem gradedTrace_augment_ofMatrix_idem {ν : Multiset I} (hν : ν.Nodup) (s : Seq ν)
    (hs : ∀ a, (Q (s (lo a)) (s (hi a))).coeff 0 = 0) (t : Seq ν) (m : ℤ) :
    gradedTrace (augment Q hν s hs : KLRAlgebra Q ν →+* k)
        (augment_eq_zero_of_mem_grading c Q hν s hs)
        (ofMatrix (fun _ : Unit => m) (Matrix.of fun _ _ : Unit => idem Q t)
          (single_mul_single (idem_mul_idem Q t))
          (IsHomog.single (idem_mem_grading c Q ν t) m)) =
      if t = s then (LaurentPolynomial.T m : LaurentPolynomial k) else 0 := by
  rw [gradedTrace_ofMatrix, Fintype.sum_unique]
  change LaurentPolynomial.C (augment Q hν s hs (idem Q t)) * LaurentPolynomial.T m = _
  rw [augment_idem]
  split_ifs
  · rw [map_one, one_mul]
  · rw [map_zero, zero_mul]

/-- For sequences `i`, `j` with one entry each, different vertices whose polynomial `Q` has no
constant term, as for two vertices of a graph joined by an edge, the class of `P_{ji}{m'}`,
transported from `K₀(R(ν' + ν))` to `K₀(R(ν + ν'))`, is not the class of `P_{ij}{m}`. -/
theorem castHom_ofMatrix_idem_append_ne [Nontrivial k] {ν ν' : Multiset I}
    (hν : Multiset.card ν = 1) (hν' : Multiset.card ν' = 1) (s : Seq ν) (s' : Seq ν') {i j : I}
    (hs : ∀ a, s a = i) (hs' : ∀ b, s' b = j) (hij : i ≠ j) (hQ : (Q i j).coeff 0 = 0)
    (m m' : ℤ) :
    castHom (fun ν : Multiset I => grading c Q ν) (add_comm ν' ν)
        (ofMatrix (fun _ : Unit => m') (Matrix.of fun _ _ : Unit => idem Q (s'.append s))
          (single_mul_single (idem_mul_idem Q (s'.append s)))
          (IsHomog.single (idem_mem_grading c Q (ν' + ν) (s'.append s)) m')) ≠
      ofMatrix (fun _ : Unit => m) (Matrix.of fun _ _ : Unit => idem Q (s.append s'))
        (single_mul_single (idem_mul_idem Q (s.append s')))
        (IsHomog.single (idem_mem_grading c Q (ν + ν') (s.append s')) m) := by
  classical
  have hcard : Multiset.card (ν + ν') = 2 := by rw [Multiset.card_add, hν, hν']
  have hlo : ∀ a : Fin (Multiset.card (ν + ν') - 1), lo a = posLeft ν ν' ⟨0, by omega⟩ :=
    fun a => Fin.ext (by have := a.2; simp only [lo_val, posLeft_val]; omega)
  have hhi : ∀ a : Fin (Multiset.card (ν + ν') - 1), hi a = posRight ν ν' ⟨0, by omega⟩ :=
    fun a => Fin.ext (by have := a.2; simp only [hi_val, posRight_val]; omega)
  have hnodup : (ν + ν').Nodup := by
    obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 hν
    obtain ⟨y, rfl⟩ := Multiset.card_eq_one.1 hν'
    have hx : x = i := (Multiset.mem_singleton.1 (s.mem ⟨0, by simp⟩)).symm.trans (hs _)
    have hy : y = j := (Multiset.mem_singleton.1 (s'.mem ⟨0, by simp⟩)).symm.trans (hs' _)
    subst hx hy
    rw [Multiset.singleton_add, Multiset.nodup_cons]
    exact ⟨fun h => hij (Multiset.mem_singleton.1 h), Multiset.nodup_singleton _⟩
  have haug : ∀ a, (Q ((s.append s') (lo a)) ((s.append s') (hi a))).coeff 0 = 0 := fun a => by
    rw [hlo a, hhi a, Seq.append_posLeft, Seq.append_posRight, hs, hs']
    exact hQ
  intro h
  have h2 := congrArg (gradedTrace (augment Q hnodup (s.append s') haug : _ →+* k)
    (augment_eq_zero_of_mem_grading c Q hnodup (s.append s') haug)) h
  rw [castHom_ofMatrix_single c Q (add_comm ν' ν) (idem_mul_idem Q (s'.append s))
    (idem_mem_grading c Q (ν' + ν) (s'.append s)) m',
    ofMatrix_congr rfl (show (Matrix.of fun _ _ : Unit =>
      congr Q (add_comm ν' ν) (idem Q (s'.append s))) = Matrix.of fun _ _ : Unit =>
      idem Q ((s'.append s).cast (add_comm ν' ν)) by rw [congr_idem]) _ _
      (single_mul_single (idem_mul_idem Q _)) (IsHomog.single (idem_mem_grading c Q _ _) m'),
    gradedTrace_augment_ofMatrix_idem, gradedTrace_augment_ofMatrix_idem, if_pos rfl,
    if_neg] at h2
  · exact (LaurentPolynomial.isUnit_T m).ne_zero h2.symm
  · intro h3
    have h4 := congrArg (fun t : Seq (ν + ν') => t (posLeft ν ν' ⟨0, by omega⟩)) h3
    have h5 : Fin.cast (congrArg Multiset.card (add_comm ν' ν).symm)
        (posLeft ν ν' ⟨0, by omega⟩) = posLeft ν' ν ⟨0, by omega⟩ := Fin.ext rfl
    simp only [Seq.cast_apply, h5, Seq.append_posLeft, hs, hs'] at h4
    exact hij h4.symm

/-- The graded rank on `K₀(R(0))`, with values in `k[T, T⁻¹]`: the class of the module cut out
by a homogeneous idempotent matrix `p` over `R(0) = k` with shifts `d` goes to
`∑ᵢ p i i T ^ (d i)`. -/
noncomputable def rankZero : K₀ c Q 0 →+ LaurentPolynomial k :=
  gradedTrace (𝒜 := grading c Q 0) (toBase Q : KLRAlgebra Q (0 : Multiset I) →+* k)
    (toBase_eq_zero_of_mem_grading c Q)

/-- The class of `R(0)` has graded rank `1`. -/
theorem rankZero_one : rankZero c Q (one c Q) = 1 := by
  refine (gradedTrace_ofMatrix _ _ _ _ _ _).trans ?_
  simp

/-- The graded rank turns the shift of the grading by `a` into multiplication by `T ^ a`. -/
theorem rankZero_T_smul (a : ℤ) (x : K₀ c Q 0) :
    rankZero c Q ((LaurentPolynomial.T a : LaurentPolynomial ℤ) • x) =
      LaurentPolynomial.T a * rankZero c Q x :=
  gradedTrace_T_smul _ _ a x

/-- The graded rank on `K₀(R(0))` is multiplicative for the product `K0.ind`, up to the
identification of `R(0 + 0)` with `R(0)`. -/
theorem rankZero_ind (x y : K₀ c Q 0) :
    rankZero c Q (castHom (fun ν : Multiset I => grading c Q ν) (zero_add 0)
      (ind c Q 0 0 x y)) = rankZero c Q x * rankZero c Q y := by
  rw [ind_eq_extProd]
  exact gradedTrace_extProd_zero c Q x y

end K0

section Regular

open GradedModuleCatB KTheory KTheory.GradedK0

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- The unit class `K0.one` is the class of `R(0)` as a graded module over itself. -/
theorem K0.one_eq_of_regular :
    K0.one c Q = GradedK0.of (regular (grading c Q (0 : Multiset I))) isFGProjective_regular := by
  let e : KLRAlgebra Q (0 : Multiset I) ≃ₗ[KLRAlgebra Q (0 : Multiset I)]
      IdemModule.carrier (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q (0 : Multiset I))) :=
    { toFun := fun a => ⟨fun _ => a, by
        rw [IdemModule.mem_carrier]
        funext j
        simp [Matrix.vecMul, dotProduct]⟩
      map_add' := fun a b => rfl
      map_smul' := fun r a => rfl
      invFun := fun v => v.1 ()
      left_inv := fun a => rfl
      right_inv := fun v => Subtype.ext (funext fun _ => rfl) }
  refine (GradedK0.of_eq_of_iso (isoOfLinearEquiv (M := regular (grading c Q 0))
    (N := IdemModule.gradedModule (grading c Q 0) (fun _ : Unit => 0)
      (Matrix.of fun _ _ => 1) (fun _ _ => by simpa using SetLike.GradedOne.one_mem)) e
    fun n x => ⟨fun hx i => ?_, fun hx => ?_⟩) _ _).symm
  · change x ∈ grading c Q 0 (n - 0)
    rw [sub_zero]
    exact hx
  · have h : x ∈ grading c Q 0 (n - 0) := hx ()
    rw [sub_zero] at h
    exact h

omit [Fact (IsHomogeneous c Q)] in
/-- The idempotent `1_{ν,0}` is the unit of `R(ν + 0)`. -/
theorem splitIdem_add_zero (ν : Multiset I) : splitIdem Q ν 0 = 1 := by
  have h := juxt_tmul_one Q (ν := ν) 1
  rw [← Algebra.TensorProduct.one_def, juxt_one] at h
  exact (congr Q (add_zero ν)).injective (h.trans (map_one _).symm)

omit [Fact (IsHomogeneous c Q)] in
/-- The idempotent `1_{0,ν}` is the unit of `R(0 + ν)`. -/
theorem splitIdem_zero_add (ν : Multiset I) : splitIdem Q 0 ν = 1 := by
  have h := juxt_one_tmul Q (ν := ν) 1
  rw [← Algebra.TensorProduct.one_def, juxt_one] at h
  exact (congr Q (zero_add ν)).injective (h.trans (map_one _).symm)

omit [Fact (IsHomogeneous c Q)] in
/-- Placing two diagrams of `R(0) = k` side by side is their product. -/
theorem juxt_zero_zero (r s : KLRAlgebra Q (0 : Multiset I)) :
    juxt Q 0 0 (r ⊗ₜ[k] s) = (r * s : KLRAlgebra Q (0 : Multiset I)) := by
  obtain ⟨ρ, rfl⟩ := (algebraMap_zero_bijective Q).2 r
  obtain ⟨σ, rfl⟩ := (algebraMap_zero_bijective Q).2 s
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    TensorProduct.smul_tmul_smul, map_smul, ← Algebra.TensorProduct.one_def, juxt_one,
    splitIdem_zero_add]
  exact (smul_mul_smul_comm ρ (1 : KLRAlgebra Q (0 : Multiset I)) σ 1).symm ▸
    congrArg (fun x : KLRAlgebra Q (0 : Multiset I) => (ρ * σ) • x) (mul_one 1).symm

/-- A finitely generated graded projective module over `R(μ)` is one over `R(ν)` when `μ = ν`,
through the identification of `R(μ)` with `R(ν)`, and its class is the transported class. -/
theorem exists_cast_module {μ ν : Multiset I} (hμ : μ = ν)
    (X : GradedModuleCatB (grading c Q μ)) (hX : isFGProjective (grading c Q μ) X) :
    ∃ (M : GradedModuleCatB (grading c Q ν)) (hM : isFGProjective (grading c Q ν) M)
      (e : M →+ X), Function.Bijective e ∧
      (∀ (r : KLRAlgebra Q ν) (m : M), e (r • m) = (congr Q hμ).symm r • e m) ∧
      (∀ (d : ℤ) (m : M), m ∈ M.deg d → e m ∈ X.deg d) ∧
      castHom (fun ν : Multiset I => grading c Q ν) hμ (GradedK0.of X hX) = GradedK0.of M hM := by
  subst hμ
  exact ⟨X, hX, AddMonoidHom.id _, Function.bijective_id, fun r m => rfl, fun d m h => h, rfl⟩

end Regular

section BaseField

open scoped DirectSum

open GradedModuleCatB KTheory KTheory.GradedK0 LaurentPolynomial Module

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- A graded module over `R(ν)` is a vector space over `k` through the structure map of
`R(ν)`. -/
@[reducible]
noncomputable def moduleBase {ν : Multiset I} (M : GradedModuleCatB (grading c Q ν)) : Module k M :=
  Module.compHom M (algebraMap k (KLRAlgebra Q ν))

attribute [local instance] moduleBase

theorem isScalarTower_base {ν : Multiset I} (M : GradedModuleCatB (grading c Q ν)) :
    IsScalarTower k (KLRAlgebra Q ν) M :=
  ⟨fun r a m => by
    change (r • a) • m = algebraMap k (KLRAlgebra Q ν) r • a • m
    rw [Algebra.smul_def, mul_smul]⟩

attribute [local instance] isScalarTower_base

/-- The homogeneous component of degree `n` of a graded module over `R(ν)`, as a subspace over
`k`. -/
def degSubspace {ν : Multiset I} (M : GradedModuleCatB (grading c Q ν)) (n : ℤ) :
    Submodule k M where
  carrier := M.deg n
  add_mem' := (M.deg n).add_mem
  zero_mem' := (M.deg n).zero_mem
  smul_mem' r x hx := by
    have h := M.smul_mem (SetLike.algebraMap_mem_graded (grading c Q ν) r) hx
    rwa [zero_add] at h

/-- A graded module is the internal direct sum of its homogeneous components, as subspaces. -/
theorem isInternal_degSubspace {ν : Multiset I} (M : GradedModuleCatB (grading c Q ν)) :
    DirectSum.IsInternal (degSubspace c Q M) :=
  GradedModule.isInternal_of_coe_eq (fun _ => rfl) M.isInternal

/-- A finite-dimensional graded module has a basis of homogeneous elements. -/
theorem exists_homogeneous_basis {ν : Multiset I} (M : GradedModuleCatB (grading c Q ν))
    [Module.Finite k M] :
    ∃ (J : Type) (_ : Fintype J) (b : Basis J k M) (δ : J → ℤ), ∀ j, b j ∈ M.deg (δ j) := by
  classical
  let B := (isInternal_degSubspace c Q M).collectedBasis fun n =>
    Module.finBasis k (degSubspace c Q M n)
  have : Finite (Σ n : ℤ, Fin (Module.finrank k (degSubspace c Q M n))) :=
    Module.Finite.finite_basis B
  exact ⟨_, Fintype.ofFinite _, B, Sigma.fst,
    fun j => (isInternal_degSubspace c Q M).collectedBasis_mem _ j⟩

/-- The coordinates of a homogeneous element in a basis of homogeneous elements vanish at the
basis vectors of other degrees. -/
theorem repr_eq_zero_of_mem_deg {ν : Multiset I} {M : GradedModuleCatB (grading c Q ν)}
    {J : Type} [Fintype J] (b : Basis J k M) {δ : J → ℤ} (hb : ∀ j, b j ∈ M.deg (δ j)) {n : ℤ}
    {x : M} (hx : x ∈ M.deg n) {j : J} (hj : δ j ≠ n) : b.repr x j = 0 := by
  classical
  let _ : DirectSum.Decomposition (degSubspace c Q M) :=
    (isInternal_degSubspace c Q M).chooseDecomposition
  have hb' : ∀ i, b i ∈ degSubspace c Q M (δ i) := hb
  have hx' : x ∈ degSubspace c Q M n := hx
  have h1 : ((DirectSum.decompose (degSubspace c Q M) x (δ j) : degSubspace c Q M (δ j)) : M) =
      ∑ i, (if δ i = δ j then b.repr x i else 0) • b i := by
    conv_lhs => rw [← b.sum_repr x]
    rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
    by_cases hi : δ i = δ j
    · rw [if_pos hi, ← hi, DirectSum.decompose_of_mem_same _ (hb' i)]
    · rw [if_neg hi, DirectSum.decompose_of_mem_ne _ (hb' i) hi, smul_zero, zero_smul]
  rw [DirectSum.decompose_of_mem_ne _ hx' (Ne.symm hj)] at h1
  have h2 := congrArg (fun y => b.repr y j) h1
  simp only [map_zero, Finsupp.zero_apply, b.repr_sum_self, if_true] at h2
  exact h2.symm

/-- An element whose coordinates in a basis of homogeneous elements vanish at the basis vectors
of degree other than `n` is homogeneous of degree `n`. -/
theorem mem_deg_of_repr_eq_zero {ν : Multiset I} {M : GradedModuleCatB (grading c Q ν)}
    {J : Type} [Fintype J] (b : Basis J k M) {δ : J → ℤ} (hb : ∀ j, b j ∈ M.deg (δ j)) {n : ℤ}
    {x : M} (hx : ∀ j, δ j ≠ n → b.repr x j = 0) : x ∈ M.deg n := by
  rw [← b.sum_repr x]
  refine (degSubspace c Q M n).sum_mem fun j _ => ?_
  by_cases hj : δ j = n
  · exact (degSubspace c Q M n).smul_mem _ (hj ▸ hb j)
  · rw [hx j hj, zero_smul]
    exact zero_mem _

/-- The number of vectors of degree `n` in a basis of homogeneous elements is the dimension of
the component of degree `n`. -/
theorem card_eq_finrank_degSubspace {ν : Multiset I} {M : GradedModuleCatB (grading c Q ν)}
    {J : Type} [Fintype J] (b : Basis J k M) {δ : J → ℤ} (hb : ∀ j, b j ∈ M.deg (δ j)) (n : ℤ) :
    Fintype.card {j // δ j = n} = Module.finrank k (degSubspace c Q M n) := by
  classical
  let f : degSubspace c Q M n →ₗ[k] ({j // δ j = n} → k) :=
    { toFun := fun x j => b.repr x.1 j.1
      map_add' := fun x y => by
        ext j
        simp
      map_smul' := fun r x => by
        ext j
        simp }
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => Subtype.ext (b.repr.injective ?_)
    ext j
    rw [ZeroMemClass.coe_zero, map_zero, Finsupp.zero_apply]
    by_cases hj : δ j = n
    · exact congrFun hx ⟨j, hj⟩
    · exact repr_eq_zero_of_mem_deg c Q b hb x.2 hj
  have hsurj : Function.Surjective f := by
    intro g
    refine ⟨⟨∑ j, (if h : δ j = n then g ⟨j, h⟩ else 0) • b j, ?_⟩, ?_⟩
    · refine mem_deg_of_repr_eq_zero c Q b hb fun j hj => ?_
      rw [b.repr_sum_self, dif_neg hj]
    · ext j
      change b.repr (∑ j, (if h : δ j = n then g ⟨j, h⟩ else 0) • b j) j.1 = g j
      rw [b.repr_sum_self, dif_pos j.2]
  exact ((LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq.trans
    (Module.finrank_fintype_fun_eq_card k)).symm

omit [Field k] in
/-- The coefficient of `qⁿ` in `∑ⱼ q ^ (δ j)` is the number of `j` with `δ j = n`. -/
theorem coeff_sum_T {J : Type} [Fintype J] (δ : J → ℤ) (n : ℤ) :
    (∑ j, (T (δ j) : ℤ[T;T⁻¹])).coeff n = Fintype.card {j // δ j = n} := by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [T_apply]
  rw [Finset.sum_boole, Fintype.card_subtype]

/-- The components of a finite-dimensional graded module vanish in all but finitely many
degrees. -/
theorem finite_support_finrank_degSubspace {ν : Multiset I} (M : GradedModuleCatB (grading c Q ν))
    [Module.Finite k M] :
    (Function.support fun n => (Module.finrank k (degSubspace c Q M n) : ℤ)).Finite := by
  obtain ⟨J, _, b, δ, hb⟩ := exists_homogeneous_basis c Q M
  refine (Set.finite_range δ).subset fun n hn => ?_
  by_contra hcon
  refine hn ?_
  have : IsEmpty {j // δ j = n} := ⟨fun j => hcon ⟨j.1, j.2⟩⟩
  change ((Module.finrank k (degSubspace c Q M n) : ℕ) : ℤ) = 0
  rw [← card_eq_finrank_degSubspace c Q b hb n, Fintype.card_eq_zero, Nat.cast_zero]

/-- A finitely generated graded module over `R(0) = k` is finite-dimensional over `k`. -/
theorem finite_base_of_isFGProjective {M : GradedModuleCatB (grading c Q (0 : Multiset I))}
    (hM : isFGProjective (grading c Q 0) M) : Module.Finite k M :=
  have := finite_zero Q (I := I)
  have := hM.1
  Module.Finite.trans (KLRAlgebra Q (0 : Multiset I)) M

/-- The graded dimension `∑ₙ dim Mₙ qⁿ` of a finitely generated graded module `M` over
`R(0) = k`. -/
noncomputable def gdim (M : GradedModuleCatB (grading c Q (0 : Multiset I)))
    (hM : isFGProjective (grading c Q 0) M) : ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite
    (fun n => (Module.finrank k (degSubspace c Q M n) : ℤ))
    (have := finite_base_of_isFGProjective c Q hM
    finite_support_finrank_degSubspace c Q M))

/-- The graded dimension is `∑ⱼ q ^ (δ j)` for a basis of homogeneous elements of degrees
`δ j`. -/
theorem gdim_eq_sum_T {M : GradedModuleCatB (grading c Q (0 : Multiset I))}
    (hM : isFGProjective (grading c Q 0) M) {J : Type} [Fintype J] (b : Basis J k M)
    {δ : J → ℤ} (hb : ∀ j, b j ∈ M.deg (δ j)) : gdim c Q M hM = ∑ j, T (δ j) := by
  refine LaurentPolynomial.ext fun n => ?_
  rw [coeff_sum_T, card_eq_finrank_degSubspace c Q b hb]
  rfl

/-- Isomorphic modules have the same graded dimension. -/
theorem gdim_eq_of_iso {M N : GradedModuleCatB (grading c Q (0 : Multiset I))} (e : M ≅ N)
    (hM : isFGProjective (grading c Q 0) M) (hN : isFGProjective (grading c Q 0) N) :
    gdim c Q M hM = gdim c Q N hN := by
  have := finite_base_of_isFGProjective c Q hM
  obtain ⟨J, _, b, δ, hb⟩ := exists_homogeneous_basis c Q M
  rw [gdim_eq_sum_T c Q hM b hb,
    gdim_eq_sum_T c Q hN (b.map ((linearEquivOfIso e).restrictScalars k)) (δ := δ) fun j => ?_]
  rw [Basis.map_apply]
  exact hom_mem_deg e.hom (hb j)

/-- The graded dimension of a product is the sum of the graded dimensions. -/
theorem gdim_prod {M N : GradedModuleCatB (grading c Q (0 : Multiset I))}
    (hM : isFGProjective (grading c Q 0) M) (hN : isFGProjective (grading c Q 0) N) :
    gdim c Q (M.prod N) (isFGProjective_prod hM hN) = gdim c Q M hM + gdim c Q N hN := by
  have := finite_base_of_isFGProjective c Q hM
  have := finite_base_of_isFGProjective c Q hN
  obtain ⟨J, _, b, δ, hb⟩ := exists_homogeneous_basis c Q M
  obtain ⟨J', _, b', δ', hb'⟩ := exists_homogeneous_basis c Q N
  let B : Basis (J ⊕ J') k (M.prod N) := b.prod b'
  rw [gdim_eq_sum_T c Q hM b hb, gdim_eq_sum_T c Q hN b' hb',
    gdim_eq_sum_T c Q _ B (δ := Sum.elim δ δ') ?_, Fintype.sum_sum_type]
  · rfl
  · rintro (j | j)
    · exact ⟨(Basis.prod_apply_inl_fst b b' j).symm ▸ hb j,
        (Basis.prod_apply_inl_snd b b' j).symm ▸ zero_mem _⟩
    · exact ⟨(Basis.prod_apply_inr_fst b b' j).symm ▸ zero_mem _,
        (Basis.prod_apply_inr_snd b b' j).symm ▸ hb' j⟩

/-- The graded dimension of `M{a}` is `q ^ a` times the graded dimension of `M`. -/
theorem gdim_shift (a : ℤ) {M : GradedModuleCatB (grading c Q (0 : Multiset I))}
    (hM : isFGProjective (grading c Q 0) M) :
    gdim c Q (M.shift a) ((isFGProjective_shift_iff a M).2 hM) = T a * gdim c Q M hM := by
  have := finite_base_of_isFGProjective c Q hM
  obtain ⟨J, _, b, δ, hb⟩ := exists_homogeneous_basis c Q M
  let B : Basis J k (M.shift a) := b
  rw [gdim_eq_sum_T c Q hM b hb, gdim_eq_sum_T c Q _ B (δ := fun j => δ j + a) ?_,
    Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm, T_add]
  · intro j
    change b j ∈ M.deg (δ j + a - a)
    rw [add_sub_cancel_right]
    exact hb j

/-- Finitely generated graded modules over `R(0) = k` with the same graded dimension are
isomorphic. -/
theorem nonempty_iso_of_gdim_eq {M N : GradedModuleCatB (grading c Q (0 : Multiset I))}
    (hM : isFGProjective (grading c Q 0) M) (hN : isFGProjective (grading c Q 0) N)
    (h : gdim c Q M hM = gdim c Q N hN) : Nonempty (M ≅ N) := by
  classical
  have := finite_base_of_isFGProjective c Q hM
  have := finite_base_of_isFGProjective c Q hN
  obtain ⟨J, _, b, δ, hb⟩ := exists_homogeneous_basis c Q M
  obtain ⟨J', _, b', δ', hb'⟩ := exists_homogeneous_basis c Q N
  rw [gdim_eq_sum_T c Q hM b hb, gdim_eq_sum_T c Q hN b' hb'] at h
  have hcard : ∀ n, Fintype.card {j // δ j = n} = Fintype.card {j // δ' j = n} := fun n => by
    have h1 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff n) h
    simp only [coeff_sum_T] at h1
    exact_mod_cast h1
  let e : J ≃ J' := (Equiv.sigmaFiberEquiv δ).symm.trans
    ((Equiv.sigmaCongrRight fun n => Fintype.equivOfCardEq (hcard n)).trans
      (Equiv.sigmaFiberEquiv δ'))
  have he : ∀ j, δ' (e j) = δ j := fun j =>
    ((Fintype.equivOfCardEq (hcard (δ j))) ⟨j, rfl⟩).2
  let f : M ≃ₗ[k] N := b.equiv b' e
  have hrepr : ∀ x j, b'.repr (f x) (e j) = b.repr x j := fun x j => by
    have h1 : (b'.reindex e.symm).repr (f x) = b.repr x :=
      (b'.reindex e.symm).repr.apply_symm_apply (b.repr x)
    rw [← h1, Basis.repr_reindex_apply, Equiv.symm_symm]
  let g : M ≃ₗ[KLRAlgebra Q (0 : Multiset I)] N :=
    { f with
      map_smul' := fun a x => by
        obtain ⟨r, rfl⟩ := (algebraMap_zero_bijective Q).2 a
        exact f.map_smul r x }
  refine ⟨isoOfLinearEquiv g fun n x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · refine mem_deg_of_repr_eq_zero c Q b' hb' fun j' hj' => ?_
    obtain ⟨j, rfl⟩ := e.surjective j'
    rw [he] at hj'
    exact (hrepr x j).trans (repr_eq_zero_of_mem_deg c Q b hb hx hj')
  · refine mem_deg_of_repr_eq_zero c Q b hb fun j hj => ?_
    rw [← he] at hj
    exact (hrepr x j).symm.trans (repr_eq_zero_of_mem_deg c Q b' hb' hx hj)

namespace K0

/-- The graded dimension on `K₀(R(0))`, as a homomorphism of groups. -/
noncomputable def gdimHom : K₀ c Q (0 : Multiset I) →+ ℤ[T;T⁻¹] :=
  GradedK0.lift (fun P => KLRAlgebra.gdim c Q P.obj P.property)
    (fun P P' ⟨e⟩ => gdim_eq_of_iso c Q e P.property P'.property)
    (fun P P' => gdim_prod c Q P.property P'.property)

theorem gdimHom_of (P : (isFGProjective (grading c Q (0 : Multiset I))).FullSubcategory) :
    gdimHom c Q (SplitK0.of P) = KLRAlgebra.gdim c Q P.obj P.property :=
  GradedK0.lift_of _ _ _ P

theorem gdimHom_T_smul (a : ℤ) (x : K₀ c Q (0 : Multiset I)) :
    gdimHom c Q ((T a : ℤ[T;T⁻¹]) • x) = T a * gdimHom c Q x := by
  have h : (gdimHom c Q).comp
      (DistribSMul.toAddMonoidHom (K₀ c Q (0 : Multiset I)) (T a : ℤ[T;T⁻¹])) =
      (AddMonoidHom.mulLeft (T a)).comp (gdimHom c Q) := GradedK0.hom_ext fun P => by
    change gdimHom c Q ((T a : ℤ[T;T⁻¹]) • SplitK0.of P) = T a * gdimHom c Q (SplitK0.of P)
    rw [T_smul_of, gdimHom_of, gdimHom_of]
    exact gdim_shift c Q a P.property
  exact DFunLike.congr_fun h x

/-- The graded dimension on `K₀(R(0))`, linear over `ℤ[q, q⁻¹]`: the class of a module `M`
goes to `∑ₙ dim Mₙ qⁿ`. -/
noncomputable def gdim : K₀ c Q (0 : Multiset I) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  { gdimHom c Q with
    map_smul' := fun r x => by
      change gdimHom c Q (r • x) = r * gdimHom c Q x
      induction r using LaurentPolynomial.induction_on' with
      | add p q hp hq => rw [add_smul, map_add, hp, hq, add_mul]
      | C_mul_T n a =>
        rw [mul_smul, GradedK0.C_smul, map_zsmul, gdimHom_T_smul, zsmul_eq_mul, mul_assoc]
        simp }

/-- The graded dimension of the class of a module. -/
theorem gdim_of (M : GradedModuleCatB (grading c Q (0 : Multiset I)))
    (hM : isFGProjective (grading c Q 0) M) :
    gdim c Q (GradedK0.of M hM) = KLRAlgebra.gdim c Q M hM :=
  gdimHom_of c Q ⟨M, hM⟩

/-- Classes in `K₀(R(0))` with the same graded dimension are equal. -/
theorem gdim_injective : Function.Injective (gdim c Q (I := I)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨P, P', rfl⟩ := SplitK0.exists_of_sub_of x
  rw [map_sub, sub_eq_zero] at hx
  obtain ⟨e⟩ := nonempty_iso_of_gdim_eq c Q P.property P'.property
    ((gdimHom_of c Q P).symm.trans (hx.trans (gdimHom_of c Q P')))
  rw [GradedK0.of_iso e, sub_self]

end K0

namespace K0

/-- The class of `R(0)` has graded dimension `1`. -/
theorem gdim_one : gdim c Q (one c Q) = 1 := by
  let g : k →ₗ[k] regular (grading c Q (0 : Multiset I)) :=
    { toFun := algebraMap k (KLRAlgebra Q (0 : Multiset I))
      map_add' := map_add _
      map_smul' := fun r s => map_mul (algebraMap k (KLRAlgebra Q (0 : Multiset I))) r s }
  let b : Basis Unit k (regular (grading c Q (0 : Multiset I))) :=
    (Basis.singleton Unit k).map (LinearEquiv.ofBijective g (algebraMap_zero_bijective Q))
  rw [one_eq_of_regular, gdim_of, gdim_eq_sum_T c Q _ b (δ := fun _ => 0) fun j => ?_]
  · simp
  · have h : ∀ a : KLRAlgebra Q (0 : Multiset I), a ∈ grading c Q 0 0 := fun a => by
      rw [grading_zero_zero]
      exact Submodule.mem_top
    exact h _

/-- `K₀(R(0))` is free of rank one over `ℤ[q, q⁻¹]` on the class of `R(0)`: every class is the
class of `R(0)` times its graded dimension. -/
theorem gdim_smul_one (x : K₀ c Q (0 : Multiset I)) : gdim c Q x • one c Q = x :=
  gdim_injective c Q (by rw [map_smul, gdim_one, smul_eq_mul, mul_one])

end K0

/-- If a finitely generated graded module `X` over `R(0) = k` is the direct sum of the tensor
products over `k` of finitely generated graded modules `M a` and `N a`, through bilinear maps
that add degrees, then its graded dimension is `∑ₐ gdim (M a) gdim (N a)`. -/
theorem gdim_eq_sum_mul {n : ℕ} {X : GradedModuleCatB (grading c Q (0 : Multiset I))}
    (hX : isFGProjective (grading c Q 0) X)
    {M N : Fin n → GradedModuleCatB (grading c Q (0 : Multiset I))}
    (hM : ∀ a, isFGProjective (grading c Q 0) (M a))
    (hN : ∀ a, isFGProjective (grading c Q 0) (N a)) (φ : ∀ a, M a →ₗ[k] N a →ₗ[k] X)
    (hdeg : ∀ (a : Fin n) (d d' : ℤ) (m : M a) (x : N a), m ∈ (M a).deg d → x ∈ (N a).deg d' →
      φ a m x ∈ X.deg (d + d'))
    (hbij : Function.Bijective
      (DirectSum.toModule k (Fin n) X fun a => TensorProduct.lift (φ a))) :
    gdim c Q X hX = ∑ a, gdim c Q (M a) (hM a) * gdim c Q (N a) (hN a) := by
  classical
  have hfM := fun a => finite_base_of_isFGProjective c Q (hM a)
  have hfN := fun a => finite_base_of_isFGProjective c Q (hN a)
  choose JM instM bM δM hbM using fun a => exists_homogeneous_basis c Q (M a)
  choose JN instN bN δN hbN using fun a => exists_homogeneous_basis c Q (N a)
  let B : Basis (Σ a, JM a × JN a) k X :=
    (Pi.basis fun a => (bM a).tensorProduct (bN a)).map
      ((DirectSum.linearEquivFunOnFintype k (Fin n) fun a => M a ⊗[k] N a).symm ≪≫ₗ
        LinearEquiv.ofBijective _ hbij)
  have hB : ∀ j : Σ a, JM a × JN a, B j = φ j.1 (bM j.1 j.2.1) (bN j.1 j.2.2) := fun j => by
    simp only [B, Basis.map_apply, Pi.basis_apply, LinearEquiv.trans_apply,
      LinearEquiv.ofBijective_apply, Basis.tensorProduct_apply']
    rw [DirectSum.linearEquivFunOnFintype_symm_single, DirectSum.toModule_lof,
      TensorProduct.lift.tmul]
  rw [gdim_eq_sum_T c Q hX B (δ := fun j => δM j.1 j.2.1 + δN j.1 j.2.2) fun j => ?_,
    Fintype.sum_sigma]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [gdim_eq_sum_T c Q (hM a) (bM a) (hbM a), gdim_eq_sum_T c Q (hN a) (bN a) (hbN a),
      Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => T_add _ _
  · rw [hB]
    exact hdeg _ _ _ _ _ (hbM _ _) (hbN _ _)

namespace K0

/-- The map `x ↦ gdim x • ([R(0)] ⊗ [R(0)])` from `K₀(R(0 + 0))` to the tensor square of
`K₀(R(0))`; it is the map induced by restriction. -/
noncomputable def resZero : K₀ c Q ((0 : Multiset I) + 0) →ₗ[ℤ[T;T⁻¹]]
    K₀ c Q (0 : Multiset I) ⊗[ℤ[T;T⁻¹]] K₀ c Q (0 : Multiset I) :=
  (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _ (one c Q ⊗ₜ[ℤ[T;T⁻¹]] one c Q)).comp (gdim c Q)

/-- The map `K0.resZero` sends the class of `R(0)` to `[R(0)] ⊗ [R(0)]`. -/
theorem resZero_one : resZero c Q (one c Q) = one c Q ⊗ₜ[ℤ[T;T⁻¹]] one c Q := by
  change gdim c Q (one c Q) • (one c Q ⊗ₜ[ℤ[T;T⁻¹]] one c Q) = _
  rw [gdim_one, one_smul]

/-- If a finitely generated graded module `X` over `R(0 + 0) = k` is the direct sum of the outer
tensor products of finitely generated graded modules `M a` and `N a` over `R(0)`, through
bilinear maps that add degrees, then `K0.resZero` sends the class of `X` to
`∑ₐ [M a] ⊗ [N a]`. -/
theorem resZero_of {n : ℕ} (X : GradedModuleCatB (grading c Q ((0 : Multiset I) + 0)))
    (hX : isFGProjective (grading c Q ((0 : Multiset I) + 0)) X)
    (M N : Fin n → GradedModuleCatB (grading c Q (0 : Multiset I)))
    (hM : ∀ a, isFGProjective (grading c Q 0) (M a))
    (hN : ∀ a, isFGProjective (grading c Q 0) (N a)) (φ : ∀ a, M a →ₗ[k] N a →ₗ[k] X)
    (hdeg : ∀ (a : Fin n) (d d' : ℤ) (m : M a) (x : N a), m ∈ (M a).deg d → x ∈ (N a).deg d' →
      φ a m x ∈ X.deg (d + d'))
    (hinj : Function.Injective
      (DirectSum.toModule k (Fin n) X fun a => TensorProduct.lift (φ a)))
    (hsurj : ∀ x : X, (∃ t, DirectSum.toModule k (Fin n) X
      (fun a => TensorProduct.lift (φ a)) t = x) ↔ splitIdem Q (0 : Multiset I) 0 • x = x) :
    resZero c Q (GradedK0.of X hX) =
      ∑ a, (GradedK0.of (M a) (hM a) : K₀ c Q 0) ⊗ₜ[ℤ[T;T⁻¹]]
        (GradedK0.of (N a) (hN a) : K₀ c Q 0) := by
  have hbij : Function.Bijective
      (DirectSum.toModule k (Fin n) X fun a => TensorProduct.lift (φ a)) :=
    ⟨hinj, fun x => (hsurj x).2 (by rw [splitIdem_zero_add, one_smul])⟩
  have h1 : ∀ a, (GradedK0.of (M a) (hM a) : K₀ c Q 0) ⊗ₜ[ℤ[T;T⁻¹]]
      (GradedK0.of (N a) (hN a) : K₀ c Q 0) =
      (KLRAlgebra.gdim c Q (M a) (hM a) * KLRAlgebra.gdim c Q (N a) (hN a)) •
        (one c Q ⊗ₜ[ℤ[T;T⁻¹]] one c Q) := fun a => by
    rw [← TensorProduct.smul_tmul_smul, ← gdim_of, ← gdim_of, gdim_smul_one, gdim_smul_one]
  have h2 : gdim c Q (GradedK0.of X hX) =
      ∑ a, KLRAlgebra.gdim c Q (M a) (hM a) * KLRAlgebra.gdim c Q (N a) (hN a) :=
    (gdim_of c Q X hX).trans (gdim_eq_sum_mul c Q hX hM hN φ hdeg hbij)
  refine (congrArg (fun p : ℤ[T;T⁻¹] => p • (one c Q ⊗ₜ[ℤ[T;T⁻¹]] one c Q)) h2).trans ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun a _ => (h1 a).symm

/-- There is a linear form on `K₀(R) ⊗ K₀(R)`, for `K₀(R) = ⨁_ν K₀(R(ν))`, with the value
`gdim x * gdim y` at `x ⊗ y` for `x` and `y` in the summand `K₀(R(0))`. -/
theorem exists_form_gdim [DecidableEq I] :
    ∃ F : (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹],
      ∀ x y : K₀ c Q (0 : Multiset I),
        F (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0 x ⊗ₜ[ℤ[T;T⁻¹]]
          DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0 y) = gdim c Q x * gdim c Q y := by
  let f : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
    (gdim c Q).comp (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0)
  have hf : ∀ x : K₀ c Q (0 : Multiset I),
      f (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0 x) = gdim c Q x := fun x =>
    congrArg (gdim c Q) (DirectSum.component.lof_self ..)
  refine ⟨TensorProduct.lift ((LinearMap.mul ℤ[T;T⁻¹] ℤ[T;T⁻¹]).compl₁₂ f f), fun x y => ?_⟩
  rw [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, hf, hf]
  rfl

/-- The tensor `[R(0)] ⊗ [R(0)]` in `K₀(R) ⊗ K₀(R)` is not zero. -/
theorem lof_one_tmul_lof_one_ne_zero [DecidableEq I] :
    DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0 (one c Q) ⊗ₜ[ℤ[T;T⁻¹]]
      DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0 (one c Q) ≠ 0 := by
  obtain ⟨F, hF⟩ := exists_form_gdim c Q
  intro h
  have h1 := congrArg F h
  rw [hF, gdim_one, mul_one, map_zero] at h1
  exact one_ne_zero h1

end K0

/-- A graded module `X` over `R(ν + 0)` is the outer tensor product of a graded module `M` over
`R(ν)` and `R(0)`, through the map `(m, x) ↦ ι_{ν,0}(1 ⊗ x) e(m)`, when `e : M → X` is a
bijection that preserves degrees with `e (r m) = ι_{ν,0}(r ⊗ 1) e(m)`. -/
theorem exists_restriction_decomposition_right (ν : Multiset I)
    (X : GradedModuleCatB (grading c Q (ν + 0))) (M : GradedModuleCatB (grading c Q ν))
    (e : M →+ X) (he : Function.Bijective e)
    (hsmul : ∀ (r : KLRAlgebra Q ν) (m : M), e (r • m) = juxt Q ν 0 (r ⊗ₜ[k] 1) • e m)
    (hdeg : ∀ (d : ℤ) (m : M), m ∈ M.deg d → e m ∈ X.deg d) :
    ∃ φ : ∀ _ : Fin 1, M →ₗ[k] regular (grading c Q (0 : Multiset I)) →ₗ[k] X,
      (∀ (a : Fin 1) (r : KLRAlgebra Q ν) (s : KLRAlgebra Q (0 : Multiset I))
        (m : M) (x : regular (grading c Q (0 : Multiset I))),
        φ a (r • m) (s • x) = juxt Q ν 0 (r ⊗ₜ[k] s) • φ a m x) ∧
      (∀ (a : Fin 1) (d d' : ℤ) (m : M) (x : regular (grading c Q (0 : Multiset I))),
        m ∈ M.deg d → x ∈ (regular (grading c Q (0 : Multiset I))).deg d' →
          φ a m x ∈ X.deg (d + d')) ∧
      Function.Injective (DirectSum.toModule k (Fin 1) X fun a => TensorProduct.lift (φ a)) ∧
      ∀ x : X, (∃ t, DirectSum.toModule k (Fin 1) X (fun a => TensorProduct.lift (φ a)) t = x) ↔
        splitIdem Q ν 0 • x = x := by
  let toA : regular (grading c Q (0 : Multiset I)) → KLRAlgebra Q (0 : Multiset I) := fun x => x
  let ofA : KLRAlgebra Q (0 : Multiset I) → regular (grading c Q (0 : Multiset I)) := fun a => a
  have hone : ∀ y : X, juxt Q ν 0 ((1 : KLRAlgebra Q ν) ⊗ₜ[k] (1 : KLRAlgebra Q 0)) • y = y :=
    fun y => by
      rw [← Algebra.TensorProduct.one_def, juxt_one, splitIdem_add_zero, one_smul]
  have hbase : ∀ (ρ : k) (m : M), e (ρ • m) = ρ • e m := fun ρ m => by
    change e (algebraMap k (KLRAlgebra Q ν) ρ • m) = ρ • e m
    rw [hsmul, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', map_smul, smul_assoc,
      hone]
  let φ₀ : M →ₗ[k] regular (grading c Q (0 : Multiset I)) →ₗ[k] X :=
    LinearMap.mk₂ k (fun (m : M) (x : regular (grading c Q (0 : Multiset I))) =>
        juxt Q ν 0 ((1 : KLRAlgebra Q ν) ⊗ₜ[k] toA x) • e m)
      (fun m m' x => by rw [map_add, smul_add])
      (fun ρ m x => by rw [hbase, smul_comm])
      (fun m x x' => by
        change juxt Q ν 0 ((1 : KLRAlgebra Q ν) ⊗ₜ[k] (toA x + toA x')) • e m = _
        rw [TensorProduct.tmul_add, map_add, add_smul])
      (fun ρ m x => by
        change juxt Q ν 0 ((1 : KLRAlgebra Q ν) ⊗ₜ[k] (ρ • toA x)) • e m = _
        rw [TensorProduct.tmul_smul, map_smul, smul_assoc])
  have hΦ : ∀ (m : M) (x : regular (grading c Q (0 : Multiset I))),
      DirectSum.toModule k (Fin 1) X (fun _ => TensorProduct.lift φ₀)
        (DirectSum.lof k (Fin 1) (fun _ => M ⊗[k] regular (grading c Q (0 : Multiset I))) 0
          (m ⊗ₜ[k] x)) = juxt Q ν 0 ((1 : KLRAlgebra Q ν) ⊗ₜ[k] toA x) • e m := fun m x => by
    rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]
    rfl
  have hrep : ∀ t : ⨁ _ : Fin 1, M ⊗[k] regular (grading c Q (0 : Multiset I)),
      ∃ m : M, t = DirectSum.lof k (Fin 1)
        (fun _ => M ⊗[k] regular (grading c Q (0 : Multiset I))) 0 (m ⊗ₜ[k] ofA 1) := by
    intro t
    induction t using DirectSum.induction_on with
    | zero => exact ⟨0, by rw [TensorProduct.zero_tmul, map_zero]⟩
    | of a y =>
      obtain rfl : a = 0 := Subsingleton.elim _ _
      induction y using TensorProduct.induction_on with
      | zero => exact ⟨0, by rw [TensorProduct.zero_tmul, map_zero, map_zero]⟩
      | tmul m x =>
        obtain ⟨ρ, hρ⟩ := (algebraMap_zero_bijective Q).2 (toA x)
        refine ⟨ρ • m, congrArg _ ?_⟩
        rw [TensorProduct.smul_tmul]
        exact congrArg _ (hρ.symm.trans (Algebra.algebraMap_eq_smul_one ρ))
      | add y y' hy hy' =>
        obtain ⟨m, hm⟩ := hy
        obtain ⟨m', hm'⟩ := hy'
        exact ⟨m + m', by rw [map_add, hm, hm', TensorProduct.add_tmul, map_add]⟩
    | add t t' ht ht' =>
      obtain ⟨m, rfl⟩ := ht
      obtain ⟨m', rfl⟩ := ht'
      exact ⟨m + m', by rw [TensorProduct.add_tmul, map_add]⟩
  refine ⟨fun _ => φ₀, fun _ r s m x => ?_, fun _ d d' m x hm hx => ?_, fun t t' h => ?_,
    fun x => ⟨fun _ => ?_, fun _ => ?_⟩⟩
  · change juxt Q ν 0 ((1 : KLRAlgebra Q ν) ⊗ₜ[k] (s * toA x)) • e (r • m) =
      juxt Q ν 0 (r ⊗ₜ[k] s) • juxt Q ν 0 ((1 : KLRAlgebra Q ν) ⊗ₜ[k] toA x) • e m
    rw [hsmul, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      mul_one]
  · have h1 := juxt_mem_grading Q c (one_mem_grading c Q ν) (mem_regular_deg.1 hx)
    have h2 := X.smul_mem h1 (hdeg d m hm)
    have h3 : (0 : ℤ) + d' + d = d + d' := by ring
    rw [h3] at h2
    exact h2
  · obtain ⟨m, rfl⟩ := hrep t
    obtain ⟨m', rfl⟩ := hrep t'
    rw [hΦ, hΦ] at h
    have h' : e m = e m' := (hone (e m)).symm.trans (h.trans (hone (e m')))
    rw [he.1 h']
  · rw [splitIdem_add_zero, one_smul]
  · obtain ⟨m, rfl⟩ := he.2 x
    exact ⟨_, (hΦ m (ofA 1)).trans (hone (e m))⟩

/-- A graded module `X` over `R(0 + ν)` is the outer tensor product of `R(0)` and a graded module
`N` over `R(ν)`, through the map `(x, n) ↦ ι_{0,ν}(x ⊗ 1) e(n)`, when `e : N → X` is a
bijection that preserves degrees with `e (r n) = ι_{0,ν}(1 ⊗ r) e(n)`. -/
theorem exists_restriction_decomposition_left (ν : Multiset I)
    (X : GradedModuleCatB (grading c Q (0 + ν))) (N : GradedModuleCatB (grading c Q ν))
    (e : N →+ X) (he : Function.Bijective e)
    (hsmul : ∀ (r : KLRAlgebra Q ν) (n : N), e (r • n) = juxt Q 0 ν (1 ⊗ₜ[k] r) • e n)
    (hdeg : ∀ (d : ℤ) (n : N), n ∈ N.deg d → e n ∈ X.deg d) :
    ∃ φ : ∀ _ : Fin 1, regular (grading c Q (0 : Multiset I)) →ₗ[k] N →ₗ[k] X,
      (∀ (a : Fin 1) (r : KLRAlgebra Q (0 : Multiset I)) (s : KLRAlgebra Q ν)
        (m : regular (grading c Q (0 : Multiset I))) (x : N),
        φ a (r • m) (s • x) = juxt Q 0 ν (r ⊗ₜ[k] s) • φ a m x) ∧
      (∀ (a : Fin 1) (d d' : ℤ) (m : regular (grading c Q (0 : Multiset I))) (x : N),
        m ∈ (regular (grading c Q (0 : Multiset I))).deg d → x ∈ N.deg d' →
          φ a m x ∈ X.deg (d + d')) ∧
      Function.Injective (DirectSum.toModule k (Fin 1) X fun a => TensorProduct.lift (φ a)) ∧
      ∀ x : X, (∃ t, DirectSum.toModule k (Fin 1) X (fun a => TensorProduct.lift (φ a)) t = x) ↔
        splitIdem Q 0 ν • x = x := by
  let toA : regular (grading c Q (0 : Multiset I)) → KLRAlgebra Q (0 : Multiset I) := fun x => x
  let ofA : KLRAlgebra Q (0 : Multiset I) → regular (grading c Q (0 : Multiset I)) := fun a => a
  have hone : ∀ y : X, juxt Q 0 ν ((1 : KLRAlgebra Q 0) ⊗ₜ[k] (1 : KLRAlgebra Q ν)) • y = y :=
    fun y => by
      rw [← Algebra.TensorProduct.one_def, juxt_one, splitIdem_zero_add, one_smul]
  have hbase : ∀ (ρ : k) (n : N), e (ρ • n) = ρ • e n := fun ρ n => by
    change e (algebraMap k (KLRAlgebra Q ν) ρ • n) = ρ • e n
    rw [hsmul, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, map_smul, smul_assoc,
      hone]
  let φ₀ : regular (grading c Q (0 : Multiset I)) →ₗ[k] N →ₗ[k] X :=
    LinearMap.mk₂ k (fun (x : regular (grading c Q (0 : Multiset I))) (n : N) =>
        juxt Q 0 ν (toA x ⊗ₜ[k] (1 : KLRAlgebra Q ν)) • e n)
      (fun x x' n => by
        change juxt Q 0 ν ((toA x + toA x') ⊗ₜ[k] (1 : KLRAlgebra Q ν)) • e n = _
        rw [TensorProduct.add_tmul, map_add, add_smul])
      (fun ρ x n => by
        change juxt Q 0 ν ((ρ • toA x) ⊗ₜ[k] (1 : KLRAlgebra Q ν)) • e n = _
        rw [← TensorProduct.smul_tmul', map_smul, smul_assoc])
      (fun x n n' => by rw [map_add, smul_add])
      (fun ρ x n => by rw [hbase, smul_comm])
  have hΦ : ∀ (x : regular (grading c Q (0 : Multiset I))) (n : N),
      DirectSum.toModule k (Fin 1) X (fun _ => TensorProduct.lift φ₀)
        (DirectSum.lof k (Fin 1) (fun _ => regular (grading c Q (0 : Multiset I)) ⊗[k] N) 0
          (x ⊗ₜ[k] n)) = juxt Q 0 ν (toA x ⊗ₜ[k] (1 : KLRAlgebra Q ν)) • e n := fun x n => by
    rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]
    rfl
  have hrep : ∀ t : ⨁ _ : Fin 1, regular (grading c Q (0 : Multiset I)) ⊗[k] N,
      ∃ n : N, t = DirectSum.lof k (Fin 1)
        (fun _ => regular (grading c Q (0 : Multiset I)) ⊗[k] N) 0 (ofA 1 ⊗ₜ[k] n) := by
    intro t
    induction t using DirectSum.induction_on with
    | zero => exact ⟨0, by rw [TensorProduct.tmul_zero, map_zero]⟩
    | of a y =>
      obtain rfl : a = 0 := Subsingleton.elim _ _
      induction y using TensorProduct.induction_on with
      | zero => exact ⟨0, by rw [TensorProduct.tmul_zero, map_zero, map_zero]⟩
      | tmul x n =>
        obtain ⟨ρ, hρ⟩ := (algebraMap_zero_bijective Q).2 (toA x)
        refine ⟨ρ • n, congrArg _ ?_⟩
        rw [← TensorProduct.smul_tmul]
        exact congrArg (· ⊗ₜ[k] n) (hρ.symm.trans (Algebra.algebraMap_eq_smul_one ρ))
      | add y y' hy hy' =>
        obtain ⟨n, hn⟩ := hy
        obtain ⟨n', hn'⟩ := hy'
        exact ⟨n + n', by rw [map_add, hn, hn', TensorProduct.tmul_add, map_add]⟩
    | add t t' ht ht' =>
      obtain ⟨n, rfl⟩ := ht
      obtain ⟨n', rfl⟩ := ht'
      exact ⟨n + n', by rw [TensorProduct.tmul_add, map_add]⟩
  refine ⟨fun _ => φ₀, fun _ r s m x => ?_, fun _ d d' m x hm hx => ?_, fun t t' h => ?_,
    fun x => ⟨fun _ => ?_, fun _ => ?_⟩⟩
  · change juxt Q 0 ν ((r * toA m) ⊗ₜ[k] (1 : KLRAlgebra Q ν)) • e (s • x) =
      juxt Q 0 ν (r ⊗ₜ[k] s) • juxt Q 0 ν (toA m ⊗ₜ[k] (1 : KLRAlgebra Q ν)) • e x
    rw [hsmul, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      mul_one]
  · have h1 := juxt_mem_grading Q c (mem_regular_deg.1 hm) (one_mem_grading c Q ν)
    have h2 := X.smul_mem h1 (hdeg d' x hx)
    rw [add_zero] at h2
    exact h2
  · obtain ⟨n, rfl⟩ := hrep t
    obtain ⟨n', rfl⟩ := hrep t'
    rw [hΦ, hΦ] at h
    have h' : e n = e n' := (hone (e n)).symm.trans (h.trans (hone (e n')))
    rw [he.1 h']
  · rw [splitIdem_zero_add, one_smul]
  · obtain ⟨n, rfl⟩ := he.2 x
    exact ⟨_, (hΦ (ofA 1) n).trans (hone (e n))⟩

end BaseField

end KLRAlgebra
