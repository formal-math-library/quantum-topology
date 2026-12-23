import Canon.Lemmas.KLR.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Rescaling the generators of Khovanov–Lauda–Rouquier algebras

Let `Q` and `Q'` be two matrices of polynomials and let `ε i`, `η i j` be units of the ground
ring.  If `Q i j (ε i u, ε j v) = η i j η j i Q' i j (u, v)` for `i ≠ j` and `η i i ε i = 1`,
then the substitution `x_{a,i} ↦ ε (i a) x_{a,i}`, `τ_{a,i} ↦ η (i a) (i (a + 1)) τ_{a,i}` is an
isomorphism from `R(ν)` for `Q` to `R(ν)` for `Q'` that preserves degrees.  A change of signs is
the standard example: it compares the matrices `u + v` and `±(u - v)` of a tree.

## Main definitions and results

* `KLRAlgebra.IsRescaling Q Q' ε η`: the two conditions on the units.
* `KLRAlgebra.IsRescaling.algEquiv`: the isomorphism of algebras.
* `KLRAlgebra.IsRescaling.hom_mem_grading`: it preserves degrees.
-/

universe u v

open Finset

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k]

section Eval

variable {A : Type*} [Semiring A] [Algebra k A]

/-- The sum defining `divDiff p` may be taken over any finite set containing the support of
`p`. -/
theorem divDiff_eq_sum_of_subset {p : MvPolynomial (Fin 2) k} {s : Finset (Fin 2 →₀ ℕ)}
    (h : p.support ⊆ s) (e x y z : A) :
    divDiff p e x y z =
      ∑ m ∈ s, p.coeff m • ∑ j ∈ range (m 0), e * x ^ j * z ^ (m 0 - 1 - j) * y ^ m 1 := by
  unfold divDiff
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.1 hm, zero_smul]

/-- The value of `p` at multiples `a x`, `b y` is `s` times the value of `p'` at `x`, `y` when
the coefficients of `p (a u, b v)` are `s` times those of `p'`. -/
theorem evalTwo_smul_smul {p p' : MvPolynomial (Fin 2) k} {a b s : k}
    (h : ∀ m : Fin 2 →₀ ℕ, a ^ m 0 * b ^ m 1 * p.coeff m = s * p'.coeff m) (e x y : A) :
    evalTwo p e (a • x) (b • y) = s • evalTwo p' e x y := by
  classical
  rw [evalTwo_eq_sum (s := p.support ∪ p'.support) Finset.subset_union_left,
    evalTwo_eq_sum (s := p.support ∪ p'.support) Finset.subset_union_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [smul_pow, mul_smul_comm, smul_mul_assoc, smul_smul]
  rw [← h m]
  congr 1
  ring

/-- The divided difference of `p` at multiples `a x`, `b y`, `a z`, multiplied by `a`, is `s`
times the divided difference of `p'` at `x`, `y`, `z` when the coefficients of `p (a u, b v)`
are `s` times those of `p'`. -/
theorem smul_divDiff_smul {p p' : MvPolynomial (Fin 2) k} {a b s : k}
    (h : ∀ m : Fin 2 →₀ ℕ, a ^ m 0 * b ^ m 1 * p.coeff m = s * p'.coeff m) (e x y z : A) :
    a • divDiff p e (a • x) (b • y) (a • z) = s • divDiff p' e x y z := by
  classical
  rw [divDiff_eq_sum_of_subset (s := p.support ∪ p'.support) Finset.subset_union_left,
    divDiff_eq_sum_of_subset (s := p.support ∪ p'.support) Finset.subset_union_right,
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h0 : a * (a ^ j * a ^ (m 0 - 1 - j)) = a ^ m 0 := by
    rw [← pow_add, ← pow_succ']
    congr 1
    have := Finset.mem_range.1 hj
    omega
  simp only [smul_pow, mul_smul_comm, smul_mul_assoc, smul_smul]
  congr 1
  rw [← h m, ← h0]
  ring

end Eval

/-- The units `ε i` on the dots and `η i j` on the crossings carry the matrix `Q` to the matrix
`Q'`: for `i ≠ j` the polynomial `Q i j (ε i u, ε j v)` is `η i j η j i` times `Q' i j`, and
`η i i ε i = 1`, so that the relation of the nilHecke ring is kept. -/
structure IsRescaling (Q Q' : I → I → MvPolynomial (Fin 2) k) (ε : I → kˣ) (η : I → I → kˣ) :
    Prop where
  /-- The crossing of two strands of one colour is scaled by the inverse of the scale of a
  dot. -/
  mul_self : ∀ i, η i i * ε i = 1
  /-- The substitution turns `Q i j` into a multiple of `Q' i j`. -/
  coeff_eq : ∀ i j, i ≠ j → ∀ m : Fin 2 →₀ ℕ,
    (ε i : k) ^ m 0 * (ε j : k) ^ m 1 * (Q i j).coeff m =
      (η i j : k) * (η j i : k) * (Q' i j).coeff m

/-- The images of the generators of `R(ν)`: the idempotents are kept, a dot on a strand of
colour `i` is multiplied by `ε i` and a crossing of strands of colours `i`, `j` by `η i j`. -/
noncomputable def rescaleGen (Q' : I → I → MvPolynomial (Fin 2) k) (ε : I → kˣ)
    (η : I → I → kˣ) (ν : Multiset I) : Gen ν → KLRAlgebra Q' ν
  | Sum3.in₀ i => idem Q' i
  | Sum3.in₁ (a, i) => (ε (i a) : k) • dot Q' a i
  | Sum3.in₂ (a, i) => (η (i (lo a)) (i (hi a)) : k) • cross Q' a i

namespace IsRescaling

variable {Q Q' : I → I → MvPolynomial (Fin 2) k} {ε : I → kˣ} {η : I → I → kˣ}

/-- The inverse units carry `Q'` back to `Q`. -/
theorem symm (h : IsRescaling Q Q' ε η) :
    IsRescaling Q' Q (fun i => (ε i)⁻¹) (fun i j => (η i j)⁻¹) where
  mul_self i := by
    rw [← mul_inv, h.mul_self, inv_one]
  coeff_eq i j hij m := by
    have e := h.coeff_eq i j hij m
    have h1 : ((((ε i)⁻¹ : kˣ) : k) ^ m 0) * (ε i : k) ^ m 0 = 1 := by
      rw [← mul_pow, Units.inv_mul, one_pow]
    have h2 : ((((ε j)⁻¹ : kˣ) : k) ^ m 1) * (ε j : k) ^ m 1 = 1 := by
      rw [← mul_pow, Units.inv_mul, one_pow]
    have h3 : (((η i j)⁻¹ : kˣ) : k) * (η i j : k) = 1 := Units.inv_mul _
    have h4 : (((η j i)⁻¹ : kˣ) : k) * (η j i : k) = 1 := Units.inv_mul _
    linear_combination
      (-(((ε i)⁻¹ : kˣ) : k) ^ m 0 * (((ε j)⁻¹ : kˣ) : k) ^ m 1 *
        (((η i j)⁻¹ : kˣ) : k) * (((η j i)⁻¹ : kˣ) : k)) * e +
      ((((η i j)⁻¹ : kˣ) : k) * (((η j i)⁻¹ : kˣ) : k) * (Q i j).coeff m *
        (((ε j)⁻¹ : kˣ) : k) ^ m 1 * (ε j : k) ^ m 1) * h1 +
      ((((η i j)⁻¹ : kˣ) : k) * (((η j i)⁻¹ : kˣ) : k) * (Q i j).coeff m) * h2 -
      ((((ε i)⁻¹ : kˣ) : k) ^ m 0 * (((ε j)⁻¹ : kˣ) : k) ^ m 1 * (Q' i j).coeff m *
        (((η j i)⁻¹ : kˣ) : k) * (η j i : k)) * h3 -
      ((((ε i)⁻¹ : kˣ) : k) ^ m 0 * (((ε j)⁻¹ : kˣ) : k) ^ m 1 * (Q' i j).coeff m) * h4

theorem mul_self_coe (h : IsRescaling Q Q' ε η) (i : I) : (η i i : k) * (ε i : k) = 1 := by
  rw [← Units.val_mul, h.mul_self, Units.val_one]

/-- The defining relations of `R(ν)` for `Q` hold for the rescaled generators of `R(ν)` for
`Q'`. -/
theorem rescaleGen_rel (h : IsRescaling Q Q' ε η) {ν : Multiset I}
    ⦃p q : FreeAlgebra k (Gen ν)⦄ (hpq : Rel Q ν p q) :
    FreeAlgebra.lift k (rescaleGen Q' ε η ν) p = FreeAlgebra.lift k (rescaleGen Q' ε η ν) q := by
  have Fi : ∀ i, FreeAlgebra.lift k (rescaleGen Q' ε η ν) (idemF i) = idem Q' i :=
    fun i => by simp [idemF, rescaleGen]
  have Fd : ∀ a i, FreeAlgebra.lift k (rescaleGen Q' ε η ν) (dotF a i) =
      (ε (i a) : k) • dot Q' a i :=
    fun a i => by simp [dotF, rescaleGen]
  have Fc : ∀ a i, FreeAlgebra.lift k (rescaleGen Q' ε η ν) (crossF a i) =
      (η (i (lo a)) (i (hi a)) : k) • cross Q' a i :=
    fun a i => by simp [crossF, rescaleGen]
  rcases hpq with ⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, i, rfl, rfl⟩ |
    ⟨a, i, rfl, rfl⟩ | ⟨a, b, i, rfl, rfl⟩ | ⟨a, i, hi', rfl, rfl⟩ | ⟨a, i, hi', rfl, rfl⟩ |
    ⟨a, b, i, hab, rfl, rfl⟩ | ⟨a, b, i, h1, h2, rfl, rfl⟩ | ⟨a, i, hi', rfl, rfl⟩ |
    ⟨a, i, hi', rfl, rfl⟩ | ⟨a, i, hi', rfl, rfl⟩ | ⟨a, i, hi', rfl, rfl⟩ |
    ⟨a, b, i, hab, hi', rfl, rfl⟩ | ⟨a, b, i, hab, h1, h2, rfl, rfl⟩
  · simp only [map_mul, Fi, idem_mul_idem]
  · simp only [map_mul, map_zero, Fi, idem_mul_idem_of_ne Q' hij]
  · rw [finsum_eq_sum_of_fintype, map_sum, map_one]
    simp only [Fi]
    exact sum_idem Q'
  · simp only [map_mul, Fi, Fd, mul_smul_comm, smul_mul_assoc, idem_mul_dot_mul_idem]
  · simp only [map_mul, Fi, Fc, mul_smul_comm, smul_mul_assoc, idem_mul_cross_mul_idem]
  · simp only [map_mul, Fd, mul_smul_comm, smul_mul_assoc, dot_mul_dot_comm Q' a b i]
    rw [smul_comm]
  · simp only [map_mul, map_zero, Fc, mul_smul_comm, smul_mul_assoc,
      cross_mul_cross_of_eq Q' hi', smul_zero]
  · simp only [map_mul, map_evalTwo, Fc, Fd, Fi, mul_smul_comm, smul_mul_assoc,
      cross_mul_cross_of_ne Q' hi', Seq.swap_apply_lo, Seq.swap_apply_hi, smul_smul]
    rw [evalTwo_smul_smul (h.coeff_eq _ _ hi')]
  · have e1 : ∀ c : Fin (Multiset.card ν), c = lo a ∨ c = hi a → i.swap b c = i c := by
      intro c hc
      refine Seq.swap_apply_of_ne i (fun h' => ?_) fun h' => ?_ <;>
        rcases hc with rfl | rfl <;> simp [Fin.ext_iff] at h' <;> omega
    have e2 : ∀ c : Fin (Multiset.card ν), c = lo b ∨ c = hi b → i.swap a c = i c := by
      intro c hc
      refine Seq.swap_apply_of_ne i (fun h' => ?_) fun h' => ?_ <;>
        rcases hc with rfl | rfl <;> simp [Fin.ext_iff] at h' <;> omega
    simp only [map_mul, Fc, mul_smul_comm, smul_mul_assoc, cross_mul_cross_far Q' i hab,
      e1 _ (Or.inl rfl), e1 _ (Or.inr rfl), e2 _ (Or.inl rfl), e2 _ (Or.inr rfl)]
    rw [smul_comm]
  · simp only [map_mul, Fc, Fd, mul_smul_comm, smul_mul_assoc, cross_mul_dot_far Q' i h1 h2,
      Seq.swap_apply_of_ne i h1 h2]
    rw [smul_comm]
  · simp only [map_mul, Fc, Fd, mul_smul_comm, smul_mul_assoc, cross_mul_dot_lo_of_ne Q' hi',
      Seq.swap_apply_hi]
    rw [smul_comm]
  · simp only [map_mul, Fc, Fd, mul_smul_comm, smul_mul_assoc, cross_mul_dot_hi_of_ne Q' hi',
      Seq.swap_apply_lo]
    rw [smul_comm]
  · have e : (η (i (lo a)) (i (lo a)) : k) * (ε (i (lo a)) : k) = 1 := h.mul_self_coe _
    simp only [map_mul, map_add, Fc, Fd, Fi, mul_smul_comm, smul_mul_assoc, smul_smul, ← hi']
    rw [mul_comm, e, one_smul, one_smul, cross_mul_dot_lo_of_eq Q' hi']
  · have e : (η (i (lo a)) (i (lo a)) : k) * (ε (i (lo a)) : k) = 1 := h.mul_self_coe _
    simp only [map_mul, map_add, Fc, Fd, Fi, mul_smul_comm, smul_mul_assoc, smul_smul, ← hi']
    rw [mul_comm, e, one_smul, one_smul, cross_mul_dot_hi_of_eq Q' hi']
  · have hb : lo b = hi a := Fin.ext (by simp [hab])
    have n2 : hi b ≠ lo a := fun h' => by simp [Fin.ext_iff] at h'; omega
    have n3 : hi b ≠ hi a := fun h' => by simp [Fin.ext_iff] at h'; omega
    have n4 : lo a ≠ lo b := fun h' => by simp [Fin.ext_iff] at h'; omega
    have n5 : lo a ≠ hi b := n2.symm
    have g1 : i.swap a (lo b) = i (lo a) := by rw [hb, Seq.swap_apply_hi]
    have g2 : i.swap a (hi b) = i (hi b) := Seq.swap_apply_of_ne i n2 n3
    have g3 : i.swap b (lo a) = i (lo a) := Seq.swap_apply_of_ne i n4 n5
    have g4 : i.swap b (hi a) = i (hi b) := by rw [← hb, Seq.swap_apply_lo]
    have g5 : (i.swap a).swap b (lo a) = i (hi a) := by
      rw [Seq.swap_apply_of_ne _ n4 n5, Seq.swap_apply_lo]
    have g6 : (i.swap a).swap b (hi a) = i (hi b) := by rw [← hb, Seq.swap_apply_lo, g2]
    have g7 : (i.swap b).swap a (lo b) = i (lo a) := by rw [hb, Seq.swap_apply_hi, g3]
    have g8 : (i.swap b).swap a (hi b) = i (hi a) := by
      rw [Seq.swap_apply_of_ne _ n2 n3, Seq.swap_apply_hi, hb]
    have g9 : i (lo b) = i (hi a) := by rw [hb]
    simp only [map_mul, Fc, mul_smul_comm, smul_mul_assoc, smul_smul, braid Q' i hab hi',
      g1, g2, g3, g4, g5, g6, g7, g8, g9]
    congr 1
    ring
  · have hb : lo b = hi a := Fin.ext (by simp [hab])
    have n2 : hi b ≠ lo a := fun h' => by simp [Fin.ext_iff] at h'; omega
    have n3 : hi b ≠ hi a := fun h' => by simp [Fin.ext_iff] at h'; omega
    have n4 : lo a ≠ lo b := fun h' => by simp [Fin.ext_iff] at h'; omega
    have n5 : lo a ≠ hi b := n2.symm
    have g1 : i.swap a (lo b) = i (lo a) := by rw [hb, Seq.swap_apply_hi]
    have g2 : i.swap a (hi b) = i (hi b) := Seq.swap_apply_of_ne i n2 n3
    have g3 : i.swap b (lo a) = i (lo a) := Seq.swap_apply_of_ne i n4 n5
    have g4 : i.swap b (hi a) = i (hi b) := by rw [← hb, Seq.swap_apply_lo]
    have g5 : (i.swap a).swap b (lo a) = i (hi a) := by
      rw [Seq.swap_apply_of_ne _ n4 n5, Seq.swap_apply_lo]
    have g6 : (i.swap a).swap b (hi a) = i (hi b) := by rw [← hb, Seq.swap_apply_lo, g2]
    have g7 : (i.swap b).swap a (lo b) = i (lo a) := by rw [hb, Seq.swap_apply_hi, g3]
    have g8 : (i.swap b).swap a (hi b) = i (hi a) := by
      rw [Seq.swap_apply_of_ne _ n2 n3, Seq.swap_apply_hi, hb]
    have g9 : i (lo b) = i (hi a) := by rw [hb]
    have e : (η (i (lo a)) (i (lo a)) : k) * (ε (i (lo a)) : k) = 1 := h.mul_self_coe _
    simp only [map_mul, map_add, map_divDiff, Fc, Fd, Fi, mul_smul_comm, smul_mul_assoc,
      smul_smul, braid_of_eq Q' hab h1 h2, smul_add, g1, g2, g3, g4, g5, g6, g7, g8, g9, ← h1]
    have key := smul_divDiff_smul (A := KLRAlgebra Q' ν) (h.coeff_eq _ _ h2) (idem Q' i)
      (dot Q' (lo a) i) (dot Q' (hi a) i) (dot Q' (hi b) i)
    have key' := congrArg (fun t => (η (i (lo a)) (i (lo a)) : k) • t) key
    simp only [smul_smul, e, one_smul] at key'
    rw [key']
    congr 2 <;> ring

/-- The homomorphism from `R(ν)` for `Q` to `R(ν)` for `Q'` given by the rescaling. -/
noncomputable def hom (h : IsRescaling Q Q' ε η) (ν : Multiset I) :
    KLRAlgebra Q ν →ₐ[k] KLRAlgebra Q' ν :=
  lift Q (rescaleGen Q' ε η ν) h.rescaleGen_rel

variable (h : IsRescaling Q Q' ε η) {ν : Multiset I}

theorem hom_idem (i : Seq ν) : h.hom ν (idem Q i) = idem Q' i := by
  rw [hom, lift_idem]
  rfl

theorem hom_dot (a : Fin (Multiset.card ν)) (i : Seq ν) :
    h.hom ν (dot Q a i) = (ε (i a) : k) • dot Q' a i := by
  rw [hom, lift_dot]
  rfl

theorem hom_cross (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    h.hom ν (cross Q a i) = (η (i (lo a)) (i (hi a)) : k) • cross Q' a i := by
  rw [hom, lift_cross]
  rfl

/-- Rescaling back is the identity. -/
theorem symm_hom_hom (x : KLRAlgebra Q ν) : h.symm.hom ν (h.hom ν x) = x := by
  have e : (h.symm.hom ν).comp (h.hom ν) = AlgHom.id k (KLRAlgebra Q ν) := by
    refine hom_ext Q (fun i => ?_) (fun a i => ?_) fun a i => ?_
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, hom_idem]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, hom_dot, map_smul, smul_smul,
        Units.mul_inv, one_smul]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, hom_cross, map_smul, smul_smul,
        Units.mul_inv, one_smul]
  exact DFunLike.congr_fun e x

/-- Rescaling is the inverse of rescaling back. -/
theorem hom_symm_hom (x : KLRAlgebra Q' ν) : h.hom ν (h.symm.hom ν x) = x := by
  have e : (h.hom ν).comp (h.symm.hom ν) = AlgHom.id k (KLRAlgebra Q' ν) := by
    refine hom_ext Q' (fun i => ?_) (fun a i => ?_) fun a i => ?_
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, hom_idem]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, hom_dot, map_smul, smul_smul,
        Units.inv_mul, one_smul]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, hom_cross, map_smul, smul_smul,
        Units.inv_mul, one_smul]
  exact DFunLike.congr_fun e x

/-- The rescaling is an isomorphism of algebras. -/
noncomputable def algEquiv (ν : Multiset I) : KLRAlgebra Q ν ≃ₐ[k] KLRAlgebra Q' ν :=
  AlgEquiv.ofAlgHom (h.hom ν) (h.symm.hom ν) (AlgHom.ext h.hom_symm_hom)
    (AlgHom.ext h.symm_hom_hom)

theorem algEquiv_apply (x : KLRAlgebra Q ν) : h.algEquiv ν x = h.hom ν x :=
  rfl

/-- The rescaling preserves degrees. -/
theorem hom_mem_grading (c : I → I → ℤ) {d : ℤ} {x : KLRAlgebra Q ν}
    (hx : x ∈ grading c Q ν d) : h.hom ν x ∈ grading c Q' ν d := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, rfl, rfl⟩ := hy
    induction l with
    | nil => simpa using one_mem_grading c Q' ν
    | cons g l ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, map_mul]
      refine mul_mem_grading c Q' ν ?_ ih
      rw [hom, lift_mk, FreeAlgebra.lift_ι_apply]
      rcases g with i | ⟨a, i⟩ | ⟨a, i⟩
      · exact mem_grading_gen c Q' ν (Sum3.in₀ i)
      · exact Submodule.smul_mem _ _ (mem_grading_gen c Q' ν (Sum3.in₁ (a, i)))
      · exact Submodule.smul_mem _ _ (mem_grading_gen c Q' ν (Sum3.in₂ (a, i)))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul r x _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih

end IsRescaling

end KLRAlgebra
