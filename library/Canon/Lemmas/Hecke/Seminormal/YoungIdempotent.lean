/-
The idempotents of Aiston and Morton are multiples of matrix units.
-/
import Canon.Lemmas.Hecke.GenericSemisimple
import Canon.Lemmas.Hecke.Seminormal.AdmissibleField
import Canon.Lemmas.Hecke.Seminormal.UniversalRing
import Canon.Lemmas.Hecke.Seminormal.YoungSupport
import Canon.Lemmas.Hecke.ShiftOne
import Canon.Lemmas.Hecke.StabilizerSum
import Canon.Lemmas.Hecke.Symmetrizer

/-!
# The quasi-idempotents of Young diagrams in the Hecke algebra

Let `P` be a row reading and `Q` a column reading tableau of one shape, let `X` be the lift of a
permutation `β` and `Y` its inverse.  The element `e = A X B Y`, with `A` the symmetriser of the
rows of `P` and `B` the antisymmetriser of the columns of `Q`, is the element of Aiston and
Morton.  Its seminormal matrix has only the row of `P`, so `e * e = α • e` with `α` its entry at
`(P, P)`, and a trace takes on `e` the value `α` times its value on the matrix unit of `P`.  When
the parameter is transcendental and `β` carries the cells of `Q` to those of `P`, the scalar `α`
is not zero: at `t = 1` it would make a Young symmetriser square to zero.

## Main results

* `HeckeAlgebraB.ContentRep.youngElt`: the element.
* `HeckeAlgebraB.ContentRep.youngElt_mul_self`: `e * e = α • e`.
* `HeckeAlgebraB.ContentRep.map_youngElt`: the value of a trace.
* `HeckeAlgebraB.ContentRep.youngScalar_eq_lift`: `α` is the image of the universal scalar.
* `HeckeAlgebraB.ContentRep.youngScalar_ne_zero`: `α ≠ 0`.
-/

open Equiv Finset

namespace MonoidAlgebra

variable {G : Type*} [Group G] [DecidableEq G]

/-- In the rational group algebra let `A` be the sum of a subgroup `S` and `C` a sum of the
elements of a set `D` with weights invariant under inverses, with `S ∩ D = {1}` and weight `1` at
`1`.  Then `(A * C) * (A * C)` is not zero. -/
theorem mul_mul_self_ne_zero_of_inter_eq_one (S D : Finset G) (ε : G → ℚ) (h1S : (1 : G) ∈ S)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hS' : ∀ a ∈ S, a⁻¹ ∈ S) (h1D : (1 : G) ∈ D)
    (hD' : ∀ a ∈ D, a⁻¹ ∈ D) (hε : ∀ a ∈ D, ε a⁻¹ = ε a) (hε1 : ε 1 = 1)
    (hSD : ∀ a ∈ S, a ∈ D → a = 1) :
    ((∑ a ∈ S, single a (1 : ℚ)) * ∑ c ∈ D, single c (ε c)) *
      ((∑ a ∈ S, single a (1 : ℚ)) * ∑ c ∈ D, single c (ε c)) ≠ 0 := by
  intro h
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ a ∈ S, single a (1 : ℚ) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ c ∈ D, single c (ε c) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = A * C * A := ⟨_, rfl⟩
  rw [← hA, ← hC] at h
  have hAA : A * A = (S.card : ℚ) • A := by
    rw [hA, Finset.sum_mul, Finset.sum_congr rfl fun a ha => ?_, Finset.sum_const,
      Nat.cast_smul_eq_nsmul]
    rw [Finset.mul_sum]
    simp only [single_mul_single, one_mul]
    exact Finset.sum_nbij' (fun b => a * b) (fun b => a⁻¹ * b) (fun b hb => hS a ha b hb)
      (fun b hb => hS a⁻¹ (hS' a ha) b hb) (fun b _ => inv_mul_cancel_left a b)
      (fun b _ => mul_inv_cancel_left a b) fun b _ => rfl
  have hpp : p * p = 0 := by
    calc p * p = A * C * (A * A) * C * A := by rw [hp]; simp only [mul_assoc]
      _ = (S.card : ℚ) • (A * C * (A * C) * A) := by
          rw [hAA, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
          congr 1
          simp only [mul_assoc]
      _ = 0 := by rw [h, zero_mul, smul_zero]
  -- the coefficients of `A * C * A`
  have hcoeff : ∀ g, p.coeff g =
      ∑ x ∈ S ×ˢ D ×ˢ S, if x.1 * x.2.1 * x.2.2 = g then ε x.2.1 else 0 := by
    intro g
    have hp' : p = ∑ x ∈ S ×ˢ D ×ˢ S, single (x.1 * x.2.1 * x.2.2) (ε x.2.1) := by
      rw [hp, hA, hC, Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, Finset.sum_product]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [single_mul_single, single_mul_single, one_mul, mul_one]
    rw [hp', coeff_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun x _ => by rw [coeff_single, Finsupp.single_apply]
  have hsymm : ∀ g, p.coeff g⁻¹ = p.coeff g := by
    intro g
    rw [hcoeff, hcoeff]
    refine Finset.sum_nbij' (fun x => (x.2.2⁻¹, x.2.1⁻¹, x.1⁻¹))
      (fun x => (x.2.2⁻¹, x.2.1⁻¹, x.1⁻¹)) ?_ ?_ (fun x _ => by simp) (fun x _ => by simp) ?_
    · intro x hx
      simp only [Finset.mem_product] at hx ⊢
      exact ⟨hS' _ hx.2.2, hD' _ hx.2.1, hS' _ hx.1⟩
    · intro x hx
      simp only [Finset.mem_product] at hx ⊢
      exact ⟨hS' _ hx.2.2, hD' _ hx.2.1, hS' _ hx.1⟩
    · intro x hx
      simp only [Finset.mem_product] at hx
      have e : x.2.2⁻¹ * x.2.1⁻¹ * x.1⁻¹ = (x.1 * x.2.1 * x.2.2)⁻¹ := by group
      simp only [e, inv_eq_iff_eq_inv, hε _ hx.2.1]
  have hone : p.coeff 1 = S.card := by
    rw [hcoeff, Finset.sum_product]
    have : ∀ a ∈ S, (∑ y ∈ D ×ˢ S, if a * y.1 * y.2 = 1 then ε y.1 else 0) = 1 := by
      intro a ha
      rw [Finset.sum_eq_single (1, a⁻¹)]
      · simp [hε1]
      · intro y hy hne
        rw [if_neg]
        intro hy1
        simp only [Finset.mem_product] at hy
        have e : y.1 = a⁻¹ * y.2⁻¹ := by
          rw [show y.1 = a⁻¹ * (a * y.1 * y.2) * y.2⁻¹ by group, hy1, mul_one]
        have e1 := hSD y.1 (e ▸ hS _ (hS' a ha) _ (hS' _ hy.2)) hy.1
        rw [e1, mul_one] at hy1
        exact hne (Prod.ext e1 (eq_inv_of_mul_eq_one_right hy1))
      · intro hn
        exact absurd (Finset.mem_product.2 ⟨h1D, hS' a ha⟩) hn
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsq : (p * p).coeff 1 = ∑ g ∈ p.coeff.support, p.coeff g ^ 2 := by
    rw [coeff_mul_apply_left, Finsupp.sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [mul_one, hsymm, sq]
  have hmem : (1 : G) ∈ p.coeff.support := by
    rw [Finsupp.mem_support_iff, hone, Nat.cast_ne_zero]
    exact (Finset.card_pos.2 ⟨1, h1S⟩).ne'
  rw [hpp, coeff_zero, Finsupp.zero_apply] at hsq
  have hle := Finset.single_le_sum (f := fun g => p.coeff g ^ 2) (fun g _ => sq_nonneg _) hmem
  rw [← hsq, hone] at hle
  have hpos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.2 (Finset.card_pos.2 ⟨1, h1S⟩)
  exact hle.not_gt (pow_pos hpos _)

end MonoidAlgebra

namespace HeckeAlgebraB

namespace ContentRep

open YoungDiagram TensorRep

variable {R : Type*} [CommRing R] {t : Rˣ} {m : ℕ}

/-- The generators, indexed by `Fin m`, of the Hecke algebra on `m + 1` strands. -/
def genT (t : Rˣ) (i : Fin m) : HeckeAlgebraB R ((t : R) - 1) t (m + 1) :=
  T ((t : R) - 1) (t : R) i

/-- The generators satisfy the braid relations. -/
theorem braidRel_genT (t : Rˣ) : Garside.Perm.BraidRel (genT (m := m) t) :=
  ⟨fun i j h => T_comm ((t : R) - 1) (t : R) (n := m + 1) i j h,
    fun i j h => T_braid ((t : R) - 1) (t : R) (n := m + 1) i j h.symm⟩

/-- The quadratic relation of the generators. -/
theorem genT_mul_self (t : Rˣ) (i : Fin m) :
    genT t i * genT t i = ((t : R) - 1) • genT t i + (t : R) • 1 :=
  (T_mul_self ((t : R) - 1) (t : R) (n := m + 1) i).trans (by rw [genT, Algebra.algebraMap_eq_smul_one])

/-- The lift `T_π` of a permutation. -/
noncomputable def permT (t : Rˣ) (π : Equiv.Perm (Fin (m + 1))) :
    HeckeAlgebraB R ((t : R) - 1) t (m + 1) :=
  Garside.Perm.permBraid (genT t) π

/-- The lifts of permutations are units. -/
theorem isUnit_permT (t : Rˣ) (π : Equiv.Perm (Fin (m + 1))) : IsUnit (permT t π) := by
  obtain ⟨w, rfl, hw⟩ := Garside.Perm.exists_isReduced π
  rw [permT, Garside.Perm.permBraid_wordPerm (braidRel_genT t) hw]
  clear hw
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons]
    exact (isUnit_T _ _ t.isUnit (n := m + 1) i).mul ih

/-- The symmetriser of the rows of a tableau. -/
noncomputable def youngRow (t : Rˣ) (P : Std (m + 1)) : HeckeAlgebraB R ((t : R) - 1) t (m + 1) :=
  Garside.Perm.stabSum (genT t) (1 : R) fun a => (P.box a).1

/-- The antisymmetriser of the columns of a tableau. -/
noncomputable def youngCol (t : Rˣ) (Q : Std (m + 1)) : HeckeAlgebraB R ((t : R) - 1) t (m + 1) :=
  Garside.Perm.stabSum (genT t) (-(↑t⁻¹ : R)) fun a => (Q.box a).2

/-- The generators of one row absorb the symmetriser of the rows. -/
theorem T_mul_youngRow (t : Rˣ) (P : Std (m + 1)) (i : Fin (m + 1 - 1))
    (h : (P.box (posL i)).1 = (P.box (posR i)).1) :
    T ((t : R) - 1) (t : R) i * youngRow t P = (t : R) • youngRow t P := by
  have h1 := Garside.Perm.gen_mul_stabSum (c := (1 : R)) (f := fun a => (P.box a).1)
    (braidRel_genT t) (genT_mul_self t) (by ring) (i := (i : Fin m)) h
  rwa [one_mul] at h1

/-- The generators of one column change the sign of the antisymmetriser of the columns. -/
theorem youngCol_mul_T (t : Rˣ) (Q : Std (m + 1)) (i : Fin (m + 1 - 1))
    (h : (Q.box (posL i)).2 = (Q.box (posR i)).2) :
    youngCol t Q * T ((t : R) - 1) (t : R) i = -youngCol t Q := by
  have h1 := Garside.Perm.stabSum_mul_gen (c := -(↑t⁻¹ : R)) (f := fun a => (Q.box a).2)
    (braidRel_genT t) (genT_mul_self t) (by linear_combination ((↑t⁻¹ : R) + 1) * Units.inv_mul t)
    (i := (i : Fin m)) h
  rwa [neg_mul, Units.inv_mul, neg_smul, one_smul] at h1

/-- The element `A X B Y` of a diagram, for reading tableaux `P` and `Q`, the lift `X` of `β` and
a further factor `Y`. -/
noncomputable def youngElt (t : Rˣ) (P Q : Std (m + 1)) (β : Equiv.Perm (Fin (m + 1)))
    (Y : HeckeAlgebraB R ((t : R) - 1) t (m + 1)) : HeckeAlgebraB R ((t : R) - 1) t (m + 1) :=
  youngRow t P * permT t β * youngCol t Q * Y

/-- The scalar `α` with `e * e = α • e`: the entry of `e` at `(P, P)`. -/
noncomputable def youngScalar (ht : Admissible t) (P Q : Std (m + 1))
    (β : Equiv.Perm (Fin (m + 1))) (Y : HeckeAlgebraB R ((t : R) - 1) t (m + 1)) : R :=
  seminormalRep ht (m + 1) (youngElt t P Q β Y) P P

variable (ht : Admissible t) {P Q : Std (m + 1)}
  (hP : ∀ i j : Fin (m + 1), i < j →
    (P.box i).1 < (P.box j).1 ∨ ((P.box i).1 = (P.box j).1 ∧ (P.box i).2 < (P.box j).2))
  (hQ : ∀ i j : Fin (m + 1), i < j →
    (Q.box i).2 < (Q.box j).2 ∨ ((Q.box i).2 = (Q.box j).2 ∧ (Q.box i).1 < (Q.box j).1))
  (hPQ : P.shape = Q.shape) (β : Equiv.Perm (Fin (m + 1)))
  (Y : HeckeAlgebraB R ((t : R) - 1) t (m + 1))

include hP hQ hPQ in
/-- The seminormal matrix of the element vanishes outside the row of `P`. -/
theorem seminormalRep_youngElt_of_ne {U : Std (m + 1)} (hU : U ≠ P) (V : Std (m + 1)) :
    seminormalRep ht (m + 1) (youngElt t P Q β Y) U V = 0 := by
  rw [youngElt, map_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun W _ => ?_
  by_contra hne
  refine hU (eq_of_seminormalRep_ne_zero ht hP hQ hPQ (fun i hi => ?_) (fun i hi => ?_)
    (left_ne_zero_of_mul hne)).1
  · rw [mul_assoc (youngRow t P), ← mul_assoc, T_mul_youngRow t P i hi, smul_mul_assoc]
  · rw [mul_assoc _ (youngCol t Q), youngCol_mul_T t Q i hi, mul_neg]

include hP hQ hPQ in
/-- **The quasi-idempotent law.** -/
theorem youngElt_mul_self :
    youngElt t P Q β Y * youngElt t P Q β Y = youngScalar ht P Q β Y • youngElt t P Q β Y := by
  apply seminormalRep_injective ht
  rw [map_mul, map_smul]
  ext U V
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hU : U = P
  · rw [hU, Finset.sum_eq_single P (fun W _ hW => by
      rw [seminormalRep_youngElt_of_ne ht hP hQ hPQ β Y hW V, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    rfl
  · rw [seminormalRep_youngElt_of_ne ht hP hQ hPQ β Y hU V, mul_zero]
    exact Finset.sum_eq_zero fun W _ => by
      rw [seminormalRep_youngElt_of_ne ht hP hQ hPQ β Y hU W, zero_mul]

include hP hQ hPQ in
/-- **The value of a trace** at the element is the scalar times the value at the matrix unit
of `P`. -/
theorem map_youngElt {S : Type*} [AddCommGroup S] [Module R S]
    (τ : HeckeAlgebraB R ((t : R) - 1) t (m + 1) →ₗ[R] S) (hτ : ∀ x y, τ (x * y) = τ (y * x)) :
    τ (youngElt t P Q β Y) = youngScalar ht P Q β Y • τ (matUnit ht P P) := by
  classical
  conv_lhs => rw [eq_sum_matUnit ht (youngElt t P Q β Y)]
  simp only [map_sum, map_smul]
  rw [Fintype.sum_eq_single P fun U hU => Finset.sum_eq_zero fun V _ => by
    rw [seminormalRep_youngElt_of_ne ht hP hQ hPQ β Y hU V, zero_smul]]
  rw [Fintype.sum_eq_single P fun V hV => ?_]
  · rfl
  by_cases hs : P.shape = V.shape
  · have e1 := matUnit_mul_matUnit ht (U := P) (V := P) (V' := P) (W := V) rfl hs
    have e2 := matUnit_mul_matUnit ht (U := P) (V := V) (V' := P) (W := P) hs rfl
    rw [if_pos rfl] at e1
    rw [if_neg hV] at e2
    rw [← e1, hτ, e2, map_zero, smul_zero]
  · rw [matUnit_of_shape_ne ht hs, map_zero, smul_zero]

/-- A ring homomorphism that matches the generators carries lifts to lifts. -/
theorem map_permT {S : Type*} [Semiring S] (F : HeckeAlgebraB R ((t : R) - 1) t (m + 1) →+* S)
    {σ : Fin m → S} (hσ : ∀ i, F (genT t i) = σ i) (π : Equiv.Perm (Fin (m + 1))) :
    F (permT t π) = Garside.Perm.permBraid σ π := by
  refine (Garside.Perm.map_permBraid (braidRel_genT t) F.toMonoidHom π).trans ?_
  congr 1
  exact funext hσ

/-- The lift of a permutation to the permutations is the permutation. -/
theorem permBraid_adjSwap_eq (π : Equiv.Perm (Fin (m + 1))) :
    Garside.Perm.permBraid Garside.Perm.adjSwap π = π :=
  (Garside.Perm.exists_isReduced π).choose_spec.1

/-- At `t = 1` the universal element `e` has a square that is not zero. -/
theorem youngScalar_tau_ne_zero {P Q : Std (m + 1)}
    (hP : ∀ i j : Fin (m + 1), i < j →
      (P.box i).1 < (P.box j).1 ∨ ((P.box i).1 = (P.box j).1 ∧ (P.box i).2 < (P.box j).2))
    (hQ : ∀ i j : Fin (m + 1), i < j →
      (Q.box i).2 < (Q.box j).2 ∨ ((Q.box i).2 = (Q.box j).2 ∧ (Q.box i).1 < (Q.box j).1))
    (hPQ : P.shape = Q.shape) {β : Equiv.Perm (Fin (m + 1))}
    (hβ : ∀ a, P.box (β a) = Q.box a)
    {Y : HeckeAlgebraB UAdm ((UAdm.tau : UAdm) - 1) UAdm.tau (m + 1)}
    (hY : permT UAdm.tau β * Y = 1) :
    youngScalar UAdm.admissible_tau P Q β Y ≠ 0 := by
  intro hα
  have h2 := youngElt_mul_self UAdm.admissible_tau hP hQ hPQ β Y
  rw [hα] at h2
  replace h2 := h2.trans (zero_smul UAdm (youngElt UAdm.tau P Q β Y))
  -- specialize at `t = 1` and read in the group algebra
  have ha : (((1 : ℚˣ) : ℚ) - 1) = 0 := by norm_num
  let G : HeckeAlgebraB UAdm ((UAdm.tau : UAdm) - 1) UAdm.tau (m + 1) →+*
      MonoidAlgebra ℚ (Equiv.Perm (Fin (m + 1))) :=
    ((toPermAlgebra _ _ ha Units.val_one).toRingHom).comp
      (UAdm.specialize (admissible_one (k := ℚ)) (m + 1))
  have hgen : ∀ i, G (genT UAdm.tau i) =
      MonoidAlgebra.of ℚ (Equiv.Perm (Fin (m + 1))) (Garside.Perm.adjSwap i) := by
    intro i
    simp only [G, genT, RingHom.comp_apply, UAdm.specialize_T, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, toPermAlgebra_T]
    rfl
  have hperm : ∀ π, G (permT UAdm.tau π) = MonoidAlgebra.single π (1 : ℚ) := by
    intro π
    rw [map_permT G hgen]
    refine ((Garside.Perm.map_permBraid
      ⟨fun i j h => Garside.Perm.adjSwap_comm h, fun i j h => Garside.Perm.adjSwap_braid h⟩
      (MonoidAlgebra.of ℚ (Equiv.Perm (Fin (m + 1)))) π).symm).trans ?_
    rw [permBraid_adjSwap_eq]
    rfl
  have hsmul : ∀ (r : UAdm) x, G (r • x) = UAdm.lift (admissible_one (k := ℚ)) r • G x := by
    intro r x
    simp only [G, Algebra.smul_def, map_mul, RingHom.comp_apply, UAdm.specialize_algebraMap,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  have hinv : UAdm.lift (admissible_one (k := ℚ)) (-(↑UAdm.tau⁻¹ : UAdm)) = -1 := by
    have h1 : (↑UAdm.tau⁻¹ : UAdm) * (UAdm.tau : UAdm) = 1 := Units.inv_mul _
    have h3 := congrArg (UAdm.lift (admissible_one (k := ℚ))) h1
    rw [map_mul, map_one, UAdm.lift_tau, Units.val_one, mul_one] at h3
    rw [map_neg, h3]
  have hY' : G Y = MonoidAlgebra.single β⁻¹ (1 : ℚ) := by
    have h := congrArg G hY
    rw [map_mul, map_one, hperm] at h
    have h' : MonoidAlgebra.single β⁻¹ (1 : ℚ) * MonoidAlgebra.single β (1 : ℚ) = 1 := by
      rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul]
      rfl
    rw [← left_inv_eq_right_inv h' h]
  have h3 := congrArg G h2
  rw [map_mul, map_zero] at h3
  refine MonoidAlgebra.mul_mul_self_ne_zero_of_inter_eq_one
    (Garside.Perm.colourStab fun a => (P.box a).1) (Garside.Perm.colourStab fun a => (P.box a).2)
    (fun g => (-1 : ℚ) ^ Garside.Perm.invCount (β⁻¹ * g * β))
    (Garside.Perm.one_mem_colourStab _) (fun a ha b hb => Garside.Perm.mul_mem_colourStab ha hb)
    (fun a ha => Garside.Perm.inv_mem_colourStab ha) (Garside.Perm.one_mem_colourStab _)
    (fun a ha => Garside.Perm.inv_mem_colourStab ha) (fun a _ => ?_) (by simp)
    (fun a ha ha' => ?_) (Eq.trans ?_ h3)
  · rw [show β⁻¹ * a⁻¹ * β = (β⁻¹ * a * β)⁻¹ by group, Garside.Perm.invCount_inv]
  · exact Equiv.ext fun x => P.isStdSeq.1 (Prod.ext (Garside.Perm.mem_colourStab.1 ha x)
      (Garside.Perm.mem_colourStab.1 ha' x))
  · have hA : G (youngRow UAdm.tau P) =
        ∑ a ∈ Garside.Perm.colourStab (fun a => (P.box a).1), MonoidAlgebra.single a (1 : ℚ) := by
      rw [youngRow, Garside.Perm.stabSum, map_sum]
      exact Finset.sum_congr rfl fun π _ => by
        rw [hsmul, one_pow, map_one, one_smul]; exact hperm π
    have hB : G (permT UAdm.tau β * youngCol UAdm.tau Q * Y) =
        ∑ c ∈ Garside.Perm.colourStab (fun a => (P.box a).2),
          MonoidAlgebra.single c ((-1 : ℚ) ^ Garside.Perm.invCount (β⁻¹ * c * β)) := by
      rw [map_mul, map_mul, hperm, hY', youngCol, Garside.Perm.stabSum, map_sum, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_nbij' (fun π => β * π * β⁻¹) (fun c => β⁻¹ * c * β) ?_ ?_
        (fun π _ => by group) (fun c _ => by group) ?_
      · intro π hπ
        refine Garside.Perm.mem_colourStab.2 fun a => ?_
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hβ,
          Garside.Perm.mem_colourStab.1 hπ (β⁻¹ a), ← hβ]
        simp
      · intro c hc
        refine Garside.Perm.mem_colourStab.2 fun a => ?_
        rw [← hβ, ← hβ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv,
          Equiv.apply_symm_apply]
        exact Garside.Perm.mem_colourStab.1 hc (β a)
      · intro π _
        rw [hsmul, map_pow, hinv, show G (Garside.Perm.permBraid (genT UAdm.tau) π) = _ from hperm π,
          MonoidAlgebra.smul_single', mul_one, MonoidAlgebra.single_mul_single, one_mul,
          MonoidAlgebra.single_mul_single, mul_one,
          show β⁻¹ * (β * π * β⁻¹) * β = π by group]
    rw [← hA, ← hB]
    simp only [youngElt, map_mul, mul_assoc]

/-- **The scalar is universal**: for `Y` the inverse of `T_β` it is the image of the scalar of
the universal admissible unit. -/
theorem youngScalar_eq_lift (hY : permT t β * Y = 1) {Y₀ : HeckeAlgebraB UAdm
    ((UAdm.tau : UAdm) - 1) UAdm.tau (m + 1)} (hY₀ : permT UAdm.tau β * Y₀ = 1) :
    youngScalar ht P Q β Y = UAdm.lift ht (youngScalar UAdm.admissible_tau P Q β Y₀) := by
  have hgen : ∀ i, UAdm.specialize ht (m + 1) (genT UAdm.tau i) = genT t i := fun i =>
    UAdm.specialize_T ht (m := m + 1) i
  have hperm : ∀ π, UAdm.specialize ht (m + 1) (permT UAdm.tau π) = permT t π := fun π =>
    map_permT _ hgen π
  have hsmul : ∀ (r : UAdm) x, UAdm.specialize ht (m + 1) (r • x) =
      UAdm.lift ht r • UAdm.specialize ht (m + 1) x := fun r x => by
    rw [Algebra.smul_def, map_mul, UAdm.specialize_algebraMap, ← Algebra.smul_def]
  have hinv : UAdm.lift ht (↑UAdm.tau⁻¹ : UAdm) = (↑t⁻¹ : R) := by
    have h3 := congrArg (UAdm.lift ht) (UAdm.tau.inv_mul)
    rw [map_mul, map_one, UAdm.lift_tau] at h3
    calc UAdm.lift ht (↑UAdm.tau⁻¹ : UAdm)
        = UAdm.lift ht (↑UAdm.tau⁻¹ : UAdm) * ((t : R) * ↑t⁻¹) := by rw [Units.mul_inv, mul_one]
      _ = ↑t⁻¹ := by rw [← mul_assoc, h3, one_mul]
  have hYeq : UAdm.specialize ht (m + 1) Y₀ = Y := by
    have h1 : permT t β * UAdm.specialize ht (m + 1) Y₀ = 1 := by
      rw [← hperm, ← map_mul, hY₀, map_one]
    exact (isUnit_permT t β).mul_left_cancel (h1.trans hY.symm)
  have he : UAdm.specialize ht (m + 1) (youngElt UAdm.tau P Q β Y₀) = youngElt t P Q β Y := by
    rw [youngElt, youngElt, map_mul, map_mul, map_mul, hYeq, hperm]
    congr 3
    · rw [youngRow, youngRow, Garside.Perm.stabSum, Garside.Perm.stabSum, map_sum]
      exact Finset.sum_congr rfl fun π _ => by
        rw [hsmul, one_pow, map_one, one_pow]; exact congrArg _ (hperm π)
    · rw [youngCol, youngCol, Garside.Perm.stabSum, Garside.Perm.stabSum, map_sum]
      exact Finset.sum_congr rfl fun π _ => by
        rw [hsmul, map_pow, map_neg, hinv]; exact congrArg _ (hperm π)
  rw [youngScalar, youngScalar, ← he, UAdm.seminormalRep_specialize]
  rfl

include hP hQ hPQ in
/-- **The scalar is not zero** when `t` is transcendental, `β` carries the cells of `Q` to those
of `P` and `Y` is the inverse of `T_β`. -/
theorem youngScalar_ne_zero
    (htr : Function.Injective (Polynomial.eval₂ (Int.castRingHom R) (t : R)))
    (hβ : ∀ a, P.box (β a) = Q.box a) (hY : permT t β * Y = 1) :
    youngScalar ht P Q β Y ≠ 0 := by
  have hlift : Function.Injective (UAdm.lift ht) := by
    refine (IsLocalization.lift_injective_iff _).2 fun x y => ?_
    rw [(IsLocalization.injective UAdm UAdm.submonoid_le_nonZeroDivisors).eq_iff]
    exact htr.eq_iff.symm
  obtain ⟨u, hu⟩ := isUnit_permT UAdm.tau β
  have hY₀ : permT UAdm.tau β * ↑u⁻¹ = 1 := by rw [← hu, Units.mul_inv]
  rw [youngScalar_eq_lift ht β Y hY hY₀, ne_eq, map_eq_zero_iff _ hlift]
  exact youngScalar_tau_ne_zero hP hQ hPQ hβ hY₀

end ContentRep

end HeckeAlgebraB
