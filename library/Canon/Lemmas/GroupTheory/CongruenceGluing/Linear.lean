/-
Power quotients of finitely generated linear groups with unipotent peripheral subgroups.
-/
import Canon.Lemmas.GroupTheory.CongruenceGluing.Basic
import Canon.Lemmas.GroupTheory.LinearResiduallyP
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.RingTheory.Adjoin.FG

/-!
# Power quotients of linear groups with unipotent peripheral subgroups

Let `H` be a finitely generated group of matrices over a field of characteristic zero with
finitely many free abelian subgroups that act unipotently, whose integral coordinates are linear
functions of the matrices, and each of which is cut out of `H` by a linear space of matrices.
Then `H` has power quotients for these subgroups: over a finitely generated ring containing all
the data and the inverses of the elements to be kept non-zero, almost every prime `p` has a
finite residue field, a unipotent matrix has order dividing `p` there and the coordinates are
visible modulo `p`.

* `GroupRing.exists_finite_field_ringHom`: almost every prime is the characteristic of a finite
  residue field.
* `Group.hasPowerQuotients_of_unipotent`: the theorem.
-/

/-- Almost every prime is the characteristic of a finite field quotient of a finitely generated
domain of characteristic zero. -/
theorem GroupRing.exists_finite_field_ringHom.{u} (A : Type u) [CommRing A] [IsDomain A]
    [CharZero A]
    [Algebra ℤ A] [Algebra.FiniteType ℤ A] :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p → ∃ (k : Type u) (_ : Field k) (_ : Finite k)
      (_ : CharP k p) (φ : A →+* k), Function.Surjective φ := by
  obtain ⟨M, hM, hprimes⟩ := GroupRing.exists_isMaximal_natCast_mem A
  refine ⟨M + 1, fun p hp hMp => ?_⟩
  obtain ⟨m, hm, hpm⟩ :=
    hprimes p hp fun h => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) h; omega
  have hfin : Finite (A ⧸ m) := by
    have := GroupRing.finite_quotient_pow_of_isMaximal A m 1
    rwa [pow_one] at this
  let := Ideal.Quotient.field m
  have hp0 : (p : A ⧸ m) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk m) p, Ideal.Quotient.eq_zero_iff_mem]
    exact hpm
  exact ⟨A ⧸ m, inferInstance, hfin, (CharP.charP_iff_prime_eq_zero hp).2 hp0,
    Ideal.Quotient.mk m, Ideal.Quotient.mk_surjective⟩

namespace Group

variable {H : Type*} [Group H] [Group.FG H] {F : Type*} [Field F] [CharZero F]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {J : Type*} [Finite J] {κ : Type*} [Finite κ]

/-- A finitely generated group of matrices in characteristic zero has power quotients for
finitely many unipotent free abelian subgroups whose coordinates are linear in the matrix
entries and which are cut out by linear conditions. -/
theorem hasPowerQuotients_of_unipotent (f : H →* Matrix ι ι F) (hf : Function.Injective f)
    (e : J → Multiplicative (κ → ℤ) →* H) (ℓ : J → κ → Matrix ι ι F →ₗ[F] F)
    (hℓ : ∀ j a i, ℓ j i (f (e j a)) = (Multiplicative.toAdd a i : F))
    (n : ℕ) (hu : ∀ j a, (f (e j a) - 1) ^ n = 0)
    (hsep : ∀ j h, f h ∈ Submodule.span F (f '' (e j).range) → h ∈ (e j).range) :
    HasPowerQuotients fun j => (e j).range := by
  classical
  intro S T hS hT
  cases nonempty_fintype J
  cases nonempty_fintype κ
  obtain ⟨A₀, f₀, hft₀, hf₀⟩ := exists_finiteType_matrix f
  have hψ : ∀ q : T, ∃ ψ : Matrix ι ι F →ₗ[F] F,
      ψ (f q.1.2) ≠ 0 ∧ ∀ y ∈ (e q.1.1).range, ψ (f y) = 0 := fun q => by
    obtain ⟨ψ, h0, hle⟩ := Submodule.exists_le_ker_of_notMem fun h => hT q.1 q.2 (hsep _ _ h)
    exact ⟨ψ, h0, fun y hy => hle (Submodule.subset_span ⟨y, hy, rfl⟩)⟩
  choose ψ hψ0 hψy using hψ
  have hent : ∀ s : S, ∃ u : ι × ι, f s u.1 u.2 - (1 : Matrix ι ι F) u.1 u.2 ≠ 0 := fun s => by
    by_contra! h
    have h1 : f s = f 1 := by
      rw [map_one]
      exact Matrix.ext fun i j => sub_eq_zero.1 (h (i, j))
    exact hS (hf h1 ▸ s.2)
  choose u hu0 using hent
  -- the coefficients and the inverses to be adjoined
  let U : Set F :=
    Set.range (fun x : J × κ × ι × ι => ℓ x.1 x.2.1 (Matrix.single x.2.2.1 x.2.2.2 1)) ∪
    Set.range (fun x : T × ι × ι => ψ x.1 (Matrix.single x.2.1 x.2.2 1)) ∪
    Set.range (fun q : T => (ψ q (f q.1.2))⁻¹) ∪
    Set.range (fun s : S => (f s (u s).1 (u s).2 - (1 : Matrix ι ι F) (u s).1 (u s).2)⁻¹)
  have hU : U.Finite :=
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)
  let A : Subalgebra ℤ F := A₀ ⊔ Algebra.adjoin ℤ U
  have : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType _).1
    (((Subalgebra.fg_iff_finiteType _).2 hft₀).sup (Subalgebra.fg_def.2 ⟨U, hU, rfl⟩))
  have hUA : ∀ x ∈ U, x ∈ A := fun x hx =>
    (le_sup_right : Algebra.adjoin ℤ U ≤ A) (Algebra.subset_adjoin hx)
  let f₁ : H →* Matrix ι ι A :=
    (Subalgebra.inclusion (le_sup_left : A₀ ≤ A)).toRingHom.mapMatrix.toMonoidHom.comp f₀
  have hf₁ : ∀ g i j, (f₁ g i j : F) = f g i j := fun g i j => hf₀ g i j
  -- a linear form with coefficients in the ring, evaluated there
  have hform : ∀ (L : Matrix ι ι F →ₗ[F] F) (c : ι → ι → A)
      (_ : ∀ i j, (c i j : F) = L (Matrix.single i j 1)) (g : H),
      ((∑ i, ∑ j, f₁ g i j * c i j : A) : F) = L (f g) := by
    intro L c hc g
    conv_rhs => rw [Matrix.matrix_eq_sum_single (f g)]
    simp only [map_sum, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, hf₁, hc]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  let c : J → κ → ι → ι → A := fun j l a b =>
    ⟨ℓ j l (Matrix.single a b 1), hUA _ (Or.inl (Or.inl (Or.inl ⟨(j, l, a, b), rfl⟩)))⟩
  let d : T → ι → ι → A := fun q a b =>
    ⟨ψ q (Matrix.single a b 1), hUA _ (Or.inl (Or.inl (Or.inr ⟨(q, a, b), rfl⟩)))⟩
  obtain ⟨N, hN⟩ := GroupRing.exists_finite_field_ringHom A
  refine ⟨max N n, fun p hp hNp => ?_⟩
  obtain ⟨k, _, _, _, φ, -⟩ := hN p hp (le_of_max_le_left hNp)
  have : Fact p.Prime := ⟨hp⟩
  let red : H →* Matrix ι ι k := φ.mapMatrix.toMonoidHom.comp f₁
  have hred : ∀ g i j, red g i j = φ (f₁ g i j) := fun g i j => rfl
  -- linear forms only depend on the reduction
  have hev : ∀ (C : ι → ι → A) (g g' : H), red g = red g' →
      φ (∑ i, ∑ j, f₁ g i j * C i j) = φ (∑ i, ∑ j, f₁ g' i j * C i j) := by
    intro C g g' h
    simp only [map_sum, map_mul, ← hred, h]
  refine ⟨red.toHomUnits.ker, inferInstance, Subgroup.finiteIndex_ker _, ?_, ?_, ?_⟩
  · rintro j _ ⟨a, rfl⟩
    constructor
    · intro hx
      have hx1 : red (e j a) = red 1 :=
        (congrArg Units.val (MonoidHom.mem_ker.1 hx)).trans (map_one red).symm
      have hdvd : ∀ l, (p : ℤ) ∣ Multiplicative.toAdd a l := fun l => by
        have hval : ∀ b, (∑ i, ∑ i', f₁ (e j b) i i' * c j l i i' : A) =
            (Multiplicative.toAdd b l : A) := fun b => Subtype.ext <| by
          rw [hform (ℓ j l) (c j l) (fun _ _ => rfl), hℓ]
          simp
        have h := hev (c j l) _ _ hx1
        have h1 := hval 1
        rw [map_one] at h1
        rw [hval, h1, map_intCast, map_intCast] at h
        exact (CharP.intCast_eq_zero_iff k p _).1 (by simpa using h)
      choose b hb using hdvd
      refine ⟨e j (Multiplicative.ofAdd b), ⟨_, rfl⟩, ?_⟩
      rw [← map_pow, ← ofAdd_nsmul]
      congr 1
      apply Multiplicative.toAdd.injective
      funext l
      simpa using (hb l).symm
    · rintro ⟨y, ⟨b, rfl⟩, hy⟩
      refine MonoidHom.mem_ker.2 (Units.ext ?_)
      rw [← hy, MonoidHom.coe_toHomUnits, map_pow, Units.val_one]
      have hnil : (f₁ (e j b) - 1) ^ n = 0 := by
        refine Matrix.map_injective (f := A.val) Subtype.val_injective ?_
        change A.val.toRingHom.mapMatrix ((f₁ (e j b) - 1) ^ n) = A.val.toRingHom.mapMatrix 0
        rw [map_pow, map_sub, map_one, map_zero, ← hu j b]
        congr 2
        exact Matrix.ext fun i i' => hf₁ _ i i'
      have hnp : (red (e j b) - 1) ^ p = 0 := by
        have h := congrArg φ.mapMatrix hnil
        rw [map_pow, map_sub, map_one, map_zero] at h
        exact pow_eq_zero_of_le (le_of_max_le_right hNp) h
      rcases isEmpty_or_nonempty ι with hι | hι
      · exact Subsingleton.elim _ _
      · rw [sub_pow_char_of_commute (p := p) (Commute.one_right (red (e j b))), one_pow,
          sub_eq_zero] at hnp
        exact hnp
  · intro s hs hx
    have h : φ (f₁ s (u ⟨s, hs⟩).1 (u ⟨s, hs⟩).2 -
        (1 : Matrix ι ι A) (u ⟨s, hs⟩).1 (u ⟨s, hs⟩).2) = 0 := by
      have hx1 : red s = 1 := congrArg Units.val (MonoidHom.mem_ker.1 hx)
      rw [map_sub, ← hred, hx1, sub_eq_zero, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    refine IsUnit.ne_zero (IsUnit.map φ ?_) h
    refine IsUnit.of_mul_eq_one ⟨_, hUA _ (Or.inr ⟨⟨s, hs⟩, rfl⟩)⟩ (Subtype.ext ?_)
    have h1 : (((1 : Matrix ι ι A) (u ⟨s, hs⟩).1 (u ⟨s, hs⟩).2 : A) : F) =
        (1 : Matrix ι ι F) (u ⟨s, hs⟩).1 (u ⟨s, hs⟩).2 := by
      rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    simp only [MulMemClass.coe_mul, AddSubgroupClass.coe_sub, OneMemClass.coe_one, hf₁, h1]
    exact mul_inv_cancel₀ (hu0 ⟨s, hs⟩)
  · intro q hq hmem
    obtain ⟨x, hx, y, hy, hxy⟩ := Subgroup.mem_sup_of_normal_left.1 hmem
    have hx1 : red x = 1 := congrArg Units.val (MonoidHom.mem_ker.1 hx)
    have heq : red q.2 = red y := by rw [← hxy, map_mul, hx1, one_mul]
    have h := hev (d ⟨q, hq⟩) _ _ heq
    rw [show (∑ i, ∑ i', f₁ y i i' * d ⟨q, hq⟩ i i' : A) = 0 from Subtype.ext <| by
      rw [hform (ψ ⟨q, hq⟩) _ (fun _ _ => rfl), hψy ⟨q, hq⟩ y hy]; rfl, map_zero] at h
    refine IsUnit.ne_zero (IsUnit.map φ ?_) h
    refine IsUnit.of_mul_eq_one
      ⟨_, hUA _ (Or.inl (Or.inr ⟨⟨q, hq⟩, rfl⟩))⟩ (Subtype.ext ?_)
    rw [MulMemClass.coe_mul, hform (ψ ⟨q, hq⟩) _ (fun _ _ => rfl)]
    exact mul_inv_cancel₀ (hψ0 ⟨q, hq⟩)

end Group
