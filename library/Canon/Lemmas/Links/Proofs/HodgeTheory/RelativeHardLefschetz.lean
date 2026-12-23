import Canon.Lemmas.Links.HodgeTheory.LefschetzSum
import Canon.Lemmas.Links.HodgeTheory.PerverseFiltration
import Canon.Lemmas.QuantumGroup.Positivity.Lefschetz.GradedHR
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Hard Lefschetz for the perverse cohomology groups of a Lefschetz algebra

Let `c` and `l` be classes of degree one of a Lefschetz algebra `A` and let `C` be a class of degree
`L.dim - e`. The product with `c` on `A / ann C` has a weight filtration, and both products act on
its associated graded space. `Published.HodgeTheory.HasPerverseHardLefschetz` asks that the powers
of `l` are isomorphisms between the pieces of one weight, `HodgeRiemann.HasGradedHL` that the powers
of the sum of the two operators are injective on the whole graded space, as in a representation of
`sl₂ × sl₂` and of its diagonal. This file proves that the two properties agree.

For the step from the pieces to the sum, the graded space is a space of Laurent polynomials modulo
those of greater weight, and both operators are of Lefschetz type on it. For the step back, the
vectors killed by a power of `l` are reduced to primitive ones for `c`, and the pairing of `A` gives
surjectivity.

## Main result

* `Published.Links.RelativeHardLefschetz.hasGradedHL_iff`
-/

noncomputable section

namespace Published.Links.RelativeHardLefschetz

open HodgeRiemann Published.HodgeTheory
open AddMonoidAlgebra (single)
open LinearMap (range)

/-- The monodromy filtration is the weight filtration, with the opposite index. -/
theorem monodromyFiltration_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (N : Module.End F V) (m : ℤ) : N.monodromyFiltration m = weightFiltration N (-m) := by
  refine le_antisymm (iSup_le fun j => iSup_le fun k => iSup_le fun h => ?_)
    (weightFiltration_le_iff.2 fun j x hx => ?_)
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    refine pow_apply_mem_weightFiltration (k := k + j) (by push_cast; omega) ?_
    rw [pow_add, Module.End.mul_apply]
    exact hx
  · rcases le_or_gt (2 * (j : ℤ) - -m + 1).toNat j with h | h
    · rw [pow_apply_eq_zero_of_le h hx]
      exact zero_mem _
    · refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem
        ((2 * (j : ℤ) - -m + 1).toNat - j) (Submodule.mem_iSup_of_mem (by omega)
          ⟨⟨x, rfl⟩, ?_⟩))
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_add,
        Nat.sub_add_cancel h.le, hx]

variable {A : Type*} [CommRing A] [Algebra ℝ A] {L : LefschetzAlgebra A} {K : Set A}
  {C c l x : A} {e n k : ℕ} {y : ℤ}

omit [Algebra ℝ A] in
/-- A power of `c T ^ 2 + l` on one class. -/
theorem gradedOperator_pow_mul_single (q : ℕ) (y : ℤ) (x : A) :
    gradedOperator c l ^ q * single y x =
      ∑ a ∈ Finset.range (q + 1),
        q.choose a • single (y + 2 * a) (c ^ a * l ^ (q - a) * x) := by
  rw [gradedOperator, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
    ← nsmul_eq_mul' (_ : AddMonoidAlgebra A ℤ), smul_mul_assoc,
    AddMonoidAlgebra.single_mul_single]
  simp only [nsmul_eq_mul, smul_zero, add_zero]
  ring_nf

/-- Powers of a class of degree one. -/
theorem pow_mem_gr (hl : l ∈ L.gr 1) (k : ℕ) : l ^ k ∈ L.gr k := by
  simpa using L.prod_mem (l := fun _ : Fin k => l) fun _ => hl

/-- A power of `c T ^ 2 + l` kills a class that the matching powers of `c` and `l` kill. -/
theorem gradedOperator_pow_mul_single_mem (hd : IsWeightDatum L C c e) (hl : l ∈ L.gr 1)
    {p s q : ℕ} (hq : p + s ≤ q)
    (hc : c ^ (p + 1) * x ∈ weightPiece L C c (y + 2 * (p + 1) + 1) (p + 1 + n))
    (hs : l ^ s * x ∈ weightPiece L C c (y + 1) (s + n)) :
    gradedOperator c l ^ q * single y x ∈ negligibleClasses L C c (q + n) := by
  rw [gradedOperator_pow_mul_single]
  refine sum_mem fun a ha => nsmul_mem (single_mem_negligibleClasses ?_) _
  rw [Finset.mem_range, Nat.lt_succ_iff] at ha
  rcases Nat.lt_or_ge p a with hp | hp
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hp)
    have := mul_mem_weightPiece (pow_mem_gr hl (q - (p + 1 + b))) (hd.pow_mul_mem (k := b) hc)
    rw [show l ^ (q - (p + 1 + b)) * (c ^ b * (c ^ (p + 1) * x)) =
      c ^ (p + 1 + b) * l ^ (q - (p + 1 + b)) * x by ring,
      show q - (p + 1 + b) + (b + (p + 1 + n)) = q + n by omega] at this
    exact weightPiece_le (by push_cast; omega) this
  · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show s ≤ q - a by omega)
    have := hd.pow_mul_mem (k := a) (mul_mem_weightPiece (pow_mem_gr hl b) hs)
    rw [show c ^ a * (l ^ b * (l ^ s * x)) = c ^ a * l ^ (s + b) * x by ring, ← hb,
      show a + (b + (s + n)) = q + n by omega] at this
    exact weightPiece_le (by omega) this

/-- Hard Lefschetz on the graded space makes the powers of `l` injective on the graded pieces. -/
theorem mem_succ_of_pow_mul_mem (hd : IsWeightDatum L C c e) (hl1 : l ∈ L.gr 1) (hl : l ∈ K)
    (h : HasGradedHL L K C c e) (s : ℕ) (hy : y = 2 * (n : ℤ) + s - e)
    (hx : x ∈ weightPiece L C c y n) (hlx : l ^ s * x ∈ weightPiece L C c (y + 1) (s + n)) :
    x ∈ weightPiece L C c (y + 1) n := by
  induction n using Nat.strong_induction_on generalizing y x with
  | _ n ih =>
  have hpow := pow_mem_gr hl1 s
  rcases le_or_gt y 0 with hy0 | hy0
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, y = -(p : ℤ) := ⟨y.natAbs, by omega⟩
    have hprim : c ^ (p + 1) * x ∈ weightPiece L C c (-(p : ℤ) + 2 * (p + 1) + 1) (p + 1 + n) := by
      have hcx : c ^ (p + 1) * x ∈ weightPiece L C c ((p + 2 : ℕ) : ℤ) (p + 1 + n) :=
        weightPiece_le (by push_cast; omega) (hd.pow_mul_mem hx)
      rcases n with _ | m
      · exact mem_weightPiece_of_mul_eq_zero hcx.1 (hd.mul_eq_zero_of_lt hcx (by omega))
      rw [show p + 1 + (m + 1) = p + 2 + m by omega] at hcx ⊢
      obtain ⟨u, hu, hcu⟩ := hd.exists_pow_mul_eq hcx
      have hlu : l ^ s * u ∈ weightPiece L C c (1 - ((p + 2 : ℕ) : ℤ)) (s + m) := by
        refine mem_weightPiece_of_pow_mul_mem (k := p + 1 + (s + (m + 1)))
          (L.mul_mem hpow hu.1) ?_
        refine weightPiece_congr (k := p + 1 + (s + (m + 1))) (w := c ^ (p + 1) * (l ^ s * x)) ?_ ?_
          (weightPiece_le (by push_cast; omega) (hd.pow_mul_mem hlx))
        · rw [show p + 1 + (s + (m + 1)) = p + 2 + (s + m) by omega]
          exact L.mul_mem hd.pow_mem (L.mul_mem hpow hu.1)
        · rw [show C * (c ^ (p + 2) * (l ^ s * u)) = l ^ s * (C * c ^ (p + 2) * u) by ring, hcu]
          ring
      have hu' := ih m (by omega) (by push_cast; omega) hu
        (weightPiece_le (by push_cast; omega) hlu)
      refine weightPiece_congr hcx.1 (by rw [← hcu, mul_assoc])
        (weightPiece_le (by push_cast; omega) (hd.pow_mul_mem (k := p + 2) hu'))
    have hN := gradedOperator_pow_mul_single_mem hd hl1 (le_refl (p + s)) hprim hlx
    have h0 := h l hl n (p + s) (by omega) _ (single_mem_gradedClasses hx) hN (-(p : ℤ))
    rwa [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h0
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, y = m := ⟨y.toNat, by omega⟩
    rcases Nat.lt_or_ge n m with hnm | hnm
    · exact mem_weightPiece_of_mul_eq_zero hx.1 (hd.mul_eq_zero_of_lt hx hnm)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hnm
    obtain ⟨u, hu, hcu⟩ := hd.exists_pow_mul_eq hx
    have hlu : l ^ s * u ∈ weightPiece L C c (1 - (m : ℤ)) (s + i) := by
      refine mem_weightPiece_of_pow_mul_mem (k := s + (m + i)) (L.mul_mem hpow hu.1) ?_
      refine weightPiece_congr (w := l ^ s * x) ?_ ?_ hlx
      · rw [show s + (m + i) = m + (s + i) by omega]
        exact L.mul_mem hd.pow_mem (L.mul_mem hpow hu.1)
      · rw [show C * (c ^ m * (l ^ s * u)) = l ^ s * (C * c ^ m * u) by ring, hcu]
        ring
    have hu' := ih i (by omega) (by push_cast at hy; omega) hu
      (weightPiece_le (by omega) hlu)
    exact weightPiece_congr hx.1 (by rw [← hcu, mul_assoc])
      (weightPiece_le (by omega) (hd.pow_mul_mem (k := m) hu'))

/-- The powers of `l` are injective on the graded pieces: the power `s` from the weight `y` in
degree `n`, if `y = 2 n + s - e`. -/
def IsInjective (L : LefschetzAlgebra A) (C c l : A) (e : ℕ) : Prop :=
  ∀ ⦃n s : ℕ⦄ ⦃y : ℤ⦄, y = 2 * (n : ℤ) + s - e → ∀ x ∈ weightPiece L C c y n,
    l ^ s * x ∈ weightPiece L C c (y + 1) (s + n) → x ∈ weightPiece L C c (y + 1) n

/-- The graded pieces in the degrees that the power `s` does not reach vanish. -/
theorem mem_succ_of_lt (hd : IsWeightDatum L C c e) (hl1 : l ∈ L.gr 1)
    (h : IsInjective L C c l e) {s : ℕ} (hks : k < s) (hy : y = 2 * (k : ℤ) - s - e)
    (hx : x ∈ weightPiece L C c y k) : x ∈ weightPiece L C c (y + 1) k := by
  have hle := hd.le_dim
  rcases le_or_gt k e with hk | hk
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    refine hd.mem_succ_of_deg rfl hx.1 fun w hw => ?_
    refine deg_mul_weightPiece_eq_zero hx (h (s := s) (by push_cast at hy; omega) w hw ?_)
      (by omega)
    have hlw := L.mul_mem (pow_mem_gr hl1 s) hw.1
    refine mem_weightPiece_of_mul_eq_zero hlw
      (L.eq_zero_of_dim_lt (L.mul_mem hd.base_mem hlw) (by omega))
  · exact mem_weightPiece_of_mul_eq_zero hx.1
      (L.eq_zero_of_dim_lt (L.mul_mem hd.base_mem hx.1) (by omega))

/-- The functionals on a graded piece are given by the classes of the opposite one. -/
theorem exists_deg_mul_eq (hd : IsWeightDatum L C c e) {j : ℕ} (hkj : k + j = e) (φ : A →ₗ[ℝ] ℝ)
    (hφ : ∀ x ∈ weightPiece L C c (y + 1) k, φ x = 0) :
    ∃ z ∈ weightPiece L C c (-y) j, ∀ x ∈ weightPiece L C c y k, φ x = L.deg (C * x * z) := by
  have := L.finite
  set P := weightPiece L C c y k with hP
  let B : A →ₗ[ℝ] Module.Dual ℝ P :=
    ((LinearMap.mul ℝ A).compr₂ L.deg).compl₁₂ LinearMap.id (LinearMap.mulLeft ℝ C ∘ₗ P.subtype)
  have hB : ∀ z (x : P), B z x = L.deg (z * (C * x)) := fun z x => rfl
  have hmem : φ.domRestrict P ∈ (weightPiece L C c (-y) j).map B := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := (weightPiece L C c (-y) j).map B),
      Submodule.mem_dualAnnihilator]
    rintro ⟨x, hx⟩ h
    rw [Submodule.mem_dualCoannihilator] at h
    refine hφ x (hd.mem_succ_of_deg hkj hx.1 fun w hw => ?_)
    have h0 := h _ (Submodule.mem_map_of_mem hw)
    rwa [hB, mul_comm] at h0
  obtain ⟨z, hz, hzφ⟩ := hmem
  refine ⟨z, hz, fun x hx => ?_⟩
  have h0 := LinearMap.congr_fun hzφ ⟨x, hx⟩
  rw [hB, mul_comm] at h0
  exact h0.symm

/-- The powers of `l` are surjective on the graded pieces. -/
theorem exists_sub_pow_mul_mem (hd : IsWeightDatum L C c e) (hl1 : l ∈ L.gr 1)
    (h : IsInjective L C c l e) (s : ℕ) (hy : y = 2 * (n : ℤ) + s - e)
    (hx : x ∈ weightPiece L C c y (s + n)) :
    ∃ u ∈ weightPiece L C c y n, x - l ^ s * u ∈ weightPiece L C c (y + 1) (s + n) := by
  have hle := hd.le_dim
  rcases le_or_gt (s + n) e with hk | hk
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
    set S := (weightPiece L C c y n).map (LinearMap.mulLeft ℝ (l ^ s)) ⊔
      weightPiece L C c (y + 1) (s + n) with hS
    by_cases hxS : x ∈ S
    · obtain ⟨_, ⟨u, hu, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.1 hxS
      exact ⟨u, hu, by simpa using hv⟩
    · exfalso
      obtain ⟨φ, hφx, hφS⟩ := Submodule.exists_le_ker_of_notMem hxS
      obtain ⟨z, hz, hzφ⟩ := exists_deg_mul_eq hd (y := y) hj.symm φ
        fun v hv => hφS (Submodule.mem_sup_right hv)
      refine hφx ((hzφ x hx).trans ?_)
      refine deg_mul_weightPiece_eq_zero hx (h (s := s) (by omega) z hz ?_)
        (by omega)
      refine hd.mem_succ_of_deg (k := n) (by omega) (L.mul_mem (pow_mem_gr hl1 s) hz.1)
        fun w hw => ?_
      rw [neg_neg] at hw
      have h0 := hφS (Submodule.mem_sup_left ⟨w, hw, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.mulLeft_apply,
        hzφ _ (mul_mem_weightPiece (pow_mem_gr hl1 s) hw)] at h0
      rw [← h0]
      congr 1
      ring
  · exact ⟨0, zero_mem _, by
      rw [mul_zero, sub_zero]
      exact mem_weightPiece_of_mul_eq_zero hx.1
        (L.eq_zero_of_dim_lt (L.mul_mem hd.base_mem hx.1) (by omega))⟩

/-! ### The graded space -/

/-- The Laurent polynomials `∑ x_y T ^ y` with `x_y` of weight at least `y + i`. -/
def laurent (C c : A) (i : ℤ) : Submodule ℝ (AddMonoidAlgebra A ℤ) where
  carrier := {v | ∀ y, toMulRange C (v.coeff y) ∈ weightFiltration (mulRangeEnd C c) (y + i)}
  zero_mem' y := by simp
  add_mem' hv hw y := by simpa using add_mem (hv y) (hw y)
  smul_mem' r v hv y := by simpa using Submodule.smul_mem _ r (hv y)

/-- The graded space of the weight filtration of `c`. -/
abbrev GradedSpace (C c : A) : Type _ :=
  laurent C c 0 ⧸ (laurent C c 1).comap (laurent C c 0).subtype

/-- The class of a Laurent polynomial in the graded space. -/
abbrev cls (C c : A) : laurent C c 0 →ₗ[ℝ] GradedSpace C c := Submodule.mkQ _

/-- The Laurent polynomials whose class vanishes. -/
theorem cls_eq_zero_iff {v : AddMonoidAlgebra A ℤ} {hv : v ∈ laurent C c 0} :
    cls C c ⟨v, hv⟩ = 0 ↔ v ∈ laurent C c 1 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

/-- The monomials with a coefficient of large weight, in any degree. -/
theorem single_mem_laurent' {i : ℤ}
    (hx : toMulRange C x ∈ weightFiltration (mulRangeEnd C c) (y + i)) :
    single y x ∈ laurent C c i := fun z => by
  rw [AddMonoidAlgebra.coeff_single]
  by_cases h : y = z
  · subst h
    rwa [Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne' h, map_zero]
    exact zero_mem _

/-- The monomials with a homogeneous coefficient of large weight. -/
theorem single_mem_laurent {i : ℤ} (hx : x ∈ weightPiece L C c (y + i) n) :
    single y x ∈ laurent C c i :=
  single_mem_laurent' hx.2

/-- The weight of the coefficient of a monomial. -/
theorem single_mem_laurent_iff {i : ℤ} (hx : x ∈ L.gr n) :
    single y x ∈ laurent C c i ↔ x ∈ weightPiece L C c (y + i) n := by
  refine ⟨fun h => ⟨hx, ?_⟩, single_mem_laurent⟩
  have := h y
  rwa [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this

/-- The classes of weight `μ.1` and degree `μ.2` in the graded space. -/
def piece (L : LefschetzAlgebra A) (C c : A) (e : ℕ) (μ : ℤ × ℤ) :
    Submodule ℝ (GradedSpace C c) where
  carrier := {z | z = 0 ∨ ∃ n : ℕ, 2 * (n : ℤ) - e = μ.2 ∧ ∃ x, ∃ hx : x ∈ weightPiece L C c μ.1 n,
    z = cls C c ⟨single μ.1 x, single_mem_laurent (by simpa using hx)⟩}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro z w (rfl | ⟨n, hn, x, hx, rfl⟩) (rfl | ⟨m, hm, x', hx', rfl⟩)
    · exact Or.inl (add_zero 0)
    · exact Or.inr ⟨m, hm, x', hx', zero_add _⟩
    · exact Or.inr ⟨n, hn, x, hx, add_zero _⟩
    · obtain rfl : m = n := by omega
      refine Or.inr ⟨m, hm, x + x', add_mem hx hx', ?_⟩
      rw [← map_add]
      congr 1
      exact Subtype.ext (AddMonoidAlgebra.single_add _ _ _).symm
  smul_mem' := by
    rintro r z (rfl | ⟨n, hn, x, hx, rfl⟩)
    · exact Or.inl (smul_zero r)
    · refine Or.inr ⟨n, hn, r • x, Submodule.smul_mem _ r hx, ?_⟩
      rw [← map_smul]
      congr 1
      exact Subtype.ext (AddMonoidAlgebra.smul_single _ _ _)

/-- The classes of monomials lie in the pieces. -/
theorem cls_single_mem_piece {μ : ℤ × ℤ} (hn : 2 * (n : ℤ) - e = μ.2)
    (hx : x ∈ weightPiece L C c μ.1 n) (h : single μ.1 x ∈ laurent C c 0) :
    cls C c ⟨single μ.1 x, h⟩ ∈ piece L C c e μ :=
  Or.inr ⟨n, hn, x, hx, rfl⟩

/-- The pieces are independent. -/
theorem iSupIndep_piece (hd : IsWeightDatum L C c e) : iSupIndep (piece L C c e) := by
  classical
  let := L.graded
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s z hz hsum μ hμ
  obtain h0 | ⟨n, hn, x, hx, hxz⟩ := hz μ hμ
  · exact h0
  -- the coefficient of weight `μ.1` and degree `n`, modulo greater weights
  set S := (weightFiltration (mulRangeEnd C c) (μ.1 + 1)).comap (toMulRange C) with hS
  let R : AddMonoidAlgebra A ℤ →ₗ[ℝ] A ⧸ S :=
    { toFun := fun v => S.mkQ (GradedAlgebra.proj L.gr n (v.coeff μ.1))
      map_add' := fun v w => by simp
      map_smul' := fun r v => by simp }
  have hR : (laurent C c 1).comap (laurent C c 0).subtype ≤
      LinearMap.ker (R ∘ₗ (laurent C c 0).subtype) := fun v hv =>
    (Submodule.Quotient.mk_eq_zero S).2 (hd.component_mem (hv μ.1))
  let R' : GradedSpace C c →ₗ[ℝ] A ⧸ S := Submodule.liftQ _ (R ∘ₗ (laurent C c 0).subtype) hR
  have hR' : ∀ (ν : ℤ × ℤ) (x : A) (h : single ν.1 x ∈ laurent C c 0), R' (cls C c ⟨_, h⟩) =
      S.mkQ (GradedAlgebra.proj L.gr n ((single ν.1 x).coeff μ.1)) := fun ν x h => rfl
  have h1 : ∀ ν ∈ s, ν ≠ μ → R' (z ν) = 0 := fun ν hν hne => by
    obtain h0 | ⟨m, hm, x', hx', h0⟩ := hz ν hν
    · rw [h0, map_zero]
    · rw [h0, hR', AddMonoidAlgebra.coeff_single]
      by_cases hνμ : ν.1 = μ.1
      · have hmn : m ≠ n := by
          rintro rfl
          exact hne (Prod.ext hνμ (hm.symm.trans hn))
        rw [hνμ, Finsupp.single_eq_same, GradedAlgebra.proj_apply,
          DirectSum.decompose_of_mem_ne L.gr hx'.1 hmn, map_zero]
      · rw [Finsupp.single_eq_of_ne' hνμ, map_zero, map_zero]
  have h2 := congrArg R' hsum
  rw [map_sum, Finset.sum_eq_single_of_mem μ hμ h1, map_zero, hxz, hR',
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem_same L.gr hx.1] at h2
  rw [hxz, cls_eq_zero_iff, single_mem_laurent_iff hx.1]
  exact ⟨hx.1, (Submodule.Quotient.mk_eq_zero S).1 h2⟩

/-- The pieces span the graded space. -/
theorem iSup_piece (hd : IsWeightDatum L C c e) : ⨆ μ, piece L C c e μ = ⊤ := by
  classical
  let := L.graded
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.mkQ_surjective _ z
  have h : ∀ y n, GradedRing.proj L.gr n (v.coeff y) ∈ weightPiece L C c y n := fun y n =>
    ⟨SetLike.coe_mem _, hd.component_mem (by simpa using hv y)⟩
  have hv' : (⟨v, hv⟩ : laurent C c 0) = ∑ y ∈ v.coeff.support,
      ∑ n ∈ (DirectSum.decompose L.gr (v.coeff y)).support,
        ⟨single y (GradedRing.proj L.gr n (v.coeff y)),
          single_mem_laurent (by simpa using h y n)⟩ := by
    refine Subtype.ext ?_
    simp only [AddSubmonoidClass.coe_finsetSum]
    conv_lhs => rw [← sum_single_coeff v]
    refine Finset.sum_congr rfl fun y _ => ?_
    conv_lhs => rw [← DirectSum.sum_support_decompose L.gr (v.coeff y)]
    exact map_sum (AddMonoidAlgebra.singleAddHom y) _ _
  rw [hv', map_sum]
  refine sum_mem fun y _ => ?_
  rw [map_sum]
  exact sum_mem fun n _ => Submodule.mem_iSup_of_mem (y, 2 * (n : ℤ) - e)
    (cls_single_mem_piece (μ := (y, 2 * (n : ℤ) - e)) rfl (h y n) _)

/-- The graded space is finite-dimensional. -/
theorem finiteDimensional_gradedSpace (hd : IsWeightDatum L C c e) :
    FiniteDimensional ℝ (GradedSpace C c) := by
  classical
  have := L.finite
  set S : Finset ℤ := Finset.Icc (-(e : ℤ)) e with hS
  let G : ∀ y : S, ((weightFiltration (mulRangeEnd C c) (y : ℤ)).comap (toMulRange C)) →ₗ[ℝ]
      laurent C c 0 := fun y =>
    ((AddMonoidAlgebra.lsingle (y : ℤ)).comp (Submodule.subtype _)).codRestrict _ fun x =>
      single_mem_laurent' (by rw [add_zero]; exact x.2)
  refine Module.Finite.of_surjective (cls C c ∘ₗ ∑ y : S, (G y).comp (LinearMap.proj y)) fun z => ?_
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.mkQ_surjective _ z
  have hv' : ∀ y, v.coeff y ∈ (weightFiltration (mulRangeEnd C c) y).comap (toMulRange C) :=
    fun y => by simpa using hv y
  refine ⟨fun y => ⟨v.coeff y, hv' y⟩, ?_⟩
  rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  intro z
  have h : ((∑ y : S, (G y).comp (LinearMap.proj y)) (fun y => ⟨v.coeff y, hv' y⟩) :
      AddMonoidAlgebra A ℤ) = ∑ y ∈ S, single y (v.coeff y) := by
    rw [LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum,
      ← Finset.sum_coe_sort S fun y => single y (v.coeff y)]
    rfl
  have hz : ((∑ y ∈ S, single y (v.coeff y) : AddMonoidAlgebra A ℤ) - v).coeff z =
      if z ∈ S then 0 else -v.coeff z := by
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases h0 : z ∈ S <;> simp [h0]
  rw [Submodule.subtype_apply, AddSubgroupClass.coe_sub, h, hz]
  split
  · rw [map_zero]
    exact zero_mem _
  · rename_i hzS
    rw [hS, Finset.mem_Icc, not_and_or] at hzS
    rw [map_neg, neg_mem_iff]
    rcases hzS with hz' | hz'
    · rw [weightFiltration_eq_top hd.mulRangeEnd_pow_eq_zero (by push_cast; omega)]
      trivial
    · have h0 := hv' z
      rw [weightFiltration_eq_bot hd.mulRangeEnd_pow_eq_zero (by push_cast; omega),
        Submodule.mem_comap, Submodule.mem_bot] at h0
      rw [h0]
      exact zero_mem _

/-- The operator on the graded space given by the product with a Laurent polynomial. -/
def act (M : AddMonoidAlgebra A ℤ) (hM : ∀ i, ∀ v ∈ laurent C c i, M * v ∈ laurent C c i) :
    Module.End ℝ (GradedSpace C c) :=
  Submodule.mapQ _ _ ((LinearMap.mulLeft ℝ M).restrict (hM 0)) fun v hv => hM 1 v hv

/-- The powers of the operator given by a Laurent polynomial. -/
theorem act_pow_cls {M : AddMonoidAlgebra A ℤ}
    (hM : ∀ i, ∀ v ∈ laurent C c i, M * v ∈ laurent C c i) (q : ℕ) {v : AddMonoidAlgebra A ℤ}
    (hv : v ∈ laurent C c 0) :
    ∃ h : M ^ q * v ∈ laurent C c 0, (act M hM ^ q) (cls C c ⟨v, hv⟩) = cls C c ⟨M ^ q * v, h⟩ := by
  induction q with
  | zero => exact ⟨by simpa using hv, by simp⟩
  | succ q ih =>
    obtain ⟨h, h1⟩ := ih
    have h2 : M ^ (q + 1) * v = M * (M ^ q * v) := by ring
    refine ⟨h2 ▸ hM 0 _ h, ?_⟩
    rw [pow_succ', Module.End.mul_apply, h1]
    exact congrArg (cls C c) (Subtype.ext h2.symm)

/-- The powers of the product with `a T ^ i` on the classes of monomials. -/
theorem act_pow_cls_single {i : ℤ} {a : A}
    (hM : ∀ j, ∀ v ∈ laurent C c j, single i a * v ∈ laurent C c j) (s : ℕ)
    (h : single y x ∈ laurent C c 0) :
    ∃ h' : single (y + s * i) (a ^ s * x) ∈ laurent C c 0,
      (act (single i a) hM ^ s) (cls C c ⟨_, h⟩) = cls C c ⟨_, h'⟩ := by
  obtain ⟨h1, h2⟩ := act_pow_cls hM s h
  have h3 : single i a ^ s * single y x = single (y + s * i) (a ^ s * x) := by
    rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, nsmul_eq_mul, add_comm]
  exact ⟨h3 ▸ h1, h2.trans (congrArg (cls C c) (Subtype.ext h3))⟩

/-- The product with `a T ^ i` is of Lefschetz type on the graded space if the powers of `a` are
bijective between opposite pieces. -/
theorem isLefschetz_act (hd : IsWeightDatum L C c e) {i : ℤ} {a : A} (ha : a ∈ L.gr 1)
    (hM : ∀ j, ∀ v ∈ laurent C c j, single i a * v ∈ laurent C c j) (γ : ℤ × ℤ →+ ℤ)
    (hγ : γ (-i, -2) = 2)
    (hinj : ∀ (n s : ℕ) (y : ℤ), γ (y, 2 * (n : ℤ) - e) = s → ∀ x ∈ weightPiece L C c y n,
      a ^ s * x ∈ weightPiece L C c (y + s * i + 1) (s + n) → x ∈ weightPiece L C c (y + 1) n)
    (hsurj : ∀ (n s : ℕ) (y : ℤ), γ (y, 2 * (n : ℤ) - e) = s →
      ∀ x ∈ weightPiece L C c (y + s * i) (s + n), ∃ u ∈ weightPiece L C c y n,
        x - a ^ s * u ∈ weightPiece L C c (y + s * i + 1) (s + n))
    (hlt : ∀ (k s : ℕ) (y : ℤ), k < s → γ (y, 2 * ((k : ℤ) - s) - e) = s →
      ∀ x ∈ weightPiece L C c (y + s * i) k, x ∈ weightPiece L C c (y + s * i + 1) k) :
    RootDatum.IsLefschetz (piece L C c e) γ (-i, -2) (act (single i a) hM) := by
  have hshift : ∀ (s : ℕ) (y d : ℤ), ((y, d) : ℤ × ℤ) - s • (-i, -2) = (y + s * i, d + 2 * s) :=
    fun s y d => by ext <;> (simp; try ring)
  have hpow : ∀ (s : ℕ) (μ : ℤ × ℤ), ∀ z ∈ piece L C c e μ,
      (act (single i a) hM ^ s) z ∈ piece L C c e (μ - s • (-i, -2)) := by
    rintro s ⟨y, d⟩ _ (rfl | ⟨n, hn, x, hx, rfl⟩)
    · rw [map_zero]
      exact zero_mem _
    · obtain ⟨h, h1⟩ := act_pow_cls_single hM s (single_mem_laurent (by simpa using hx))
      rw [h1, hshift]
      refine cls_single_mem_piece (n := s + n) (μ := (y + s * i, d + 2 * s)) ?_ ?_ h
      · push_cast
        simp only at hn ⊢
        linarith
      · simpa using (single_mem_laurent_iff (L.mul_mem (pow_mem_gr ha s) hx.1)).1 h
  refine ⟨hγ, iSupIndep_piece hd, iSup_piece hd, fun μ z hz => by simpa using hpow 1 μ z hz,
    fun μ s hs => ⟨fun z hz => hpow s μ z hz, fun z hz w hw hzw => ?_, fun w hw => ?_⟩⟩
  · rw [← sub_eq_zero, ← map_sub] at hzw
    rw [← sub_eq_zero]
    obtain h0 | ⟨n, hn, x, hx, h0⟩ := sub_mem hz hw
    · exact h0
    · obtain ⟨h, h1⟩ := act_pow_cls_single hM s (single_mem_laurent (by simpa using hx))
      rw [h0, h1, cls_eq_zero_iff,
        single_mem_laurent_iff (L.mul_mem (pow_mem_gr ha s) hx.1)] at hzw
      rw [h0, cls_eq_zero_iff, single_mem_laurent_iff hx.1]
      exact hinj n s μ.1 (by rw [hn]; exact hs) x hx hzw
  · obtain ⟨y, d⟩ := μ
    rw [hshift] at hw
    obtain rfl | ⟨k, hk, x, hx, rfl⟩ := hw
    · exact ⟨0, zero_mem _, map_zero _⟩
    simp only at hk hx
    rcases Nat.lt_or_ge k s with hks | hks
    · refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero, eq_comm, cls_eq_zero_iff, single_mem_laurent_iff hx.1]
      refine hlt k s y hks ?_ x hx
      rwa [show 2 * ((k : ℤ) - s) - e = d by linarith]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hks
      have hn : 2 * (n : ℤ) - e = d := by
        push_cast at hk
        linarith
      obtain ⟨u, hu, hxu⟩ := hsurj n s y (by rwa [hn]) x hx
      have hu' : single y u ∈ laurent C c 0 := single_mem_laurent (by simpa using hu)
      obtain ⟨h, h1⟩ := act_pow_cls_single hM s hu'
      refine ⟨_, cls_single_mem_piece (μ := (y, d)) hn hu hu', ?_⟩
      rw [h1, eq_comm, ← sub_eq_zero, ← map_sub]
      change cls C c ⟨single (y + s * i) x - single (y + s * i) (a ^ s * u), _⟩ = 0
      rw [cls_eq_zero_iff, ← AddMonoidAlgebra.single_sub, single_mem_laurent_iff hxu.1]
      exact hxu

/-- The product with `c T ^ 2` acts on the graded space. -/
theorem single_two_mul_mem (i : ℤ) {v : AddMonoidAlgebra A ℤ} (hv : v ∈ laurent C c i) :
    single 2 c * v ∈ laurent C c i := fun y => by
  have h := apply_mem_weightFiltration_add_two (hv (y - 2))
  have h1 := mulRangeEnd_pow_toMulRange C c 1 (v.coeff (y - 2))
  rw [pow_one, pow_one] at h1
  rwa [h1, show y - 2 + i + 2 = y + i by ring, ← coeff_single_mul'] at h

/-- The product with `l` acts on the graded space. -/
theorem single_zero_mul_mem (i : ℤ) {v : AddMonoidAlgebra A ℤ} (hv : v ∈ laurent C c i) :
    single 0 l * v ∈ laurent C c i := fun y => by
  have hcomm : Commute (mulRangeEnd C l) (mulRangeEnd C c) :=
    LinearMap.ext fun z => Subtype.ext (by simp [mul_left_comm])
  have h := map_mem_weightFiltration_of_commute hcomm (hv y)
  have h1 := mulRangeEnd_pow_toMulRange C l 1 (v.coeff y)
  rw [pow_one, pow_one] at h1
  rwa [h1, ← sub_zero y, ← coeff_single_mul', sub_zero] at h

/-- If the powers of `l` are injective on the graded pieces, the powers of `c T ^ 2 + l` are
injective on the graded space. -/
theorem mem_negligible_of_isInjective (hd : IsWeightDatum L C c e) (hl : l ∈ L.gr 1)
    (h : IsInjective L C c l e) {q : ℕ} (hnq : 2 * n + q = e) {v : AddMonoidAlgebra A ℤ}
    (hv : v ∈ gradedClasses L C c n)
    (hNv : gradedOperator c l ^ q * v ∈ negligibleClasses L C c (q + n)) :
    v ∈ negligibleClasses L C c n := by
  have := finiteDimensional_gradedSpace hd
  have hN := isLefschetz_act hd hd.class_mem (fun j v hv => single_two_mul_mem j hv)
    (-AddMonoidHom.fst ℤ ℤ) (by simp)
    (fun n s y hs x hx hcx => by
      obtain rfl : y = -(s : ℤ) := by simp at hs; omega
      rw [neg_add_eq_sub]
      exact mem_weightPiece_of_pow_mul_mem (y := s) hx.1 (weightPiece_le (by omega) hcx))
    (fun n s y hs x hx => by
      obtain rfl : y = -(s : ℤ) := by simp at hs; omega
      obtain ⟨u, hu, hux⟩ := hd.exists_pow_mul_eq (weightPiece_le (y' := s) (by omega) hx)
      refine ⟨u, hu, mem_weightPiece_of_mul_eq_zero (sub_mem hx.1 (L.mul_mem hd.pow_mem hu.1)) ?_⟩
      rw [mul_sub, ← hux, mul_assoc, sub_self])
    (fun k s y hks hs x hx => by
      obtain rfl : y = -(s : ℤ) := by simp at hs; omega
      exact mem_weightPiece_of_mul_eq_zero hx.1
        (hd.mul_eq_zero_of_lt (weightPiece_le (y' := s) (by omega) hx) hks))
  have hL := isLefschetz_act hd hl (fun j v hv => single_zero_mul_mem j hv)
    (AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ) (by simp)
    (fun n s y hs x hx hlx => by
      refine h (s := s) ?_ x hx (by simpa using hlx)
      simp at hs
      omega)
    (fun n s y hs x hx => by
      obtain ⟨u, hu, hux⟩ := exists_sub_pow_mul_mem hd hl h s (n := n) (y := y)
        (by simp at hs; omega) (by simpa using hx)
      exact ⟨u, hu, by simpa using hux⟩)
    (fun k s y hks hs x hx => by
      simpa using mem_succ_of_lt hd hl h hks (y := y) (by simp at hs; omega) (by simpa using hx))
  have hv0 : v ∈ laurent C c 0 := fun y => by simpa using (hv y).2
  have hsum : act (single 2 c) (fun j v hv => single_two_mul_mem j hv) +
      act (single 0 l) (fun j v hv => single_zero_mul_mem j hv) =
        act (gradedOperator c l) (C := C) (c := c) fun j v hv => by
          rw [gradedOperator, add_mul]
          exact add_mem (single_two_mul_mem j hv) (single_zero_mul_mem j hv) := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.mkQ_surjective _ z
    refine (map_add (cls C c) _ _).symm.trans (congrArg (cls C c) (Subtype.ext ?_))
    exact (add_mul _ _ _).symm
  have hz := LefschetzSum.eq_zero_of_add_pow hN hL (by simp) (by simp) (fun z => ?_) q
    (x := cls C c ⟨v, hv0⟩) ?_ ?_
  · rw [cls_eq_zero_iff] at hz
    exact fun y => ⟨(hv y).1, hz y⟩
  · obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.mkQ_surjective _ z
    exact congrArg (cls C c) (Subtype.ext (mul_left_comm _ _ _))
  · have hv' : (⟨v, hv0⟩ : laurent C c 0) = ∑ y ∈ v.coeff.support,
        ⟨single y (v.coeff y), single_mem_laurent (by simpa using hv y)⟩ := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      exact (sum_single_coeff v).symm
    rw [hv', map_sum]
    refine sum_mem fun y _ => Submodule.mem_iSup_of_mem (y, 2 * (n : ℤ) - e)
      (Submodule.mem_iSup_of_mem (by simp; omega) ?_)
    exact cls_single_mem_piece (μ := (y, 2 * (n : ℤ) - e)) rfl (hv y) _
  · rw [hsum]
    obtain ⟨h1, h2⟩ := act_pow_cls (C := C) (c := c) (M := gradedOperator c l) (fun j v hv => by
      rw [gradedOperator, add_mul]
      exact add_mem (single_two_mul_mem j hv) (single_zero_mul_mem j hv)) q hv0
    rw [h2, cls_eq_zero_iff]
    exact fun y => (hNv y).2

/-! ### The algebra modulo the annihilator of `C` -/

/-- The product with `a` on `A / ann C`. -/
abbrev mulMod (C a : A) : Module.End ℝ (A ⧸ Ideal.torsionOf A A C) :=
  LinearMap.mulLeft ℝ (Ideal.Quotient.mk _ a)

/-- The classes of `A / ann C` in the degree `r`, where those of degree `n` in `A` have the degree
`2 n`. -/
def degreePart (L : LefschetzAlgebra A) (C : A) (r : ℤ) :
    Submodule ℝ (A ⧸ Ideal.torsionOf A A C) :=
  ⨆ (n : ℕ) (_ : 2 * (n : ℤ) = r),
    (L.gr n).map (Ideal.Quotient.mkₐ ℝ (Ideal.torsionOf A A C)).toLinearMap

/-- The classes in the degree `r` are those of one degree `n`. -/
theorem mem_degreePart {r : ℤ} {z : A ⧸ Ideal.torsionOf A A C} :
    z ∈ degreePart L C r ↔
      z = 0 ∨ ∃ n : ℕ, 2 * (n : ℤ) = r ∧ ∃ x ∈ L.gr n, Ideal.Quotient.mk _ x = z := by
  constructor
  · intro hz
    by_cases hr : ∃ n : ℕ, 2 * (n : ℤ) = r
    · obtain ⟨n, hn⟩ := hr
      have h : degreePart L C r ≤
          (L.gr n).map (Ideal.Quotient.mkₐ ℝ (Ideal.torsionOf A A C)).toLinearMap :=
        iSup_le fun m => iSup_le fun hm => by rw [show m = n by omega]
      exact Or.inr ⟨n, hn, h hz⟩
    · have h : degreePart L C r ≤ ⊥ := iSup_le fun m => iSup_le fun hm => absurd ⟨m, hm⟩ hr
      exact Or.inl (h hz)
  · rintro (rfl | ⟨n, hn, x, hx, rfl⟩)
    · exact zero_mem _
    · exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn ⟨x, hx, rfl⟩)

/-- The component of degree `n` of a class of `A / ann C`. -/
theorem exists_component (hd : IsWeightDatum L C c e) (n : ℕ) :
    letI := L.graded
    ∃ f : Module.End ℝ (A ⧸ Ideal.torsionOf A A C), ∀ x, f (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (GradedAlgebra.proj L.gr n x) := by
  let := L.graded
  refine ⟨Submodule.liftQ _ ((Ideal.Quotient.mkₐ ℝ (Ideal.torsionOf A A C)).toLinearMap ∘ₗ
    GradedAlgebra.proj L.gr n) (fun x hx => ?_) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv ℝ (Ideal.torsionOf A A C)).symm.toLinearMap,
    fun x => rfl⟩
  refine Ideal.Quotient.eq_zero_iff_mem.2 ((Ideal.mem_torsionOf_iff _ _).2 ?_)
  have hx0 : C * x = 0 := by simpa [mul_comm] using hx
  rw [smul_eq_mul, mul_comm, GradedAlgebra.proj_apply,
    ← DirectSum.coe_decompose_mul_add_of_left_mem L.gr hd.base_mem, hx0]
  simp

/-- The weight of a class of `A / ann C`. -/
theorem mk_mem_monodromyFiltration_iff {m : ℤ} :
    Ideal.Quotient.mk (Ideal.torsionOf A A C) x ∈
      (mulMod C c).monodromyFiltration m ↔
        toMulRange C x ∈ weightFiltration (mulRangeEnd C c) (-m) := by
  have hI : (Ideal.torsionOf A A C).restrictScalars ℝ = LinearMap.ker (LinearMap.mulLeft ℝ C) := by
    ext x
    simp [Ideal.mem_torsionOf_iff, mul_comm]
  let g : (A ⧸ Ideal.torsionOf A A C) ≃ₗ[ℝ] range (LinearMap.mulLeft ℝ C) :=
    (Submodule.Quotient.restrictScalarsEquiv ℝ (Ideal.torsionOf A A C)).symm ≪≫ₗ
      Submodule.quotEquivOfEq _ _ hI ≪≫ₗ (LinearMap.mulLeft ℝ C).quotKerEquivRange
  have hg : ∀ x, g (Ideal.Quotient.mk _ x) = toMulRange C x := fun x => rfl
  have hgN : ∀ v, g (mulMod C c v) =
      mulRangeEnd C c (g v) := fun v => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [LinearMap.mulLeft_apply, ← map_mul, hg, hg]
    simpa using (mulRangeEnd_pow_toMulRange C c 1 x).symm
  rw [monodromyFiltration_eq, ← hg]
  refine ⟨map_mem_weightFiltration g.toLinearMap hgN, fun h => ?_⟩
  rw [← g.symm_apply_apply (Ideal.Quotient.mk _ x)]
  refine map_mem_weightFiltration g.symm.toLinearMap (fun v => ?_) h
  rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq, hgN, LinearEquiv.apply_symm_apply]

/-- The projections of `A / ann C` to the classes of one degree, which the product with `c` shifts
by two. -/
theorem exists_proj (hd : IsWeightDatum L C c e) :
    ∃ π : ℤ → Module.End ℝ (A ⧸ Ideal.torsionOf A A C), (∀ r z, π r z ∈ degreePart L C r) ∧
      (∀ r, ∀ z ∈ degreePart L C r, π r z = z) ∧
        ∀ r z, mulMod C c (π r z) = π (r + 2) (mulMod C c z) := by
  classical
  let := L.graded
  choose f hf using exists_component hd
  refine ⟨fun r => if Even r ∧ 0 ≤ r then f (r.toNat / 2) else 0, fun r z => ?_, fun r z hz => ?_,
    fun r z => ?_⟩ <;> beta_reduce
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    split_ifs with h
    · rw [hf]
      exact mem_degreePart.2 (Or.inr ⟨r.toNat / 2, by grind, _, SetLike.coe_mem _, rfl⟩)
    · exact zero_mem _
  · obtain rfl | ⟨n, hn, x, hx, rfl⟩ := mem_degreePart.1 hz
    · exact map_zero _
    · rw [if_pos ⟨⟨n, by omega⟩, by omega⟩, hf, show r.toNat / 2 = n by omega]
      exact congrArg _ (DirectSum.decompose_of_mem_same L.gr hx)
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← map_mul]
    split_ifs with h h1 h1
    · rw [hf, hf, ← map_mul, show (r + 2).toNat / 2 = 1 + r.toNat / 2 by omega]
      exact congrArg _ (DirectSum.coe_decompose_mul_add_of_left_mem L.gr hd.class_mem).symm
    · grind
    · rw [hf, show (r + 2).toNat / 2 = 0 by grind, LinearMap.zero_apply, mul_zero]
      refine (congrArg _ ?_).trans (map_zero _) |>.symm
      exact DirectSum.coe_decompose_mul_of_left_mem_of_not_le L.gr hd.class_mem (by simp)
    · simp

/-- The perverse filtration of `A / ann C` is given by the weight of the classes of one degree. -/
theorem mem_perverseFiltration (hd : IsWeightDatum L C c e) {p r : ℤ}
    {z : A ⧸ Ideal.torsionOf A A C} :
    z ∈ perverseFiltration (degreePart L C) e (mulMod C c) p r ↔
      z = 0 ∨ ∃ n : ℕ, 2 * (n : ℤ) = r ∧ ∃ x ∈ weightPiece L C c (p + r - e) n,
        Ideal.Quotient.mk _ x = z := by
  obtain ⟨π, hπ, hπ', hc⟩ := exists_proj hd
  rw [perverseFiltration_eq_of_proj _ _ _ hπ hπ' hc, Submodule.mem_inf, mem_degreePart]
  constructor
  · rintro ⟨h, h0 | ⟨n, hn, x, hx, rfl⟩⟩
    · exact Or.inl h0
    · refine Or.inr ⟨n, hn, x, ⟨hx, ?_⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, show p + r - e = -(e - p - r) by ring]
      exact mk_mem_monodromyFiltration_iff.1 h
  · rintro (rfl | ⟨n, hn, x, hx, rfl⟩)
    · exact ⟨zero_mem _, Or.inl rfl⟩
    · refine ⟨mk_mem_monodromyFiltration_iff.2 ?_, Or.inr ⟨n, hn, x, hx.1, rfl⟩⟩
      rw [show -(e - p - r) = p + r - e by ring]
      exact hx.2

/-- The step of the perverse filtration in which the class of an element of degree `n` lies. -/
theorem mk_mem_perverseFiltration (hd : IsWeightDatum L C c e) {p r : ℤ} (hn : 2 * (n : ℤ) = r)
    (hx : x ∈ L.gr n) :
    Ideal.Quotient.mk _ x ∈ perverseFiltration (degreePart L C) e (mulMod C c) p r ↔
      x ∈ weightPiece L C c (p + r - e) n := by
  refine ⟨fun h => ⟨hx, ?_⟩, fun h => (mem_perverseFiltration hd).2 (Or.inr ⟨n, hn, x, h, rfl⟩)⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, show p + r - e = -(e - p - r) by ring]
  exact mk_mem_monodromyFiltration_iff.1 (perverseFiltration_le _ _ _ h).1

/-- The class of degree two of `A / ann C` that a class of degree one of `A` gives. -/
def degreeTwo (L : LefschetzAlgebra A) (C : A) (a : L.gr 1) : degreePart L C 2 :=
  ⟨Ideal.Quotient.mk _ a, mem_degreePart.2 (Or.inr ⟨1, by norm_num, a, a.2, rfl⟩)⟩

/-- Hard Lefschetz for the perverse cohomology groups of `A / ann C` in terms of the classes of
`A`. -/
theorem hasPerverseHardLefschetz_iff (hd : IsWeightDatum L C c e) (hl : l ∈ L.gr 1) :
    HasPerverseHardLefschetz (degreePart L C) e (degreeTwo L C ⟨l, hl⟩)
      (degreeTwo L C ⟨c, hd.class_mem⟩) ↔ IsInjective L C c l e := by
  have hpow (i : ℕ) (x : A) : (degreeTwo L C ⟨l, hl⟩ : A ⧸ Ideal.torsionOf A A C) ^ i *
      Ideal.Quotient.mk _ x = Ideal.Quotient.mk _ (l ^ i * x) := by
    rw [map_mul, map_pow]
    rfl
  have hP (p r : ℤ) : perverseFiltration (degreePart L C) e
      (Algebra.lmul ℝ (A ⧸ Ideal.torsionOf A A C) (degreeTwo L C ⟨c, hd.class_mem⟩)) p r =
        perverseFiltration (degreePart L C) e (mulMod C c) p r := rfl
  obtain ⟨π, hπ, hπ', hc⟩ := exists_proj hd
  constructor
  · intro h n s y hy x hx hlx
    obtain ⟨h1, -⟩ := isPerverseIso_iff.1 (h.eta s (2 * n))
    have h2 := (h1 (Ideal.Quotient.mk _ x) ((mk_mem_perverseFiltration hd rfl hx.1).2
      (by rwa [show - -(s : ℤ) + 2 * n - e = y by omega]))).2
    rw [hpow, hP, hP, mk_mem_perverseFiltration hd (by push_cast; ring) hlx.1,
      mk_mem_perverseFiltration hd rfl hx.1,
      show -(s : ℤ) + 1 + (2 * n + 2 * s) - e = y + 1 by omega,
      show - -(s : ℤ) + 1 + 2 * n - e = y + 1 by omega] at h2
    exact h2.1 hlx
  · intro h
    refine ⟨fun i r => isPerverseIso_iff.2 ⟨fun z hz => ?_, fun z hz => ?_⟩,
      isPerverseIso_pow_of_proj hπ hπ' hc⟩
    · obtain rfl | ⟨n, hn, x, hx, rfl⟩ := (mem_perverseFiltration hd).1 hz
      · simp
      · have hlx := mul_mem_weightPiece (pow_mem_gr hl i) hx
        rw [hpow, hP, hP, hP, mk_mem_perverseFiltration hd (by push_cast; omega) hlx.1,
          mk_mem_perverseFiltration hd (by push_cast; omega) hlx.1,
          mk_mem_perverseFiltration hd hn hx.1,
          show -(i : ℤ) + (r + 2 * i) - e = - -(i : ℤ) + r - e by ring,
          show -(i : ℤ) + 1 + (r + 2 * i) - e = - -(i : ℤ) + r - e + 1 by ring,
          show - -(i : ℤ) + 1 + r - e = - -(i : ℤ) + r - e + 1 by ring]
        exact ⟨hlx, h (s := i) (by omega) x hx, mul_mem_weightPiece (pow_mem_gr hl i)⟩
    · obtain rfl | ⟨k, hk, x, hx, rfl⟩ := (mem_perverseFiltration hd).1 hz
      · exact ⟨0, zero_mem _, by simp⟩
      · rcases Nat.lt_or_ge k i with hki | hki
        · refine ⟨0, zero_mem _, ?_⟩
          rw [mul_zero, sub_zero, hP, mk_mem_perverseFiltration hd hk hx.1,
            show -(i : ℤ) + 1 + (r + 2 * i) - e = -i + (r + 2 * i) - e + 1 by ring]
          exact mem_succ_of_lt hd hl h hki (by omega) hx
        · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hki
          obtain ⟨u, hu, hxu⟩ := exists_sub_pow_mul_mem hd hl h i (by push_cast at hk; omega) hx
          refine ⟨Ideal.Quotient.mk _ u, (mem_perverseFiltration hd).2
            (Or.inr ⟨n, by push_cast at hk; omega, u, ?_, rfl⟩), ?_⟩
          · rwa [show - -(i : ℤ) + r - e = -i + (r + 2 * i) - e by ring]
          · rw [hpow, ← map_sub, hP, mk_mem_perverseFiltration hd hk hxu.1,
              show -(i : ℤ) + 1 + (r + 2 * i) - e = -i + (r + 2 * i) - e + 1 by ring]
            exact hxu

/-- **The two hard Lefschetz properties agree.** Let `C` be a class of degree `L.dim - e` of the
Lefschetz algebra `A`, let `c` be a class of degree one, and let `K` be a set of such classes. Then
`HodgeRiemann.HasGradedHL` says that for every `l` in `K` the classes `l` and `c` of the algebra
`A / ann C` have the property `Published.HodgeTheory.HasPerverseHardLefschetz`, where the classes of
degree `n` have the degree `2 n`. -/
theorem hasGradedHL_iff (hd : IsWeightDatum L C c e) (hK : K ⊆ L.gr 1) :
    HasGradedHL L K C c e ↔
      ∀ l (hl : l ∈ K), HasPerverseHardLefschetz (degreePart L C) e (degreeTwo L C ⟨l, hK hl⟩)
        (degreeTwo L C ⟨c, hd.class_mem⟩) := by
  refine ⟨fun h l hl => ?_, fun h l hl n q hnq v hv hNv => ?_⟩
  · exact (hasPerverseHardLefschetz_iff hd (hK hl)).2 fun n s y hy x hx hlx =>
      mem_succ_of_pow_mul_mem hd (hK hl) hl h s hy hx hlx
  · exact mem_negligible_of_isInjective hd (hK hl)
      ((hasPerverseHardLefschetz_iff hd (hK hl)).1 (h l hl)) hnq hv hNv

end Published.Links.RelativeHardLefschetz
