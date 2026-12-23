/-
The types of root data and the types of root systems of Lie superalgebras.
-/
import Canon.Lemmas.LieSuper.Kac.RootDatumBase
import Canon.Published2.SuperRootSystem.Types

/-!
# Types and bases of root systems of Lie superalgebras

The classification of the simple Lie superalgebras with a nondegenerate Killing form works with root
data, `LieSuperalgebraB.SuperRootDatum`: a form, the even roots and the odd roots.  Their types and
their bases are compared with the official notions of `Canon.Published2.SuperRootSystem.Types`.

## Main results

* `Published2.Links.LieSuper.isTypeD_iff`, `Published2.Links.LieSuper.isTypeG_iff`: the root data of
  `osp(2m|2n)` and of `G(3)`.
* `Published2.Links.LieSuper.isBase_iff`: the bases among the linearly independent families.
* `Published2.Links.LieSuper.exists_isBase_not_linearIndependent`: in the proofs a base may be
  linearly dependent.
-/

open LieSuperalgebraB

namespace Published2.Links.LieSuper

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The even and the odd roots of a root datum. -/
def datumRoots (D : SuperRootDatum K V) (i : ZMod 2) : Set V :=
  if i = 0 then D.even else D.odd

/-- Signs of the field and signs of the integers act in the same way. -/
theorem exists_isSign (p : V → Prop) (v : V) :
    (∃ s : K, IsSign s ∧ p (s • v)) ↔ ∃ s : ℤˣ, p (s • v) := by
  constructor
  · rintro ⟨s, rfl | rfl, h⟩
    · exact ⟨1, by simpa using h⟩
    · exact ⟨-1, by simpa using h⟩
  · rintro ⟨s, h⟩
    obtain rfl | rfl := Int.units_eq_one_or s
    · exact ⟨1, .inl rfl, by simpa using h⟩
    · exact ⟨-1, .inr rfl, by simpa using h⟩

/-- The same for two vectors. -/
theorem exists_isSign₂ (x y v : V) :
    (∃ s t : K, IsSign s ∧ IsSign t ∧ v = s • x + t • y) ↔ ∃ s t : ℤˣ, v = s • x + t • y := by
  have h1 := fun s : ℤˣ => exists_isSign (K := K) (fun z => v = s • x + z) y
  have h2 := exists_isSign (K := K) (fun z => ∃ t : K, IsSign t ∧ v = z + t • y) x
  simp only [h1] at h2
  rw [← h2]
  simp only [exists_and_left]

/-- The same for two vectors with a condition. -/
theorem exists_isSign_and (c : Prop) (x y v : V) :
    (∃ s t : K, c ∧ IsSign s ∧ IsSign t ∧ v = s • x + t • y) ↔
      c ∧ ∃ s t : ℤˣ, v = s • x + t • y := by
  rw [← exists_isSign₂ (K := K)]
  exact ⟨fun ⟨s, t, hc, h⟩ => ⟨hc, s, t, h⟩, fun ⟨hc, s, t, h⟩ => ⟨s, t, hc, h⟩⟩

/-- **A root datum is that of `osp(2m|2n)`** in the proofs exactly when its form and its roots are
the root system of type `D(m,n)`. -/
theorem isTypeD_iff (D : SuperRootDatum K V) (m n : ℕ) :
    (∃ ε δ c, D.IsTypeD m n ε δ c) ↔
      Published2.SuperRootSystem.IsTypeD D.form (datumRoots D) m n := by
  have heven : ∀ (ε : Fin m → V) (δ : Fin n → V), (∀ v : V, v ∈ D.even ↔
      (∃ i k, ∃ s t : K, i ≠ k ∧ IsSign s ∧ IsSign t ∧ v = s • ε i + t • ε k) ∨
      (∃ j l, ∃ s t : K, j ≠ l ∧ IsSign s ∧ IsSign t ∧ v = s • δ j + t • δ l) ∨
      ∃ j, ∃ s : K, IsSign s ∧ v = (2 * s) • δ j) ↔
        D.even = ClassicalRoots.typeD ε ∪ ClassicalRoots.typeC δ := by
    intro ε δ
    rw [Set.ext_iff]
    refine forall_congr' fun v => iff_congr Iff.rfl ?_
    have h1 : ∀ j, (∃ s : K, IsSign s ∧ v = (2 * s) • δ j) ↔ ∃ s : ℤˣ, v = s • (2 • δ j) := by
      intro j
      rw [← exists_isSign (K := K) (fun z => v = z) (2 • δ j)]
      simp only [mul_comm (2 : K), mul_smul, ofNat_smul_eq_nsmul]
    simp only [exists_isSign_and, h1]
    rfl
  have hodd : ∀ (ε : Fin m → V) (δ : Fin n → V), (∀ v : V, v ∈ D.odd ↔
      ∃ i j, ∃ s t : K, IsSign s ∧ IsSign t ∧ v = s • ε i + t • δ j) ↔
        D.odd = {x | ∃ i j, ∃ s t : ℤˣ, x = s • ε i + t • δ j} := by
    intro ε δ
    rw [Set.ext_iff]
    simp only [exists_isSign₂]
    rfl
  constructor
  · rintro ⟨ε, δ, c, h⟩
    exact ⟨c, ε, δ, h.ne_zero, h.form_ε, h.form_δ,
      fun i j => ⟨h.form_ε_δ i j, (D.form_symm _ _).trans (h.form_ε_δ i j)⟩,
      (heven ε δ).1 h.mem_even_iff, (hodd ε δ).1 h.mem_odd_iff⟩
  · rintro ⟨c, ε, δ, hc, h1, h2, h3, h4, h5⟩
    exact ⟨ε, δ, c, hc, h1, h2, fun i j => (h3 i j).1, (heven ε δ).2 h4, (hodd ε δ).2 h5⟩

section TypeG

open ExceptionalRoots

/-- The two signs of the field. -/
theorem exists_isSign_iff (p : K → Prop) : (∃ s : K, IsSign s ∧ p s) ↔ p 1 ∨ p (-1) := by
  simp only [IsSign, or_and_right, exists_or, exists_eq_left]

/-- The two signs of the integers. -/
theorem exists_units_iff (p : ℤˣ → Prop) : (∃ s : ℤˣ, p s) ↔ p 1 ∨ p (-1) := by
  refine ⟨?_, fun h => h.elim (fun h => ⟨1, h⟩) fun h => ⟨-1, h⟩⟩
  rintro ⟨s, h⟩
  obtain rfl | rfl := Int.units_eq_one_or s
  exacts [.inl h, .inr h]

/-- The even roots of `G(3)` in the two coordinates. -/
theorem mem_gThreeEven_iff (d x y v : V) :
    v ∈ gThreeEven ![x, -y, y - x] d ↔ ∃ s : K, IsSign s ∧
      (v = s • (2 : K) • d ∨ v = s • x ∨ v = s • y ∨ v = s • (x - y) ∨ v = s • (x + y) ∨
        v = s • ((2 : K) • x - y) ∨ v = s • ((2 : K) • y - x)) := by
  have h1 : x - (y - x) = (2 : K) • x - y := by module
  have h2 : -y - x = -(x + y) := by abel
  have h3 : -y - (y - x) = -((2 : K) • y - x) := by module
  have h4 : y - x - x = -((2 : K) • x - y) := by module
  have h5 : y - x + y = (2 : K) • y - x := by module
  have h6 : (2 : ℕ) • d = (2 : K) • d := by module
  have h7 : -(x - y) = y - x := by abel
  have h8 : -(y - x) = x - y := by abel
  simp only [gThreeEven, ClassicalRoots.typeA, Set.mem_union, Set.mem_ofPred_eq,
    exists_isSign_iff, exists_units_iff, one_smul, Units.neg_smul, neg_smul, Fin.exists_fin_succ,
    Fin.exists_fin_zero]
  simp [h1, h2, h3, h4, h5, h6, -neg_sub, -neg_add_rev]
  rw [h7, h8]
  tauto

/-- The odd roots of `G(3)` in the two coordinates. -/
theorem mem_gThreeOdd_iff (d x y v : V) :
    v ∈ gThreeOdd ![x, -y, y - x] d ↔ ∃ s : K, IsSign s ∧
      (v = s • d ∨ ∃ t : K, IsSign t ∧
      (v = s • d + t • x ∨ v = s • d + t • y ∨ v = s • d + t • (x - y))) := by
  simp only [gThreeOdd, Set.mem_union, Set.mem_ofPred_eq,
    exists_isSign_iff, exists_units_iff, one_smul, Units.neg_smul, neg_smul, Fin.exists_fin_succ,
    Fin.exists_fin_zero]
  simp [add_comm]
  tauto

/-- In a field with a root datum of `G(3)` the number two is not zero. -/
theorem two_ne_zero_of_isTypeG {D : SuperRootDatum K V} {d x y : V} {a : K}
    (h : D.IsTypeG d x y a) : (2 : K) ≠ 0 := by
  intro h2
  have hx : x ∈ D.even := (h.mem_even_iff x).2 ⟨1, .inl rfl, .inr (.inl (one_smul K x).symm)⟩
  have hy : y ∈ D.even :=
    (h.mem_even_iff y).2 ⟨1, .inl rfl, .inr (.inr (.inl (one_smul K y).symm))⟩
  have hz : ∀ v : V, v + v = 0 := fun v => by rw [← two_smul K, h2, zero_smul]
  have hyx : y ≠ x := fun e => h.ne_zero <| by
    have h3 := h.form_x_y
    rw [e, h.form_x_x, h2, div_zero] at h3
    exact h3
  obtain ⟨p, q, hpq, -⟩ := D.string_even x hx y hy hyx fun e =>
    hyx (e.trans (neg_eq_of_add_eq_zero_left (hz x)))
  have h4 : y + (2 * ((p : ℤ) + 1)) • x ∈ D.even := by
    rw [mul_comm, mul_smul, two_smul, hz, smul_zero, add_zero]
    exact hy
  have := ((hpq _).1 h4).2
  omega

/-- **A root datum is that of `G(3)`** in the proofs exactly when its form and its roots are the
root system of `G(3)`. -/
theorem isTypeG_iff (D : SuperRootDatum K V) :
    (∃ d x y a, D.IsTypeG d x y a) ↔ Published2.SuperRootSystem.IsTypeG D.form (datumRoots D) := by
  have heven : ∀ d x y : V, (∀ v : V, v ∈ D.even ↔ ∃ s : K, IsSign s ∧
      (v = s • (2 : K) • d ∨ v = s • x ∨ v = s • y ∨ v = s • (x - y) ∨ v = s • (x + y) ∨
        v = s • ((2 : K) • x - y) ∨ v = s • ((2 : K) • y - x))) ↔
          D.even = gThreeEven ![x, -y, y - x] d := fun d x y => by
    simp only [Set.ext_iff, mem_gThreeEven_iff (K := K)]
  have hodd : ∀ d x y : V, (∀ v : V, v ∈ D.odd ↔ ∃ s : K, IsSign s ∧
      (v = s • d ∨ ∃ t : K, IsSign t ∧
        (v = s • d + t • x ∨ v = s • d + t • y ∨ v = s • d + t • (x - y)))) ↔
          D.odd = gThreeOdd ![x, -y, y - x] d := fun d x y => by
    simp only [Set.ext_iff, mem_gThreeOdd_iff (K := K)]
  constructor
  · rintro ⟨d, x, y, a, h⟩
    have h2 := two_ne_zero_of_isTypeG h
    refine ⟨-(a / 2), ![x, -y, y - x], d, by simp [h.ne_zero, h2], ?_, fun i j => ?_, ?_,
      fun i => ?_, (heven d x y).1 h.mem_even_iff, (hodd d x y).1 h.mem_odd_iff⟩
    · rw [Fin.sum_univ_three]
      show x + -y + (y - x) = 0
      abel
    · have hyx := (D.form_symm y x).trans h.form_x_y
      fin_cases i <;> fin_cases j <;>
        simp [h.form_x_x, h.form_y_y, h.form_x_y, hyx] <;> field_simp <;> ring
    · rw [h.form_d_d]
      field_simp
    · have h3 := (D.form_symm x d).trans h.form_d_x
      have h4 := (D.form_symm y d).trans h.form_d_y
      fin_cases i <;> simp [h.form_d_x, h.form_d_y, h3, h4]
  · rintro ⟨c, ε, δ, -, hsum, h1, h2, h3, h4, h5⟩
    change D.even = gThreeEven ε δ at h4
    rw [Fin.sum_univ_three] at hsum
    have hε : ![ε 0, - -ε 1, -ε 1 - ε 0] = ε := by
      funext i
      fin_cases i
      · rfl
      · exact neg_neg _
      · refine (eq_of_sub_eq_zero ?_).symm
        rw [← hsum]
        show ε 2 - (-ε 1 - ε 0) = _
        abel
    have h0 : ε 0 ∈ D.even := h4.symm ▸ .inl (.inr ⟨0, 1, (one_smul _ _).symm⟩)
    have ha : -2 * c ≠ 0 := by simpa [h1] using D.form_self_ne_zero _ h0
    have h2' : (2 : K) ≠ 0 := fun h => ha (by rw [h, neg_zero, zero_mul])
    refine ⟨δ, ε 0, -ε 1, -2 * c, ha, by simp [h1], by simp [h1], ?_, ?_, ?_, ?_,
      (heven δ _ _).2 (by rwa [hε]), (hodd δ _ _).2 (by rw [hε]; exact h5)⟩
    · rw [map_neg, h1]
      field_simp
      simp
    · rw [h2, neg_mul, neg_neg]
    · exact (h3 0).2
    · rw [map_neg, (h3 1).2, neg_zero]

end TypeG

section Base

/-- What is reached from a family is a sum of its members. -/
theorem exists_eq_sum_of_isReached {ι : Type*} [Fintype ι] {Δ : Set V} {α : ι → V} {β : V}
    (h : IsReached Δ α β) : ∃ c : ι → ℤ, (∀ i, 0 ≤ c i) ∧ β = ∑ i, c i • α i := by
  classical
  have h0 : ∀ i j : ι, (0 : ℤ) ≤ (Pi.single i 1 : ι → ℤ) j := fun i j =>
    (Pi.single_nonneg.2 zero_le_one : (0 : ι → ℤ) ≤ Pi.single i 1) j
  induction h with
  | base i => exact ⟨Pi.single i 1, h0 i, by simp [Pi.single_apply, ite_smul]⟩
  | add i _ _ ih =>
    obtain ⟨c, hc, rfl⟩ := ih
    exact ⟨c + Pi.single i 1, fun j => add_nonneg (hc j) (h0 i j),
      by simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul]⟩

/-- **For linearly independent families the bases of a root datum in the proofs are the official
bases** with the given parities and Gram matrix from which every root or its opposite is reached by
adding members of the family. -/
theorem isBase_iff [CharZero K] {ι : Type*} [Fintype ι] (D : SuperRootDatum K V) {α : ι → V}
    (hα : LinearIndependent K α) (G : Matrix ι ι K) (p : ι → ZMod 2) :
    D.IsBase α G p ↔ Published2.SuperRootSystem.IsBase K (D.even ∪ D.odd) α ∧
      (∀ i, α i ∈ datumRoots D (p i)) ∧
      (∃ s : K, s ≠ 0 ∧ ∀ i j, D.form (α i) (α j) = s * G i j) ∧
      ∀ β ∈ D.even ∪ D.odd, IsReached (D.even ∪ D.odd) α β ∨ IsReached (D.even ∪ D.odd) α (-β) := by
  classical
  constructor
  · intro h
    have hp : ∀ i, α i ∈ datumRoots D (p i) := fun i => by
      rcases ZMod.two_eq_zero_or_one (p i) with hi | hi
      · simpa [datumRoots, hi] using h.mem_even i hi
      · simpa [datumRoots, hi] using h.mem_odd i hi
    refine ⟨⟨fun i => ?_, hα, fun β hβ => ?_⟩, hp, h.gram, h.isReached⟩
    · have := hp i
      unfold datumRoots at this
      split_ifs at this
      exacts [.inl this, .inr this]
    · rcases h.isReached β hβ with h1 | h1
      · obtain ⟨c, hc, e⟩ := exists_eq_sum_of_isReached h1
        exact ⟨c, .inl hc, e⟩
      · obtain ⟨c, hc, e⟩ := exists_eq_sum_of_isReached h1
        refine ⟨-c, .inr fun i => neg_nonpos.2 (hc i), ?_⟩
        rw [← neg_neg β, e]
        simp
  · rintro ⟨-, hp, ⟨s, hs, hG⟩, hr⟩
    exact .of_isReached (E := datumRoots D) rfl rfl hp hs hG hα hr

/-- The root datum of `sl(2)`: the even roots `1` and `-1` on a line. -/
def lineDatum : SuperRootDatum ℚ ℚ where
  form := LinearMap.mul ℚ ℚ
  even := {1, -1}
  odd := ∅
  form_symm := mul_comm
  finite_even := by simp
  finite_odd := Set.finite_empty
  zero_notMem_even := by simp
  zero_notMem_odd := Set.notMem_empty 0
  notMem_odd _ _ := Set.notMem_empty _
  neg_mem_even := by simp
  neg_mem_odd := by simp
  eq_zero_of_forall_form x h := by simpa using h 1 (by simp)
  mem_of_orthogonal S h a ha ha' b hb := by
    by_contra hS
    have h1 := h a ha ha' b hS hb
    simp only [Set.union_empty, Set.mem_insert_iff, Set.mem_singleton_iff] at ha' hb
    rcases ha' with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at h1
  form_self_ne_zero := by simp
  smul_mem_even := by
    rintro e (rfl | rfl) c h
    · simpa using h
    · simpa [neg_eq_iff_eq_neg, or_comm] using h
  string_even := by
    rintro e (rfl | rfl) b (rfl | rfl) h1 h2 <;> simp at h1 h2
  string_odd := by simp
  two_smul_mem_even := by simp
  isotropic_even := by simp
  isotropic_odd := by simp

/-- **Without linear independence the notions differ**: the two roots of `sl(2)` are a base in the
sense of the proofs. -/
theorem exists_isBase_not_linearIndependent :
    ∃ G p, lineDatum.IsBase ![1, -1] G p ∧ ¬LinearIndependent ℚ ![(1 : ℚ), -1] := by
  refine ⟨!![1, -1; -1, 1], 0, ⟨fun i _ => ?_, fun i h => ?_, ⟨1, one_ne_zero, fun i j => ?_⟩,
    fun i j hij => ?_, fun β hβ => .inl ?_⟩, fun h => ?_⟩
  · fin_cases i <;> simp [lineDatum]
  · simp at h
  · fin_cases i <;> fin_cases j <;> simp [lineDatum]
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [lineDatum]
  · obtain rfl | rfl : β = 1 ∨ β = -1 := by simpa [lineDatum] using hβ
    exacts [.base 0, .base 1]
  · have := (LinearIndependent.pair_iff.1 h 1 1 (by simp)).1
    exact one_ne_zero this

end Base

end Published2.Links.LieSuper
