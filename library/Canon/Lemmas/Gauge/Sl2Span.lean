/-
`sl₂`-triples in complexified Lie algebras of groups of matrices.
-/
import Canon.Lemmas.Gauge.Sl2Trace
import Canon.Lemmas.Gauge.Serre
import Canon.Lemmas.Gauge.SU2

/-!
# `sl₂`-triples in Lie algebras of matrices

For a set `S` of complex matrices, `Gauge.sl2Traces S` is the set of the real numbers
`tr (h * h)` for the `sl₂`-triples `(h, e, f)` in `S`.  When `S` is the complexified Lie algebra
of a group of matrices, half the least of these numbers is the Dynkin index of the group.

* `Gauge.exists_nat_of_mem_sl2Traces`, `Gauge.two_le_of_mem_sl2Traces`: these numbers are twice
  positive integers.
* `Gauge.sInf_setOf_mul_mem`: the infimum of the numbers `r` with `c * r` in a set.
* `Gauge.isLeast_sl2Traces_of_trace_eq_zero_mem`: the least is `2` when `S` contains the matrices
  of trace zero, of size at least two.
* `Gauge.isLeast_sl2Traces_span_lieAlgebra`: the least is `2` for the complexified Lie algebra
  of a group that contains `SU(n)`, `n ≥ 2`.
* `Gauge.sl2Traces_eq_empty_of_commute`: there is none when the matrices of `S` commute.
* `Gauge.sl2Traces_span_blockDiagonal_const`: for block diagonal matrices with `m` equal blocks
  they are multiplied by `m`.
* `Gauge.sl2Traces_span_conj`: they do not change under conjugation by an invertible matrix.
-/

open scoped Matrix.Norms.L2Operator Pointwise
open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Gauge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real numbers `tr (h * h)` for the `sl₂`-triples `(h, e, f)` in a set `S` of complex
matrices, the bracket being the commutator. -/
def sl2Traces (S : Set (Matrix n n ℂ)) : Set ℝ :=
  {t | ∃ h ∈ S, ∃ e ∈ S, ∃ f ∈ S, IsSl2Triple h e f ∧ (h * h).trace = (t : ℂ)}

/-- For an `sl₂`-triple `(h, e, f)` of complex matrices, a real number equal to `tr (h * h)` is
twice a positive integer. -/
theorem exists_nat_of_mem_sl2Traces {S : Set (Matrix n n ℂ)} {t : ℝ} (ht : t ∈ sl2Traces S) :
    ∃ m : ℕ, 1 ≤ m ∧ t = 2 * m := by
  obtain ⟨h, -, e, -, f, -, hs, htr⟩ := ht
  obtain ⟨m, hm, hm'⟩ := hs.exists_nat_trace_mul_self
  rw [htr] at hm'
  exact ⟨m, hm, by exact_mod_cast hm'⟩

/-- For an `sl₂`-triple `(h, e, f)` of complex matrices, a real number equal to `tr (h * h)` is
at least `2`. -/
theorem two_le_of_mem_sl2Traces {S : Set (Matrix n n ℂ)} {t : ℝ} (ht : t ∈ sl2Traces S) :
    2 ≤ t := by
  obtain ⟨m, hm, rfl⟩ := exists_nat_of_mem_sl2Traces ht
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

/-- A nonempty set of real numbers that are natural numbers has a least element, a natural
number. -/
theorem exists_nat_isLeast_of_forall_exists_nat {A : Set ℝ} (hA : A.Nonempty)
    (h : ∀ r ∈ A, ∃ m : ℕ, r = m) : ∃ m : ℕ, IsLeast A m := by
  classical
  have hex : ∃ m : ℕ, (m : ℝ) ∈ A := by
    obtain ⟨r, hr⟩ := hA
    obtain ⟨m, rfl⟩ := h r hr
    exact ⟨m, hr⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun r hr => ?_⟩
  obtain ⟨m, rfl⟩ := h r hr
  exact_mod_cast Nat.find_min' hex hr

/-- The numbers `tr (h * h)` of the `sl₂`-triples in a larger set contain those of a smaller. -/
theorem sl2Traces_mono {S T : Set (Matrix n n ℂ)} (hST : S ⊆ T) : sl2Traces S ⊆ sl2Traces T := by
  rintro t ⟨h, hh, e, he, f, hf, hs, htr⟩
  exact ⟨h, hST hh, e, hST he, f, hST hf, hs, htr⟩

/-- The infimum of the real numbers `r` with `c * r` in a set `A`, for `c > 0`, is the infimum
of `A` divided by `c`. -/
theorem sInf_setOf_mul_mem (A : Set ℝ) {c : ℝ} (hc : 0 < c) :
    sInf {r : ℝ | c * r ∈ A} = sInf A / c := by
  have h : {r : ℝ | c * r ∈ A} = c⁻¹ • A := by
    ext r
    rw [Set.mem_smul_set]
    constructor
    · intro hr
      exact ⟨c * r, hr, by simp [smul_eq_mul, hc.ne']⟩
    · rintro ⟨a, ha, rfl⟩
      simpa [smul_eq_mul, hc.ne'] using ha
  rw [h, Real.sInf_smul_of_nonneg (inv_nonneg.mpr hc.le), smul_eq_mul, div_eq_inv_mul]

/-- The `sl₂`-triple of two distinct indices `a`, `b`: the diagonal matrix with entries `1` at
`a` and `-1` at `b`, and the two matrix units at `(a, b)` and `(b, a)`. -/
theorem isSl2Triple_single {a b : n} (hab : a ≠ b) :
    IsSl2Triple (Matrix.single a a (1 : ℂ) - Matrix.single b b 1) (Matrix.single a b 1)
      (Matrix.single b a 1) where
  h_ne_zero := by
    intro h
    have := congrFun (congrFun h a) a
    simp [hab.symm] at this
  lie_e_f := by
    rw [Ring.lie_def]
    simp
  lie_h_e_nsmul := by
    rw [Ring.lie_def]
    simp [sub_mul, mul_sub, hab.symm, two_smul]
  lie_h_f_nsmul := by
    rw [Ring.lie_def]
    simp [sub_mul, mul_sub, hab, two_smul]
    abel

/-- When `S` contains the matrices of trace zero, of size at least two, the least of the numbers
`tr (h * h)` over the `sl₂`-triples in `S` is `2`. -/
theorem isLeast_sl2Traces_of_trace_eq_zero_mem [Nontrivial n] {S : Set (Matrix n n ℂ)}
    (hS : ∀ X : Matrix n n ℂ, X.trace = 0 → X ∈ S) : IsLeast (sl2Traces S) 2 := by
  refine ⟨?_, fun t ht => two_le_of_mem_sl2Traces ht⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne n
  refine ⟨_, hS _ ?_, _, hS _ ?_, _, hS _ ?_, isSl2Triple_single hab, ?_⟩
  · simp [Matrix.trace_sub]
  · simp [Matrix.trace, hab]
  · simp [Matrix.trace, hab.symm]
  · simp [sub_mul, mul_sub, hab, hab.symm]
    norm_num

/-- For a group `G` of matrices of size at least two that contains `SU(n)`, the least of the
numbers `tr (h * h)` over the `sl₂`-triples in the complexified Lie algebra is `2`. -/
theorem isLeast_sl2Traces_span_lieAlgebra [Nontrivial n] {G : Submonoid (Matrix n n ℂ)}
    (h1 : specialUnitaryGroup n ℂ ≤ G) :
    IsLeast (sl2Traces (Submodule.span ℂ (lieAlgebra G) : Set (Matrix n n ℂ))) 2 := by
  have hmono : lieAlgebra (specialUnitaryGroup n ℂ) ⊆ lieAlgebra G := fun Y hY t => h1 (hY t)
  exact isLeast_sl2Traces_of_trace_eq_zero_mem fun X hX =>
    Submodule.span_mono hmono ((mem_span_lieAlgebra_specialUnitaryGroup_iff X).mpr hX)

/-- There is no `sl₂`-triple in a set of matrices that commute with each other. -/
theorem sl2Traces_eq_empty_of_commute {S : Set (Matrix n n ℂ)}
    (hS : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X) : sl2Traces S = ∅ := by
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨h, -, e, he, f, hf, hs, -⟩
  apply hs.h_ne_zero
  rw [← hs.lie_e_f, Ring.lie_def, hS e he f hf, sub_self]

/-- A linear map that is injective and takes commutators to commutators takes `sl₂`-triples to
`sl₂`-triples, and only these. -/
theorem isSl2Triple_map_iff {n' : Type*} [Fintype n'] [DecidableEq n']
    (φ : Matrix n n ℂ →ₗ[ℂ] Matrix n' n' ℂ) (hinj : Function.Injective φ)
    (hlie : ∀ X Y, φ ⁅X, Y⁆ = ⁅φ X, φ Y⁆) (h e f : Matrix n n ℂ) :
    IsSl2Triple (φ h) (φ e) (φ f) ↔ IsSl2Triple h e f := by
  constructor
  · intro t
    refine ⟨fun h0 => t.h_ne_zero (by rw [h0, map_zero]), hinj ?_, hinj ?_, hinj ?_⟩
    · rw [hlie, t.lie_e_f]
    · rw [hlie, t.lie_h_e_nsmul, map_nsmul]
    · rw [hlie, t.lie_h_f_nsmul, map_neg, map_nsmul]
  · intro t
    refine ⟨fun h0 => t.h_ne_zero (hinj (by rw [h0, map_zero])), ?_, ?_, ?_⟩
    · rw [← hlie, t.lie_e_f]
    · rw [← hlie, t.lie_h_e_nsmul, map_nsmul]
    · rw [← hlie, t.lie_h_f_nsmul, map_neg, map_nsmul]

/-- The numbers `tr (h * h)` of the `sl₂`-triples in the image of a complex subspace under an
injective linear map that takes commutators to commutators and multiplies the trace of a square
by `c` are `c` times those of the subspace. -/
theorem sl2Traces_map {n' : Type*} [Fintype n'] [DecidableEq n']
    (φ : Matrix n n ℂ →ₗ[ℂ] Matrix n' n' ℂ) (hinj : Function.Injective φ)
    (hlie : ∀ X Y, φ ⁅X, Y⁆ = ⁅φ X, φ Y⁆) (c : ℝ)
    (htr : ∀ X, (φ X * φ X).trace = (c : ℂ) * (X * X).trace) (L : Set (Matrix n n ℂ)) :
    sl2Traces (Submodule.span ℂ (φ '' L) : Set (Matrix n' n' ℂ)) =
      c • sl2Traces (Submodule.span ℂ L : Set (Matrix n n ℂ)) := by
  rw [Submodule.span_image]
  ext t
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, _, ⟨e, he, rfl⟩, _, ⟨f, hf, rfl⟩, hs, ht⟩
    obtain ⟨r, -, hr⟩ := ((isSl2Triple_map_iff φ hinj hlie h e f).mp hs).exists_real_trace_mul_self
    refine ⟨2 * r, ⟨h, hh, e, he, f, hf, (isSl2Triple_map_iff φ hinj hlie h e f).mp hs, ?_⟩, ?_⟩
    · rw [hr]
      push_cast
      ring
    · rw [htr, hr] at ht
      rw [smul_eq_mul]
      exact_mod_cast ht
  · rintro ⟨t', ⟨h, hh, e, he, f, hf, hs, ht'⟩, rfl⟩
    refine ⟨_, ⟨h, hh, rfl⟩, _, ⟨e, he, rfl⟩, _, ⟨f, hf, rfl⟩,
      (isSl2Triple_map_iff φ hinj hlie h e f).mpr hs, ?_⟩
    rw [htr, ht', smul_eq_mul]
    push_cast
    ring

section BlockDiagonal

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- For the block diagonal matrices with `m` equal blocks in a set `L`, the numbers `tr (h * h)`
of the `sl₂`-triples in the complex span are those of `L` multiplied by the number of blocks. -/
theorem sl2Traces_span_blockDiagonal_const [Nonempty m] (L : Set (Matrix n n ℂ)) :
    sl2Traces (Submodule.span ℂ ((fun X : Matrix n n ℂ => blockDiagonal fun _ : m => X) '' L) :
        Set (Matrix (n × m) (n × m) ℂ)) =
      (Fintype.card m : ℝ) • sl2Traces (Submodule.span ℂ L : Set (Matrix n n ℂ)) := by
  let φ : Matrix n n ℂ →ₗ[ℂ] Matrix (n × m) (n × m) ℂ :=
    { toFun := fun X => blockDiagonal fun _ : m => X
      map_add' := fun X Y => by
        rw [← blockDiagonal_add]
        rfl
      map_smul' := fun c X => by
        rw [RingHom.id_apply, ← blockDiagonal_smul]
        rfl }
  have hinj : Function.Injective φ := by
    intro X X' h
    obtain ⟨k₀⟩ := ‹Nonempty m›
    have h' : (blockDiagonal fun _ : m => X) = blockDiagonal fun _ : m => X' := h
    exact congrFun (blockDiagonal_injective h') k₀
  have hlie : ∀ X Y, φ ⁅X, Y⁆ = ⁅φ X, φ Y⁆ := by
    intro X Y
    show (blockDiagonal fun _ : m => ⁅X, Y⁆) =
      ⁅blockDiagonal fun _ : m => X, blockDiagonal fun _ : m => Y⁆
    rw [Ring.lie_def, Ring.lie_def, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_sub]
    rfl
  have htr : ∀ X, (φ X * φ X).trace = ((Fintype.card m : ℝ) : ℂ) * (X * X).trace := by
    intro X
    show ((blockDiagonal fun _ : m => X) * (blockDiagonal fun _ : m => X)).trace = _
    rw [← blockDiagonal_mul, trace_blockDiagonal]
    simp
  exact sl2Traces_map φ hinj hlie _ htr L

end BlockDiagonal

/-- The numbers `tr (h * h)` of the `sl₂`-triples in the complex span do not change when a set
of matrices is conjugated by an invertible matrix. -/
theorem sl2Traces_span_conj (g : (Matrix n n ℂ)ˣ) (L L' : Set (Matrix n n ℂ))
    (hL : ∀ X, X ∈ L' ↔ (↑g⁻¹ : Matrix n n ℂ) * X * g ∈ L) :
    sl2Traces (Submodule.span ℂ L' : Set (Matrix n n ℂ)) =
      sl2Traces (Submodule.span ℂ L : Set (Matrix n n ℂ)) := by
  let φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun X => (g : Matrix n n ℂ) * X * (↑g⁻¹ : Matrix n n ℂ)
      map_add' := fun X Y => by rw [mul_add, add_mul]
      map_smul' := fun c X => by simp }
  have hinj : Function.Injective φ := by
    intro X X' h
    have h' : (g : Matrix n n ℂ) * X * (↑g⁻¹ : Matrix n n ℂ) =
        (g : Matrix n n ℂ) * X' * (↑g⁻¹ : Matrix n n ℂ) := h
    have h2 := congrArg (fun Z => (↑g⁻¹ : Matrix n n ℂ) * Z * (g : Matrix n n ℂ)) h'
    simpa [mul_assoc] using h2
  have hlie : ∀ X Y, φ ⁅X, Y⁆ = ⁅φ X, φ Y⁆ := by
    intro X Y
    show (g : Matrix n n ℂ) * ⁅X, Y⁆ * (↑g⁻¹ : Matrix n n ℂ) =
      ⁅(g : Matrix n n ℂ) * X * (↑g⁻¹ : Matrix n n ℂ),
        (g : Matrix n n ℂ) * Y * (↑g⁻¹ : Matrix n n ℂ)⁆
    simp only [Ring.lie_def, mul_sub, sub_mul]
    simp [mul_assoc]
  have htr : ∀ X, (φ X * φ X).trace = ((1 : ℝ) : ℂ) * (X * X).trace := by
    intro X
    show ((g : Matrix n n ℂ) * X * (↑g⁻¹ : Matrix n n ℂ) *
      ((g : Matrix n n ℂ) * X * (↑g⁻¹ : Matrix n n ℂ))).trace = _
    have h : (g : Matrix n n ℂ) * X * (↑g⁻¹ : Matrix n n ℂ) *
        ((g : Matrix n n ℂ) * X * (↑g⁻¹ : Matrix n n ℂ)) =
        (g : Matrix n n ℂ) * (X * X * (↑g⁻¹ : Matrix n n ℂ)) := by
      simp [mul_assoc]
    rw [h, Matrix.trace_mul_comm, mul_assoc, Units.inv_mul, mul_one]
    simp
  have himg : L' = φ '' L := by
    ext X
    rw [hL]
    constructor
    · intro hX
      refine ⟨_, hX, ?_⟩
      show (g : Matrix n n ℂ) * ((↑g⁻¹ : Matrix n n ℂ) * X * g) * (↑g⁻¹ : Matrix n n ℂ) = X
      simp [mul_assoc]
    · rintro ⟨Y, hY, rfl⟩
      show (↑g⁻¹ : Matrix n n ℂ) * ((g : Matrix n n ℂ) * Y * (↑g⁻¹ : Matrix n n ℂ)) * g ∈ L
      simpa [mul_assoc] using hY
  rw [himg, sl2Traces_map φ hinj hlie 1 htr L, one_smul]

/-! ### Examples -/

/-- The Lie algebra of `SU(2)` itself, before complexification, contains no `sl₂`-triple: the
commutator with an element of it has no real eigenvalue other than zero. -/
theorem sl2Traces_lieAlgebra_specialUnitaryGroup_two :
    sl2Traces (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)) = ∅ := by
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨h, hh, e, he, f, hf, hs, -⟩
  rw [lieAlgebra_specialUnitaryGroup_two] at hh he hf
  obtain ⟨a, b, c, rfl⟩ := SU2Rep.mem_su2_iff_exists.mp hh
  have key : ∀ X ∈ SU2Rep.su2, ⁅SU2Rep.su2Mat a b c, X⁆ = (2 : ℝ) • X ∨
      ⁅SU2Rep.su2Mat a b c, X⁆ = (-2 : ℝ) • X → X = 0 := by
    intro X hX hlie
    obtain ⟨x, y, z, rfl⟩ := SU2Rep.mem_su2_iff_exists.mp hX
    rw [Ring.lie_def, su2Mat_commutator, SU2Rep.smul_su2Mat, SU2Rep.smul_su2Mat] at hlie
    rw [SU2Rep.su2Mat_eq_zero_iff]
    rcases hlie with h1 | h1
    · obtain ⟨h1, h2, h3⟩ := SU2Rep.su2Mat_injective h1
      have : x * x + y * y + z * z = 0 := by
        linear_combination (-x / 2) * h1 + (-y / 2) * h2 + (-z / 2) * h3
      exact ⟨by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z],
        by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z],
        by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]⟩
    · obtain ⟨h1, h2, h3⟩ := SU2Rep.su2Mat_injective h1
      have : x * x + y * y + z * z = 0 := by
        linear_combination (x / 2) * h1 + (y / 2) * h2 + (z / 2) * h3
      exact ⟨by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z],
        by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z],
        by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]⟩
  have he0 : e = 0 := by
    refine key e he (Or.inl ?_)
    rw [hs.lie_h_e_nsmul, ofNat_smul_eq_nsmul ℝ]
  have hf0 : f = 0 := by
    refine key f hf (Or.inr ?_)
    rw [hs.lie_h_f_nsmul, neg_smul, ofNat_smul_eq_nsmul ℝ]
  apply hs.h_ne_zero
  rw [← hs.lie_e_f, he0, hf0, Ring.lie_def]
  simp

/-- The principal `sl₂`-triple of the `3 × 3` matrices of trace zero: `h = diag (2, 0, -2)` has
`tr (h * h) = 8`. -/
theorem eight_mem_sl2Traces_span_lieAlgebra_specialUnitaryGroup_three :
    (8 : ℝ) ∈ sl2Traces (Submodule.span ℂ (lieAlgebra (specialUnitaryGroup (Fin 3) ℂ)) :
      Set (Matrix (Fin 3) (Fin 3) ℂ)) := by
  refine ⟨!![2, 0, 0; 0, 0, 0; 0, 0, -2], ?_, !![0, 1, 0; 0, 0, 1; 0, 0, 0], ?_,
    !![0, 0, 0; 2, 0, 0; 0, 2, 0], ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [SetLike.mem_coe, mem_span_lieAlgebra_specialUnitaryGroup_iff]
    simp [Matrix.trace, Fin.sum_univ_three]
  · rw [SetLike.mem_coe, mem_span_lieAlgebra_specialUnitaryGroup_iff]
    simp [Matrix.trace, Fin.sum_univ_three]
  · rw [SetLike.mem_coe, mem_span_lieAlgebra_specialUnitaryGroup_iff]
    simp [Matrix.trace, Fin.sum_univ_three]
  · intro h
    have := congrFun (congrFun h 0) 0
    simp at this
  · rw [Ring.lie_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [Ring.lie_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [Ring.lie_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp [Matrix.trace, Fin.sum_univ_three]
    norm_num

end Gauge
