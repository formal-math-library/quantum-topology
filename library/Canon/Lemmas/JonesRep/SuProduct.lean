import Canon.Lemmas.JonesRep.SuGenerate
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Products of the Lie algebras `su(N)`: from each factor to all factors together

Let `𝔤` be a real subspace, closed under commutators, of a product of matrix algebras, with
skew-Hermitian components: the Lie algebra of a closed group of unitary matrices acting on
several spaces at once. Suppose that `𝔤` projects onto the traceless skew-Hermitian matrices of
each factor.

* `exists_traceless_of_proj`: each traceless skew-Hermitian matrix of a factor is then the
  component of an element of `𝔤` all of whose components are traceless, because `su(N)` is
  spanned by commutators.
* `separated_of_card_ne`: two factors of different sizes are separated: the elements vanishing
  in one of them do not all vanish in the other, unless all elements do. Otherwise the two
  projections would have the same kernel and `su(N)`, `su(N')` the same dimension
  (`finrank_of_forall_mem_iff`: the dimension is `N ^ 2 - 1`).
* `single_mem_of_card_ne`: if the factors have pairwise different sizes, those of size at most
  one aside, then `𝔤` contains every traceless skew-Hermitian matrix placed in one factor.
-/

namespace JonesRep

open Matrix Module

section Dimension

variable {N : Type*} [Fintype N]

/-- The real dimension of the space of Hermitian matrices. -/
theorem finrank_selfAdjoint_matrix :
    finrank ℝ (selfAdjoint (Matrix N N ℂ)) = Fintype.card N ^ 2 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (imaginaryPart : Matrix N N ℂ →ₗ[ℝ] selfAdjoint (Matrix N N ℂ))
  rw [LinearMap.range_eq_top.2 imaginaryPart_surjective, finrank_top, ker_imaginaryPart,
    finrank_real_of_complex, finrank_matrix, finrank_self] at h1
  have h2 : finrank ℝ (selfAdjoint.submodule ℝ (Matrix N N ℂ)) =
      finrank ℝ (selfAdjoint (Matrix N N ℂ)) := rfl
  rw [h2] at h1
  rw [pow_two]
  omega

variable [DecidableEq N]

/-- The real dimension of the space of traceless skew-Hermitian matrices of size `n` is
`n ^ 2 - 1`. -/
theorem finrank_of_forall_mem_iff {K : Submodule ℝ (Matrix N N ℂ)}
    (hK : ∀ Z, Z ∈ K ↔ Zᴴ = -Z ∧ Z.trace = 0) : finrank ℝ K = Fintype.card N ^ 2 - 1 := by
  rcases isEmpty_or_nonempty N with hN | hN
  · rw [Fintype.card_eq_zero, finrank_zero_of_subsingleton]
    rfl
  have : Module.Finite ℝ (selfAdjoint (Matrix N N ℂ)) :=
    inferInstanceAs (Module.Finite ℝ (selfAdjoint.submodule ℝ (Matrix N N ℂ)))
  -- `K` is the kernel of the Hermitian part together with the imaginary part of the trace
  let Ψ : Matrix N N ℂ →ₗ[ℝ] selfAdjoint (Matrix N N ℂ) × ℝ :=
    realPart.prod (Complex.imLm ∘ₗ traceLinearMap N ℝ ℂ)
  have hΨ : ∀ Z, Ψ Z = (realPart Z, Z.trace.im) := fun Z => rfl
  have hker : K = LinearMap.ker Ψ := by
    ext Z
    rw [hK, LinearMap.mem_ker, hΨ, Prod.mk_eq_zero, Subtype.ext_iff, realPart_apply_coe,
      ZeroMemClass.coe_zero, star_eq_conjTranspose]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      simp
    · rintro ⟨h1, h2⟩
      have h3 : Zᴴ = -Z := by
        have h4 : Z + Zᴴ = 0 := by
          have := congrArg (fun W => (2 : ℝ) • W) h1
          simpa [smul_smul] using this
        exact eq_neg_of_add_eq_zero_right h4
      refine ⟨h3, ?_⟩
      have h5 : star Z.trace = -Z.trace := by rw [← trace_conjTranspose, h3, trace_neg]
      have h6 : Z.trace.re = 0 := by
        have := congrArg Complex.re h5
        simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
        linarith
      exact Complex.ext h6 h2
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨H, t⟩
    refine ⟨(H : Matrix N N ℂ) + ((t / Fintype.card N : ℝ) * Complex.I : ℂ) • 1, ?_⟩
    have hH : star (H : Matrix N N ℂ) = H := selfAdjoint.mem_iff.1 H.2
    have h1 : ((H : Matrix N N ℂ)).trace.im = 0 := by
      have h2 : star (H : Matrix N N ℂ).trace = (H : Matrix N N ℂ).trace := by
        rw [← trace_conjTranspose, ← star_eq_conjTranspose, hH]
      have := congrArg Complex.im h2
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    have hc : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [hΨ]
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [realPart_apply_coe, star_add, star_smul, star_one, hH, Complex.star_def, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      module
    · simp only [trace_add, trace_smul, trace_one, Complex.add_im, h1, zero_add, smul_eq_mul]
      simp [hc]
  have h1 := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, ← hker, finrank_prod,
    finrank_selfAdjoint_matrix, finrank_self, finrank_real_of_complex, finrank_matrix,
    finrank_self] at h1
  rw [pow_two] at h1 ⊢
  omega

end Dimension

section Product

variable {ι : Type*} {N : ι → Type*} [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]

/-- A traceless matrix of size at most one is zero. -/
theorem eq_zero_of_trace_eq_zero_of_card_le_one {N : Type*} [Fintype N]
    (h : Fintype.card N ≤ 1) {Z : Matrix N N ℂ} (hZ : Z.trace = 0) : Z = 0 := by
  have : Subsingleton N := Fintype.card_le_one_iff_subsingleton.1 h
  ext a b
  rw [Subsingleton.elim b a, Matrix.zero_apply, ← hZ, Matrix.trace, Fintype.sum_subsingleton _ a,
    diag_apply]

/-- **`su(N)` is spanned by commutators.** If a real subspace `𝔤` of a product of matrix
algebras is closed under commutators and projects onto the traceless skew-Hermitian matrices of
the factor `i`, then each of these is the component at `i` of an element of `𝔤` all of whose
components are traceless. -/
theorem exists_traceless_of_proj {𝔤 : Submodule ℝ (∀ i, Matrix (N i) (N i) ℂ)}
    (hLie : ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, X * Y - Y * X ∈ 𝔤) (i : ι)
    (hproj : ∀ Z : Matrix (N i) (N i) ℂ, Zᴴ = -Z → Z.trace = 0 → ∃ X ∈ 𝔤, X i = Z)
    {Z : Matrix (N i) (N i) ℂ} (hZ : Zᴴ = -Z) (hZt : Z.trace = 0) :
    ∃ X ∈ 𝔤, X i = Z ∧ ∀ j, (X j).trace = 0 := by
  -- the components at `i` of the elements with traceless components
  let J : Submodule ℝ (Matrix (N i) (N i) ℂ) :=
    { carrier := {W | ∃ X ∈ 𝔤, X i = W ∧ ∀ j, (X j).trace = 0}
      add_mem' := by
        rintro _ _ ⟨X, hX, rfl, hX0⟩ ⟨Y, hY, rfl, hY0⟩
        exact ⟨X + Y, 𝔤.add_mem hX hY, rfl, fun j => by
          rw [Pi.add_apply, trace_add, hX0 j, hY0 j, add_zero]⟩
      zero_mem' := ⟨0, 𝔤.zero_mem, rfl, fun j => by rw [Pi.zero_apply, trace_zero]⟩
      smul_mem' := by
        rintro c _ ⟨X, hX, rfl, hX0⟩
        exact ⟨c • X, 𝔤.smul_mem c hX, rfl, fun j => by
          rw [Pi.smul_apply, trace_smul, hX0 j, smul_zero]⟩ }
  have hJ : ∀ Z' : Matrix (N i) (N i) ℂ, Z'ᴴ = -Z' → Z'.trace = 0 → ∀ W ∈ J,
      Z' * W - W * Z' ∈ J := by
    rintro Z' hZ' hZ't _ ⟨X, hX, rfl, -⟩
    obtain ⟨Y, hY, rfl⟩ := hproj Z' hZ' hZ't
    exact ⟨Y * X - X * Y, hLie Y hY X hX, rfl, fun j => trace_bracket _ _⟩
  by_cases hc : Fintype.card (N i) ≤ 1
  · refine ⟨0, 𝔤.zero_mem, ?_, fun j => by rw [Pi.zero_apply, trace_zero]⟩
    rw [eq_zero_of_trace_eq_zero_of_card_le_one hc hZt, Pi.zero_apply]
  · obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.1 (not_le.1 hc)
    -- a nonzero commutator
    obtain ⟨XA, hXA, hXAi⟩ := hproj _ (suA_conjTranspose a b) (suA_trace hab)
    obtain ⟨XS, hXS, hXSi⟩ := hproj _ (suS_conjTranspose a b) (suS_trace hab)
    have hW : (2 : ℝ) • suD a b ∈ J :=
      ⟨XA * XS - XS * XA, hLie XA hXA XS hXS, by
        rw [Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, hXAi, hXSi, suA_bracket_suS_self hab],
        fun j => trace_bracket _ _⟩
    have hne : (2 : ℝ) • suD a b ≠ 0 := by
      intro h0
      have h1 := congrFun (congrFun h0 a) a
      simp [suD, hab.symm] at h1
    exact mem_of_ideal hJ hW (by rw [conjTranspose_smul, suD_conjTranspose, smul_neg, star_trivial])
      (by rw [trace_smul, suD_trace, smul_zero]) hne hZ hZt

/-- **Factors of different sizes are separated.** Let `𝔥` be a real subspace of a product of
matrix algebras, all of whose components are traceless and skew-Hermitian, and which projects
onto the traceless skew-Hermitian matrices of every factor. If the factors `i` and `j` have
different sizes, then some element of `𝔥` vanishes in one of them and not in the other, unless
all elements vanish in one of them: otherwise the two projections would have the same kernel,
and their images the same dimension. -/
theorem separated_of_card_ne {𝔥 : Submodule ℝ (∀ i, Matrix (N i) (N i) ℂ)}
    (hsu : ∀ X ∈ 𝔥, ∀ i, (X i)ᴴ = -X i ∧ (X i).trace = 0)
    (hproj : ∀ i (Z : Matrix (N i) (N i) ℂ), Zᴴ = -Z → Z.trace = 0 → ∃ X ∈ 𝔥, X i = Z)
    {i j : ι} (hij : Fintype.card (N i) ≠ Fintype.card (N j)) :
    (∃ X ∈ 𝔥, X i ≠ 0 ∧ X j = 0) ∨ (∃ X ∈ 𝔥, X i = 0 ∧ X j ≠ 0) ∨
      (∀ X ∈ 𝔥, X i = 0) ∨ ∀ X ∈ 𝔥, X j = 0 := by
  by_contra hcon
  simp only [not_or, not_exists, not_and, not_forall, not_not] at hcon
  obtain ⟨h1, h2, ⟨X₁, hX₁, hX₁i⟩, -⟩ := hcon
  -- the two projections
  let p : ∀ k, 𝔥 →ₗ[ℝ] Matrix (N k) (N k) ℂ := fun k => (LinearMap.proj k).comp 𝔥.subtype
  have hp : ∀ k (X : 𝔥), p k X = (X : ∀ i, Matrix (N i) (N i) ℂ) k := fun k X => rfl
  have hrange : ∀ k Z, Z ∈ LinearMap.range (p k) ↔ Zᴴ = -Z ∧ Z.trace = 0 := by
    intro k Z
    constructor
    · rintro ⟨X, rfl⟩
      exact hsu X X.2 k
    · rintro ⟨hZ, hZt⟩
      obtain ⟨X, hX, rfl⟩ := hproj k Z hZ hZt
      exact ⟨⟨X, hX⟩, rfl⟩
  have hker : LinearMap.ker (p i) = LinearMap.ker (p j) := by
    ext X
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hp, hp]
    constructor
    · intro h
      exact h2 X X.2 h
    · intro h
      by_contra h0
      exact h1 X X.2 h0 h
  have hfin : finrank ℝ (LinearMap.range (p i)) = finrank ℝ (LinearMap.range (p j)) := by
    rw [← (p i).quotKerEquivRange.finrank_eq, ← (p j).quotKerEquivRange.finrank_eq, hker]
  rw [finrank_of_forall_mem_iff (hrange i), finrank_of_forall_mem_iff (hrange j)] at hfin
  -- the factor `i` has size at least two
  have hi : 2 ≤ Fintype.card (N i) := by
    by_contra hc
    exact hX₁i (eq_zero_of_trace_eq_zero_of_card_le_one (by omega) (hsu X₁ hX₁ i).2)
  have h4 : 2 * 2 ≤ Fintype.card (N i) * Fintype.card (N i) := Nat.mul_le_mul hi hi
  rw [pow_two, pow_two] at hfin
  have h5 : Fintype.card (N i) * Fintype.card (N i) = Fintype.card (N j) * Fintype.card (N j) := by
    omega
  exact hij (Nat.mul_self_inj.1 h5)

/-- **From each factor to all factors together.** Let `𝔤` be a real subspace, closed under
commutators, of a finite product of matrix algebras, with skew-Hermitian components, which
projects onto the traceless skew-Hermitian matrices of every factor. If any two factors have
different sizes, or one of them has size at most one, then `𝔤` contains every traceless
skew-Hermitian matrix placed in one factor. -/
theorem single_mem_of_card_ne [Fintype ι] [DecidableEq ι]
    {𝔤 : Submodule ℝ (∀ i, Matrix (N i) (N i) ℂ)}
    (hLie : ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, X * Y - Y * X ∈ 𝔤) (hskew : ∀ X ∈ 𝔤, ∀ i, (X i)ᴴ = -X i)
    (hproj : ∀ i (Z : Matrix (N i) (N i) ℂ), Zᴴ = -Z → Z.trace = 0 → ∃ X ∈ 𝔤, X i = Z)
    (hcard : ∀ i j, i ≠ j → Fintype.card (N i) ≠ Fintype.card (N j) ∨
      Fintype.card (N i) ≤ 1 ∨ Fintype.card (N j) ≤ 1)
    (i : ι) (Z : Matrix (N i) (N i) ℂ) (hZ : Zᴴ = -Z) (hZt : Z.trace = 0) :
    Pi.single i Z ∈ 𝔤 := by
  -- the elements with traceless components
  let 𝔥 : Submodule ℝ (∀ i, Matrix (N i) (N i) ℂ) :=
    { carrier := {X | X ∈ 𝔤 ∧ ∀ j, (X j).trace = 0}
      add_mem' := fun hX hY => ⟨𝔤.add_mem hX.1 hY.1, fun j => by
        rw [Pi.add_apply, trace_add, hX.2 j, hY.2 j, add_zero]⟩
      zero_mem' := ⟨𝔤.zero_mem, fun j => by rw [Pi.zero_apply, trace_zero]⟩
      smul_mem' := fun c X hX => ⟨𝔤.smul_mem c hX.1, fun j => by
        rw [Pi.smul_apply, trace_smul, hX.2 j, smul_zero]⟩ }
  have hLie' : ∀ X ∈ 𝔥, ∀ Y ∈ 𝔥, X * Y - Y * X ∈ 𝔥 := fun X hX Y hY =>
    ⟨hLie X hX.1 Y hY.1, fun j => trace_bracket _ _⟩
  have hsu : ∀ X ∈ 𝔥, ∀ i, (X i)ᴴ = -X i ∧ (X i).trace = 0 := fun X hX i =>
    ⟨hskew X hX.1 i, hX.2 i⟩
  have hproj' : ∀ i (Z : Matrix (N i) (N i) ℂ), Zᴴ = -Z → Z.trace = 0 → ∃ X ∈ 𝔥, X i = Z := by
    intro i Z hZ hZt
    obtain ⟨X, hX, hXi, hX0⟩ := exists_traceless_of_proj hLie i (hproj i) hZ hZt
    exact ⟨X, ⟨hX, hX0⟩, hXi⟩
  refine (single_mem_of_separated hLie' hsu hproj' Finset.univ
    (fun i hi => absurd (Finset.mem_univ i) hi) (fun i _ j _ hij => ?_) i Z hZ hZt).1
  rcases hcard i j hij with h | h | h
  · exact separated_of_card_ne hsu hproj' h
  · exact Or.inr (Or.inr (Or.inl fun X hX =>
      eq_zero_of_trace_eq_zero_of_card_le_one h (hsu X hX i).2))
  · exact Or.inr (Or.inr (Or.inr fun X hX =>
      eq_zero_of_trace_eq_zero_of_card_le_one h (hsu X hX j).2))

end Product

end JonesRep
