import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-!
# Finitely generated projective graded modules over a connected graded ring are free

Let `P` be a ring graded by the natural numbers whose elements of degree `0` are zero or units,
as a polynomial ring over a field. Let `X` be a module over `P` that is the internal direct sum of
subgroups `deg n`, `n` an integer, such that an element of degree `e` of `P` sends `deg n` into
`deg (n + e * w)` for a fixed integer `w > 0`. If `X` is finitely generated and projective, it
has a finite basis of homogeneous elements (`GradedModule.exists_homogeneous_basis_of_projective`):
a family of homogeneous generators of the least size is a basis, by the graded lemma of Nakayama.
Two finite bases of homogeneous elements have the same number of elements of each degree
(`GradedModule.card_eq_of_homogeneous_bases`), when `P` has a homomorphism to a field that
vanishes in positive degrees: the matrices of the change of basis are inverse to each other and
respect the degrees.
-/

open DirectSum

namespace GradedModule

variable {P : Type*} [Ring P] {σ : Type*} [SetLike σ P] [AddSubgroupClass σ P] (𝒜 : ℕ → σ)
  [GradedRing 𝒜] {X : Type*} [AddCommGroup X] [Module P X] (deg : ℤ → AddSubgroup X)

variable {J : Type*} (δ : J → ℤ) (w : ℤ)

/-- The part of degree `N` of a family of coefficients `z j`, where `z j` is the coefficient of a
vector of degree `δ j` and an element of degree `e` of `P` raises the degree by `e * w`: the
component of `z j` of the degree `e` with `δ j + e * w = N`, and zero if there is none. -/
noncomputable def coeffComponent (N : ℤ) (z : J → P) : J → P := fun j =>
  open Classical in
  if h : ∃ e : ℕ, δ j + e * w = N then (decompose 𝒜 (z j) h.choose : P) else 0

variable {δ w}

theorem coeffComponent_of_eq (hw : 0 < w) {N : ℤ} (z : J → P) {j : J} {e : ℕ}
    (he : δ j + e * w = N) : coeffComponent 𝒜 δ w N z j = decompose 𝒜 (z j) e := by
  have h : ∃ e : ℕ, δ j + e * w = N := ⟨e, he⟩
  have h1 : h.choose = e := by
    have h2 := h.choose_spec
    have h3 : ((h.choose : ℤ) - e) * w = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact_mod_cast sub_eq_zero.1 h4
    · exact absurd h4 hw.ne'
  unfold coeffComponent
  rw [dif_pos h, h1]

theorem coeffComponent_of_not {N : ℤ} (z : J → P) {j : J} (h : ¬ ∃ e : ℕ, δ j + e * w = N) :
    coeffComponent 𝒜 δ w N z j = 0 :=
  dif_neg h

theorem coeffComponent_mem (hw : 0 < w) (N : ℤ) (z : J → P) (j : J) :
    coeffComponent 𝒜 δ w N z j = 0 ∨
      ∃ e : ℕ, δ j + e * w = N ∧ coeffComponent 𝒜 δ w N z j ∈ 𝒜 e := by
  by_cases h : ∃ e : ℕ, δ j + e * w = N
  · obtain ⟨e, he⟩ := h
    exact Or.inr ⟨e, he, (coeffComponent_of_eq 𝒜 hw z he).symm ▸ (decompose 𝒜 (z j) e).2⟩
  · exact Or.inl (coeffComponent_of_not 𝒜 z h)

/-- The component of degree `N` of a combination of homogeneous vectors is the combination with
the parts of degree `N` of the coefficients. -/
theorem decompose_sum_smul [DecidableEq ℤ] [Decomposition deg] [Fintype J] (hw : 0 < w)
    (hsmul : ∀ (e : ℕ) (n : ℤ) (p : P) (x : X), p ∈ 𝒜 e → x ∈ deg n → p • x ∈ deg (n + e * w))
    {b : J → X} (hb : ∀ j, b j ∈ deg (δ j)) (N : ℤ) (z : J → P) :
    ((decompose deg (∑ j, z j • b j) N : deg N) : X) =
      ∑ j, coeffComponent 𝒜 δ w N z j • b j := by
  classical
  rw [decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← sum_support_decompose 𝒜 (z j), Finset.sum_smul]
  rw [decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  by_cases h : ∃ e : ℕ, δ j + e * w = N
  · obtain ⟨e, he⟩ := h
    rw [coeffComponent_of_eq 𝒜 hw z he, Finset.sum_eq_single e]
    · exact decompose_of_mem_same deg (he ▸ hsmul e (δ j) _ _ (decompose 𝒜 (z j) e).2 (hb j))
    · intro e' _ hne
      refine decompose_of_mem_ne deg (hsmul e' (δ j) _ _ (decompose 𝒜 (z j) e').2 (hb j)) ?_
      intro h1
      have h3 : ((e' : ℤ) - e) * w = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact hne (by exact_mod_cast sub_eq_zero.1 h4)
      · exact absurd h4 hw.ne'
    · intro he'
      rw [DFinsupp.notMem_support_iff.1 he']
      simp
  · rw [coeffComponent_of_not 𝒜 z h, zero_smul]
    refine Finset.sum_eq_zero fun e' _ => ?_
    exact decompose_of_mem_ne deg (hsmul e' (δ j) _ _ (decompose 𝒜 (z j) e').2 (hb j))
      fun h1 => h ⟨e', h1⟩

/-- The coefficients of a homogeneous vector in a basis of homogeneous vectors are homogeneous:
the coefficient of a basis vector of degree `δ j` has the degree `e` with `δ j + e * w = N`, or
it vanishes. -/
theorem coeff_mem_of_sum_smul_mem (hint : IsInternal deg) (hw : 0 < w)
    (hsmul : ∀ (e : ℕ) (n : ℤ) (p : P) (x : X), p ∈ 𝒜 e → x ∈ deg n → p • x ∈ deg (n + e * w))
    [Fintype J] {b : J → X} (hb : ∀ j, b j ∈ deg (δ j))
    (hinj : Function.Injective (fun z : J → P => ∑ j, z j • b j)) {z : J → P} {N : ℤ}
    (hz : ∑ j, z j • b j ∈ deg N) (j : J) :
    z j = 0 ∨ ∃ e : ℕ, δ j + e * w = N ∧ z j ∈ 𝒜 e := by
  classical
  let _ : Decomposition deg := hint.chooseDecomposition
  have h1 := decompose_sum_smul 𝒜 deg hw hsmul hb N z
  rw [decompose_of_mem_same deg hz] at h1
  have h2 : z = coeffComponent 𝒜 δ w N z := hinj h1
  have h3 := coeffComponent_mem 𝒜 (δ := δ) hw N z j
  rwa [← h2] at h3

/-- Two bases of homogeneous vectors of a graded module over a graded ring `P`, with a ring
homomorphism `ε` from `P` to a field that vanishes in positive degrees: there are at most as
many vectors of degree `N` in the first basis as in the second one. -/
theorem card_le_of_homogeneous_bases {K : Type*} [Field K] (ε : P →+* K)
    (hε : ∀ e : ℕ, 0 < e → ∀ p ∈ 𝒜 e, ε p = 0) (hint : IsInternal deg) (hw : 0 < w)
    (hsmul : ∀ (e : ℕ) (n : ℤ) (p : P) (x : X), p ∈ 𝒜 e → x ∈ deg n → p • x ∈ deg (n + e * w))
    {L : Type*} [Fintype J] [Fintype L] {b : J → X} (hb : ∀ j, b j ∈ deg (δ j))
    (hbij : Function.Bijective (fun z : J → P => ∑ j, z j • b j)) {b' : L → X} {δ' : L → ℤ}
    (hb' : ∀ l, b' l ∈ deg (δ' l))
    (hbij' : Function.Bijective (fun z : L → P => ∑ l, z l • b' l)) (N : ℤ) :
    Fintype.card {j // δ j = N} ≤ Fintype.card {l // δ' l = N} := by
  classical
  choose M hM using fun l => hbij.2 (b' l)
  choose M' hM' using fun j => hbij'.2 (b j)
  have hMM : ∀ j j', ∑ l, M' j l * M l j' = if j = j' then 1 else 0 := by
    intro j j'
    have h1 : (fun j' => ∑ l, M' j l * M l j') = fun j' => if j = j' then (1 : P) else 0 := by
      refine hbij.1 ?_
      change ∑ j', (∑ l, M' j l * M l j') • b j' = ∑ j', (if j = j' then (1 : P) else 0) • b j'
      have h2 : ∑ j', (if j = j' then (1 : P) else 0) • b j' = b j := by
        simp
      rw [h2]
      conv_rhs => rw [← hM' j]
      change _ = ∑ l, M' j l • b' l
      simp_rw [← hM, Finset.sum_smul, Finset.smul_sum, mul_smul]
      exact Finset.sum_comm
    exact congrFun h1 j'
  have hzero : ∀ (j : J) (l : L), δ j = N → δ' l ≠ N → ε (M' j l) = 0 := by
    intro j l hj hl
    have hz : ∑ l, M' j l • b' l ∈ deg (δ j) := by
      have h1 : ∑ l, M' j l • b' l = b j := hM' j
      rw [h1]
      exact hb j
    rcases coeff_mem_of_sum_smul_mem 𝒜 deg hint hw hsmul hb' hbij'.1 hz l with h | ⟨e, he, hmem⟩
    · rw [h, map_zero]
    · refine hε e (Nat.pos_of_ne_zero fun h0 => hl ?_) _ hmem
      rw [h0] at he
      simpa [hj] using he
  let U : Matrix {j // δ j = N} {l // δ' l = N} K := fun j l => ε (M' j.1 l.1)
  let V : Matrix {l // δ' l = N} {j // δ j = N} K := fun l j => ε (M l.1 j.1)
  have hUV : U * V = 1 := by
    ext j j'
    have h1 : (U * V) j j' = ∑ l : {l // δ' l = N}, ε (M' j.1 l.1) * ε (M l.1 j'.1) := rfl
    have h2 : ∑ l : {l // δ' l = N}, ε (M' j.1 l.1) * ε (M l.1 j'.1) =
        ∑ l, ε (M' j.1 l) * ε (M l j'.1) := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun l => δ' l = N) (by simp)
        (fun l => ε (M' j.1 l) * ε (M l j'.1))]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl => ?_
      rw [hzero j.1 l j.2 (by simpa using hl), zero_mul]
    rw [h1, h2]
    simp_rw [← map_mul]
    rw [← map_sum, hMM, Matrix.one_apply]
    by_cases hjj : j = j'
    · rw [if_pos hjj, if_pos (congrArg Subtype.val hjj), map_one]
    · rw [if_neg hjj, if_neg fun h => hjj (Subtype.ext h), map_zero]
  calc Fintype.card {j // δ j = N} = (1 : Matrix {j // δ j = N} {j // δ j = N} K).rank :=
        Matrix.rank_one.symm
    _ = (U * V).rank := by rw [hUV]
    _ ≤ V.rank := Matrix.rank_mul_le_right U V
    _ ≤ Fintype.card {l // δ' l = N} := Matrix.rank_le_card_height V

/-- Two bases of homogeneous vectors of a graded module over a graded ring `P`, with a ring
homomorphism `ε` from `P` to a field that vanishes in positive degrees, have the same number
of vectors of each degree. -/
theorem card_eq_of_homogeneous_bases {K : Type*} [Field K] (ε : P →+* K)
    (hε : ∀ e : ℕ, 0 < e → ∀ p ∈ 𝒜 e, ε p = 0) (hint : IsInternal deg) (hw : 0 < w)
    (hsmul : ∀ (e : ℕ) (n : ℤ) (p : P) (x : X), p ∈ 𝒜 e → x ∈ deg n → p • x ∈ deg (n + e * w))
    {L : Type*} [Fintype J] [Fintype L] {b : J → X} (hb : ∀ j, b j ∈ deg (δ j))
    (hbij : Function.Bijective (fun z : J → P => ∑ j, z j • b j)) {b' : L → X} {δ' : L → ℤ}
    (hb' : ∀ l, b' l ∈ deg (δ' l))
    (hbij' : Function.Bijective (fun z : L → P => ∑ l, z l • b' l)) (N : ℤ) :
    Fintype.card {j // δ j = N} = Fintype.card {l // δ' l = N} :=
  le_antisymm (card_le_of_homogeneous_bases 𝒜 deg ε hε hint hw hsmul hb hbij hb' hbij' N)
    (card_le_of_homogeneous_bases 𝒜 deg ε hε hint hw hsmul hb' hbij' hb hbij N)

/-- A finitely generated projective module over a ring `P` graded by the natural numbers, whose
elements of degree `0` are zero or units, has a finite basis of homogeneous elements, when the
module is graded by the integers and the elements of degree `e` of `P` raise the degree by
`e * w` for an integer `w > 0`. -/
theorem exists_homogeneous_basis_of_projective (h0 : ∀ p ∈ 𝒜 0, p = 0 ∨ IsUnit p)
    (hint : IsInternal deg) {w : ℤ} (hw : 0 < w)
    (hsmul : ∀ (e : ℕ) (n : ℤ) (p : P) (x : X), p ∈ 𝒜 e → x ∈ deg n → p • x ∈ deg (n + e * w))
    [Module.Finite P X] [Module.Projective P X] :
    ∃ (n : ℕ) (b : Fin n → X) (δ : Fin n → ℤ), (∀ j, b j ∈ deg (δ j)) ∧
      Function.Bijective (fun z : Fin n → P => ∑ j, z j • b j) := by
  classical
  let _ : Decomposition deg := hint.chooseDecomposition
  -- homogeneous generators
  have hspan : Submodule.span P {x : X | ∃ n, x ∈ deg n} = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    rw [← sum_support_decompose deg x]
    exact Submodule.sum_mem _ fun n _ => Submodule.subset_span ⟨n, (decompose deg x n).2⟩
  obtain ⟨s, hs, hs'⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1
    (hspan ▸ (Module.Finite.fg_top : (⊤ : Submodule P X).FG))
  have hex : ∃ n, ∃ b : Fin n → X, (∀ j, ∃ d, b j ∈ deg d) ∧
      Submodule.span P (Set.range b) = ⊤ := by
    refine ⟨s.card, fun j => (s.equivFin.symm j : X), fun j => hs (s.equivFin.symm j).2, ?_⟩
    have hr : Set.range (fun j => (s.equivFin.symm j : X)) = ↑s := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        exact (s.equivFin.symm j).2
      · intro hx
        exact ⟨s.equivFin ⟨x, hx⟩, by simp⟩
    rw [hr, ← hs', hspan]
  obtain ⟨n, ⟨b, hb, hb'⟩, hmin⟩ : ∃ n, (∃ b : Fin n → X, (∀ j, ∃ d, b j ∈ deg d) ∧
      Submodule.span P (Set.range b) = ⊤) ∧ ∀ m < n, ¬ ∃ b : Fin m → X, (∀ j, ∃ d, b j ∈ deg d) ∧
      Submodule.span P (Set.range b) = ⊤ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  choose δ hδ using hb
  refine ⟨n, b, δ, hδ, ?_⟩
  -- the map from the free module
  let π : (Fin n → P) →ₗ[P] X := Fintype.linearCombination P b
  have hπ : ∀ z, π z = ∑ j, z j • b j := fun z => Fintype.linearCombination_apply P b z
  have hπs : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hb']
  obtain ⟨σ', hσ'⟩ := Module.projective_lifting_property π LinearMap.id hπs
  have hσπ : ∀ x, π (σ' x) = x := fun x => LinearMap.congr_fun hσ' x
  have hcomp : ∀ (N : ℤ) (z : Fin n → P) (j : Fin n) (e : ℕ), δ j + e * w = N →
      coeffComponent 𝒜 δ w N z j = decompose 𝒜 (z j) e :=
    fun N z j e he => coeffComponent_of_eq 𝒜 hw z he
  have hproj : ∀ (N : ℤ) (z : Fin n → P),
      ((decompose deg (π z) N : deg N) : X) = π (coeffComponent 𝒜 δ w N z) := fun N z => by
    rw [hπ, hπ]
    exact decompose_sum_smul 𝒜 deg hw hsmul hδ N z
  -- homogeneous vectors of coefficients in the kernel vanish
  have hstep : ∀ N : ℤ, (∀ N' < N, ∀ y : Fin n → P,
      (∀ j, y j = 0 ∨ ∃ e : ℕ, δ j + e * w = N' ∧ y j ∈ 𝒜 e) → π y = 0 → y = 0) →
      ∀ y : Fin n → P, (∀ j, y j = 0 ∨ ∃ e : ℕ, δ j + e * w = N ∧ y j ∈ 𝒜 e) → π y = 0 →
        y = 0 := by
    intro N IH y hy hπy
    by_cases hunit : ∃ j, y j ≠ 0 ∧ δ j = N
    · -- a generator is superfluous
      exfalso
      obtain ⟨j, hj, hjN⟩ := hunit
      have hj0 : y j ∈ 𝒜 0 := by
        rcases hy j with h | ⟨e, he, hmem⟩
        · exact absurd h hj
        · have h3 : (e : ℤ) * w = 0 := by linarith
          rcases mul_eq_zero.1 h3 with h4 | h4
          · have : e = 0 := by exact_mod_cast h4
            exact this ▸ hmem
          · exact absurd h4 hw.ne'
      obtain ⟨u, hu⟩ := (h0 _ hj0).resolve_left hj
      clear_value π
      cases n with
      | zero => exact j.elim0
      | succ m =>
        refine hmin m (Nat.lt_succ_self m) ⟨fun l => b (j.succAbove l),
          fun l => ⟨δ (j.succAbove l), hδ _⟩, ?_⟩
        have hsum : y j • b j + ∑ l, y (j.succAbove l) • b (j.succAbove l) = 0 := by
          rw [← Fin.sum_univ_succAbove (fun l => y l • b l) j, ← hπ, hπy]
        have hbj : b j ∈ Submodule.span P (Set.range fun l => b (j.succAbove l)) := by
          have h1 : b j = (↑u⁻¹ : P) • (y j • b j) := by
            rw [← mul_smul, ← hu, Units.inv_mul, one_smul]
          rw [h1, eq_neg_of_add_eq_zero_left hsum]
          refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun l _ => ?_))
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
        refine eq_top_iff.2 (hb'.ge.trans (Submodule.span_le.2 ?_))
        rintro _ ⟨l, rfl⟩
        by_cases hl : l = j
        · exact hl ▸ hbj
        · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl
          exact Submodule.subset_span ⟨l', rfl⟩
    · -- the coefficients have positive degrees
      have hpos : ∀ j, y j = 0 ∨ ∃ e : ℕ, 0 < e ∧ δ j + e * w = N ∧ y j ∈ 𝒜 e := by
        intro j
        rcases hy j with h | ⟨e, he, hmem⟩
        · exact Or.inl h
        · by_cases hj : y j = 0
          · exact Or.inl hj
          · refine Or.inr ⟨e, Nat.pos_of_ne_zero fun h0e => hunit ⟨j, hj, ?_⟩, he, hmem⟩
            rw [h0e] at he
            simpa using he
      let u : Fin n → Fin n → P := fun j => Pi.single j 1 - σ' (π (Pi.single j 1))
      have hu : ∀ j, π (u j) = 0 := fun j => by
        change π (Pi.single j 1 - σ' (π (Pi.single j 1))) = 0
        rw [map_sub, hσπ, sub_self]
      have hyu : y = ∑ j, y j • u j := by
        have h1 : ∑ j, y j • (Pi.single j 1 : Fin n → P) = y := by
          conv_rhs => rw [pi_eq_sum_univ y]
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          funext l
          simp [Pi.single_apply, eq_comm]
        have h2 : ∑ j, y j • σ' (π (Pi.single j 1)) = σ' (π y) := by
          conv_rhs => rw [← h1]
          simp only [map_sum, map_smul]
        calc y = ∑ j, y j • (Pi.single j 1 : Fin n → P) -
              ∑ j, y j • σ' (π (Pi.single j 1)) := by rw [h1, h2, hπy, map_zero, sub_zero]
          _ = ∑ j, y j • u j := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => (smul_sub _ _ _).symm
      funext l
      rcases hy l with h | ⟨el, hel, hmeml⟩
      · exact h
      · have h1 : y l = ∑ j, y j * u j l := by
          conv_lhs => rw [hyu]
          simp [Finset.sum_apply]
        rw [← decompose_of_mem_same 𝒜 hmeml, h1, decompose_sum, DFinsupp.finsetSum_apply,
          AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rcases hpos j with h | ⟨ej, hejpos, hej, hmemj⟩
        · rw [h, zero_mul, decompose_zero]
          rfl
        · by_cases hle : ej ≤ el
          · rw [coe_decompose_mul_of_left_mem_of_le 𝒜 hmemj hle]
            have hN' : δ l + ((el - ej : ℕ) : ℤ) * w = N - ej * w := by
              rw [Nat.cast_sub hle]
              linarith
            have hlt : N - ej * w < N := by
              have : (0 : ℤ) < ej * w := mul_pos (by exact_mod_cast hejpos) hw
              linarith
            have hzero := IH (N - ej * w) hlt (coeffComponent 𝒜 δ w (N - ej * w) (u j))
              (fun l' => ?_) (by rw [← hproj, hu, decompose_zero]; rfl)
            · rw [← hcomp (N - ej * w) (u j) l (el - ej) hN', hzero]
              exact mul_zero _
            · exact coeffComponent_mem 𝒜 hw _ _ l'
          · exact coe_decompose_mul_of_left_mem_of_not_le 𝒜 hmemj hle
  have hall : ∀ (N : ℤ) (y : Fin n → P),
      (∀ j, y j = 0 ∨ ∃ e : ℕ, δ j + e * w = N ∧ y j ∈ 𝒜 e) → π y = 0 → y = 0 := by
    let D : ℤ := -∑ j, |δ j|
    have hD : ∀ j, D ≤ δ j := fun j => by
      have h1 : |δ j| ≤ ∑ l, |δ l| :=
        Finset.single_le_sum (f := fun l => |δ l|) (fun l _ => abs_nonneg _) (Finset.mem_univ j)
      have h2 := neg_abs_le (δ j)
      change -∑ l, |δ l| ≤ δ j
      linarith
    have key : ∀ (t : ℕ) (N : ℤ), N < D + t → ∀ y : Fin n → P,
        (∀ j, y j = 0 ∨ ∃ e : ℕ, δ j + e * w = N ∧ y j ∈ 𝒜 e) → π y = 0 → y = 0 := by
      intro t
      induction t with
      | zero =>
        intro N hN y hy _
        funext j
        rcases hy j with h | ⟨e, he, -⟩
        · exact h
        · exfalso
          have h1 := hD j
          have h2 : (0 : ℤ) ≤ e * w := mul_nonneg (Nat.cast_nonneg e) hw.le
          simp only [Nat.cast_zero, add_zero] at hN
          linarith
      | succ t ih =>
        intro N hN
        refine hstep N fun N' hN' => ih N' ?_
        push_cast at hN
        linarith
    intro N
    exact key (N - D + 1).toNat N (by
      have := Int.self_le_toNat (N - D + 1)
      linarith)
  refine ⟨?_, fun x => ?_⟩
  · have hinj : Function.Injective π := by
      refine (injective_iff_map_eq_zero π).2 fun z hz => ?_
      have hz0 : ∀ N, coeffComponent 𝒜 δ w N z = 0 := fun N =>
        hall N _ (coeffComponent_mem 𝒜 hw N z) (by rw [← hproj, hz, decompose_zero]; rfl)
      funext j
      have h1 : decompose 𝒜 (z j) = 0 := by
        refine DFinsupp.ext fun e => Subtype.ext ?_
        rw [← hcomp (δ j + e * w) z j e rfl, hz0]
        rfl
      exact (decompose 𝒜).injective (h1.trans (decompose_zero 𝒜).symm)
    intro z z' h
    exact hinj (by rw [hπ, hπ]; exact h)
  · obtain ⟨z, hz⟩ := hπs x
    exact ⟨z, (hπ z).symm.trans hz⟩

end GradedModule
