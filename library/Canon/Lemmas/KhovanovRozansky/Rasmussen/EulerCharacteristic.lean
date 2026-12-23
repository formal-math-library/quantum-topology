import Canon.Lemmas.KhovanovRozansky.Rasmussen.Convergence
import Canon.Lemmas.KhovanovRozansky.Rasmussen.SecondPage
import Canon.Lemmas.KhovanovRozansky.Rasmussen.Limit
import Canon.Lemmas.Homology.PageEulerCharacteristic
import Canon.KhovanovRozansky.Rasmussen.CollapsedHHH
import Canon.Lemmas.Soergel.TwoStrandTrefoil
import Canon.Lemmas.KhovanovRozansky.ComplexFinite
import Canon.Lemmas.Algebra.GradedEulerChar
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The Euler characteristic of Rasmussen's spectral sequence

In each quantum degree the complex of a braid word is finite-dimensional and lives in finitely
many homological degrees, so every page of its spectral sequence has an Euler characteristic,
the alternating sum over the homological degrees of the dimensions, and all pages have the same
one. The second page is the collapsed triply graded homology and the limit is the `sl(n)` homology
of the closure diagram: the two have the same Euler characteristic in every quantum degree.

## Main results

* `KhovanovRozansky.Rasmussen.finite_filtration`, `filtration_eq_bot_of_not_mem`: the pieces of
  the complex are finite-dimensional, and zero outside finitely many homological degrees.
* `KhovanovRozansky.Rasmussen.finite_collapsedHHH`: the collapsed triply graded homology is
  finite-dimensional in every bidegree, and zero outside finitely many homological degrees.
* `KhovanovRozansky.Rasmussen.finsum_negOnePow_finrank_linkHomology_closureDiagram`: in every
  quantum degree the `sl(n)` homology of the closure diagram of a braid word and the collapsed
  triply graded homology of the word have the same Euler characteristic;
  `sum_negOnePow_finrank_linkHomology_closureDiagram` writes it as a finite sum.
* `KhovanovRozansky.Rasmussen.finrank_linkHomology_closureDiagram_le`: in every bidegree the
  `sl(n)` homology has at most the dimension of the collapsed triply graded homology.
* `KhovanovRozansky.Rasmussen.finsum_negOnePow_finrank_collapsedHHH_cube`: the Euler
  characteristic of the collapsed triply graded homology of the cube of the generator on two
  strands, whose closed braid is a trefoil, for every `n`.
* `KhovanovRozansky.Rasmussen.finrank_linkHomology_cube_of_le`: the `sl(n)` homology of this
  diagram of the trefoil in the quantum degrees up to `3 n - 3`, for every `n`.
* `KhovanovRozansky.Rasmussen.gradedEulerChar_linkHomology_cube`: the graded Euler characteristic
  of the `sl(n)` homology of this diagram is `[n] (q^(2n-2) + q^(2n+2) - q^(4n))`.
-/

namespace Module

open AddMonoidAlgebra

/-- The coefficient of `t ^ s` in the graded Euler characteristic of a family of modules with
non-zero rank in finitely many bidegrees: the alternating sum over the degrees `d` of the ranks
of the modules `H d s`. -/
theorem coeff_gradedEulerChar_eq_finsum {k : Type*} [Semiring k] {A : Type*} (H : ℤ → A → Type*)
    [∀ d s, AddCommMonoid (H d s)] [∀ d s, Module k (H d s)]
    (hfin : {p : ℤ × A | finrank k (H p.1 p.2) ≠ 0}.Finite) (s : A) :
    (gradedEulerChar k H).coeff s = ∑ᶠ d : ℤ, (d.negOnePow : ℤ) * (finrank k (H d s) : ℤ) := by
  classical
  have h1 : gradedEulerChar k H = ∑ p ∈ hfin.toFinset,
      single p.2 ((p.1.negOnePow : ℤ) * (finrank k (H p.1 p.2) : ℤ)) := by
    unfold gradedEulerChar
    refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
    have := support_gradedEulerChar_term_subset H hp
    simpa using this
  rw [h1, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [← Finset.sum_filter]
  rw [finsum_eq_sum_of_support_subset
    (s := (hfin.toFinset.filter fun p => p.2 = s).image Prod.fst) _ (fun d hd => by
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨(d, s), ?_, rfl⟩
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨fun h0 => hd ?_, rfl⟩
      change _ * ((finrank k (H d s) : ℕ) : ℤ) = 0
      have h0' : finrank k (H d s) = 0 := h0
      rw [h0', Nat.cast_zero, mul_zero])]
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl fun p hp => by rw [← (Finset.mem_filter.mp hp).2]
  · intro p hp q hq h
    rw [Finset.mem_coe, Finset.mem_filter] at hp hq
    exact Prod.ext h (hp.2.trans hq.2.symm)

end Module

namespace KhovanovRozansky
namespace Rasmussen

open Module

/-- The homogeneous polynomials of a given degree in finitely many variables of degree two form
a finite-dimensional space. -/
theorem finite_weightedHomogeneousSubmodule_two (σ : Type*) [Finite σ] (a : ℤ) :
    Module.Finite ℚ
      ↥(MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ : σ => (2 : ℤ)) a) := by
  rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
  have hfin : Finite {e : σ →₀ ℕ | Finsupp.weight (fun _ : σ => (2 : ℤ)) e = a} := by
    refine Set.Finite.subset (Finsupp.finite_of_degree_le (σ := σ) a.toNat) fun e he => ?_
    have h2 : Finsupp.weight (fun _ : σ => (2 : ℤ)) e = 2 * (e.degree : ℤ) := by
      rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_comm]
    have he' : Finsupp.weight (fun _ : σ => (2 : ℤ)) e = a := he
    rw [h2] at he'
    change e.degree ≤ a.toNat
    omega
  exact Module.Finite.equiv (AddMonoidAlgebra.supportedEquivFinsupp (R := ℚ) (S := ℚ) _).symm

section Finite

open MatrixFactorization

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The pieces of the cube of resolutions are finite-dimensional. -/
theorem finite_cubePiece (i j p : ℤ) : Module.Finite ℚ ↥(cubePiece n w i j p) := by
  classical
  let S : (Fin w.length → Bool) → Finset (Mark w) →
      Submodule ℚ (MvPolynomial (Mark w) ℚ) := fun ε I =>
    MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ => (2 : ℤ))
      (j - n * (writhe w + m - 2 * (I.card : ℤ)) - qShift w ε I)
  have hS : ∀ ε I, Module.Finite ℚ ↥(S ε I) := fun ε I =>
    finite_weightedHomogeneousSubmodule_two _ _
  have hmem : ∀ (z : ↥(cubePiece n w i j p)) ε I,
      (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) ε I ∈ S ε I := by
    intro z ε I
    have hz := (mem_cubePiece_iff n w i j p _).mp z.2 ε I
    by_cases h : cubeDegree w ε + I.card - m = i ∧ p ≤ 2 * (I.card : ℤ) - writhe w - m
    · exact (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).mpr (hz.1 h)
    · rw [hz.2 h]
      exact zero_mem _
  let φ : ↥(cubePiece n w i j p) →ₗ[ℚ]
      (∀ ε : Fin w.length → Bool, ∀ I : Finset (Mark w), ↥(S ε I)) :=
    LinearMap.pi fun ε => LinearMap.pi fun I =>
      (((coeff w ε I).restrictScalars ℚ).comp (cubePiece n w i j p).subtype).codRestrict (S ε I)
        fun z => hmem z ε I
  refine Module.Finite.of_injective φ fun z z' h => ?_
  apply Subtype.ext
  funext ε I
  have h1 := congrArg (fun f => ((f ε I : ↥(S ε I)) : MvPolynomial (Mark w) ℚ)) h
  exact h1

/-- The pieces of Rasmussen's complex are finite-dimensional. -/
theorem finite_filtration (i j p : ℤ) : Module.Finite ℚ ↥(filtration n w i j p) := by
  have h1 := finite_cubePiece n w i j p
  have h2 : Module.Finite ℚ
      ↥((cubePiece n w i j p).submoduleOf (LinearMap.ker (dPlusPoly n w))) := by
    let ψ : ↥((cubePiece n w i j p).submoduleOf (LinearMap.ker (dPlusPoly n w))) →ₗ[ℚ]
        ↥(cubePiece n w i j p) :=
      ((LinearMap.ker (dPlusPoly n w)).subtype.comp (Submodule.subtype _)).codRestrict
        (cubePiece n w i j p) fun z => z.2
    refine Module.Finite.of_injective ψ fun z z' h => ?_
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun y : ↥(cubePiece n w i j p) =>
      (y : CubeSpace w (MvPolynomial (Mark w) ℚ))) h
  exact Module.Finite.map _ _

/-- The cube of resolutions lives in finitely many homological degrees. -/
theorem cubePiece_eq_bot_of_not_mem (i j p : ℤ)
    (hi : i ∉ Finset.Icc (-((w.length + m : ℕ) : ℤ)) ((w.length * (m + 1) : ℕ) : ℤ)) :
    cubePiece n w i j p = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [mem_cubePiece_iff] at hz
  rw [Submodule.mem_bot]
  funext ε I
  refine (hz ε I).2 fun h => hi ?_
  have hcard : I.card ≤ (w.length + 1) * m := by
    have := Finset.card_le_univ I
    simpa [Mark] using this
  have hcard' : ((I.card : ℕ) : ℤ) ≤ (((w.length + 1) * m : ℕ) : ℤ) := by
    exact_mod_cast hcard
  have hprod : (((w.length + 1) * m : ℕ) : ℤ) =
      ((w.length * (m + 1) : ℕ) : ℤ) - (w.length : ℤ) + m := by
    push_cast
    ring
  have h0 : (0 : ℤ) ≤ (I.card : ℤ) := Int.natCast_nonneg _
  have hdeg : -(w.length : ℤ) ≤ cubeDegree w ε ∧ cubeDegree w ε ≤ (w.length : ℤ) := by
    unfold cubeDegree
    constructor
    · calc -(w.length : ℤ) = ∑ _j : Fin w.length, (-1 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
    · calc _ ≤ ∑ _j : Fin w.length, (1 : ℤ) := Finset.sum_le_sum fun j _ => by
            split_ifs <;> norm_num
        _ = (w.length : ℤ) := by simp
  rw [Finset.mem_Icc]
  have hm0 : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg _
  constructor <;> omega

/-- Rasmussen's complex lives in finitely many homological degrees. -/
theorem filtration_eq_bot_of_not_mem (i j p : ℤ)
    (hi : i ∉ Finset.Icc (-((w.length + m : ℕ) : ℤ)) ((w.length * (m + 1) : ℕ) : ℤ)) :
    filtration n w i j p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  rw [mem_filtration_iff] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  rw [cubePiece_eq_bot_of_not_mem n w i j p hi] at hz
  have hz0 : z = 0 := Subtype.ext ((Submodule.mem_bot ℚ).mp hz)
  rw [hz0, map_zero]

end Finite

section Euler

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- Every page of Rasmussen's spectral sequence is finite-dimensional in every bidegree, and is
zero outside finitely many homological degrees. -/
theorem finite_page (k i j : ℤ) :
    Module.Finite ℚ (page n w k i j) ∧
      (i ∉ Finset.Icc (-((w.length + m : ℕ) : ℤ)) ((w.length * (m + 1) : ℕ) : ℤ) →
        Subsingleton (page n w k i j)) :=
  FilteredComplex.finite_directSum_page (differential n w) (fun i p => filtration n w i j p)
    (fun i p => finite_filtration n w i j p) (-writhe w - m)
    (2 * (((w.length + 1) * m : ℕ) : ℤ) - writhe w - m + 1)
    (fun i p hp => filtration_eq_of_le n w i j p hp)
    (fun i p hp => filtration_eq_bot_of_lt n w i j p (by omega))
    (Finset.Icc (-((w.length + m : ℕ) : ℤ)) ((w.length * (m + 1) : ℕ) : ℤ))
    (fun i hi p => filtration_eq_bot_of_not_mem n w i j p hi) k i

/-- Two consecutive pages of Rasmussen's spectral sequence have the same Euler characteristic in
every quantum degree. -/
theorem finsum_negOnePow_finrank_page_succ (k j : ℤ) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (finrank ℚ (page n w (k + 1) i j) : ℤ) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (finrank ℚ (page n w k i j) : ℤ) :=
  FilteredComplex.finsum_negOnePow_finrank_directSum_page_succ (differential n w)
    (differential_comp_differential n w) (fun i p => filtration n w i j p)
    (fun i p => filtration_antitone n w i j (by omega))
    (fun i p => finite_filtration n w i j p) (-writhe w - m)
    (2 * (((w.length + 1) * m : ℕ) : ℤ) - writhe w - m + 1)
    (fun i p hp => filtration_eq_of_le n w i j p hp)
    (fun i p hp => filtration_eq_bot_of_lt n w i j p (by omega))
    (Finset.Icc (-((w.length + m : ℕ) : ℤ)) ((w.length * (m + 1) : ℕ) : ℤ))
    (fun i hi p => filtration_eq_bot_of_not_mem n w i j p hi) k

/-- Every page from the second on has the Euler characteristic of the second page. -/
theorem finsum_negOnePow_finrank_page (k j : ℤ) (hk : 2 ≤ k) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (finrank ℚ (page n w k i j) : ℤ) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (finrank ℚ (page n w 2 i j) : ℤ) := by
  induction k, hk using Int.leInduction with
  | base => rfl
  | succ k _ ih => rw [finsum_negOnePow_finrank_page_succ, ih]

/-- Rasmussen's spectral sequence stops: the pages of index at least the length of the
filtration are the limit page. -/
theorem nonempty_page_equiv_pageInfty (k i j : ℤ)
    (hk : 2 * (((w.length + 1) * m : ℕ) : ℤ) + 1 ≤ k) :
    Nonempty (page n w k i j ≃ₗ[ℚ] pageInfty n w i j) := by
  have h : ∀ p : ℤ, Nonempty (FilteredComplex.page (differential n w) (differential n w)
      (filtration n w (i - 1) j) (filtration n w i j) (filtration n w (i + 1) j) k p ≃ₗ[ℚ]
      FilteredComplex.pageInfty (differential n w) (differential n w)
        (filtration n w (i - 1) j) (filtration n w i j) (filtration n w (i + 1) j) p) := fun p =>
    FilteredComplex.nonempty_page_equiv_pageInfty_of_le _ _ _ _ _
      (differential_comp_differential n w)
      (filtration_antitone n w (i - 1) j) (filtration_antitone n w i j)
      (filtration_antitone n w (i + 1) j)
      (p₀ := -writhe w - m) (p₁ := 2 * (((w.length + 1) * m : ℕ) : ℤ) - writhe w - m + 1)
      (fun p hp => filtration_eq_of_le n w (i - 1) j p hp)
      (fun p hp => filtration_eq_of_le n w i j p hp)
      (filtration_eq_bot_of_lt n w i j _ (by omega))
      (filtration_eq_bot_of_lt n w (i + 1) j _ (by omega)) k (by omega) p
  exact ⟨DFinsupp.mapRange.linearEquiv fun p => (h p).some⟩

/-- The collapsed triply graded homology of a braid word is finite-dimensional in every
bidegree, and is zero outside finitely many homological degrees. -/
theorem finite_collapsedHHH (i j : ℤ) :
    Module.Finite ℚ (collapsedHHH n w i j) ∧
      (i ∉ Finset.Icc (-((w.length + m : ℕ) : ℤ)) ((w.length * (m + 1) : ℕ) : ℤ) →
        Subsingleton (collapsedHHH n w i j)) := by
  obtain ⟨e⟩ := nonempty_page_two_bfc_equiv_HHH n w i j
  have e' : page n w 2 i j ≃ₗ[ℚ] collapsedHHH n w i j := e
  obtain ⟨h1, h2⟩ := finite_page n w 2 i j
  exact ⟨Module.Finite.equiv e', fun hi => e'.symm.toEquiv.subsingleton_congr.mpr (h2 hi)⟩

/-- The dimension of the `sl(n)` homology of the closure diagram of a braid word is that of a
page of Rasmussen's spectral sequence of index past the length of the filtration. -/
theorem finrank_linkHomology_closureDiagram (i j : ℤ) :
    finrank ℚ (linkHomology n (Braid.closureDiagram w) (Braid.closureOrientation w) i j) =
      finrank ℚ (page n w (2 * (((w.length + 1) * m : ℕ) : ℤ) + 2) i j) := by
  obtain ⟨e1⟩ := nonempty_homology_equiv_linkHomology n w i j
  obtain ⟨e2⟩ := directSum_pageInfty_equiv_homology n w i j
  obtain ⟨e3⟩ := nonempty_page_equiv_pageInfty n w
    (2 * (((w.length + 1) * m : ℕ) : ℤ) + 2) i j (by omega)
  have e2' : pageInfty n w i j ≃ₗ[ℚ] homology n w i j := e2
  exact ((e3.trans e2').trans e1).finrank_eq.symm

/-- The dimension of the collapsed triply graded homology of a braid word is that of the second
page of Rasmussen's spectral sequence. -/
theorem finrank_collapsedHHH (i j : ℤ) :
    finrank ℚ (collapsedHHH n w i j) = finrank ℚ (page n w 2 i j) := by
  obtain ⟨e⟩ := nonempty_page_two_bfc_equiv_HHH n w i j
  have e' : page n w 2 i j ≃ₗ[ℚ] collapsedHHH n w i j := e
  exact e'.finrank_eq.symm

/-- **The Euler characteristic of `sl(n)` homology on closed braids.** For every `n`, every braid
word `w` and every quantum degree `j`, the alternating sum over the homological degrees `i` of
the dimensions of the `sl(n)` homology of the closure diagram of `w` equals that of the collapsed
triply graded homology of `w`: the two are the limit and the second page of one spectral
sequence, whose pages are finite-dimensional in each quantum degree. -/
theorem finsum_negOnePow_finrank_linkHomology_closureDiagram (j : ℤ) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (finrank ℚ (linkHomology n (Braid.closureDiagram w)
        (Braid.closureOrientation w) i j) : ℤ) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (finrank ℚ (collapsedHHH n w i j) : ℤ) := by
  simp only [finrank_linkHomology_closureDiagram, finrank_collapsedHHH]
  exact finsum_negOnePow_finrank_page n w _ j (by omega)

/-- The dimension of a page of Rasmussen's spectral sequence, in a bidegree, is at most that of
the page before: a term of a page is a subquotient of the term of the page before. -/
theorem finrank_page_succ_le (k i j : ℤ) :
    finrank ℚ (page n w (k + 1) i j) ≤ finrank ℚ (page n w k i j) :=
  FilteredComplex.finrank_directSum_page_succ_le (differential n w)
    (differential_comp_differential n w) (fun i p => filtration n w i j p)
    (fun i p => filtration_antitone n w i j (by omega))
    (fun i p => finite_filtration n w i j p) (-writhe w - m)
    (2 * (((w.length + 1) * m : ℕ) : ℤ) - writhe w - m + 1)
    (fun i p hp => filtration_eq_of_le n w i j p hp)
    (fun i p hp => filtration_eq_bot_of_lt n w i j p (by omega)) k i

/-- The dimension of a page from the second on, in a bidegree, is at most that of the second
page. -/
theorem finrank_page_le (k i j : ℤ) (hk : 2 ≤ k) :
    finrank ℚ (page n w k i j) ≤ finrank ℚ (page n w 2 i j) := by
  induction k, hk using Int.leInduction with
  | base => exact le_rfl
  | succ k _ ih => exact (finrank_page_succ_le n w k i j).trans ih

/-- In every bidegree the dimension of the `sl(n)` homology of the closure diagram of a braid
word is at most that of the collapsed triply graded homology of the word. -/
theorem finrank_linkHomology_closureDiagram_le (i j : ℤ) :
    finrank ℚ (linkHomology n (Braid.closureDiagram w) (Braid.closureOrientation w) i j) ≤
      finrank ℚ (collapsedHHH n w i j) := by
  rw [finrank_linkHomology_closureDiagram, finrank_collapsedHHH]
  exact finrank_page_le n w _ i j (by omega)

/-- The `sl(n)` homology of the closure diagram of a braid word is zero outside finitely many
homological degrees: those of the cube of resolutions. -/
theorem subsingleton_linkHomology_closureDiagram (i j : ℤ)
    (hi : i ∉ Finset.Icc (-((w.length + m : ℕ) : ℤ)) ((w.length * (m + 1) : ℕ) : ℤ)) :
    Subsingleton (linkHomology n (Braid.closureDiagram w) (Braid.closureOrientation w) i j) := by
  obtain ⟨e1⟩ := nonempty_homology_equiv_linkHomology n w i j
  obtain ⟨e2⟩ := directSum_pageInfty_equiv_homology n w i j
  obtain ⟨e3⟩ := nonempty_page_equiv_pageInfty n w
    (2 * (((w.length + 1) * m : ℕ) : ℤ) + 2) i j (by omega)
  have e2' : pageInfty n w i j ≃ₗ[ℚ] homology n w i j := e2
  exact ((e3.trans e2').trans e1).symm.toEquiv.subsingleton_congr.mpr
    ((finite_page n w _ i j).2 hi)

/-- The Euler characteristic of `sl(n)` homology on closed braids as a finite sum: over the
homological degrees of the cube of resolutions, outside which both sides vanish, the alternating
sum of the dimensions of the `sl(n)` homology of the closure diagram of `w` equals that of the
collapsed triply graded homology of `w`, in every quantum degree. -/
theorem sum_negOnePow_finrank_linkHomology_closureDiagram (j : ℤ) :
    ∑ i ∈ Finset.Icc (-((w.length + m : ℕ) : ℤ)) ((w.length * (m + 1) : ℕ) : ℤ),
        (i.negOnePow : ℤ) * (finrank ℚ (linkHomology n (Braid.closureDiagram w)
          (Braid.closureOrientation w) i j) : ℤ) =
      ∑ i ∈ Finset.Icc (-((w.length + m : ℕ) : ℤ)) ((w.length * (m + 1) : ℕ) : ℤ),
        (i.negOnePow : ℤ) * (finrank ℚ (collapsedHHH n w i j) : ℤ) := by
  rw [← finsum_eq_sum_of_support_subset, ← finsum_eq_sum_of_support_subset]
  · exact finsum_negOnePow_finrank_linkHomology_closureDiagram n w j
  · intro i hi
    by_contra hmem
    have := (finite_collapsedHHH n w i j).2 (by simpa using hmem)
    exact hi (by
      change _ * ((finrank ℚ _ : ℕ) : ℤ) = 0
      rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero])
  · intro i hi
    by_contra hmem
    have := subsingleton_linkHomology_closureDiagram n w i j (by simpa using hmem)
    exact hi (by
      change _ * ((finrank ℚ _ : ℕ) : ℤ) = 0
      rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero])

end Euler

section Trefoil

variable (n : ℕ)

/-- The dimension of the collapsed homology, with any formulas for the internal and the
homological degree of the summands that agree with those of the definition. -/
theorem finrank_collapsedHHH_eq {m : ℕ} (w : List (Fin (m - 1) × Bool)) (i j : ℤ)
    (c b : ℤ → ℤ) (hc : ∀ h, c h = j - 2 * h - m - n * (writhe w - m + 2 * h))
    (hb : ∀ h, b h = i + writhe w + h) :
    finrank ℚ (collapsedHHH n w i j) =
      finrank ℚ
        (DirectSum ℤ fun h => Soergel.HHH (Soergel.rouquierEH ℚ m w) (c h) h (b h)) := by
  obtain rfl : c = fun h => j - 2 * h - m - n * (writhe w - m + 2 * h) := funext hc
  obtain rfl : b = fun h => i + writhe w + h := funext hb
  rfl

/-- The collapsed triply graded homology of the cube of the generator on two strands, whose
closed braid is a trefoil: its dimension in every bidegree, for every `n`. It is zero unless
`j + n` is odd; then there is a line in homological degree `0` from the quantum degree `n - 1`
on, in degree `-1` from `3 n - 1` on, in degree `-2` from `n + 3` on, in degree `-3` from
`3 n + 1` on and a second one from `3 n + 3` on, and in degree `-4` from `5 n + 1` on. -/
theorem finrank_collapsedHHH_cube (i j : ℤ) :
    finrank ℚ (collapsedHHH n (m := 2) [(0, true), (0, true), (0, true)] i j) =
      if Odd (j + n) then
        (if i = 0 ∧ (n : ℤ) - 1 ≤ j then 1 else 0) +
        (if i = -1 ∧ 3 * (n : ℤ) - 1 ≤ j then 1 else 0) +
        (if i = -2 ∧ (n : ℤ) + 3 ≤ j then 1 else 0) +
        (if i = -3 ∧ 3 * (n : ℤ) + 1 ≤ j then 1 else 0) +
        (if i = -3 ∧ 3 * (n : ℤ) + 3 ≤ j then 1 else 0) +
        (if i = -4 ∧ 5 * (n : ℤ) + 1 ≤ j then 1 else 0)
      else 0 := by
  have hw : writhe (m := 2) [(0, true), (0, true), (0, true)] = 3 := by decide
  rw [finrank_collapsedHHH_eq n (m := 2) [(0, true), (0, true), (0, true)] i j
    (fun h => j - 2 * h - 2 - n * (1 + 2 * h)) (fun h => i + 3 + h)
    (fun h => by rw [hw]; push_cast; ring) (fun h => by rw [hw])]
  have hfin : ∀ h : ℤ, Module.Finite ℚ (Soergel.HHH
      (Soergel.rouquierEH ℚ 2 [(0, true), (0, true), (0, true)])
      (j - 2 * h - 2 - n * (1 + 2 * h)) h (i + 3 + h)) :=
    fun h => Soergel.TwoStrand.finite_HHH_rouquierEH_trefoil ℚ _ _ _
  have hrank := Soergel.TwoStrand.finrank_HHH_rouquierEH_trefoil ℚ
  have hsub : ∀ h : ℤ, h ∉ ({0, 1, 2} : Finset ℤ) →
      Subsingleton (Soergel.HHH (Soergel.rouquierEH ℚ 2 [(0, true), (0, true), (0, true)])
        (j - 2 * h - 2 - n * (1 + 2 * h)) h (i + 3 + h)) := by
    intro h hh
    have := hfin h
    refine (Module.finrank_eq_zero_iff_of_free ℚ _).mp ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
    rw [hrank, if_neg (fun hc => by omega), if_neg (fun hc => by omega),
      if_neg (fun hc => by omega)]
  rw [Module.finrank_directSum_of_subsingleton
    (fun h : ℤ => Soergel.HHH (Soergel.rouquierEH ℚ 2 [(0, true), (0, true), (0, true)])
      (j - 2 * h - 2 - n * (1 + 2 * h)) h (i + 3 + h)) {0, 1, 2} hsub]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    hrank, hrank, hrank]
  have key : ∀ x : ℤ, (x - (j + n + 1)) % 2 = 0 → (Even x ↔ Odd (j + n)) := by
    intro x hx
    rw [Int.even_iff, Int.odd_iff]
    omega
  simp (disch := omega) only [key]
  by_cases hpar : Odd (j + n)
  · simp only [hpar, and_true, if_true]
    grind
  · simp only [hpar, and_false, if_false, add_zero]

/-- The Euler characteristic of the collapsed triply graded homology of the cube of the
generator on two strands, in every quantum degree `j` and for every `n`: the coefficient of `q^j`
in `(q^(n-1) + q^(n+3) - q^(3n-1) - q^(3n+1) - q^(3n+3) + q^(5n+1)) / (1 - q²)`, which is the
polynomial `[n] (q^(2n-2) + q^(2n+2) - q^(4n))` with `[n] = q^(1-n) + q^(3-n) + ⋯ + q^(n-1)`. -/
theorem finsum_negOnePow_finrank_collapsedHHH_cube (j : ℤ) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
        (finrank ℚ (collapsedHHH n (m := 2) [(0, true), (0, true), (0, true)] i j) : ℤ) =
      if Odd (j + n) then
        (if (n : ℤ) - 1 ≤ j then 1 else 0) + (if (n : ℤ) + 3 ≤ j then 1 else 0) -
        (if 3 * (n : ℤ) - 1 ≤ j then 1 else 0) - (if 3 * (n : ℤ) + 1 ≤ j then 1 else 0) -
        (if 3 * (n : ℤ) + 3 ≤ j then 1 else 0) + (if 5 * (n : ℤ) + 1 ≤ j then 1 else 0)
      else 0 := by
  have hsupp : (Function.support fun i : ℤ => (i.negOnePow : ℤ) *
      (finrank ℚ (collapsedHHH n (m := 2) [(0, true), (0, true), (0, true)] i j) : ℤ)) ⊆
      ↑({0, -1, -2, -3, -4} : Finset ℤ) := by
    intro i hi
    rw [Function.mem_support] at hi
    by_contra hmem
    apply hi
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hmem
    have h0 : finrank ℚ (collapsedHHH n (m := 2) [(0, true), (0, true), (0, true)] i j) = 0 := by
      rw [finrank_collapsedHHH_cube]
      split_ifs <;> omega
    rw [h0, Nat.cast_zero, mul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h0 : (Int.negOnePow 0 : ℤ) = 1 := by simp
  have h1 : (Int.negOnePow (-1) : ℤ) = -1 := by simp
  have h2 : (Int.negOnePow (-2) : ℤ) = 1 := by
    rw [Int.negOnePow_even _ ⟨-1, by norm_num⟩, Units.val_one]
  have h3 : (Int.negOnePow (-3) : ℤ) = -1 := by
    rw [Int.negOnePow_odd _ ⟨-2, by norm_num⟩, Units.val_neg, Units.val_one]
  have h4 : (Int.negOnePow (-4) : ℤ) = 1 := by
    rw [Int.negOnePow_even _ ⟨-2, by norm_num⟩, Units.val_one]
  rw [h0, h1, h2, h3, h4]
  simp only [finrank_collapsedHHH_cube]
  by_cases hpar : Odd (j + n)
  · simp only [hpar, if_true]
    norm_num
    split_ifs <;> omega
  · simp only [hpar, if_false]
    norm_num

/-- The `sl(n)` homology of the closure diagram of the cube of the generator on two strands, a
diagram of the trefoil, in the quantum degrees `j ≤ 3 n - 3`, for every `n`: for `j + n` odd it
is a line in homological degree `0` when `n - 1 ≤ j` and in homological degree `-2` when
`n + 3 ≤ j`, and it is zero in every other bidegree. In these quantum degrees the collapsed
triply graded homology lives in even homological degrees, so the Euler characteristic and the
bound by the second page give the dimensions. -/
theorem finrank_linkHomology_cube_of_le (i j : ℤ) (hj : j ≤ 3 * (n : ℤ) - 3) :
    finrank ℚ (linkHomology n (Braid.closureDiagram (n := 2) [(0, true), (0, true), (0, true)])
        (Braid.closureOrientation (n := 2) [(0, true), (0, true), (0, true)]) i j) =
      if Odd (j + n) then
        (if i = 0 ∧ (n : ℤ) - 1 ≤ j then 1 else 0) + (if i = -2 ∧ (n : ℤ) + 3 ≤ j then 1 else 0)
      else 0 := by
  have he : ∀ i : ℤ,
      finrank ℚ (collapsedHHH n (m := 2) [(0, true), (0, true), (0, true)] i j) =
      if Odd (j + n) then
        (if i = 0 ∧ (n : ℤ) - 1 ≤ j then 1 else 0) + (if i = -2 ∧ (n : ℤ) + 3 ≤ j then 1 else 0)
      else 0 := by
    intro i
    rw [finrank_collapsedHHH_cube]
    split_ifs <;> omega
  have hle : ∀ i : ℤ, finrank ℚ (linkHomology n
      (Braid.closureDiagram (n := 2) [(0, true), (0, true), (0, true)])
      (Braid.closureOrientation (n := 2) [(0, true), (0, true), (0, true)]) i j) ≤
      finrank ℚ (collapsedHHH n (m := 2) [(0, true), (0, true), (0, true)] i j) := fun i =>
    finrank_linkHomology_closureDiagram_le n (m := 2) [(0, true), (0, true), (0, true)] i j
  have hχ := finsum_negOnePow_finrank_linkHomology_closureDiagram n (m := 2)
    [(0, true), (0, true), (0, true)] j
  have hsum : ∀ f : ℤ → ℕ, (∀ i, i ≠ 0 → i ≠ -2 → f i = 0) →
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (f i : ℤ) = (f 0 : ℤ) + (f (-2) : ℤ) := by
    intro f hf
    rw [finsum_eq_sum_of_support_subset (s := {0, -2}) _ (fun i hi => by
        by_contra hmem
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or] at hmem
        exact hi (by
          change _ * ((f i : ℕ) : ℤ) = 0
          rw [hf i hmem.1 hmem.2, Nat.cast_zero, mul_zero])),
      Finset.sum_insert (by decide), Finset.sum_singleton, Int.negOnePow_zero, Units.val_one,
      one_mul, Int.negOnePow_even _ ⟨-1, by norm_num⟩, Units.val_one, one_mul]
  have he0 : ∀ i : ℤ, i ≠ 0 → i ≠ -2 →
      finrank ℚ (collapsedHHH n (m := 2) [(0, true), (0, true), (0, true)] i j) = 0 := by
    intro i h0 h2
    rw [he]
    split_ifs <;> omega
  rw [hsum _ fun i h0 h2 => Nat.le_zero.mp ((hle i).trans (he0 i h0 h2).le), hsum _ he0] at hχ
  have h0 := hle 0
  have h2 := hle (-2)
  by_cases hi0 : i = 0
  · subst hi0
    rw [← he 0]
    omega
  by_cases hi2 : i = -2
  · subst hi2
    rw [← he (-2)]
    omega
  · rw [← he i, he0 i hi0 hi2]
    exact Nat.le_zero.mp ((hle i).trans (he0 i hi0 hi2).le)

/-- The number of `a < n` with `2 a + e = j`. -/
theorem sum_range_ite_two_mul_add (n : ℕ) (e j : ℤ) :
    ∑ a ∈ Finset.range n, (if 2 * (a : ℤ) + e = j then (1 : ℤ) else 0) =
      if e ≤ j ∧ j < e + 2 * (n : ℤ) ∧ (j - e) % 2 = 0 then 1 else 0 := by
  by_cases h : e ≤ j ∧ j < e + 2 * (n : ℤ) ∧ (j - e) % 2 = 0
  · rw [if_pos h, Finset.sum_eq_single ((j - e) / 2).toNat]
    · rw [if_pos]
      omega
    · intro b _ hne
      rw [if_neg]
      intro heq
      apply hne
      omega
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      omega
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [if_neg]
    intro heq
    apply h
    omega

open LaurentPolynomial in
/-- **The graded Euler characteristic of the `sl(n)` homology of the trefoil**, for every `n`:
for the closure diagram of the cube of the generator on two strands it is the Laurent polynomial
`[n] (q^(2n-2) + q^(2n+2) - q^(4n))`, with `[n] = q^(1-n) + q^(3-n) + ⋯ + q^(n-1)`. -/
theorem gradedEulerChar_linkHomology_cube (n : ℕ) :
    gradedEulerChar ℚ (fun i j : ℤ => linkHomology n
        (Braid.closureDiagram (n := 2) [(0, true), (0, true), (0, true)])
        (Braid.closureOrientation (n := 2) [(0, true), (0, true), (0, true)]) i j) =
      (∑ a ∈ Finset.range n, (T (2 * (a : ℤ) + 1 - n) : LaurentPolynomial ℤ)) *
        (T (2 * (n : ℤ) - 2) + T (2 * (n : ℤ) + 2) - T (4 * (n : ℤ))) := by
  obtain ⟨S, hS⟩ := exists_finset_subsingleton_homology_linkComplex n
    (Braid.closureDiagram (n := 2) [(0, true), (0, true), (0, true)])
    (Braid.closureOrientation (n := 2) [(0, true), (0, true), (0, true)])
  have hfin : {p : ℤ × ℤ | finrank ℚ (linkHomology n
      (Braid.closureDiagram (n := 2) [(0, true), (0, true), (0, true)])
      (Braid.closureOrientation (n := 2) [(0, true), (0, true), (0, true)]) p.1 p.2) ≠
      0}.Finite := by
    refine S.finite_toSet.subset fun p hp => ?_
    by_contra hpS
    have h0 := hS 0 p.1 p.2 hpS
    have h1 := hS 1 p.1 p.2 hpS
    have : Subsingleton (linkHomology n
        (Braid.closureDiagram (n := 2) [(0, true), (0, true), (0, true)])
        (Braid.closureOrientation (n := 2) [(0, true), (0, true), (0, true)]) p.1 p.2) :=
      inferInstanceAs (Subsingleton (_ × _))
    exact hp (finrank_zero_of_subsingleton (R := ℚ) (M := linkHomology n
      (Braid.closureDiagram (n := 2) [(0, true), (0, true), (0, true)])
      (Braid.closureOrientation (n := 2) [(0, true), (0, true), (0, true)]) p.1 p.2))
  apply AddMonoidAlgebra.ext
  ext j
  rw [coeff_gradedEulerChar_eq_finsum _ hfin j,
    finsum_negOnePow_finrank_linkHomology_closureDiagram,
    finsum_negOnePow_finrank_collapsedHHH_cube]
  have hT : ∀ c : ℤ, (∑ a ∈ Finset.range n, (T (2 * (a : ℤ) + 1 - n) : LaurentPolynomial ℤ)) *
      T c = ∑ a ∈ Finset.range n, (T (2 * (a : ℤ) + (c + 1 - n)) : LaurentPolynomial ℤ) := by
    intro c
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← T_add]
    congr 1
    ring
  have hR : (∑ a ∈ Finset.range n, (T (2 * (a : ℤ) + 1 - n) : LaurentPolynomial ℤ)) *
      (T (2 * (n : ℤ) - 2) + T (2 * (n : ℤ) + 2) - T (4 * (n : ℤ))) =
      (∑ a ∈ Finset.range n, (T (2 * (a : ℤ) + ((n : ℤ) - 1)) : LaurentPolynomial ℤ)) +
      (∑ a ∈ Finset.range n, (T (2 * (a : ℤ) + ((n : ℤ) + 3)) : LaurentPolynomial ℤ)) -
      ∑ a ∈ Finset.range n, (T (2 * (a : ℤ) + (3 * (n : ℤ) + 1)) : LaurentPolynomial ℤ) := by
    rw [mul_sub, mul_add, hT, hT, hT,
      show 2 * (n : ℤ) - 2 + 1 - n = (n : ℤ) - 1 by ring,
      show 2 * (n : ℤ) + 2 + 1 - n = (n : ℤ) + 3 by ring,
      show 4 * (n : ℤ) + 1 - n = 3 * (n : ℤ) + 1 by ring]
  rw [hR, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sum,
    AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
    Finsupp.finsetSum_apply, T_apply, sum_range_ite_two_mul_add]
  by_cases hpar : Odd (j + n)
  · simp only [hpar, if_true]
    rw [Int.odd_iff] at hpar
    split_ifs <;> omega
  · simp only [hpar, if_false]
    rw [Int.odd_iff] at hpar
    split_ifs <;> omega

end Trefoil

end Rasmussen
end KhovanovRozansky
