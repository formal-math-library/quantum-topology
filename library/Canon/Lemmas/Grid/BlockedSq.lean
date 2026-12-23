/-
The differentials of the associated graded grid complexes square to zero, with signs.
-/
import Canon.Grid.MinusHomology
import Canon.Lemmas.Grid.CountOpHomotopy
import Canon.Lemmas.Grid.DifferentialSq
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The square of the differentials counting rectangles without `X`

For a grid diagram `G`, the differentials of the associated graded objects of the grid complex
count the empty rectangles that contain no `X` (and no `O` of a set `Z` of columns). The pairs of
such rectangles cancel in pairs, and no thin annulus contributes, since every row and every
column contains an `X`. So these differentials square to zero: for a sign assignment over any
commutative ring, and for arbitrary signs when `2 = 0`.

## Main results

* `Grid.Diagram.blockedBoundary_comp_blockedBoundary`,
  `Grid.Diagram.blockedBoundary_comp_blockedBoundary_of_two_eq_zero`: the differential
  `Grid.Diagram.blockedBoundary` squares to zero.
* `Grid.Diagram.gradedDifferential_comp_gradedDifferential`,
  `Grid.Diagram.gradedDifferential_comp_gradedDifferential_of_two_eq_zero`: the differential
  `Grid.Diagram.gradedDifferential` squares to zero.
* `Grid.Diagram.nonempty_gridHomology_linearEquiv_homology`,
  `Grid.Diagram.nonempty_minusHomology_linearEquiv_homology`: grid homology and its minus version
  are homology of short complexes of modules in Mathlib's sense.
-/

open Finset

namespace Grid

/-- The homology of an endomorphism `d` with `d ∘ d = 0`, in the sense of `Grid.endHomology`, is
the homology, in Mathlib's sense, of the short complex `V ⟶ V ⟶ V` both of whose maps are `d`. -/
theorem nonempty_endHomology_linearEquiv_homology {R : Type*} [Ring R] {V : Type*}
    [AddCommGroup V] [Module R V] (d : V →ₗ[R] V) (h : d ∘ₗ d = 0) :
    Nonempty (endHomology d ≃ₗ[R]
      ((CategoryTheory.ShortComplex.moduleCatMk d d h).homology : ModuleCat R)) := by
  have e₁ : ((CategoryTheory.ShortComplex.moduleCatMk d d h).homology : ModuleCat R) ≃ₗ[R]
      (↥(LinearMap.ker d) ⧸ LinearMap.range (d.codRestrict (LinearMap.ker d)
        fun x => LinearMap.mem_ker.2 (LinearMap.congr_fun h x))) :=
    (CategoryTheory.ShortComplex.moduleCatMk d d h).moduleCatHomologyIso.toLinearEquiv
  have heq : LinearMap.range (d.codRestrict (LinearMap.ker d)
      fun x => LinearMap.mem_ker.2 (LinearMap.congr_fun h x)) =
      (LinearMap.range d).comap (LinearMap.ker d).subtype := by
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, Subtype.ext hy⟩
  exact ⟨(e₁.trans (Submodule.quotEquivOfEq _ _ heq)).symm⟩

/-- For an endomorphism `d` with `d ∘ d = 0` that maps the submodule `B` into the submodule `A`:
the elements of `A` killed by `d`, modulo the images of the elements of `B`, form the homology,
in Mathlib's sense, of the short complex `B ⟶ A ⟶ V` whose two maps are restrictions of `d`. -/
theorem nonempty_cyclesModBoundaries_linearEquiv_homology {R : Type*} [Ring R] {V : Type*}
    [AddCommGroup V] [Module R V] (d : V →ₗ[R] V) (h : d ∘ₗ d = 0) (A B : Submodule R V)
    (hBA : ∀ x ∈ B, d x ∈ A) :
    Nonempty (cyclesModBoundaries d A B ≃ₗ[R]
      ((CategoryTheory.ShortComplex.moduleCatMk (d.restrict hBA) (d.domRestrict A)
        (LinearMap.ext fun x => LinearMap.congr_fun h x)).homology : ModuleCat R)) := by
  have hz : ∀ x : ↥B, d.restrict hBA x ∈ LinearMap.ker (d.domRestrict A) := fun x =>
    LinearMap.mem_ker.2 (LinearMap.congr_fun h x)
  have e₁ : ((CategoryTheory.ShortComplex.moduleCatMk (d.restrict hBA) (d.domRestrict A)
      (LinearMap.ext fun x => LinearMap.congr_fun h x)).homology : ModuleCat R) ≃ₗ[R]
      (↥(LinearMap.ker (d.domRestrict A)) ⧸ LinearMap.range
        ((d.restrict hBA).codRestrict (LinearMap.ker (d.domRestrict A)) hz)) :=
    (CategoryTheory.ShortComplex.moduleCatMk (d.restrict hBA) (d.domRestrict A)
      (LinearMap.ext fun x => LinearMap.congr_fun h x)).moduleCatHomologyIso.toLinearEquiv
  let e : ↥(LinearMap.ker (d.domRestrict A)) ≃ₗ[R] ↥(LinearMap.ker d ⊓ A) :=
    { toFun := fun x => ⟨x.1.1, LinearMap.mem_ker.1 x.2, x.1.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.2⟩, LinearMap.mem_ker.2 y.2.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have heq : (LinearMap.range ((d.restrict hBA).codRestrict (LinearMap.ker (d.domRestrict A))
      hz)).map (e : ↥(LinearMap.ker (d.domRestrict A)) →ₗ[R] ↥(LinearMap.ker d ⊓ A)) =
      (B.map d).comap (LinearMap.ker d ⊓ A).subtype := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, hb⟩
      exact ⟨b.1, b.2, congrArg Subtype.val hb⟩
    · rintro ⟨b, hb, hby⟩
      exact ⟨_, ⟨⟨b, hb⟩, rfl⟩, Subtype.ext hby⟩
  exact ⟨(e₁.trans (Submodule.Quotient.equiv _ _ e heq)).symm⟩

namespace Diagram

variable {n : ℕ} (G : Diagram n)

section Sum

variable {M : Type*} [AddCommGroup M]

/-- The row above a horizontal circle contains an `X`. -/
theorem not_chainCond_zero_hAnnulus (Z : Finset (Fin n)) (i : Fin n) :
    ¬ G.ChainCond Z 0 (hAnnulus i (finRotate n i)) := fun h => by
  have h2 := congrFun ((G.chainCond_hAnnulus (G.two_le_of_column i) Z 0 i).1 h).1 (G.X.symm i)
  rw [Pi.single_eq_same] at h2
  exact zero_ne_one h2

/-- The column to the right of a vertical circle contains an `X`. -/
theorem not_chainCond_zero_vAnnulus (Z : Finset (Fin n)) (i : Fin n) :
    ¬ G.ChainCond Z 0 (vAnnulus i (finRotate n i)) := fun h => by
  have h2 := congrFun ((G.chainCond_vAnnulus (G.two_le_of_column i) Z 0 i).1 h).1 i
  rw [Pi.single_eq_same] at h2
  exact zero_ne_one h2

/-- The juxtaposition of two empty rectangles contains no `X` and no `O` of `Z` exactly when
both rectangles contain none. -/
theorem chainCond_zero_juxt (Z : Finset (Fin n)) (r₁ r₂ : EmptyRectB n) :
    G.ChainCond Z 0 (juxt r₁ r₂) ↔
      G.ChainCond Z 0 r₁.rect.chain ∧ G.ChainCond Z 0 r₂.rect.chain :=
  chainCond_add_zero (RectB.chain_eq_zero_or_eq_one _) (RectB.chain_eq_zero_or_eq_one _)

/-- For a sign assignment, the signed sum over the pairs of empty rectangles `r₁`, `r₂`, with `r₁`
starting at `x` and `r₂` starting where `r₁` ends, whose juxtaposition contains no `X` and no `O`
of `Z`, of any function of the juxtaposition and of the final state, vanishes. -/
theorem sum_juxt_chainCond_zero (S : SignAssignment n) (Z : Finset (Fin n))
    (F : (Fin n × Fin n → ℤ) → Equiv.Perm (Fin n) → M) (x : Equiv.Perm (Fin n)) :
    ∑ r₁ ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
      ∑ r₂ ∈ univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
        ((S.sign r₁ * S.sign r₂ : ℤˣ) : ℤ) •
          (if G.ChainCond Z 0 (juxt r₁ r₂) then F (juxt r₁ r₂) r₂.tgt else 0) = 0 := by
  rw [S.sum_juxt (fun ch z => if G.ChainCond Z 0 ch then F ch z else 0) x]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg (G.not_chainCond_zero_hAnnulus Z i), if_neg (G.not_chainCond_zero_vAnnulus Z i),
    sub_zero]

/-- In a group where `m + m = 0` for all `m`, the sum over the pairs of empty rectangles `r₁`,
`r₂`, with `r₁` starting at `x` and `r₂` starting where `r₁` ends, whose juxtaposition contains
no `X` and no `O` of `Z`, of any function of the juxtaposition and of the final state,
vanishes. -/
theorem sum_juxt_chainCond_zero_of_add_self (h2 : ∀ m : M, m + m = 0) (Z : Finset (Fin n))
    (F : (Fin n × Fin n → ℤ) → Equiv.Perm (Fin n) → M) (x : Equiv.Perm (Fin n)) :
    ∑ r₁ ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
      ∑ r₂ ∈ univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
        (if G.ChainCond Z 0 (juxt r₁ r₂) then F (juxt r₁ r₂) r₂.tgt else 0) = 0 := by
  rw [sum_juxt_of_add_self h2 (fun ch z => if G.ChainCond Z 0 ch then F ch z else 0) x]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg (G.not_chainCond_zero_hAnnulus Z i), if_neg (G.not_chainCond_zero_vAnnulus Z i),
    add_zero]

end Sum

variable (k : Type*) [CommRing k]

/-- The differential `Grid.Diagram.blockedBoundary` on a generator, as a sum over all the empty
rectangles starting at its grid state. -/
theorem blockedBoundary_single_eq_sum_ite (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n))
    (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) (a : k) :
    G.blockedBoundary k S Z (Finsupp.single g a) =
      ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = g.1),
        if G.ChainCond Z 0 r.rect.chain then
          Finsupp.single (r.tgt, g.2 + G.chainExponent r.rect.chain)
            (a * (((S r : ℤˣ) : ℤ) : k))
        else 0 := by
  unfold blockedBoundary
  rw [Finsupp.linearCombination_single, Finset.smul_sum, ← Finset.sum_filter,
    Finset.filter_filter]
  refine Finset.sum_congr ?_ fun r _ => ?_
  · ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ChainCond, funext_iff,
      Pi.zero_apply]
  · rw [Finsupp.smul_single, smul_eq_mul]
    rfl

/-- The square of the differential `Grid.Diagram.blockedBoundary` on a generator, as a sum over
the pairs of empty rectangles. -/
theorem blockedBoundary_blockedBoundary_single (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n))
    (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    G.blockedBoundary k S Z (G.blockedBoundary k S Z (Finsupp.single (x, m) 1)) =
      ∑ r₁ ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
        ∑ r₂ ∈ univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
          ((S r₁ * S r₂ : ℤˣ) : ℤ) •
            (if G.ChainCond Z 0 (juxt r₁ r₂) then
              (Finsupp.single (r₂.tgt, m + G.chainExponent (juxt r₁ r₂)) (1 : k) :
                (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)
            else 0) := by
  rw [blockedBoundary_single_eq_sum_ite, map_sum]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  by_cases h1 : G.ChainCond Z 0 r₁.rect.chain
  · rw [if_pos h1, blockedBoundary_single_eq_sum_ite]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    by_cases h2 : G.ChainCond Z 0 r₂.rect.chain
    · rw [if_pos h2, if_pos ((G.chainCond_zero_juxt Z r₁ r₂).2 ⟨h1, h2⟩), Finsupp.smul_single,
        zsmul_eq_mul]
      unfold juxt
      rw [chainExponent_add (RectB.chain_eq_zero_or_eq_one _) (RectB.chain_eq_zero_or_eq_one _),
        add_assoc]
      push_cast
      ring_nf
    · rw [if_neg h2, if_neg fun h => h2 ((G.chainCond_zero_juxt Z r₁ r₂).1 h).2, smul_zero]
  · rw [if_neg h1, map_zero]
    symm
    refine Finset.sum_eq_zero fun r₂ _ => ?_
    rw [if_neg fun h => h1 ((G.chainCond_zero_juxt Z r₁ r₂).1 h).1, smul_zero]

/-- **The differential of the associated graded grid complex squares to zero**, with the
variables of any set `Z` of columns set to zero, for a sign assignment and any commutative ring
of coefficients. -/
theorem blockedBoundary_comp_blockedBoundary (S : SignAssignment n) (Z : Finset (Fin n)) :
    G.blockedBoundary k S.sign Z ∘ₗ G.blockedBoundary k S.sign Z = 0 := by
  apply Finsupp.lhom_ext'
  rintro ⟨x, m⟩
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rw [blockedBoundary_blockedBoundary_single]
  exact G.sum_juxt_chainCond_zero S Z
    (fun ch z => Finsupp.single (z, m + G.chainExponent ch) (1 : k)) x

/-- **The differential of the associated graded grid complex squares to zero when `2 = 0` in
`k`**, with the variables of any set `Z` of columns set to zero and any choice of signs. -/
theorem blockedBoundary_comp_blockedBoundary_of_two_eq_zero (h2 : (2 : k) = 0)
    (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) :
    G.blockedBoundary k S Z ∘ₗ G.blockedBoundary k S Z = 0 := by
  have hM : ∀ m : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k, m + m = 0 := by
    intro m
    rw [← two_smul k m, h2, zero_smul]
  have hu : ∀ (u : ℤˣ) (m : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k),
      ((u : ℤˣ) : ℤ) • m = m := by
    intro u m
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · simpa using neg_eq_of_add_eq_zero_left (hM m)
  apply Finsupp.lhom_ext'
  rintro ⟨x, m⟩
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rw [blockedBoundary_blockedBoundary_single]
  simp only [hu]
  exact G.sum_juxt_chainCond_zero_of_add_self hM Z
    (fun ch z => Finsupp.single (z, m + G.chainExponent ch) (1 : k)) x

/-- The differential `Grid.Diagram.gradedDifferential` on a multiple `p · x` of a grid state, as
a sum over all the empty rectangles starting at `x`. -/
theorem gradedDifferential_single (S : EmptyRectB n → ℤˣ) (x : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin n) k) :
    G.gradedDifferential k S (Finsupp.single x p) =
      ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
        if G.ChainCond ∅ 0 r.rect.chain then
          Finsupp.single r.tgt
            (p * ((((S r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) * G.chainMonomial k r.rect.chain))
        else 0 := by
  unfold gradedDifferential
  rw [Finsupp.linearCombination_single, Finset.smul_sum, ← Finset.sum_filter,
    Finset.filter_filter]
  refine Finset.sum_congr ?_ fun r _ => ?_
  · ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ChainCond, funext_iff,
      Pi.zero_apply, Finset.notMem_empty, false_imp_iff, implies_true, and_true]
  · rw [Finsupp.smul_single, smul_eq_mul]
    rfl

/-- The square of the differential `Grid.Diagram.gradedDifferential` on a grid state, as a sum
over the pairs of empty rectangles. -/
theorem gradedDifferential_gradedDifferential_single (S : EmptyRectB n → ℤˣ)
    (x : Equiv.Perm (Fin n)) :
    G.gradedDifferential k S (G.gradedDifferential k S (Finsupp.single x 1)) =
      ∑ r₁ ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
        ∑ r₂ ∈ univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
          ((S r₁ * S r₂ : ℤˣ) : ℤ) •
            (if G.ChainCond ∅ 0 (juxt r₁ r₂) then
              (Finsupp.single r₂.tgt (G.chainMonomial k (juxt r₁ r₂)) :
                Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k)
            else 0) := by
  rw [gradedDifferential_single, map_sum]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  by_cases h1 : G.ChainCond ∅ 0 r₁.rect.chain
  · rw [if_pos h1, gradedDifferential_single]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    by_cases h2 : G.ChainCond ∅ 0 r₂.rect.chain
    · rw [if_pos h2, if_pos ((G.chainCond_zero_juxt ∅ r₁ r₂).2 ⟨h1, h2⟩), Finsupp.smul_single,
        zsmul_eq_mul, chainMonomial_juxt]
      congr 1
      push_cast
      ring
    · rw [if_neg h2, if_neg fun h => h2 ((G.chainCond_zero_juxt ∅ r₁ r₂).1 h).2, smul_zero]
  · rw [if_neg h1, map_zero]
    symm
    refine Finset.sum_eq_zero fun r₂ _ => ?_
    rw [if_neg fun h => h1 ((G.chainCond_zero_juxt ∅ r₁ r₂).1 h).1, smul_zero]

/-- **The differential of the associated graded object of the grid complex squares to zero**,
for a sign assignment and any commutative ring of coefficients. -/
theorem gradedDifferential_comp_gradedDifferential (S : SignAssignment n) :
    G.gradedDifferential k S.sign ∘ₗ G.gradedDifferential k S.sign = 0 := by
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rw [gradedDifferential_gradedDifferential_single]
  exact G.sum_juxt_chainCond_zero S ∅ (fun ch z => Finsupp.single z (G.chainMonomial k ch)) x

/-- **The differential of the associated graded object of the grid complex squares to zero when
`2 = 0` in `k`**, for any choice of signs. -/
theorem gradedDifferential_comp_gradedDifferential_of_two_eq_zero (h2 : (2 : k) = 0)
    (S : EmptyRectB n → ℤˣ) : G.gradedDifferential k S ∘ₗ G.gradedDifferential k S = 0 := by
  have hM : ∀ m : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k, m + m = 0 := by
    intro m
    have h2' : (2 : MvPolynomial (Fin n) k) = 0 := by
      rw [← map_ofNat (MvPolynomial.C (σ := Fin n) (R := k)) 2, h2, map_zero]
    rw [← two_smul (MvPolynomial (Fin n) k) m, h2', zero_smul]
  have hu : ∀ (u : ℤˣ) (m : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k),
      ((u : ℤˣ) : ℤ) • m = m := by
    intro u m
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · simpa using neg_eq_of_add_eq_zero_left (hM m)
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rw [gradedDifferential_gradedDifferential_single]
  simp only [hu]
  exact G.sum_juxt_chainCond_zero_of_add_self hM ∅
    (fun ch z => Finsupp.single z (G.chainMonomial k ch)) x

/-- The differential of the associated graded grid complex with the variables of the columns in
`Z` set to zero squares to zero, for all coefficients and all signs: it is the signed count of
rectangles for signs that can serve over `k`, and zero for the others. -/
theorem gridBoundary_comp_gridBoundary (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) :
    G.gridBoundary k S Z ∘ₗ G.gridBoundary k S Z = 0 := by
  unfold gridBoundary
  split_ifs with hS
  · rcases hS with h2 | ⟨T, rfl⟩
    · exact G.blockedBoundary_comp_blockedBoundary_of_two_eq_zero k h2 S Z
    · exact G.blockedBoundary_comp_blockedBoundary k T Z
  · exact LinearMap.zero_comp _

/-- The differential of the associated graded object of the grid complex squares to zero, for
all coefficients and all signs. -/
theorem minusDifferential_comp_minusDifferential (S : EmptyRectB n → ℤˣ) :
    G.minusDifferential k S ∘ₗ G.minusDifferential k S = 0 := by
  unfold minusDifferential
  split_ifs with hS
  · rcases hS with h2 | ⟨T, rfl⟩
    · exact G.gradedDifferential_comp_gradedDifferential_of_two_eq_zero k h2 S
    · exact G.gradedDifferential_comp_gradedDifferential k T
  · exact LinearMap.zero_comp _

/-- Grid homology in one bidegree is homology in Mathlib's sense: the homology of the short
complex formed by the chains of bidegree `(d + 1, s)`, the chains of bidegree `(d, s)` and all
chains, with the restrictions of the differential. -/
theorem nonempty_gridHomology_linearEquiv_homology (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n))
    (d : ℤ) (s : G.Component → ℚ) :
    ∃ (h₁ : ∀ v ∈ G.gradedPiece k Z (d + 1) s, G.gridBoundary k S Z v ∈ G.gradedPiece k Z d s)
      (h₂ : ((G.gridBoundary k S Z).domRestrict (G.gradedPiece k Z d s)).comp
        ((G.gridBoundary k S Z).restrict h₁) = 0),
      Nonempty (G.gridHomology k S Z d s ≃ₗ[k]
        ((CategoryTheory.ShortComplex.moduleCatMk
          (X₁ := ↥(G.gradedPiece k Z (d + 1) s)) (X₂ := ↥(G.gradedPiece k Z d s))
          ((G.gridBoundary k S Z).restrict h₁)
          ((G.gridBoundary k S Z).domRestrict (G.gradedPiece k Z d s)) h₂).homology :
          ModuleCat k)) :=
  ⟨fun _ hv => G.gridBoundary_mem_gradedPiece k S Z hv,
    LinearMap.ext fun x => LinearMap.congr_fun (G.gridBoundary_comp_gridBoundary k S Z) x,
    nonempty_cyclesModBoundaries_linearEquiv_homology _ (G.gridBoundary_comp_gridBoundary k S Z)
      _ _ _⟩

/-- The minus version of grid homology is homology in Mathlib's sense: the homology of the short
complex of modules over the polynomial ring both of whose maps are the differential. -/
theorem nonempty_minusHomology_linearEquiv_homology (S : EmptyRectB n → ℤˣ) :
    Nonempty (G.minusHomology k S ≃ₗ[MvPolynomial (Fin n) k]
      ((CategoryTheory.ShortComplex.moduleCatMk (G.minusDifferential k S)
        (G.minusDifferential k S) (G.minusDifferential_comp_minusDifferential k S)).homology :
        ModuleCat (MvPolynomial (Fin n) k))) :=
  nonempty_endHomology_linearEquiv_homology _ (G.minusDifferential_comp_minusDifferential k S)

end Diagram

end Grid
