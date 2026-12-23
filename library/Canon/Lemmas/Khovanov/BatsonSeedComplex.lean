/-
The deformed complex of Batson and Seed: differential, degrees and filtration.
-/
import Canon.Lemmas.Khovanov.BatsonSeedDeformed
import Canon.Lemmas.Khovanov.DeformedFirstPage
import Canon.Lemmas.Khovanov.DeformedWeights
import Canon.Lemmas.Khovanov.Incidence

/-!
# The deformed complex of Batson and Seed

Elementary properties of the differential `d + d'` and of the filtration of Batson and Seed on a
planar diagram.

## Main results

* `KhovanovB.batsonSeedDifferential_comp_self`: the square is zero for a sign assignment.
* `KhovanovB.batsonSeedPerturbation_eq_sum_mixed`: only crossings between different components
  count; `KhovanovB.batsonSeedWeight_ne_zero`: for different weights all of them do.
* `KhovanovB.batsonSeedPerturbation_mem_bigradedCochains`: the bidegree `(-1, -2)` of `d'`.
* `KhovanovB.batsonSeedDifferential_mem_diagonal`: `d + d'` raises `h - q` by one.
* `KhovanovB.mem_batsonSeedFiltration_iff`, `KhovanovB.batsonSeedFiltration_antitone`,
  `KhovanovB.batsonSeedPerturbation_mem_batsonSeedFiltration`,
  `KhovanovB.exists_batsonSeedFiltration_bounds`: the filtration.
-/

namespace KhovanovB

open Diagram

variable {R : Type*} [CommRing R] {D : PD} (o : D.Orientation) (s : D.Crossing → ℤˣ)
  (w : D.Component → R)

/-- The perturbation is the sum over the crossings between different components. -/
theorem batsonSeedPerturbation_eq_sum_mixed :
    batsonSeedPerturbation R D s w =
      ∑ c ∈ Finset.univ.filter fun c => D.overComponent c ≠ D.underComponent c,
        batsonSeedWeight s w c • reverseEdgeMap R D c := by
  refine (Finset.sum_filter_of_ne fun c _ h => ?_).symm
  intro heq
  exact h (by rw [batsonSeedWeight, heq, sub_self, mul_zero, zero_smul])

/-- For pairwise different weights the coefficient of a crossing between different components is
not zero. -/
theorem batsonSeedWeight_ne_zero [NoZeroDivisors R] [Nontrivial R] (hw : Function.Injective w)
    {c : D.Crossing} (hc : D.overComponent c ≠ D.underComponent c) :
    batsonSeedWeight s w c ≠ 0 := by
  refine mul_ne_zero ?_ (sub_ne_zero.2 (hw.ne hc))
  rcases Int.units_eq_one_or (s c) with h | h <;> simp [h]

/-- The differential of Batson and Seed squares to zero for a sign assignment. -/
theorem batsonSeedDifferential_comp_self (hD : D.IsPlanar)
    (hs : ∀ d : D.Dart,
      s d.1 * s (D.edge d).1 = if D.isOver d = D.isOver (D.edge d) then -1 else 1) :
    batsonSeedDifferential R D s w ∘ₗ batsonSeedDifferential R D s w = 0 := by
  rw [batsonSeedDifferential_eq_deformedMatrix hD]
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply,
    Matrix.vecMul_vecMul, Matrix.submatrix_mul_equiv]
  unfold batsonSeedWeight
  rw [PD.deformedMatrix_circleOf_mul_self hD s hs w, Matrix.submatrix_zero, Pi.zero_def,
    Pi.zero_def]
  exact Matrix.vecMul_zero _

/-- A non-zero value of the perturbation comes from a generator of homological degree one more
and of quantum degree two more. -/
theorem exists_of_batsonSeedPerturbation_ne_zero (hD : D.IsPlanar) {f : EnhancedState D → R}
    {y : EnhancedState D} (hy : batsonSeedPerturbation R D s w f y ≠ 0) :
    ∃ x, f x ≠ 0 ∧ y.homologicalDegree o = x.homologicalDegree o - 1 ∧
      y.quantumDegree o = x.quantumDegree o - 2 := by
  simp only [batsonSeedPerturbation, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, reverseEdgeMap, Matrix.vecMulLinear_apply, Matrix.vecMul,
    dotProduct, Matrix.of_apply] at hy
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hc)
  refine ⟨x, left_ne_zero_of_mul hx, ?_⟩
  rw [edgeIncidence_reverse_eq_reverseEntry hD] at hx
  obtain ⟨hh, hq⟩ := CubeCommutes.degree_of_reverseEntry_ne_zero D.circleOf_surjective
    (CubeCommutes.mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) fun st c hc => hD.circleOf_merge_or_split st c hc)
    (c := c) (x := EnhancedState.equivSigma D x) (y := EnhancedState.equivSigma D y)
    fun h0 => right_ne_zero_of_mul hx (by rw [h0, mul_zero, Int.cast_zero])
  rw [homologicalDegree_eq_height, homologicalDegree_eq_height, quantumDegree_eq_qDegree,
    quantumDegree_eq_qDegree, hh, hq]
  constructor <;> ring

/-- Khovanov's differential has bidegree `(1, 0)`. -/
theorem differential_mem_bigradedCochains (hD : D.IsPlanar) (i j : ℤ) :
    bigradedCochains R D o i j ≤
      (bigradedCochains R D o (i + 1) j).comap (differential R D) := by
  intro f hf
  rw [Submodule.mem_comap, mem_bigradedCochains_iff]
  intro y hy
  obtain ⟨x, hx, h1, h2⟩ := exists_of_differential_ne_zero hD o hy
  obtain ⟨h3, h4⟩ := (mem_bigradedCochains_iff o).1 hf x hx
  exact ⟨by omega, by omega⟩

/-- The perturbation has bidegree `(-1, -2)`. -/
theorem batsonSeedPerturbation_mem_bigradedCochains (hD : D.IsPlanar) (i j : ℤ) :
    bigradedCochains R D o i j ≤
      (bigradedCochains R D o (i - 1) (j - 2)).comap (batsonSeedPerturbation R D s w) := by
  intro f hf
  rw [Submodule.mem_comap, mem_bigradedCochains_iff]
  intro y hy
  obtain ⟨x, hx, h1, h2⟩ := exists_of_batsonSeedPerturbation_ne_zero o s w hD hy
  obtain ⟨h3, h4⟩ := (mem_bigradedCochains_iff o).1 hf x hx
  exact ⟨by omega, by omega⟩

/-- The chains of one bidegree are those of the bracket in the shifted height and degree. -/
theorem bigradedCochains_eq_shiftedBracketPiece (i j : ℤ) :
    bigradedCochains R D o i j = bracketPiece R D
      (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
      (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
        2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card) := by
  ext f
  rw [mem_bigradedCochains_iff]
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  rw [homologicalDegree_eq_height, quantumDegree_eq_qDegree, ← height_eq_cube, ← qDegree_eq_cube]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The differential of Batson and Seed raises the difference of the homological and the quantum
degree by one. -/
theorem batsonSeedDifferential_mem_diagonal (hD : D.IsPlanar) (k : ℤ) :
    (⨆ (i : ℤ) (j : ℤ) (_ : i - j = k), bigradedCochains R D o i j) ≤
      (⨆ (i : ℤ) (j : ℤ) (_ : i - j = k + 1), bigradedCochains R D o i j).comap
        (batsonSeedDifferential R D s w) := by
  refine iSup_le fun i => iSup_le fun j => iSup_le fun hij f hf => ?_
  rw [Submodule.mem_comap, batsonSeedDifferential, LinearMap.add_apply]
  refine add_mem ?_ ?_
  · exact Submodule.mem_iSup_of_mem (i + 1) (Submodule.mem_iSup_of_mem j
      (Submodule.mem_iSup_of_mem (by omega) (differential_mem_bigradedCochains o hD i j hf)))
  · exact Submodule.mem_iSup_of_mem (i - 1) (Submodule.mem_iSup_of_mem (j - 2)
      (Submodule.mem_iSup_of_mem (by omega)
        (batsonSeedPerturbation_mem_bigradedCochains o s w hD i j hf)))

/-- The differential of Batson and Seed keeps the steps `q ≤ p`, and there it differs from
Khovanov's differential by a map into the steps `q ≤ p - 1`. -/
theorem batsonSeedDifferential_mem_quantumStep (hD : D.IsPlanar) (p : ℤ) :
    ∀ x ∈ ⨆ (j : ℤ) (_ : j ≤ p), quantumGrading R D o j,
      batsonSeedDifferential R D s w x ∈ (⨆ (j : ℤ) (_ : j ≤ p), quantumGrading R D o j) ∧
        batsonSeedDifferential R D s w x - differential R D x ∈
          ⨆ (j : ℤ) (_ : j ≤ p - 1), quantumGrading R D o j := by
  intro f hf
  have hq := (mem_iSup_quantumGrading_iff o (P := fun j => j ≤ p)).1 hf
  have h1 : batsonSeedPerturbation R D s w f ∈ ⨆ (j : ℤ) (_ : j ≤ p - 1),
      quantumGrading R D o j := (mem_iSup_quantumGrading_iff o).2 fun y hy => by
    obtain ⟨x, hx, -, h2⟩ := exists_of_batsonSeedPerturbation_ne_zero o s w hD hy
    have := hq x hx
    omega
  rw [batsonSeedDifferential, LinearMap.add_apply, add_sub_cancel_left]
  refine ⟨add_mem ((mem_iSup_quantumGrading_iff o).2 fun y hy => ?_)
    ((mem_iSup_quantumGrading_iff o).2 fun y hy => ?_), h1⟩
  · obtain ⟨x, hx, -, h2⟩ := exists_of_differential_ne_zero hD o hy
    have := hq x hx
    omega
  · obtain ⟨x, hx, -, h2⟩ := exists_of_batsonSeedPerturbation_ne_zero o s w hD hy
    have := hq x hx
    omega

/-- The step `-p` of the filtration, written with `-2 p`: the form in which the pages read it. -/
theorem batsonSeedFiltration_neg_apply (p : ℤ) : batsonSeedFiltration R D o (-p) =
    ⨆ (j : ℤ) (_ : j - (Fintype.card D.Component : ℤ) ≤ -2 * p), quantumGrading R D o j := by
  simp only [batsonSeedFiltration, mul_neg, neg_mul]

/-- A chain lies in the step `-p` of the filtration exactly when all its generators have a
quantum degree of at most the number of components minus `2 p`. -/
theorem mem_batsonSeedFiltration_iff {p : ℤ} {f : EnhancedState D → R} :
    f ∈ batsonSeedFiltration R D o (-p) ↔
      ∀ x, f x ≠ 0 → x.quantumDegree o - (Fintype.card D.Component : ℤ) ≤ -2 * p := by
  rw [batsonSeedFiltration_neg_apply]
  exact mem_iSup_quantumGrading_iff o

/-- Read at `-p` the filtration decreases. -/
theorem batsonSeedFiltration_antitone : Antitone (fun p => batsonSeedFiltration R D o (-p)) :=
  fun p q hpq f hf => (mem_batsonSeedFiltration_iff o).2 fun x hx => by
    have := (mem_batsonSeedFiltration_iff o).1 hf x hx
    omega

/-- Khovanov's differential keeps the steps. -/
theorem differential_mem_batsonSeedFiltration (hD : D.IsPlanar) (p : ℤ) :
    batsonSeedFiltration R D o (-p) ≤ (batsonSeedFiltration R D o (-p)).comap (differential R D) :=
  fun f hf => (mem_batsonSeedFiltration_iff o).2 fun y hy => by
    obtain ⟨x, hx, -, h2⟩ := exists_of_differential_ne_zero hD o hy
    have := (mem_batsonSeedFiltration_iff o).1 hf x hx
    omega

/-- The perturbation lowers the steps by one. -/
theorem batsonSeedPerturbation_mem_batsonSeedFiltration (hD : D.IsPlanar) (p : ℤ) :
    batsonSeedFiltration R D o (-p) ≤
      (batsonSeedFiltration R D o (-(p + 1))).comap (batsonSeedPerturbation R D s w) :=
  fun f hf => (mem_batsonSeedFiltration_iff o).2 fun y hy => by
    obtain ⟨x, hx, -, h2⟩ := exists_of_batsonSeedPerturbation_ne_zero o s w hD hy
    have := (mem_batsonSeedFiltration_iff o).1 hf x hx
    omega

/-- The differential keeps the steps. -/
theorem batsonSeedDifferential_mem_batsonSeedFiltration (hD : D.IsPlanar) (p : ℤ) :
    batsonSeedFiltration R D o (-p) ≤
      (batsonSeedFiltration R D o (-p)).comap (batsonSeedDifferential R D s w) := fun f hf => by
  rw [Submodule.mem_comap, batsonSeedDifferential, LinearMap.add_apply]
  exact add_mem (differential_mem_batsonSeedFiltration o hD p hf)
    (batsonSeedFiltration_antitone o (by omega : p ≤ p + 1)
      (batsonSeedPerturbation_mem_batsonSeedFiltration o s w hD p hf))

/-- The filtration has finite length. -/
theorem exists_batsonSeedFiltration_bounds :
    ∃ p₀ p₁ : ℤ, (∀ p ≤ p₀, batsonSeedFiltration R D o (-p) = ⊤) ∧
      ∀ p ≥ p₁, batsonSeedFiltration R D o (-p) = ⊥ := by
  obtain ⟨lo, hlo⟩ := (Set.finite_range fun x : EnhancedState D => x.quantumDegree o).bddBelow
  obtain ⟨hi, hhi⟩ := (Set.finite_range fun x : EnhancedState D => x.quantumDegree o).bddAbove
  refine ⟨min 0 ((Fintype.card D.Component : ℤ) - hi),
    max 0 ((Fintype.card D.Component : ℤ) - lo + 1),
    fun p hp => eq_top_iff.2 fun f _ => (mem_batsonSeedFiltration_iff o).2 fun x _ => ?_,
    fun p hp => eq_bot_iff.2 fun f hf => ?_⟩
  · have : x.quantumDegree o ≤ hi := hhi ⟨x, rfl⟩
    omega
  · rw [Submodule.mem_bot]
    funext x
    by_contra hx
    have : lo ≤ x.quantumDegree o := hlo ⟨x, rfl⟩
    have := (mem_batsonSeedFiltration_iff o).1 hf x hx
    omega

end KhovanovB
