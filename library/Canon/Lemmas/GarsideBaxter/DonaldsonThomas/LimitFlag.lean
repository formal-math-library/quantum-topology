import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.InvariantFlag
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The opposite invariant flag of a triangular matrix and its limit

An upper triangular matrix with distinct diagonal entries has one upper unitriangular matrix of
eigenvectors, and one invariant flag opposite to the standard flag.  When each diagonal entry
becomes small against the later ones, the eigenvectors tend to the limit of the columns divided by
their diagonal entries.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.eigenMatrix`: the unitriangular matrix of eigenvectors.

## Main statements

* `GarsideBaxter.DonaldsonThomas.mul_eigenMatrix`: the columns are eigenvectors.
* `GarsideBaxter.DonaldsonThomas.mk_eq_of_invariant`: the opposite invariant flag.
* `GarsideBaxter.DonaldsonThomas.tendsto_eigenMatrix`: the limit.
-/

open scoped MatrixGroups
open Filter Topology Matrix FockGoncharov HigherTeichmuller

namespace GarsideBaxter.DonaldsonThomas

variable {K : Type*} [Field K] {m : ℕ}

/-- The `i`-th entry of the eigenvector with last entry `1` at `j` of a triangular matrix. -/
def eigenEntry (M : Matrix (Fin m) (Fin m) K) (j i : Fin m) : K :=
  if i = j then 1 else
    (∑ k ∈ (Finset.Ioc i j).attach, M i k * eigenEntry M j k) / (M j j - M i i)
termination_by m - (i : ℕ)
decreasing_by
  have h := (Finset.mem_Ioc.1 k.2).1
  have := k.1.isLt
  have := i.isLt
  have := Fin.lt_def.1 h
  omega

/-- The upper unitriangular matrix of eigenvectors. -/
def eigenMatrix (M : Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => eigenEntry M j i

/-- The recursion of the entries from the diagonal upwards. -/
theorem eigenMatrix_apply (M : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    eigenMatrix M i j = if i = j then 1 else
      (∑ k ∈ Finset.Ioc i j, M i k * eigenMatrix M k j) / (M j j - M i i) := by
  simp only [eigenMatrix, Matrix.of_apply]
  rw [eigenEntry, Finset.sum_attach _ fun k => M i k * eigenEntry M j k]

/-- The diagonal entries are `1`. -/
theorem eigenMatrix_self (M : Matrix (Fin m) (Fin m) K) (i : Fin m) : eigenMatrix M i i = 1 := by
  simp [eigenMatrix_apply M i i]

/-- The entries below the diagonal are `0`. -/
theorem eigenMatrix_of_lt (M : Matrix (Fin m) (Fin m) K) {i j : Fin m} (h : j < i) :
    eigenMatrix M i j = 0 := by
  rw [eigenMatrix_apply, if_neg h.ne', Finset.Ioc_eq_empty h.not_gt]
  simp

/-- The product of two triangular matrices, entrywise. -/
theorem mul_apply_of_triangular {A B : Matrix (Fin m) (Fin m) K} (hA : A.BlockTriangular id)
    (hB : ∀ i j, j < i → B i j = 0) (i j : Fin m) :
    (A * B) i j = if i ≤ j then A i i * B i j + ∑ k ∈ Finset.Ioc i j, A i k * B k j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [← Finset.sum_subset (Finset.subset_univ (Finset.Icc i j)) fun k _ hk => ?_,
      Finset.Icc_eq_cons_Ioc h, Finset.sum_cons]
    rcases lt_or_ge k i with hki | hki
    · rw [hA hki, zero_mul]
    · rw [hB k j (lt_of_not_ge fun hkj => hk (Finset.mem_Icc.2 ⟨hki, hkj⟩)), mul_zero]
  · refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k i with hki | hki
    · rw [hA hki, zero_mul]
    · rw [hB k j ((lt_of_not_ge h).trans_le hki), mul_zero]

variable {M : Matrix (Fin m) (Fin m) K}

/-- The columns are eigenvectors. -/
theorem mul_eigenMatrix (hM : M.BlockTriangular id) (hd : ∀ i j, i < j → M i i ≠ M j j) :
    M * eigenMatrix M = eigenMatrix M * diagonal fun i => M i i := by
  ext i j
  rw [mul_apply_of_triangular hM (fun _ _ => eigenMatrix_of_lt M), Matrix.mul_diagonal]
  rcases lt_trichotomy i j with h | rfl | h
  · have hne : M j j - M i i ≠ 0 := sub_ne_zero.2 (hd i j h).symm
    have hval := eigenMatrix_apply M i j
    rw [if_neg h.ne, eq_div_iff hne] at hval
    rw [if_pos h.le, ← hval]
    ring
  · simp [eigenMatrix_self]
  · simp [eigenMatrix_of_lt M h, h.not_ge]

/-- **The opposite invariant flag**: a flag in relative position the longest element to the
standard one that the triangular `g` fixes is spanned by the eigenvectors, the last first. -/
theorem mk_eq_of_invariant {g : GL (Fin m) K}
    (hg : (g : Matrix (Fin m) (Fin m) K).BlockTriangular id)
    (hd : ∀ i j, i < j →
      (g : Matrix (Fin m) (Fin m) K) i i ≠ (g : Matrix (Fin m) (Fin m) K) j j)
    {G : Flag K m}
    (hpos : HasRelativePosition (QuotientGroup.mk 1) G Fin.revPerm)
    (hfix : (Matrix.ProjGenLinGroup.mk g : PGL(m, K)) • G = G) :
    ∃ v : GL (Fin m) K, (v : Matrix (Fin m) (Fin m) K) =
        (eigenMatrix (g : Matrix (Fin m) (Fin m) K)).submatrix id Fin.revPerm ∧
      G = QuotientGroup.mk v := by
  set E := eigenMatrix (g : Matrix (Fin m) (Fin m) K)
  have hE : E.BlockTriangular id := fun _ _ h => eigenMatrix_of_lt _ h
  let e : GL (Fin m) K := GeneralLinearGroup.mkOfDetNeZero E (by
    rw [det_of_isUpperTriangular hE]
    simp [E, eigenMatrix_self])
  have hreg : IsRegularAt (ProjGenLinGroup.mk g) ((1 : GL (Fin m) K) : Flag K m) :=
    ⟨1, g, rfl, rfl, by rw [inv_one, one_mul, mul_one]; exact hg, fun i j h => by
      rcases lt_trichotomy i j with h' | h' | h'
      · exact absurd (by simpa using h) (hd i j h')
      · exact h'
      · exact absurd (by simpa using h.symm) (hd j i h')⟩
  have he : ((1 : GL (Fin m) K) : Flag K m) = (e : Flag K m) :=
    QuotientGroup.eq.2 (by rw [inv_one, one_mul]; exact hE)
  have hdiag : ((e⁻¹ * g * e : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      diagonal fun i => (g : Matrix (Fin m) (Fin m) K) i i := by
    rw [mul_assoc, Units.val_mul, Units.val_mul, show (g : Matrix (Fin m) (Fin m) K) *
      (e : Matrix (Fin m) (Fin m) K) = E * _ from mul_eigenMatrix hg hd]
    exact Units.inv_mul_cancel_left e _
  refine ⟨e * permGL Fin.revPerm, mul_permGL e _,
    (existsUnique_fixed_relativePosition hreg Fin.revPerm).unique ⟨hfix, hpos⟩
      ⟨smul_mk_eq_iff.2 ?_, e, e * permGL Fin.revPerm, he.symm, rfl, mul_permGL e _⟩⟩
  rw [show (e * permGL Fin.revPerm)⁻¹ * g * (e * permGL Fin.revPerm) =
    (permGL Fin.revPerm)⁻¹ * (e⁻¹ * g * e) * permGL Fin.revPerm by group]
  show Matrix.BlockTriangular _ id
  rw [permGL_conj_diagonal Fin.revPerm hdiag]
  exact blockTriangular_diagonal _

/-- Diagonal entries that become small against the later ones are eventually distinct. -/
theorem eventually_diag_ne {α : Type*} {l : Filter α} {M : α → Matrix (Fin m) (Fin m) ℝ}
    (hne : ∀ᶠ a in l, ∀ j, M a j j ≠ 0)
    (hratio : ∀ i j, i < j → Tendsto (fun a => M a i i / M a j j) l (𝓝 0)) :
    ∀ᶠ a in l, ∀ i j, i < j → M a i i ≠ M a j j := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  by_cases h : i < j
  · filter_upwards [hne, (hratio i j h).eventually_ne zero_ne_one] with a ha h1 _ he
    exact h1 (by rw [he, div_self (ha j)])
  · exact Eventually.of_forall fun a hij => absurd hij h

/-- **The limit of the eigenvectors.** -/
theorem tendsto_eigenMatrix {α : Type*} {l : Filter α} {M : α → Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} (hne : ∀ᶠ a in l, ∀ j, M a j j ≠ 0)
    (hratio : ∀ i j, i < j → Tendsto (fun a => M a i i / M a j j) l (𝓝 0))
    (hU : ∀ i j, i < j → Tendsto (fun a => M a i j / M a j j) l (𝓝 (U i j)))
    (i j : Fin m) (hij : i < j) :
    Tendsto (fun a => eigenMatrix (M a) i j) l (𝓝 (U i j)) := by
  suffices h : ∀ n : ℕ, ∀ i : Fin m, m - (i : ℕ) ≤ n → i < j →
      Tendsto (fun a => eigenMatrix (M a) i j) l (𝓝 (U i j)) from h _ i le_rfl hij
  intro n
  induction n with
  | zero => intro i hi; have := i.isLt; omega
  | succ n ih =>
    intro i hi hij
    have hden : Tendsto (fun a => 1 - M a i i / M a j j) l (𝓝 1) := by
      simpa using (hratio i j hij).const_sub 1
    have hterm : ∀ k ∈ Finset.Ioc i j, Tendsto (fun a => M a i k * eigenMatrix (M a) k j / M a j j)
        l (𝓝 (if k = j then U i j else 0)) := by
      intro k hk
      obtain ⟨hik, hkj⟩ := Finset.mem_Ioc.1 hk
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · simpa [eigenMatrix_self] using hU i k hik
      · have hk' : m - (k : ℕ) ≤ n := by
          have := Fin.lt_def.1 hik
          have := k.isLt
          omega
        have h := ((hU i k hik).mul (hratio k j hlt)).mul (ih k hk' hlt)
        rw [mul_zero, zero_mul] at h
        rw [if_neg hlt.ne]
        refine h.congr' ?_
        filter_upwards [hne] with a ha
        field_simp [ha k, ha j]
    have h := (tendsto_finsetSum _ hterm).div hden one_ne_zero
    rw [Finset.sum_ite_eq' (Finset.Ioc i j) j, if_pos (Finset.mem_Ioc.2 ⟨hij, le_rfl⟩),
      div_one] at h
    refine h.congr' ?_
    filter_upwards [hne] with a ha
    rw [eigenMatrix_apply, if_neg hij.ne, Pi.div_apply, ← Finset.sum_div,
      one_sub_div (ha j), div_div_div_cancel_right₀ (ha j)]

end GarsideBaxter.DonaldsonThomas
