import Canon.Lemmas.HigherFusion.Ribbon.Strata.Basic
import Mathlib.Analysis.Convex.StdSimplex

/-!
# The unzipped simplex

The cubes over the strata of the simplex map to the simplex.  The `k`-th coordinate of the image of
`u` is `u 0 * … * u (k - 1) * (1 - u k)`: the part of the mass that has come to the vertex `k` and
stays there.  The part of the cube where no coordinate is zero is mapped homeomorphically to the
stratum, and on the face towards a lower stratum the map is that of the lower cube.

## Main definitions

* `HigherFusion.Region.simplexPoint j`: the map of the cube over the stratum `j`.
* `HigherFusion.Region.stratum j`: the stratum `j`.
* `HigherFusion.Region.cubeStratum j`: the homeomorphism.
-/

open Set

noncomputable section

namespace HigherFusion.Region

/-- The part of the mass of the simplex that lies beyond the vertices before `k`, at a point of the
cube over a stratum. -/
def mass {j : ℕ} (u : Fin j → ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, if h : i < j then u ⟨i, h⟩ else 0

/-- The masses are those over a lower stratum on the face towards it. -/
theorem mass_lower {i j : ℕ} (h : i ≤ j) {u : Fin j → ℝ} (hu : u ∈ face i j) :
    mass (lower h u) = mass u := by
  funext k
  rcases le_or_gt k i with hk | hk
  · refine Finset.prod_congr rfl fun l hl => ?_
    have hl := (Finset.mem_range.1 hl).trans_le hk
    rw [dif_pos hl, dif_pos (hl.trans_le h)]
    rfl
  · refine (Finset.prod_eq_zero (Finset.mem_range.2 hk) (dif_neg (lt_irrefl i))).trans
      (Finset.prod_eq_zero (Finset.mem_range.2 hk) ?_).symm
    split_ifs with h'
    exacts [hu.2 h', rfl]

/-- Beyond the vertices up to `j` there is nothing over the stratum `j`. -/
theorem mass_of_lt {j k : ℕ} (u : Fin j → ℝ) (h : j < k) : mass u k = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.2 h) (dif_neg (lt_irrefl j))

/-- The masses do not increase. -/
theorem mass_succ_le {j : ℕ} {u : Fin j → ℝ} (hu : ∀ i, u i ∈ Icc 0 1) (k : ℕ) :
    mass u (k + 1) ≤ mass u k := by
  have h : ∀ i, (if h : i < j then u ⟨i, h⟩ else 0) ∈ Icc (0 : ℝ) 1 := fun i => by
    split_ifs
    exacts [hu _, ⟨le_rfl, zero_le_one⟩]
  rw [mass, Finset.prod_range_succ]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => (h i).1) (h k).2

/-- Over the open cube there is mass beyond all vertices before `j`. -/
theorem mass_pos {j : ℕ} {u : Fin j → ℝ} (hu : ∀ i, u i ∈ Ioc 0 1) {k : ℕ} (hk : k ≤ j) :
    0 < mass u k :=
  Finset.prod_pos fun i hi => by
    rw [dif_pos ((Finset.mem_range.1 hi).trans_le hk)]
    exact (hu _).1

/-- The masses depend continuously on the point of the cube. -/
theorem continuous_mass (j k : ℕ) : Continuous fun u : Fin j → ℝ => mass u k := by
  refine continuous_finsetProd _ fun i _ => ?_
  split_ifs
  exacts [continuous_apply _, continuous_const]

/-- The point of the simplex under a point of the cube over a stratum. -/
def simplexPoint {n : ℕ} (j : Fin (n + 1)) (u : {u : Fin j → ℝ // ∀ i, u i ∈ Icc 0 1}) :
    stdSimplex ℝ (Fin (n + 1)) :=
  ⟨fun k => mass u.1 k - mass u.1 (k + 1), fun k => sub_nonneg.2 (mass_succ_le u.2 k), by
    rw [Fin.sum_univ_eq_sum_range (fun k => mass u.1 k - mass u.1 (k + 1)) (n + 1),
      Finset.sum_range_sub', mass_of_lt u.1 j.2, sub_zero]
    rfl⟩

/-- The stratum `j` of the simplex: the points whose last coordinate that is not zero is the
`j`-th. -/
def stratum {n : ℕ} (j : Fin (n + 1)) : Set (stdSimplex ℝ (Fin (n + 1))) :=
  {s | 0 < s.1 j ∧ ∀ k, j < k → s.1 k = 0}

/-- The strata do not meet. -/
theorem eq_of_mem_stratum {n : ℕ} {i j : Fin (n + 1)} {s : stdSimplex ℝ (Fin (n + 1))}
    (hi : s ∈ stratum i) (hj : s ∈ stratum j) : i = j :=
  le_antisymm (not_lt.1 fun h => hi.1.ne' (hj.2 i h)) (not_lt.1 fun h => hj.1.ne' (hi.2 j h))

/-- The mass of a point of the simplex beyond the vertices before `i`. -/
def tailMass {n : ℕ} (s : stdSimplex ℝ (Fin (n + 1))) (i : ℕ) : ℝ :=
  ∑ k : Fin (n + 1), if i ≤ k then s.1 k else 0

section

variable {n : ℕ} (s : stdSimplex ℝ (Fin (n + 1)))

/-- The whole mass is `1`. -/
theorem tailMass_zero : tailMass s 0 = 1 := by
  simp only [tailMass, Nat.zero_le, if_true]
  exact s.2.2

/-- Beyond one vertex more there is less by its coordinate. -/
theorem tailMass_eq (i : Fin (n + 1)) : tailMass s i = s.1 i + tailMass s (i + 1) := by
  have h : ∀ k : Fin (n + 1), (if (i : ℕ) ≤ k then s.1 k else 0) =
      (if k = i then s.1 k else 0) + if (i : ℕ) + 1 ≤ k then s.1 k else 0 := fun k => by
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | simp
  simp only [tailMass, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

variable {s} {j : Fin (n + 1)}

/-- On the stratum `j` there is mass beyond all vertices before `j`. -/
theorem tailMass_pos (hs : s ∈ stratum j) {i : ℕ} (hi : i ≤ j) : 0 < tailMass s i :=
  Finset.sum_pos' (fun k _ => by split_ifs; exacts [s.2.1 k, le_rfl])
    ⟨j, Finset.mem_univ j, (if_pos hi).symm ▸ hs.1⟩

/-- On the stratum `j` there is nothing beyond the vertex `j`. -/
theorem tailMass_of_lt (hs : s ∈ stratum j) {i : ℕ} (hi : j < i) : tailMass s i = 0 :=
  Finset.sum_eq_zero fun k _ => by
    split_ifs with h
    exacts [hs.2 k (hi.trans_le h), rfl]

/-- The masses of the point of the simplex under a point of the cube. -/
theorem tailMass_simplexPoint (u : {u : Fin j → ℝ // ∀ i, u i ∈ Icc 0 1}) {i : ℕ} (hi : i ≤ n + 1) :
    tailMass (simplexPoint j u) i = mass u.1 i := by
  induction i with
  | zero => exact tailMass_zero _
  | succ i ih =>
    have h := tailMass_eq (simplexPoint j u) ⟨i, hi⟩
    have h' : (simplexPoint j u).1 ⟨i, hi⟩ = mass u.1 i - mass u.1 (i + 1) := rfl
    have h'' := ih (i.le_succ.trans hi)
    simp only at h
    linarith

/-- The part of the mass beyond the vertices before `i` that goes beyond `i`. -/
def share (j : Fin (n + 1)) (s : stdSimplex ℝ (Fin (n + 1))) (i : Fin j) : ℝ :=
  tailMass s (i + 1) / tailMass s i

/-- The masses are those of the shares. -/
theorem mass_share (hs : s ∈ stratum j) (k : ℕ) : mass (share j s) k = tailMass s k := by
  induction k with
  | zero => exact (tailMass_zero s).symm
  | succ k ih =>
    rcases lt_or_ge k j with hk | hk
    · rw [mass, Finset.prod_range_succ, dif_pos hk]
      change mass (share j s) k * _ = _
      rw [ih]
      exact mul_div_cancel₀ _ (tailMass_pos hs hk.le).ne'
    · have hk := Nat.lt_succ_of_le hk
      exact (mass_of_lt _ hk).trans (tailMass_of_lt hs hk).symm

/-- A point of the cube over a point of the stratum `j` has no coordinate that is zero. -/
theorem pos_of_mem_stratum {u : {u : Fin j → ℝ // ∀ i, u i ∈ Icc 0 1}}
    (hu : simplexPoint j u ∈ stratum j) (i : Fin j) : 0 < u.1 i := by
  refine lt_of_le_of_ne (u.2 i).1 fun h => hu.1.ne' ?_
  change mass u.1 j - mass u.1 (j + 1) = 0
  rw [mass_of_lt _ (Nat.lt_succ_self _), sub_zero]
  exact Finset.prod_eq_zero (Finset.mem_range.2 i.2) ((dif_pos i.2).trans h.symm)

/-- The mass of a point of the simplex is continuous. -/
theorem continuous_tailMass (i : ℕ) :
    Continuous fun s : stdSimplex ℝ (Fin (n + 1)) => tailMass s i := by
  refine continuous_finsetSum _ fun k _ => ?_
  split_ifs
  exacts [(continuous_apply k).comp' continuous_subtype_val, continuous_const]

variable (j) in
/-- The point of the simplex depends continuously on that of the cube. -/
theorem continuous_simplexPoint : Continuous (simplexPoint j) := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  exact ((continuous_mass j k).comp' continuous_subtype_val).sub
    ((continuous_mass j (k + 1)).comp' continuous_subtype_val)

variable (j) in
/-- The part of the cube over the stratum `j` where no coordinate is zero is this stratum. -/
def cubeStratum : {u : Fin j → ℝ // ∀ i, u i ∈ Ioc 0 1} ≃ₜ stratum j where
  toFun u := ⟨simplexPoint j ⟨u, fun i => Ioc_subset_Icc_self (u.2 i)⟩, by
    refine ⟨?_, fun k hk => ?_⟩
    · change 0 < mass u.1 j - mass u.1 (j + 1)
      rw [mass_of_lt _ (Nat.lt_succ_self _), sub_zero]
      exact mass_pos u.2 le_rfl
    · change mass u.1 k - mass u.1 (k + 1) = 0
      rw [mass_of_lt _ hk, mass_of_lt _ (Nat.lt_succ_of_lt hk), sub_zero]⟩
  invFun s := ⟨share j s, fun i => by
    have h := tailMass_eq s.1 ⟨i, i.2.trans j.2⟩
    have h' := s.1.2.1 ⟨i, i.2.trans j.2⟩
    have hi := tailMass_pos s.2 i.2.le
    exact ⟨div_pos (tailMass_pos s.2 i.2) hi,
      (div_le_one hi).2 (h.ge.trans' (le_add_of_nonneg_left h'))⟩⟩
  left_inv u := by
    refine Subtype.ext (funext fun i => ?_)
    have hi := i.2.trans j.2
    change tailMass (simplexPoint j _) (i + 1) / tailMass (simplexPoint j _) i = u.1 i
    rw [tailMass_simplexPoint _ hi, tailMass_simplexPoint _ hi.le, mass, Finset.prod_range_succ,
      dif_pos i.2]
    exact mul_div_cancel_left₀ _ (mass_pos u.2 i.2.le).ne'
  right_inv s := by
    refine Subtype.ext (Subtype.ext (funext fun k => ?_))
    change mass (share j s) k - mass (share j s) (k + 1) = _
    rw [mass_share s.2, mass_share s.2, tailMass_eq]
    exact add_sub_cancel_right _ _
  continuous_toFun := by
    exact Continuous.subtype_mk ((continuous_simplexPoint j).comp'
      (continuous_subtype_val.subtype_mk _)) _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact ((continuous_tailMass (i + 1)).comp' continuous_subtype_val).div
      ((continuous_tailMass i).comp' continuous_subtype_val) fun s => (tailMass_pos s.2 i.2.le).ne'

end

end HigherFusion.Region

end
