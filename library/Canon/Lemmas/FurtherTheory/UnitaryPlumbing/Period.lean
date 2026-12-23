/-
The colours of U(N) under translation by a period.
-/
import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.Unknot
import Mathlib.Tactic

/-!
# The fermion of U(N)

Moving one coordinate of a colour by the period `l = k + N` is the product with an invertible
colour of twist `(-1) ^ (k + 1)`.  In a coloured plumbing link it costs a sign, and none if the
colours follow a characteristic sublink.

## Main results

* `FurtherTheory.UnitaryPlumbing.unitarySMatrix_add_period`,
  `FurtherTheory.UnitaryPlumbing.unitaryTwist_add_period`: the sign of an entry and of a twist.
* `FurtherTheory.UnitaryPlumbing.linkValue_add_period`,
  `FurtherTheory.UnitaryPlumbing.linkValue_shift`: a coloured plumbing link.
* `FurtherTheory.UnitaryPlumbing.unitarySMatrix_fermion`,
  `FurtherTheory.UnitaryPlumbing.unitaryTwist_fermion`: the braiding and the twist of the fermion.
-/

noncomputable section

open Finset
open scoped Real

open ChernSimons

namespace FurtherTheory.UnitaryPlumbing

variable {N k : ℕ}

/-- The `S`-matrix is symmetric. -/
theorem unitarySMatrix_symm (N k : ℕ) (a b : Fin N → ℝ) :
    unitarySMatrix N k a b = unitarySMatrix N k b a := by
  unfold unitarySMatrix
  rw [← Matrix.det_transpose]
  congr 2
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  ring_nf

/-- Moving one coordinate of a row by `l` changes an entry by a sign. -/
theorem unitarySMatrix_add_period (hl : 0 < k + N) (a b : Fin N → ℝ) (i : Fin N) {D : ℤ}
    (hb : ∀ j, ∃ n : ℤ, b j = (D : ℝ) / 2 + n) :
    unitarySMatrix N k (Function.update a i (a i + ((k + N : ℕ) : ℝ))) b =
      (-1) ^ D * unitarySMatrix N k a b := by
  set L : ℂ := ((k + N : ℕ) : ℂ) with hL
  have hL0 : L ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  set M : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j =>
    Complex.exp (-(2 * π * Complex.I * ((a i : ℂ) * (b j : ℂ))) / L) with hM
  have hupd : (Matrix.of fun i' j : Fin N => Complex.exp (-(2 * π * Complex.I *
      ((Function.update a i (a i + ((k + N : ℕ) : ℝ)) i' : ℝ) * (b j : ℂ))) / L)) =
      Matrix.updateRow M i (((-1 : ℂ) ^ D) • M i) := by
    ext i' j
    rcases eq_or_ne i' i with rfl | hne
    · obtain ⟨n, hn⟩ := hb j
      have h1 : (-1 : ℂ) ^ D = Complex.exp ((D : ℂ) * (π * Complex.I)) := by
        rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
      simp only [Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, hM, Matrix.of_apply,
        Function.update_self, h1, ← Complex.exp_add]
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-(D + n), ?_⟩
      rw [hn]
      push_cast
      rw [← Nat.cast_add, ← hL]
      field_simp
      ring
    · simp [Matrix.updateRow_ne hne, Function.update_of_ne hne, hM]
  simp only [unitarySMatrix, ← hL, hupd, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, hM]
  ring

/-- Moving one coordinate by `l` changes the twist by a sign. -/
theorem unitaryTwist_add_period (hl : 0 < k + N) (a : Fin N → ℝ) (i : Fin N) {D : ℤ}
    (ha : ∃ n : ℤ, a i = (D : ℝ) / 2 + n) :
    unitaryTwist N k (Function.update a i (a i + ((k + N : ℕ) : ℝ))) =
      (-1) ^ (D + (k + N : ℕ)) * unitaryTwist N k a := by
  set L : ℂ := ((k + N : ℕ) : ℂ) with hL
  have hL0 : L ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  obtain ⟨n, hn⟩ := ha
  have hsum : (∑ j, ((Function.update a i (a i + ((k + N : ℕ) : ℝ)) j : ℝ) : ℂ) ^ 2) =
      (∑ j, (a j : ℂ) ^ 2) + (2 * (a i : ℂ) * L + L ^ 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => (a j : ℂ) ^ 2) (Finset.mem_univ i),
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
    simp only [Function.update_self, hL]
    push_cast
    ring
  rw [unitaryTwist, unitaryTwist, hsum, ← hL,
    show (-1 : ℂ) ^ (D + (k + N : ℕ)) = Complex.exp ((D + (k + N : ℕ) : ℤ) * (π * Complex.I)) by
      rw [Complex.exp_int_mul, Complex.exp_pi_mul_I],
    ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n, ?_⟩
  rw [hn]
  push_cast
  rw [← Nat.cast_add, ← hL]
  field_simp
  ring

/-- The coordinates of the vacuum are integers or half-integers. -/
theorem weylVector_half (N : ℕ) (j : Fin N) :
    ∃ n : ℤ, weylVector N j = (((N : ℤ) - 1 : ℤ) : ℝ) / 2 + n :=
  ⟨(j : ℤ) - ((N : ℤ) - 1), by rw [weylVector]; push_cast; ring⟩

/-- Moving one coordinate by `l` changes the quantum dimension by the sign `(-1) ^ (N - 1)`. -/
theorem unitaryDimension_add_period (hl : 0 < k + N) (a : Fin N → ℝ) (i : Fin N) :
    unitaryDimension N k (Function.update a i (a i + ((k + N : ℕ) : ℝ))) =
      (-1) ^ ((N : ℤ) - 1) * unitaryDimension N k a := by
  rw [unitaryDimension, unitaryDimension, unitarySMatrix_symm, unitarySMatrix_add_period hl _ _ i
    (weylVector_half N), unitarySMatrix_symm, mul_div_assoc]

/-- A row of the linking matrix applied to a vector. -/
theorem linkingMatrix_mulVec {s : ℕ} (Γ : Plumbing.Graph s) (c : Fin s → ℤ) (v : Fin s) :
    open Classical in Γ.linkingMatrix.mulVec c v = Γ.weight v * c v +
      ∑ u, if Γ.graph.Adj v u then c u else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, Plumbing.Graph.linkingMatrix, Matrix.of_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), if_pos rfl,
    ← Finset.add_sum_erase _ (fun u => if Γ.graph.Adj v u then c u else 0)
      (Finset.mem_univ v), if_neg (Γ.graph.irrefl (v := v)), zero_add]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [if_neg (Finset.ne_of_mem_erase hu).symm, ite_mul, one_mul, zero_mul]

/-- A degree counts the neighbours. -/
theorem degree_eq_sum {s : ℕ} (Γ : Plumbing.Graph s) (v : Fin s) :
    open Classical in (Γ.degree v : ℤ) = ∑ u, if Γ.graph.Adj v u then 1 else 0 := by
  classical
  rw [Plumbing.Graph.degree, Set.ncard_eq_toFinset_card', Finset.card_eq_sum_ones,
    Finset.sum_boole]
  simp only [SimpleGraph.neighborSet, Nat.cast_inj]
  rw [Finset.sum_const, smul_eq_mul, mul_one]
  exact congrArg Finset.card (Finset.ext fun u => Set.mem_toFinset.trans
    ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, fun h => (Finset.mem_filter.1 h).2⟩)

/-- Summing over the edges at a vertex. -/
theorem sum_edges_at {s : ℕ} (Γ : Plumbing.Graph s) (D : Fin s → ℤ) (v : Fin s) :
    open Classical in (∑ e ∈ univ.filter fun e : Fin s × Fin s => e.1 < e.2 ∧ Γ.graph.Adj e.1 e.2,
      if e.1 = v then D e.2 else if e.2 = v then D e.1 else 0) =
        ∑ u, if Γ.graph.Adj v u then D u else 0 := by
  classical
  have hsplit : ∀ e : Fin s × Fin s, (if e.1 < e.2 ∧ Γ.graph.Adj e.1 e.2 then
      (if e.1 = v then D e.2 else if e.2 = v then D e.1 else 0) else 0) =
      (if e.1 = v ∧ v < e.2 ∧ Γ.graph.Adj v e.2 then D e.2 else 0) +
        (if e.2 = v ∧ e.1 < v ∧ Γ.graph.Adj v e.1 then D e.1 else 0) := by
    rintro ⟨u, w⟩
    by_cases h1 : u = v
    · subst h1
      by_cases hw : w = u
      · subst hw; simp
      · simp [hw]
    · by_cases h2 : w = v
      · subst h2; simp [h1, Γ.graph.adj_comm u w]
      · simp [h1, h2]
  rw [Finset.sum_filter, Finset.sum_congr rfl fun e _ => hsplit e,
    Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm (γ := Fin s)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rcases lt_trichotomy v u with h | h | h
  · simp [h, lt_asymm h]
  · subst h; simp
  · simp [h, lt_asymm h]

/-- **A coloured plumbing link under the fermion**: moving a coordinate of the colour at `v` by `l`
costs the sign by which `c` fails to be characteristic there, at even `k`. -/
theorem linkValue_add_period (hl : 0 < k + N) {s : ℕ} (Γ : Plumbing.Graph s) (c : Fin s → ℤ)
    (α : Fin s → Fin N → ℝ)
    (hα : ∀ v i, ∃ n : ℤ, α v i = weylVector N i + ((((k : ℤ) + 1) * c v : ℤ) : ℝ) / 2 + n)
    (v : Fin s) (i : Fin N) :
    let β := Function.update α v (Function.update (α v) i (α v i + ((k + N : ℕ) : ℝ)))
    (∏ u, unitaryDimension N k (β u)) * unitaryLinkValue N k Γ β =
      (-1) ^ (((k : ℤ) + 1) * (Γ.linkingMatrix.mulVec c v + Γ.weight v)) *
        ((∏ u, unitaryDimension N k (α u)) * unitaryLinkValue N k Γ α) := by
  classical
  intro β
  have hne : ((-1 : ℂ)) ≠ 0 := neg_ne_zero.2 one_ne_zero
  set D : Fin s → ℤ := fun v => (N : ℤ) - 1 + ((k : ℤ) + 1) * c v with hD
  have hhalf : ∀ v j, ∃ n : ℤ, α v j = (D v : ℝ) / 2 + n := fun v j => by
    obtain ⟨n, hn⟩ := hα v j
    refine ⟨(j : ℤ) - ((N : ℤ) - 1) + n, ?_⟩
    rw [hn, hD, weylVector]
    push_cast
    ring
  have hβ : β v = Function.update (α v) i (α v i + ((k + N : ℕ) : ℝ)) := Function.update_self ..
  have hβ' : ∀ u, u ≠ v → β u = α u := fun u hu => Function.update_of_ne hu ..
  have hdim : ∏ u, unitaryDimension N k (β u) =
      (-1) ^ ((N : ℤ) - 1) * ∏ u, unitaryDimension N k (α u) := by
    rw [← mul_prod_erase _ _ (mem_univ v), ← mul_prod_erase _ (fun u => unitaryDimension N k (α u))
      (mem_univ v), prod_congr rfl fun u hu => by rw [hβ' u (ne_of_mem_erase hu)], hβ,
      unitaryDimension_add_period hl, mul_assoc]
  have hvert : (∏ u, unitaryDimension N k (β u) ^ (1 - (Γ.degree u : ℤ)) *
      unitaryTwist N k (β u) ^ Γ.weight u) =
        (-1) ^ (((N : ℤ) - 1) * (1 - Γ.degree v) + (D v + (k + N : ℕ)) * Γ.weight v) *
          ∏ u, unitaryDimension N k (α u) ^ (1 - (Γ.degree u : ℤ)) *
            unitaryTwist N k (α u) ^ Γ.weight u := by
    rw [← mul_prod_erase _ _ (mem_univ v), ← mul_prod_erase _ (fun u =>
      unitaryDimension N k (α u) ^ (1 - (Γ.degree u : ℤ)) * unitaryTwist N k (α u) ^ Γ.weight u)
      (mem_univ v), prod_congr rfl fun u hu => by rw [hβ' u (ne_of_mem_erase hu)], hβ,
      unitaryDimension_add_period hl, unitaryTwist_add_period hl _ i (hhalf v i), mul_zpow,
      mul_zpow, ← _root_.zpow_mul, ← _root_.zpow_mul, zpow_add₀ hne]
    ring
  set edges := univ.filter fun e : Fin s × Fin s => e.1 < e.2 ∧ Γ.graph.Adj e.1 e.2 with hedges
  have hedge : ∏ e ∈ edges, unitarySMatrix N k (β e.1) (β e.2) /
      unitarySMatrix N k (weylVector N) (weylVector N) =
        (-1) ^ (∑ u, if Γ.graph.Adj v u then D u else 0) * ∏ e ∈ edges,
          unitarySMatrix N k (α e.1) (α e.2) /
            unitarySMatrix N k (weylVector N) (weylVector N) := by
    rw [← sum_edges_at Γ D v, ← hedges, ← prod_zpow_eq hne, ← prod_mul_distrib]
    refine prod_congr rfl fun e he => ?_
    have hlt := (mem_filter.1 he).2.1
    split_ifs with h1 h2
    · rw [h1, hβ, hβ' e.2 (by rw [← h1]; exact hlt.ne'),
        unitarySMatrix_add_period hl _ _ i (hhalf e.2), mul_div_assoc]
    · rw [h2, hβ, hβ' e.1 h1, unitarySMatrix_symm,
        unitarySMatrix_add_period hl _ _ i (hhalf e.1), unitarySMatrix_symm, mul_div_assoc]
    · rw [hβ' _ h1, hβ' _ h2, zpow_zero, one_mul]
  have hsign : (-1 : ℂ) ^ ((N : ℤ) - 1) *
      (-1) ^ (((N : ℤ) - 1) * (1 - Γ.degree v) + (D v + (k + N : ℕ)) * Γ.weight v) *
      (-1) ^ (∑ u, if Γ.graph.Adj v u then D u else 0) =
        (-1) ^ (((k : ℤ) + 1) * (Γ.linkingMatrix.mulVec c v + Γ.weight v)) := by
    have hsum : (∑ u, if Γ.graph.Adj v u then D u else 0) = ((N : ℤ) - 1) * Γ.degree v +
        ((k : ℤ) + 1) * ∑ u, if Γ.graph.Adj v u then c u else 0 := by
      rw [degree_eq_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      split_ifs <;> simp [hD]
    rw [← zpow_add₀ hne, ← zpow_add₀ hne, hsum, linkingMatrix_mulVec,
      show (N : ℤ) - 1 + (((N : ℤ) - 1) * (1 - Γ.degree v) + (D v + (k + N : ℕ)) * Γ.weight v) +
        (((N : ℤ) - 1) * Γ.degree v + ((k : ℤ) + 1) * ∑ u, if Γ.graph.Adj v u then c u else 0) =
        ((k : ℤ) + 1) * (Γ.weight v * c v + (∑ u, if Γ.graph.Adj v u then c u else 0) +
          Γ.weight v) + 2 * (((N : ℤ) - 1) * (1 + Γ.weight v)) by
      simp only [hD]; push_cast; ring, zpow_add₀ hne, _root_.zpow_mul (-1 : ℂ) 2]
    norm_num
  rw [unitaryLinkValue, unitaryLinkValue, hdim, hvert]
  change _ * (_ * ∏ e ∈ edges, _) = _ * (_ * (_ * ∏ e ∈ edges, _))
  rw [hedge, ← hsign]
  ring

/-- Adding the fermion to the colour at one more vertex. -/
theorem linkValue_insert (hl : 0 < k + N) {s : ℕ} (Γ : Plumbing.Graph s) (c : Fin s → ℤ)
    (α : Fin s → Fin N → ℝ)
    (hα : ∀ v i, ∃ n : ℤ, α v i = weylVector N i + ((((k : ℤ) + 1) * c v : ℤ) : ℝ) / 2 + n)
    (i : Fin N) {v : Fin s} {T : Finset (Fin s)} (hv : v ∉ T) :
    let β := fun (T : Finset (Fin s)) v =>
      if v ∈ T then Function.update (α v) i (α v i + ((k + N : ℕ) : ℝ)) else α v
    (∏ u, unitaryDimension N k (β (insert v T) u)) * unitaryLinkValue N k Γ (β (insert v T)) =
      (-1) ^ (((k : ℤ) + 1) * (Γ.linkingMatrix.mulVec c v + Γ.weight v)) *
        ((∏ u, unitaryDimension N k (β T u)) * unitaryLinkValue N k Γ (β T)) := by
  intro β
  have hβv : β T v = α v := if_neg hv
  have hβα : ∀ v j, ∃ n : ℤ, β T v j =
      weylVector N j + ((((k : ℤ) + 1) * c v : ℤ) : ℝ) / 2 + n := fun v j => by
    obtain ⟨n, hn⟩ := hα v j
    by_cases hT : v ∈ T
    · rcases eq_or_ne j i with rfl | hj
      · refine ⟨n + (k + N : ℕ), ?_⟩
        simp only [β, hT, if_true, Function.update_self, hn]
        push_cast
        ring
      · exact ⟨n, by simp only [β, hT, if_true, Function.update_of_ne hj, hn]⟩
    · exact ⟨n, by simp only [β, hT, if_false, hn]⟩
  have he : β (insert v T) =
      Function.update (β T) v (Function.update (β T v) i (β T v i + ((k + N : ℕ) : ℝ))) := by
    funext u
    rcases eq_or_ne u v with rfl | hu
    · simp [β, hv]
    · simp [hu, β]
  rw [he]
  exact linkValue_add_period hl Γ c (β T) hβα v i

/-- For a characteristic sublink the fermion may be added to any colours. -/
theorem linkValue_shift (hl : 0 < k + N) {s : ℕ} (Γ : Plumbing.Graph s) (c : Fin s → ℤ)
    (hc : ∀ v, Γ.linkingMatrix.mulVec c v ≡ Γ.weight v [ZMOD 2]) (α : Fin s → Fin N → ℝ)
    (hα : ∀ v i, ∃ n : ℤ, α v i = weylVector N i + ((((k : ℤ) + 1) * c v : ℤ) : ℝ) / 2 + n)
    (i : Fin N) (T : Finset (Fin s)) :
    let β := fun v => if v ∈ T then Function.update (α v) i (α v i + ((k + N : ℕ) : ℝ)) else α v
    (∏ u, unitaryDimension N k (β u)) * unitaryLinkValue N k Γ β =
      (∏ u, unitaryDimension N k (α u)) * unitaryLinkValue N k Γ α := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert v T hv ih =>
    have heven : Even (Γ.linkingMatrix.mulVec c v + Γ.weight v) := by
      obtain ⟨t, ht⟩ := (hc v).symm.dvd
      exact ⟨Γ.weight v + t, by linarith⟩
    have h := linkValue_insert hl Γ c α hα i hv
    rw [(heven.mul_left _).neg_one_zpow] at h
    exact (h.trans (one_mul _)).trans ih

/-- Permuting the coordinates of a row changes an entry by the sign. -/
theorem unitarySMatrix_comp_perm (N k : ℕ) (a b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    unitarySMatrix N k (a ∘ σ) b = (Equiv.Perm.sign σ : ℤ) * unitarySMatrix N k a b := by
  have h := Matrix.det_permute σ (Matrix.of fun i j : Fin N =>
    Complex.exp (-(2 * π * Complex.I * ((a i : ℂ) * (b j : ℂ))) / ((k + N : ℕ) : ℂ)))
  rw [unitarySMatrix, unitarySMatrix, mul_left_comm, ← h]
  rfl

/-- The fermion `1^N ⊗ k` of `U(N)` at level `k`, the product of the determinant and the longest
row, in coordinates shifted by `ρ`. -/
def fermion (N k : ℕ) (i : Fin N) : ℝ :=
  weylVector N i + (1 + if (i : ℕ) + 1 = N then (k : ℝ) else 0)

/-- The fermion is the vacuum with one coordinate moved by `l`, in order. -/
theorem fermion_eq (n k : ℕ) : fermion (n + 1) k =
    Function.update (weylVector (n + 1)) 0 (weylVector (n + 1) 0 + ((k + (n + 1) : ℕ) : ℝ)) ∘
      finRotate (n + 1) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [fermion, weylVector]
    ring
  · have hj : (finRotate (n + 1)) j.castSucc = j.succ := by
      ext; simp
    rw [Function.comp_apply, hj, Function.update_of_ne (Fin.succ_ne_zero j)]
    simp [fermion, weylVector, j.isLt.ne]
    ring

/-- **The degree is the braiding with the fermion.** -/
theorem unitarySMatrix_fermion {N k : ℕ} (hN : 0 < N) {s : ℤ} {a : Fin N → ℝ}
    (ha : ∀ i, ∃ n : ℤ, a i = weylVector N i + ((((k : ℤ) + 1) * s : ℤ) : ℝ) / 2 + n) :
    unitarySMatrix N k (fermion N k) a =
      (-1) ^ (((k : ℤ) + 1) * s) * unitarySMatrix N k (weylVector N) a := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hne : ((-1 : ℂ)) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hhalf : ∀ j, ∃ m : ℤ, a j = (((n : ℤ) + ((k : ℤ) + 1) * s : ℤ) : ℝ) / 2 + m := fun j => by
    obtain ⟨m, hm⟩ := ha j
    refine ⟨(j : ℤ) - n + m, ?_⟩
    rw [hm, weylVector]
    push_cast
    ring
  rw [fermion_eq, unitarySMatrix_comp_perm, unitarySMatrix_add_period (by omega) _ _ _ hhalf,
    sign_finRotate, ← mul_assoc, zpow_add₀ hne, ← mul_assoc]
  congr 2
  push_cast
  rw [zpow_natCast, ← mul_pow]
  norm_num

/-- The twist of the fermion is `(-1) ^ (k + 1)`. -/
theorem unitaryTwist_fermion {N k : ℕ} (hN : 0 < N) :
    unitaryTwist N k (fermion N k) = (-1) ^ (k + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h := unitaryTwist_add_period (k := k) (N := n + 1) (by omega) (weylVector (n + 1)) 0
    (weylVector_half _ 0)
  have hθ : unitaryTwist (n + 1) k (weylVector (n + 1)) = 1 := by simp [unitaryTwist]
  have hperm : ∀ b : Fin (n + 1) → ℝ, unitaryTwist (n + 1) k (b ∘ finRotate (n + 1)) =
      unitaryTwist (n + 1) k b := fun b => by
    rw [unitaryTwist, unitaryTwist]
    congr 4
    exact Equiv.sum_comp (finRotate (n + 1)) fun i => (b i : ℂ) ^ 2
  rw [fermion_eq, hperm, h, hθ, mul_one,
    show (((n + 1 : ℕ) : ℤ) - 1 + ((k + (n + 1) : ℕ) : ℤ)) = ((2 * n + (k + 1) : ℕ) : ℤ) by
      push_cast; ring, zpow_natCast, pow_add, pow_mul]
  norm_num

end FurtherTheory.UnitaryPlumbing

end
