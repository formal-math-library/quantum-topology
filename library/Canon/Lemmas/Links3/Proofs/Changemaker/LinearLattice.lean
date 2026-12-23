import Canon.Lemmas.Greene.LinearLattice
import Canon.Published3.Changemaker.LinearLattice
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Sums of linear lattices

Some proofs present a sum of linear lattices on the positions `0, …, N`, some of which are gaps:
the runs of positions between gaps are the generators of the summands. The lattices with their
pairings are, up to isometry, the official sums of linear lattices whose weights are at least two.

## Main results

* `Published3.Links.LinearLattice.coordEquiv`: the lattice in the coordinates of its generators.
* `Published3.Links.LinearLattice.form_coordEquiv`: the pairing has the official matrix.
* `Published3.Links.LinearLattice.exists_linearLatticeSum`: all data give such a sum.
* `Published3.Links.LinearLattice.exists_linearLatticeData`: all such sums come from data.
-/

open Function Matrix

noncomputable section

namespace Published3.Links.LinearLattice

open Greene Greene.LinearLatticeData

variable (D : LinearLatticeData) {ι : Type*} {p : ι → ℕ}

/-- **The lattice.** If `p` numbers the positions of the generators, the vectors of the lattice have
one integer coordinate for each generator. -/
def coordEquiv (hp : Injective p) (hr : ∀ j, j ∈ Set.range p ↔ ¬ D.gap j ∧ j < D.length) :
    (ι → ℤ) ≃ₗ[ℤ] D.lattice where
  toFun x := ⟨extend p x 0, fun j hj => extend_apply' _ _ _ fun h =>
    hj.elim ((hr j).1 h).1 ((hr j).1 h).2.not_ge⟩
  map_add' x y := Subtype.ext (map_add (ExtendByZero.linearMap ℤ p) x y)
  map_smul' c x := Subtype.ext (map_smul (ExtendByZero.linearMap ℤ p) c x)
  invFun y i := (y : ℕ → ℤ) (p i)
  left_inv x := funext fun i => hp.extend_apply x 0 i
  right_inv y := Subtype.ext (funext fun j => by
    by_cases h : j ∈ Set.range p
    · obtain ⟨i, rfl⟩ := h
      exact hp.extend_apply (fun i => (y : ℕ → ℤ) (p i)) 0 i
    · have h' : D.gap j ∨ D.length ≤ j := by
        rwa [hr, not_and_or, not_not, not_lt] at h
      exact (extend_apply' (fun i => (y : ℕ → ℤ) (p i)) (0 : ℕ → ℤ) _ h).trans (y.2 j h').symm)

variable {D} {m : ℕ} {n : Fin m → ℕ} {a : (k : Fin m) → Fin (n k) → ℤ} {p : (Σ k, Fin (n k)) → ℕ}

/-- The entries of the matrix of a sum of linear lattices. -/
theorem linearLatticeSum_apply (a : (k : Fin m) → Fin (n k) → ℤ) (s t : Σ k, Fin (n k)) :
    linearLatticeSum a s t = if s = t then a s.1 s.2 else
      if s.1 = t.1 ∧ ((s.2 : ℕ) + 1 = t.2 ∨ (t.2 : ℕ) + 1 = s.2) then -1 else 0 := by
  obtain ⟨k, i⟩ := s
  obtain ⟨l, j⟩ := t
  rw [linearLatticeSum, blockDiagonal'_apply]
  by_cases h : k = l
  · subst h
    simp only [Lisca.linearLattice, Plumbing.Graph.linkingMatrix, neg_apply, of_apply,
      SimpleGraph.pathGraph_adj, Pi.neg_apply, dif_pos, cast_eq, Sigma.mk.injEq, heq_eq_eq,
      true_and]
    split_ifs <;> simp
  · simp [h]

/-- **The pairing.** If the generators are numbered as those of a sum of linear lattices, with the
same neighbours and weights, the pairing of the lattice is the one of the sum. -/
theorem form_coordEquiv (hp : Injective p)
    (hr : ∀ j, j ∈ Set.range p ↔ ¬ D.gap j ∧ j < D.length)
    (ha : ∀ s, (D.excess (p s) : ℤ) + 2 = a s.1 s.2)
    (hadj : ∀ s t, p s + 1 = p t ↔ s.1 = t.1 ∧ (s.2 : ℕ) + 1 = t.2)
    (x y : (Σ k, Fin (n k)) → ℤ) :
    D.form (coordEquiv D hp hr x) (coordEquiv D hp hr y) = x ⬝ᵥ linearLatticeSum a *ᵥ y := by
  have hi (s : Σ k, Fin (n k)) : D.IsInterval (p s) (p s + 1) := by
    have := (hr (p s)).1 ⟨s, rfl⟩
    refine ⟨Nat.lt_succ_self _, this.2, fun j h1 h2 => ?_⟩
    obtain rfl : j = p s := by omega
    exact this.1
  have hv (s : Σ k, Fin (n k)) : coordEquiv D hp hr (Pi.single s 1) = (hi s).vec := by
    refine Subtype.ext (funext fun j => ?_)
    change extend p (Pi.single s 1) 0 j = if p s ≤ j ∧ j < p s + 1 then 1 else 0
    by_cases h : j ∈ Set.range p
    · obtain ⟨t, rfl⟩ := h
      rw [hp.extend_apply, Pi.single_apply]
      refine if_congr ?_ rfl rfl
      rw [← hp.eq_iff]
      omega
    · rw [extend_apply' _ _ _ h, if_neg fun h' => h ⟨s, by omega⟩]
      rfl
  rw [← toLinearMap₂'_apply']
  refine LinearMap.congr_fun₂ (f := D.form.compl₁₂ (coordEquiv D hp hr).toLinearMap
    (coordEquiv D hp hr).toLinearMap) (LinearMap.ext_basis (Pi.basisFun ℤ _) (Pi.basisFun ℤ _)
    fun s t => ?_) x y
  rw [Pi.basisFun_apply, Pi.basisFun_apply, toLinearMap₂'_apply', mulVec_single_one,
    single_one_dotProduct]
  change D.form (coordEquiv D hp hr (Pi.single s 1)) (coordEquiv D hp hr (Pi.single t 1)) = _
  rw [hv, hv, (hi s).form_vec, col_apply, linearLatticeSum_apply]
  by_cases h : s = t
  · subst h
    simp [← ha]
    ring
  · have h1 : p s ≠ p t := hp.ne h
    have h2 : p s = p t + 1 ↔ s.1 = t.1 ∧ (t.2 : ℕ) + 1 = s.2 := by
      rw [eq_comm, hadj, eq_comm]
    rw [Finset.Ico_eq_empty (by omega), if_neg h1, if_neg (by omega), if_neg h]
    by_cases hk : s.1 = t.1
    · simp only [h2, hadj, hk, true_and, Finset.sum_empty]
      split_ifs <;> omega
    · simp [h2, hadj, hk]

/-- **Sums of linear lattices.** The lattice of any data is a sum of linear lattices whose weights
are at least two. -/
theorem exists_linearLatticeSum (D : LinearLatticeData) :
    ∃ (m : ℕ) (n : Fin m → ℕ) (a : (k : Fin m) → Fin (n k) → ℤ)
      (e : ((Σ k, Fin (n k)) → ℤ) ≃ₗ[ℤ] D.lattice), (∀ k i, 2 ≤ a k i) ∧
        ∀ x y, D.form (e x) (e y) = x ⬝ᵥ linearLatticeSum a *ᵥ y := by
  classical
  have hex (k : Fin D.length) : ∃ j, (k : ℕ) < j ∧ D.gap j := ⟨D.length, k.2, D.gap_length⟩
  -- the run after the gap `k`
  let n (k : Fin D.length) : ℕ := if D.gap k then Nat.find (hex k) - k - 1 else 0
  let p (s : Σ k, Fin (n k)) : ℕ := s.1 + 1 + s.2
  have hn (s : Σ k, Fin (n k)) : D.gap s.1 ∧ p s < Nat.find (hex s.1) := by
    have h := s.2.2
    by_cases hs : D.gap s.1
    · simp only [n, if_pos hs] at h
      refine ⟨hs, ?_⟩
      simp only [p]
      omega
    · simp [n, if_neg hs] at h
  have hlt {s t : Σ k, Fin (n k)} (h : (s.1 : ℕ) < t.1) : p s + 1 < p t := by
    have h1 := (hn s).2
    have h2 := Nat.find_min' (hex s.1) ⟨h, (hn t).1⟩
    simp only [p] at h1 ⊢
    omega
  have heq {s t : Σ k, Fin (n k)} (h : (s.1 : ℕ) = t.1) : s.1 = t.1 := Fin.ext h
  have hp : Injective p := fun ⟨k, i⟩ ⟨l, j⟩ h => by
    rcases lt_trichotomy (k : ℕ) l with h' | h' | h'
    · have := hlt (s := ⟨k, i⟩) (t := ⟨l, j⟩) h'
      omega
    · obtain rfl := Fin.ext h'
      obtain rfl : i = j := Fin.ext (by simp only [p] at h; omega)
      rfl
    · have := hlt (s := ⟨l, j⟩) (t := ⟨k, i⟩) h'
      omega
  refine ⟨D.length, n, fun k i => D.excess (p ⟨k, i⟩) + 2,
    coordEquiv D hp fun j => ⟨?_, fun h => ?_⟩,
    fun k i => le_add_of_nonneg_left (Int.natCast_nonneg _),
    form_coordEquiv hp _ (fun s => rfl) fun s t => ?_⟩
  · rintro ⟨s, rfl⟩
    refine ⟨fun hg => Nat.find_min (hex s.1) (hn s).2 ⟨?_, hg⟩,
      (hn s).2.trans_le (Nat.find_min' (hex s.1) ⟨s.1.2, D.gap_length⟩)⟩
    simp only [p]
    omega
  · have h1 : D.gap (Nat.findGreatest D.gap j) := Nat.findGreatest_spec (Nat.zero_le j) D.gap_zero
    have h2 : Nat.findGreatest D.gap j < j :=
      (Nat.findGreatest_le j).lt_of_ne fun h' => h.1 (h' ▸ h1)
    let k : Fin D.length := ⟨Nat.findGreatest D.gap j, h2.trans h.2⟩
    have h3 : j < Nat.find (hex k) := by
      by_contra! hle
      have := Nat.le_findGreatest hle (Nat.find_spec (hex k)).2
      exact absurd (Nat.find_spec (hex k)).1 this.not_gt
    refine ⟨⟨k, ⟨j - k - 1, ?_⟩⟩, ?_⟩
    · simp only [n, k, if_pos h1]
      omega
    · simp only [p, k]
      omega
  · rcases lt_trichotomy (s.1 : ℕ) t.1 with h' | h' | h'
    · have := hlt h'
      exact iff_of_false (by omega) fun h => h'.ne (congrArg Fin.val h.1)
    · simp only [p, heq h', true_and]
      omega
    · have := hlt h'
      exact iff_of_false (by omega) fun h => h'.ne' (congrArg Fin.val h.1)

/-- **Data of a sum.** Every sum of linear lattices whose weights are at least two is the lattice of
some data. -/
theorem exists_linearLatticeData (ha : ∀ k i, 2 ≤ a k i) :
    ∃ (D : LinearLatticeData) (e : ((Σ k, Fin (n k)) → ℤ) ≃ₗ[ℤ] D.lattice),
      ∀ x y, D.form (e x) (e y) = x ⬝ᵥ linearLatticeSum a *ᵥ y := by
  -- the generators of the summand `k` are placed after the position `k * N`
  let N := 2 + ∑ k, n k
  let p (s : Σ k, Fin (n k)) : ℕ := s.1 * N + (1 + s.2)
  have hN (s : Σ k, Fin (n k)) : 2 + (s.2 : ℕ) < N :=
    Nat.add_lt_add_left (s.2.2.trans_le (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ s.1))) 2
  have hlt {k l : ℕ} (h : k < l) : k * N + N ≤ l * N :=
    (Nat.succ_mul k N).symm.trans_le (Nat.mul_le_mul_right N h)
  have key {k l x y : ℕ} (hx : x < N) (hy : y < N) (h : k * N + x = l * N + y) : k = l ∧ x = y := by
    rcases lt_trichotomy k l with h' | rfl | h'
    · have := hlt h'
      omega
    · exact ⟨rfl, by omega⟩
    · have := hlt h'
      omega
  have hp : Injective p := fun ⟨k, i⟩ ⟨l, j⟩ h => by
    have h1 := hN ⟨k, i⟩
    have h2 := hN ⟨l, j⟩
    obtain ⟨h3, h4⟩ := key (by omega) (by omega) h
    obtain rfl : k = l := Fin.ext h3
    obtain rfl : i = j := Fin.ext (Nat.add_left_cancel h4)
    rfl
  have hlen (s : Σ k, Fin (n k)) : p s < m * N := by
    have h1 := hN s
    have h2 := hlt s.1.2
    simp only [p]
    omega
  let D : LinearLatticeData :=
    { length := m * N
      excess := extend p (fun s => (a s.1 s.2 - 2).toNat) 0
      gap := fun j => j ∉ Set.range p
      gap_zero := by
        rintro ⟨s, hs⟩
        simp only [p] at hs
        omega
      gap_length := by
        rintro ⟨s, hs⟩
        exact (hlen s).ne hs }
  have hr (j : ℕ) : j ∈ Set.range p ↔ ¬ D.gap j ∧ j < D.length :=
    ⟨fun ⟨s, hs⟩ => ⟨not_not.2 ⟨s, hs⟩, hs ▸ hlen s⟩, fun h => not_not.1 h.1⟩
  refine ⟨D, coordEquiv D hp hr, form_coordEquiv hp hr (fun s => ?_) fun s t => ?_⟩
  · have := ha s.1 s.2
    simp only [D]
    rw [hp.extend_apply]
    omega
  · have h1 := hN s
    have h2 := hN t
    constructor
    · intro h
      obtain ⟨h3, h4⟩ := key (k := s.1) (l := t.1) (x := 2 + s.2) (y := 1 + t.2) h1 (by omega)
        (by simp only [p] at h; omega)
      exact ⟨Fin.ext h3, by omega⟩
    · rintro ⟨h3, h4⟩
      simp only [p, h3]
      omega

end Published3.Links.LinearLattice
