/-
The Euler characteristic of a relatively graded plus module relative to the bottom of its tower.
-/
import Canon.Lemmas.KnotFloer.PlusCone.ConeParts
import Canon.Lemmas.KnotFloer.SurgeryFormula.GradedModules
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Nat.Log

/-!
# The reduced Euler characteristic of a plus module

In a relatively graded module over `F₂[U]` of the type of `HF⁺` the tower has a lowest degree
`d`.  The alternating sum, with sign `+` in the parity of `d`, of the dimensions of the pieces
less those of the tower depends only on the relatively graded module.

## Main definitions

* `KnotFloer.PlusCone.pieceRank`, `KnotFloer.PlusCone.HasReducedEuler`.

## Main results

* `KnotFloer.PlusCone.HasReducedEuler.unique`, `of_equiv`: it is an invariant.
* `KnotFloer.PlusCone.exists_isLeast_hasReducedEuler`: it is read from the alternating counts in
  high degree.
-/

noncomputable section

open HeegaardFloer Polynomial
open scoped Polynomial

namespace KnotFloer.PlusCone

open SurgeryFormula

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2)[X] V] [AddCommGroup W]
  [Module (ZMod 2)[X] W] {P : ℤ → AddSubgroup V} {Q : ℤ → AddSubgroup W}

omit [Module (ZMod 2)[X] V] in
/-- The dimension over `F₂` of a finite piece, read from its number of elements. -/
def pieceRank (P : ℤ → AddSubgroup V) (k : ℤ) : ℕ :=
  Nat.log 2 (Nat.card (P k))

/-- The reduced Euler characteristic of a graded module is `χ`: its tower has a lowest degree `d`,
and for large `m` the alternating sum of the dimensions from `d - 2 m` to `d + 2 m`, positive in
the parity of `d`, exceeds the `m + 1` degrees of the tower there by `χ`. -/
def HasReducedEuler (P : ℤ → AddSubgroup V) (χ : ℤ) : Prop :=
  ∃ d, IsLeast (towerDegrees (ZMod 2) P) d ∧ ∃ M : ℕ, ∀ m ≥ M,
    ∑ k ∈ Finset.Icc (d - 2 * m) (d + 2 * m), ((k - d).negOnePow : ℤ) * pieceRank P k =
      χ + m + 1

/-- The reduced Euler characteristic is unique. -/
theorem HasReducedEuler.unique {χ χ' : ℤ} (h : HasReducedEuler P χ) (h' : HasReducedEuler P χ') :
    χ = χ' := by
  obtain ⟨d, hd, M, hM⟩ := h
  obtain ⟨d', hd', M', hM'⟩ := h'
  obtain rfl := hd.unique hd'
  have := (hM (max M M') (le_max_left _ _)).symm.trans (hM' (max M M') (le_max_right _ _))
  omega

omit [Module (ZMod 2)[X] V] in
/-- A piece with one element has dimension zero. -/
theorem pieceRank_eq_zero {k : ℤ} (h : P k = ⊥) : pieceRank P k = 0 := by
  rw [pieceRank, h]
  simp

/-- A relatively graded isomorphism moves the tower degrees by its shift. -/
theorem mem_towerDegrees_of_equiv (φ : V ≃ₗ[(ZMod 2)[X]] W) {c : ℤ}
    (hφ : ∀ k v, v ∈ P k ↔ φ v ∈ Q (k + c)) (k : ℤ) :
    k ∈ towerDegrees (ZMod 2) P ↔ k + c ∈ towerDegrees (ZMod 2) Q := by
  refine ⟨fun h N => ?_, fun h N => ?_⟩
  · obtain ⟨g, hg, hne⟩ := h N
    refine ⟨φ g, by rw [show k + c + 2 * (N : ℤ) = k + 2 * N + c by ring]; exact (hφ _ g).1 hg, ?_⟩
    rw [← map_smul]
    exact fun h0 => hne (φ.injective (h0.trans (map_zero φ).symm))
  · obtain ⟨g, hg, hne⟩ := h N
    refine ⟨φ.symm g, (hφ _ _).2 (by
      rwa [φ.apply_symm_apply, show k + 2 * (N : ℤ) + c = k + c + 2 * N by ring]), fun h0 => hne ?_⟩
    have := congrArg φ h0
    rwa [map_smul, φ.apply_symm_apply, map_zero] at this

/-- A relatively graded isomorphism keeps the dimensions of the pieces. -/
theorem pieceRank_eq_of_equiv (φ : V ≃ₗ[(ZMod 2)[X]] W) {c : ℤ}
    (hφ : ∀ k v, v ∈ P k ↔ φ v ∈ Q (k + c)) (k : ℤ) : pieceRank P k = pieceRank Q (k + c) := by
  rw [pieceRank, pieceRank]
  exact congrArg (Nat.log 2) (Nat.card_congr (φ.toEquiv.subtypeEquiv (hφ k)))

/-- **The reduced Euler characteristic is an invariant of relatively graded modules.** -/
theorem HasReducedEuler.of_equiv {χ : ℤ} (h : HasReducedEuler P χ)
    (e : HasRelativelyGradedEquiv (R := ZMod 2) P Q) : HasReducedEuler Q χ := by
  obtain ⟨φ, c, hφ⟩ := e
  obtain ⟨d, hd, M, hM⟩ := h
  refine ⟨d + c, ⟨(mem_towerDegrees_of_equiv φ hφ d).1 hd.1, fun k hk => ?_⟩, M, fun m hm => ?_⟩
  · have := hd.2 ((mem_towerDegrees_of_equiv φ hφ (k - c)).2 (by rwa [sub_add_cancel]))
    omega
  rw [← hM m hm, show d + c - 2 * (m : ℤ) = d - 2 * m + c by ring,
    show d + c + 2 * (m : ℤ) = d + 2 * m + c by ring, ← Finset.map_add_right_Icc, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [addRightEmbedding_apply, pieceRank_eq_of_equiv φ hφ k, show k + c - (d + c) = k - d by ring]

/-- In high degrees a non-zero piece is in the tower. -/
theorem exists_mem_towerDegrees_of_ne_bot (hP : IsPlusType P) :
    ∃ ℓ, ∀ k ≥ ℓ, P k ≠ ⊥ → k ∈ towerDegrees (ZMod 2) P := by
  obtain ⟨ℓ, hℓ⟩ := hP.exists_bijOn
  refine ⟨ℓ, fun k hk hne N => ?_⟩
  rw [Ne, AddSubgroup.eq_bot_iff_forall] at hne
  push Not at hne
  obtain ⟨y, hy, hy0⟩ := hne
  suffices ∃ g ∈ P (k + 2 * N), (X ^ N : (ZMod 2)[X]) • g = y by
    obtain ⟨g, hg, hgy⟩ := this
    exact ⟨g, hg, hgy ▸ hy0⟩
  induction N with
  | zero => exact ⟨y, by simpa using hy, by simp⟩
  | succ N ih =>
    obtain ⟨g, hg, hgy⟩ := ih
    obtain ⟨g', hg', hgg⟩ := (hℓ (k + 2 * (N + 1)) (by omega)).surjOn
      (show g ∈ P (k + 2 * (N + 1) - 2) by
        rwa [show k + 2 * ((N : ℤ) + 1) - 2 = k + 2 * N by ring])
    refine ⟨g', by rwa [Nat.cast_succ], ?_⟩
    rw [pow_succ, mul_smul, show (X : (ZMod 2)[X]) • g' = g from hgg, hgy]

/-- **Reading the reduced Euler characteristic.**  If in high degrees only the parity of `r`
occurs and the alternating sum up to `r + 2 R`, positive in that parity, is `c + R` for large
`R`, the tower has a lowest degree `r + 2 δ` and the characteristic is `c + δ - 1`. -/
theorem exists_isLeast_hasReducedEuler (hP : IsPlusType P) {r c L ℓ : ℤ}
    (hlow : ∀ k < L, P k = ⊥) (hodd : ∀ k ≥ ℓ, ¬ Even (k - r) → P k = ⊥) {R₀ : ℤ}
    (hsum : ∀ R ≥ R₀,
      ∑ k ∈ Finset.Icc L (r + 2 * R), ((k - r).negOnePow : ℤ) * pieceRank P k = c + R) :
    ∃ δ, IsLeast (towerDegrees (ZMod 2) P) (r + 2 * δ) ∧ HasReducedEuler P (c + δ - 1) := by
  obtain ⟨ℓ₁, hℓ₁⟩ := exists_mem_towerDegrees_of_ne_bot hP
  have hsucc : ∀ R ≥ max R₀ (max 0 (max (L - r) (max (ℓ - r) (ℓ₁ - r)))),
      pieceRank P (r + 2 * (R + 1)) = 1 := by
    intro R hR
    have hz : P (r + 2 * R + 1) = ⊥ := hodd _ (by omega) (by
      rw [Int.not_even_iff_odd]
      exact ⟨R, by ring⟩)
    have h2 := hsum R (by omega)
    have h3 := hsum (R + 1) (by omega)
    rw [show Finset.Icc L (r + 2 * (R + 1)) =
        insert (r + 2 * (R + 1)) (insert (r + 2 * R + 1) (Finset.Icc L (r + 2 * R))) by
      ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), pieceRank_eq_zero hz, h2,
      show r + 2 * (R + 1) - r = 2 * (R + 1) by ring, Int.negOnePow_even _ (by simp)] at h3
    push_cast at h3
    omega
  set R₁ := max R₀ (max 0 (max (L - r) (max (ℓ - r) (ℓ₁ - r))))
  have hne : (towerDegrees (ZMod 2) P).Nonempty := by
    refine ⟨r + 2 * (R₁ + 1), hℓ₁ _ (by omega) fun h0 => ?_⟩
    have := hsucc R₁ le_rfl
    rw [pieceRank_eq_zero h0] at this
    omega
  have hpar : ∀ k ∈ towerDegrees (ZMod 2) P, L ≤ k ∧ Even (k - r) := fun k hk => by
    refine ⟨by_contra fun hlt => ?_, by_contra fun hev => ?_⟩
    · obtain ⟨g, hg, hne⟩ := hk 0
      rw [Nat.cast_zero, mul_zero, add_zero, hlow k (by omega), AddSubgroup.mem_bot] at hg
      exact hne (by simp [hg])
    · obtain ⟨g, hg, hne⟩ := hk (ℓ - k).toNat
      rw [hodd _ (by omega) fun h => hev (by
        simpa [Int.even_add, Int.even_sub] using h), AddSubgroup.mem_bot] at hg
      exact hne (by simp [hg])
  obtain ⟨d, hd, hmin⟩ := Int.exists_least_of_bdd (P := (· ∈ towerDegrees (ZMod 2) P))
    ⟨L, fun k hk => (hpar k hk).1⟩ hne
  obtain ⟨δ, hδ⟩ := (hpar d hd).2
  obtain rfl : d = r + 2 * δ := by omega
  refine ⟨δ, ⟨hd, fun k hk => hmin k hk⟩, r + 2 * δ, ⟨hd, fun k hk => hmin k hk⟩,
    (max (R₀ - δ) (r + 2 * δ - L)).toNat, fun m hm => ?_⟩
  have h := hsum (δ + m) (by omega)
  rw [show c + δ - 1 + (m : ℤ) + 1 = c + (δ + m) by ring, ← h]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans (Finset.sum_subset (fun k hk => ?_)
    fun k hk hk' => ?_).symm
  · rw [show k - r = k - (r + 2 * δ) + 2 * δ by ring, Int.negOnePow_add, Int.negOnePow_two_mul,
      mul_one]
  · simp only [Finset.mem_Icc] at hk ⊢
    omega
  · simp only [Finset.mem_Icc] at hk hk'
    rw [pieceRank_eq_zero (hlow k (by omega))]
    simp

end KnotFloer.PlusCone
