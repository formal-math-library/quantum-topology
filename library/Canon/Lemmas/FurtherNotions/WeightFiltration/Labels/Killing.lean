/-
Labelled cycles without simplices of small dimension in the higher levels.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Labels.Filling
import Canon.Lemmas.FurtherNotions.WeightFiltration.Labels.Subdivision

/-!
# Labelled cycles in contractible neighbourhoods

Let the neighbourhoods of the points of the levels have empty or contractible finite intersections.
A labelled cycle whose simplices in the levels `p ≥ r` have positive dimension is homologous to one
in the levels `p < r`.
-/

open AlgebraicTopology CategoryTheory Finsupp Simplicial Set

noncomputable section

namespace FurtherNotions.WeightFiltration

variable {Y : ℕ → Type} [∀ p, TopologicalSpace (Y p)] {d : ∀ p, Fin (p + 1) → C(Y (p + 1), Y p)}

/-- The difference of two labelled cycles. -/
theorem IsLabelledCycle.sub {z z' : ∀ p b q, LabelledChain (Y (p + 1)) b q}
    (h : IsLabelledCycle d z) (h' : IsLabelledCycle d z') :
    IsLabelledCycle d fun p b q => z p b q - z' p b q := fun p b q => by
  simp only [map_sub, h p b q, h' p b q, smul_sub]
  abel

/-- The simplices of the boundary of labelled simplices in the neighbourhoods of their labels. -/
theorem labelledBoundary_mem_near {N : ∀ p, Y (p + 1) → Set (Y (p + 1))}
    (hN : ∀ p j x, MapsTo (d (p + 1) j) (N (p + 1) x) (N p (d (p + 1) j x)))
    {u : ∀ p b q, LabelledChain (Y (p + 1)) b q}
    (hu : ∀ p b q, u p b q ∈ supported ℤ ℤ (near (N p) b q)) (p b q : ℕ) :
    labelledBoundary d u p b q ∈ supported ℤ ℤ (near (N p) b q) :=
  Submodule.add_mem _ (Submodule.add_mem _ (simplexBoundary_mem_near (hu _ _ _))
    (labelBoundary_mem_near (hu _ _ _)))
      (Submodule.smul_mem _ _ (faceBoundary_mem_near (hN p) (hu _ _ _)))

/-- A cocycle vanishes on the image of a boundary. -/
theorem linearCombination_labelledBoundary
    (hd : ∀ (p : ℕ) (i j : Fin (p + 1)), i ≤ j → ∀ x,
      d p i (d (p + 1) j.succ x) = d p j (d (p + 1) i.castSucc x))
    {i : ℕ} {a : singularCochain (Y 0) ℚ i} (ha : singularCoboundary ℚ _ ℚ i a = 0)
    (u : ∀ p b q, LabelledChain (Y (p + 1)) b q) :
    linearCombination ℤ a (faceSum d 0 i (lmapDomain ℤ ℤ Prod.snd (labelledBoundary d u 0 0 i))) =
      0 := by
  have h2 (c : singularChain (Y (0 + 1 + 1)) i) : faceSum d 0 i (faceSum d (0 + 1) i c) = 0 := by
    refine alternatingSum_alternatingSum (fun j l h σ => ?_) _
    exact SingularSimplex.ext_toMap fun _ => hd 0 j l h _
  rw [labelledBoundary, map_add, map_add (lmapDomain ℤ ℤ Prod.snd),
    lmapDomain_snd_labelBoundary (u 0 (0 + 1) i), add_zero, pow_zero, one_smul,
    lmapDomain_snd_simplexBoundary, lmapDomain_snd_faceBoundary, map_add, h2, add_zero,
    ← simplexSum_alternatingSum, ← linearCombination_singularCoboundary, ha]
  exact LinearMap.congr_fun (linearCombination_zero _ _ _) _

/-- **Killing the higher levels.**  Let the neighbourhoods of the points of the levels have empty or
contractible finite intersections, and let the faces respect them.  A labelled cycle without
simplices of dimension `0` in the levels `p ≥ r` can be replaced by one without simplices of
dimension at most `n` there, without a change of the value of a cocycle on its image. -/
theorem exists_isLabelledCycle_eq_zero
    (hd : ∀ (p : ℕ) (i j : Fin (p + 1)), i ≤ j → ∀ x,
      d p i (d (p + 1) j.succ x) = d p j (d (p + 1) i.castSucc x))
    {N : ∀ p, Y (p + 1) → Set (Y (p + 1))}
    (hN : ∀ p j x, MapsTo (d (p + 1) j) (N (p + 1) x) (N p (d (p + 1) j x)))
    (hN' : ∀ p, ∀ F : Finset (Y (p + 1)), F.Nonempty → (⋂ x ∈ F, N p x).Nonempty →
      ContractibleSpace ↥(⋂ x ∈ F, N p x))
    {i r : ℕ} {a : singularCochain (Y 0) ℚ i} (ha : singularCoboundary ℚ _ ℚ i a = 0)
    {z : ∀ p b q, LabelledChain (Y (p + 1)) b q} (hz : IsLabelledCycle d z)
    (hzN : ∀ p b q, z p b q ∈ supported ℤ ℤ (near (N p) b q)) (hr : ∀ p b, r ≤ p → z p b 0 = 0)
    (n : ℕ) :
    ∃ z', IsLabelledCycle d z' ∧ (∀ p b q, z' p b q ∈ supported ℤ ℤ (near (N p) b q)) ∧
      (∀ p b q, r ≤ p → q ≤ n → z' p b q = 0) ∧
        linearCombination ℤ a (faceSum d 0 i (lmapDomain ℤ ℤ Prod.snd (z' 0 0 i))) =
          linearCombination ℤ a (faceSum d 0 i (lmapDomain ℤ ℤ Prod.snd (z 0 0 i))) := by
  induction n with
  | zero =>
    refine ⟨z, hz, hzN, fun p b q hp hq => ?_, rfl⟩
    obtain rfl : q = 0 := by omega
    exact hr p b hp
  | succ n ih =>
    obtain ⟨z', hz', hzN', h0, hv⟩ := ih
    have hy (p b : ℕ) : ∃ y ∈ supported ℤ ℤ (near (N p) b (n + 2)),
        r ≤ p → simplexBoundary _ b (n + 1) y = z' p b (n + 1) := by
      by_cases hp : r ≤ p
      · obtain ⟨y, hy, hyz⟩ := exists_simplexBoundary_eq (hN' p) (hzN' p b (n + 1)) (by
          rw [hz', h0 p (b + 1) n hp le_rfl, h0 (p + 1) b n (by omega) le_rfl, map_zero, map_zero,
            smul_zero, add_zero])
        exact ⟨y, hy, fun _ => hyz⟩
      · exact ⟨0, Submodule.zero_mem _, fun h => absurd h hp⟩
    choose y hyN hy using hy
    let u (p b : ℕ) : ∀ q, LabelledChain (Y (p + 1)) b q := Pi.single (n + 2) (y p b)
    have hu₀ (p b : ℕ) : u p b (n + 2) = y p b := Pi.single_eq_same _ _
    have hu {p b q : ℕ} (h : q ≠ n + 2) : u p b q = 0 := Pi.single_eq_of_ne h _
    refine ⟨fun p b q => z' p b q - labelledBoundary d u p b q,
      hz'.sub (isLabelledCycle_labelledBoundary hd u), fun p b q => Submodule.sub_mem _ (hzN' p b q)
        (labelledBoundary_mem_near hN (fun p b q => ?_) p b q), fun p b q hp hq => ?_, ?_⟩
    · by_cases h : q = n + 2
      · subst h
        exact (hu₀ p b).symm ▸ hyN p b
      · rw [hu h]
        exact Submodule.zero_mem _
    · change z' p b q - labelledBoundary d u p b q = 0
      rw [labelledBoundary, hu (q := q) (by omega), hu (q := q) (by omega), map_zero, map_zero,
        smul_zero, add_zero, add_zero]
      rcases Nat.lt_or_ge q (n + 1) with h | h
      · rw [hu (by omega), map_zero, sub_zero, h0 p b q hp (by omega)]
      · obtain rfl : q = n + 1 := by omega
        rw [hu₀, hy p b hp, sub_self]
    · rw [map_sub, map_sub, map_sub, linearCombination_labelledBoundary hd ha, sub_zero, hv]

end FurtherNotions.WeightFiltration
