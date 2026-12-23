/-
Cocycles that vanish on labelled cycles.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Labels.Killing

/-!
# Cocycles that vanish on labelled cycles

A cocycle of the lowest space of an augmented semi-simplicial space is a coboundary in the levels
`p < r` if and only if it vanishes on the images of the labelled cycles in small neighbourhoods
whose simplices in the levels `p ≥ r` have positive dimension.

## Main results

* `FurtherNotions.WeightFiltration.vanishesBelow_of_forall_isLabelledCycle`.
* `FurtherNotions.WeightFiltration.exists_forall_isLabelledCycle`, for neighbourhoods with contractible
  intersections.
-/

open AlgebraicTopology CategoryTheory Finsupp Simplicial Set Topology

noncomputable section

namespace FurtherNotions.WeightFiltration

variable {Y : ℕ → Type} [∀ p, TopologicalSpace (Y p)] {d : ∀ p, Fin (p + 1) → C(Y (p + 1), Y p)}

/-- The points of the levels have small neighbourhoods that the faces respect, with any property
that small neighbourhoods of the points of each level can have. -/
theorem exists_neighbourhoods (d : ∀ p, Fin (p + 1) → C(Y (p + 1), Y p))
    {P : ∀ p, (Y (p + 1) → Set (Y (p + 1))) → Prop}
    (hP : ∀ p (U : Y (p + 1) → Set (Y (p + 1))), (∀ x, U x ∈ 𝓝 x) →
      ∃ N, (∀ x, N x ∈ 𝓝 x ∧ N x ⊆ U x) ∧ P p N)
    {U : ∀ p, Y (p + 1) → Set (Y (p + 1))} (hU : ∀ p x, U p x ∈ 𝓝 x) :
    ∃ N : ∀ p, Y (p + 1) → Set (Y (p + 1)), (∀ p x, N p x ∈ 𝓝 x ∧ N p x ⊆ U p x) ∧
      (∀ p, P p (N p)) ∧ ∀ p j x, MapsTo (d (p + 1) j) (N (p + 1) x) (N p (d (p + 1) j x)) := by
  choose! g hg hgP using hP
  -- the neighbourhoods that the faces send to given neighbourhoods
  let V (p : ℕ) (N : Y (p + 1) → Set (Y (p + 1))) (x : Y (p + 2)) : Set (Y (p + 2)) :=
    U (p + 1) x ∩ ⋂ j, d (p + 1) j ⁻¹' N (d (p + 1) j x)
  let N : ∀ p, Y (p + 1) → Set (Y (p + 1)) := fun p =>
    Nat.rec (g 0 (U 0)) (fun p N => g (p + 1) (V p N)) p
  have hV (p) (h : ∀ x, N p x ∈ 𝓝 x) (x) : V p (N p) x ∈ 𝓝 x :=
    Filter.inter_mem (hU _ x) (Filter.iInter_mem.2 fun j =>
      (d (p + 1) j).continuous.continuousAt (h _))
  have hN : ∀ p x, N p x ∈ 𝓝 x := by
    intro p
    induction p with
    | zero => exact fun x => (hg 0 (U 0) (hU 0) x).1
    | succ p ih => exact fun x => (hg (p + 1) (V p (N p)) (hV p ih) x).1
  have hNV (p) (x) : N (p + 1) x ⊆ V p (N p) x := (hg (p + 1) (V p (N p)) (hV p (hN p)) x).2
  refine ⟨N, fun p x => ⟨hN p x, ?_⟩, fun p => ?_, fun p j x y hy => mem_iInter.1 (hNV p x hy).2 j⟩
  · cases p with
    | zero => exact (hg 0 (U 0) (hU 0) x).2
    | succ p => exact fun y hy => (hNV p x hy).1
  · cases p with
    | zero => exact hgP 0 (U 0) (hU 0)
    | succ p => exact hgP (p + 1) (V p (N p)) (hV p (hN p))

variable (hd : ∀ (p : ℕ) (i j : Fin (p + 1)), i ≤ j → ∀ x,
  d p i (d (p + 1) j.succ x) = d p j (d (p + 1) i.castSucc x))

/-- **Labels.**  A cocycle that vanishes on the images of the labelled cycles of the first levels in
some neighbourhoods of the points is a coboundary in these levels. -/
theorem vanishesBelow_of_forall_isLabelledCycle {i r : ℕ} {a : singularCochain (Y 0) ℚ i}
    (ha : singularCoboundary ℚ _ ℚ i a = 0) {N : ∀ p, Y (p + 1) → Set (Y (p + 1))}
    (hN : ∀ p x, N p x ∈ 𝓝 x)
    (h : ∀ z, IsLabelledCycle d z → (∀ p b q, z p b q ∈ supported ℤ ℤ (near (N p) b q)) →
      (∀ p b q, z p b q ≠ 0 → p < r ∧ p + b + q = i) →
        linearCombination ℤ a (faceSum d 0 i (lmapDomain ℤ ℤ Prod.snd (z 0 0 i))) = 0) :
    (augmentedCochains hd ℚ ℚ).tail.VanishesBelow r
      ((augmentedCochains hd ℚ ℚ).tailShift.augment (Pi.single i a)) := by
  obtain ⟨M, hM, -, hMd⟩ := exists_neighbourhoods d (P := fun _ _ => True)
    (fun p U hU => ⟨U, fun x => ⟨hU x, subset_rfl⟩, trivial⟩) hN
  refine vanishesBelow_of_forall_isTotalCycle hd fun w hw hr => ?_
  obtain ⟨w', hw', hr', hs, hv⟩ := exists_isTotalCycle_small hd hw hr ha fun p x => (hM p x).1
  obtain ⟨z, hz, hzM, hzr, hzw⟩ := exists_isLabelledCycle hd hw' hMd hs hr'
  rw [← hv, ← hzw]
  have hMN (p b q : ℕ) : near (M p) b q ⊆ near (N p) b q := fun u hu t j => (hM p _).2 (hu t j)
  exact h z hz (fun p b q => supported_mono (hMN p b q) (hzM p b q)) hzr

/-- The images of a labelled cycle in the levels form a total cycle. -/
theorem IsLabelledCycle.isTotalCycle {z : ∀ p b q, LabelledChain (Y (p + 1)) b q}
    (hz : IsLabelledCycle d z) :
    IsTotalCycle d fun p q => lmapDomain ℤ ℤ Prod.snd (z p 0 q) := fun p q => by
  have h := congrArg (lmapDomain ℤ ℤ Prod.snd) (hz p 0 q)
  rw [lmapDomain_snd_simplexBoundary, map_add, lmapDomain_snd_labelBoundary, pow_zero, one_smul,
    lmapDomain_snd_faceBoundary] at h
  exact h.trans (zero_add _)

/-- **Cones.**  If small neighbourhoods of the points of the levels have contractible intersections,
a cocycle that is a coboundary in the levels `p < r` vanishes on the images of the labelled cycles
in small neighbourhoods whose simplices in the levels `p ≥ r` have positive dimension. -/
theorem exists_forall_isLabelledCycle {i r : ℕ} {a : singularCochain (Y 0) ℚ i}
    (ha : singularCoboundary ℚ _ ℚ i a = 0)
    (hY : ∀ p (U : Y (p + 1) → Set (Y (p + 1))), (∀ x, U x ∈ 𝓝 x) →
      ∃ N : Y (p + 1) → Set (Y (p + 1)), (∀ x, N x ∈ 𝓝 x ∧ N x ⊆ U x) ∧
        ∀ F : Finset (Y (p + 1)), F.Nonempty → (⋂ x ∈ F, N x).Nonempty →
          ContractibleSpace ↥(⋂ x ∈ F, N x))
    (h : (augmentedCochains hd ℚ ℚ).tail.VanishesBelow r
      ((augmentedCochains hd ℚ ℚ).tailShift.augment (Pi.single i a))) :
    ∃ N : ∀ p, Y (p + 1) → Set (Y (p + 1)), (∀ p x, N p x ∈ 𝓝 x) ∧
      ∀ z, IsLabelledCycle d z → (∀ p b q, z p b q ∈ supported ℤ ℤ (near (N p) b q)) →
        (∀ p b, r ≤ p → z p b 0 = 0) →
          linearCombination ℤ a (faceSum d 0 i (lmapDomain ℤ ℤ Prod.snd (z 0 0 i))) = 0 := by
  obtain ⟨N, hN, hN', hNd⟩ := exists_neighbourhoods d hY (U := fun _ _ => univ)
    fun _ _ => Filter.univ_mem
  refine ⟨N, fun p x => (hN p x).1, fun z hz hzN hr => ?_⟩
  obtain ⟨z', hz', -, h0, hv⟩ := exists_isLabelledCycle_eq_zero hd hNd hN' ha hz hzN hr i
  have hw := linearCombination_faceSum_eq_zero hd h hz'.isTotalCycle fun p q hp hpq => by
    rw [h0 p 0 q hp (by omega), map_zero]
  exact hv.symm.trans hw

end FurtherNotions.WeightFiltration
