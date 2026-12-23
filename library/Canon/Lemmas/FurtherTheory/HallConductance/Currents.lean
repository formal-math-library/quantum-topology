/-
The currents of conserving terms through the boundaries of regions.
-/
import Canon.Lemmas.FurtherTheory.HallConductance.Inversion

/-!
# Currents of finite-range terms

The current of a term depends only on the part of its sites in the region and adds up over disjoint
regions; the currents through the boundary of a finite region add up to the derivation of its
charge.

* `FurtherTheory.boundaryCurrent_congr`: the dependence on the region.
* `FurtherTheory.boundaryCurrent_union`: disjoint regions.
* `FurtherTheory.norm_boundaryCurrent_le`: the size of a current.
* `FurtherTheory.hasCommutator_regionCharge`: the continuity equation of a finite region.
-/

open Filter Topology MeasureTheory ComplexOrder
open Quantum.Lattice LatticeDynamics

namespace FurtherTheory

section Current

open scoped Classical

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)
  (Φ : ∀ X : Finset V, VolumeOp d X) (Q : ∀ j : V, VolumeOp d {j}) {S S' : Set V} {Z : Finset V}

/-- The current does not see the region outside the set of the term. -/
theorem boundaryCurrent_congr (h : ∀ x ∈ Z, (x ∈ S ↔ x ∈ S')) :
    boundaryCurrent hι Φ Q S Z = boundaryCurrent hι Φ Q S' Z := by
  rw [boundaryCurrent, boundaryCurrent, Finset.filter_congr h]

/-- A term outside the region has no current. -/
theorem boundaryCurrent_of_disjoint (h : ∀ x ∈ Z, x ∉ S) : boundaryCurrent hι Φ Q S Z = 0 := by
  rw [boundaryCurrent, Finset.filter_false_of_mem h, regionCharge, Finset.sum_empty, mul_zero,
    zero_mul, sub_zero, smul_zero]

variable {hι Φ Q} in
/-- Only nonzero terms of nonempty sets have a current. -/
theorem ne_zero_and_nonempty_of_boundaryCurrent_ne_zero (h : boundaryCurrent hι Φ Q S Z ≠ 0) :
    Φ Z ≠ 0 ∧ Z.Nonempty := by
  refine ⟨fun h0 => h (by simp [boundaryCurrent, h0]), ?_⟩
  by_contra h0
  exact h (boundaryCurrent_of_disjoint _ _ _ fun x hx => absurd ⟨x, hx⟩ h0)

/-- A conserving term inside the region has no current. -/
theorem boundaryCurrent_of_subset (h : ∀ x ∈ Z, x ∈ S)
    (hc : Commute (regionCharge hι Q Z) (ι Z (Φ Z))) : boundaryCurrent hι Φ Q S Z = 0 := by
  rw [boundaryCurrent, Finset.filter_true_of_mem h, hc.eq, sub_self, smul_zero]

/-- The current with any way to decide which sites are in the region. -/
theorem boundaryCurrent_eq [i : DecidablePred fun x => x ∈ S] :
    boundaryCurrent hι Φ Q S Z =
      Complex.I • (ι Z (Φ Z) * regionCharge hι Q (Z.filter fun x => x ∈ S) -
        regionCharge hι Q (Z.filter fun x => x ∈ S) * ι Z (Φ Z)) := by
  rw [boundaryCurrent]
  congr!

/-- The currents through the boundaries of disjoint regions add up. -/
theorem boundaryCurrent_union (h : Disjoint S S') (Z : Finset V) :
    boundaryCurrent hι Φ Q (S ∪ S') Z =
      boundaryCurrent hι Φ Q S Z + boundaryCurrent hι Φ Q S' Z := by
  have hu : regionCharge hι Q (Z.filter fun x => x ∈ S ∪ S') =
      regionCharge hι Q (Z.filter fun x => x ∈ S) +
        regionCharge hι Q (Z.filter fun x => x ∈ S') := by
    simp only [Set.mem_union, Finset.filter_or, regionCharge]
    exact Finset.sum_union (Finset.disjoint_filter.2 fun x _ hx hx' =>
      Set.disjoint_left.1 h hx hx')
  simp only [boundaryCurrent_eq hι Φ Q, hu, mul_add, add_mul, add_sub_add_comm, smul_add]

/-- The charge of a region is at most its number of sites times the largest charge. -/
theorem norm_regionCharge_le {q : ℝ} (hq : ∀ j, ‖Q j‖ ≤ q) (X : Finset V) :
    ‖regionCharge hι Q X‖ ≤ X.card * q := by
  rw [regionCharge, ← nsmul_eq_mul]
  exact norm_sum_le_of_le _ (fun j _ => (hι.norm_apply {j} (Q j)).trans_le (hq j)) |>.trans
    (by rw [Finset.sum_const])

/-- The size of a current. -/
theorem norm_boundaryCurrent_le {M q : ℝ} (hM : ‖Φ Z‖ ≤ M) (hq0 : 0 ≤ q) (hq : ∀ j, ‖Q j‖ ≤ q)
    (S : Set V) : ‖boundaryCurrent hι Φ Q S Z‖ ≤ 2 * M * (Z.card * q) := by
  rw [boundaryCurrent, norm_smul, Complex.norm_I, one_mul]
  refine (norm_commutator_le _ _).trans ?_
  rw [hι.norm_apply]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  gcongr
  exact (norm_regionCharge_le hι Q hq _).trans (by gcongr; exact Finset.filter_subset _ _)

/-- The charge of a region lies in its algebra. -/
theorem exists_apply_eq_regionCharge (X : Finset V) : ∃ b, ι X b = regionCharge hι Q X := by
  have h : regionCharge hι Q X ∈ localRange ι X := sum_mem fun j hj =>
    hι.monotone_localRange (Finset.singleton_subset_iff.2 hj) (apply_mem_localRange _ (Q j))
  exact h

/-- The charges of two regions commute. -/
theorem commute_regionCharge (X Y : Finset V) :
    Commute (regionCharge hι Q X) (regionCharge hι Q Y) :=
  Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => by
    rcases eq_or_ne i j with rfl | hij
    · exact Commute.refl _
    · exact hι.commute_apply (Finset.disjoint_singleton.2 hij) _ _

/-- The commutator of a term with the charge of a finite region is its current. -/
theorem commutator_regionCharge (T Z : Finset V) :
    ι Z (Φ Z) * regionCharge hι Q T - regionCharge hι Q T * ι Z (Φ Z) =
      -Complex.I • boundaryCurrent hι Φ Q (T : Set V) Z := by
  have hsplit : regionCharge hι Q T =
      regionCharge hι Q (Z.filter fun x => x ∈ (T : Set V)) + regionCharge hι Q (T \ Z) := by
    rw [show (Z.filter fun x => x ∈ (T : Set V)) = T ∩ Z by ext; simp [and_comm]]
    exact (Finset.sum_inter_add_sum_sdiff T Z _).symm
  have hc : Commute (ι Z (Φ Z)) (regionCharge hι Q (T \ Z)) := by
    obtain ⟨b, hb⟩ := exists_apply_eq_regionCharge hι Q (T \ Z)
    exact hb ▸ hι.commute_apply Finset.disjoint_sdiff _ _
  rw [hsplit, boundaryCurrent_eq, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, mul_add,
    add_mul, hc.eq, add_sub_add_right_eq_sub]

/-- **The continuity equation.** The currents through the boundary of a finite region add up to the
derivation of its charge. -/
theorem hasCommutator_regionCharge (T : Finset V) (U : Finset (Finset V))
    (hU : ∀ Z ∉ U, boundaryCurrent hι Φ Q (T : Set V) Z = 0) :
    HasCommutator ι Φ (regionCharge hι Q T)
      (-Complex.I • ∑ Z ∈ U, boundaryCurrent hι Φ Q (T : Set V) Z) := by
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop (U.biUnion id)).mono fun Λ hΛ => ?_)
  beta_reduce
  rw [hι.apply_volumeHamiltonian, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  simp only [commutator_regionCharge]
  exact Finset.sum_subset (fun Z hZ => Finset.mem_powerset.2
    ((Finset.subset_biUnion_of_mem id hZ).trans hΛ)) fun Z _ hZ => by rw [hU Z hZ, smul_zero]

end Current

section Average

variable {A : Type*} [CStarAlgebra A] {τ : ℝ → (A ≃⋆ₐ[ℂ] A)}
  (hτ : ∀ a, Continuous fun t => τ t a) {W : ℝ → ℝ} (hW : Integrable W)
include hτ hW

/-- The evolution of an element is integrable against an integrable weight. -/
theorem integrable_smul_apply (a : A) : Integrable fun t => (W t : ℂ) • τ t a :=
  ((hW.ofReal (𝕜 := ℂ)).smul_bdd ‖a‖ (hτ a).aestronglyMeasurable
    (.of_forall fun _ => le_of_eq (StarAlgEquiv.norm_map _ _))).congr (.of_forall fun _ => rfl)

/-- The average of a sum of two elements. -/
theorem filteredEvolution_add (a b : A) :
    filteredEvolution τ W (a + b) = filteredEvolution τ W a + filteredEvolution τ W b := by
  simp only [filteredEvolution, map_add, smul_add]
  exact integral_add (integrable_smul_apply hτ hW a) (integrable_smul_apply hτ hW b)

/-- The average of a finite sum. -/
theorem filteredEvolution_sum {κ : Type*} (s : Finset κ) (a : κ → A) :
    filteredEvolution τ W (∑ i ∈ s, a i) = ∑ i ∈ s, filteredEvolution τ W (a i) := by
  simp only [filteredEvolution, map_sum, Finset.smul_sum]
  exact integral_finsetSum _ fun i _ => integrable_smul_apply hτ hW (a i)

end Average

end FurtherTheory
