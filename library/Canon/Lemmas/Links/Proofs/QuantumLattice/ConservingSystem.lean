import Canon.Lemmas.Quantum.CommutingProjector.Vanishing
import Canon.Published.QuantumLattice.ChargedProjectors

/-!
# Commuting projections with a conserved charge in the plane

`Published.QuantumLattice.IsChargedProjectorHamiltonian` describes local commuting projector
Hamiltonians with an on-site charge over any metric space of sites.
`Quantum.CommutingProjector.IsConservingSystem` describes them over sites with two integer
coordinates, and its range is a natural number.

## Main results

* `Published.Links.ConservingSystem.isConservingSystem_iff`: the two notions agree, if the distance
  of two sites is the greater one of the differences of their coordinates;
  `Published.Links.ConservingSystem.exists_dist_eq_max`: there always is such a distance.
* `Published.Links.ConservingSystem.isConservingSystem_plane_iff`: they agree on the square lattice.
-/

open Quantum.CommutingProjector Quantum.Lattice Published.QuantumLattice

namespace Published.Links.ConservingSystem

/-- The greater one of the differences of two integer coordinates is a distance of the sites. -/
theorem exists_dist_eq_max {V : Type*} (c₁ c₂ : V → ℤ) : ∃ _ : PseudoMetricSpace V,
    ∀ x y : V, dist x y = max |((c₁ x - c₁ y : ℤ) : ℝ)| |((c₂ x - c₂ y : ℤ) : ℝ)| :=
  ⟨.induced (fun x => (c₁ x, c₂ x)) inferInstance, fun x y => by
    rw [Int.cast_sub, Int.cast_sub, ← Int.dist_eq, ← Int.dist_eq]
    rfl⟩

/-- A finite set of sites has a diameter less than `R`, where `r < R ≤ r + 1`, if and only if both
coordinates differ by at most `r` on it. -/
theorem diam_lt_iff {V : Type*} [PseudoMetricSpace V] {c₁ c₂ : V → ℤ} {r : ℕ} {R : ℝ}
    (hc : ∀ x y, dist x y = max |((c₁ x - c₁ y : ℤ) : ℝ)| |((c₂ x - c₂ y : ℤ) : ℝ)|)
    (h₁ : r < R) (h₂ : R ≤ r + 1) (X : Finset V) :
    Metric.diam (X : Set V) < R ↔ ∀ x ∈ X, ∀ y ∈ X, |c₁ x - c₁ y| ≤ r ∧ |c₂ x - c₂ y| ≤ r := by
  refine ⟨fun h x hx y hy => ?_, fun h => ?_⟩
  · have hxy : max |((c₁ x - c₁ y : ℤ) : ℝ)| |((c₂ x - c₂ y : ℤ) : ℝ)| < r + 1 :=
      (hc x y ▸ Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx hy).trans_lt (h.trans_le h₂)
    rw [max_lt_iff] at hxy
    exact ⟨Int.lt_add_one_iff.1 (by exact_mod_cast hxy.1),
      Int.lt_add_one_iff.1 (by exact_mod_cast hxy.2)⟩
  · refine (Metric.diam_le_of_forall_dist_le r.cast_nonneg fun x hx y hy => ?_).trans_lt h₁
    rw [hc]
    exact max_le (by exact_mod_cast (h x hx y hy).1) (by exact_mod_cast (h x hx y hy).2)

/-- **The two notions agree.** Let `c₁` and `c₂` be integer coordinates of the sites, and let the
distance of two sites be the greater one of the differences of their coordinates. The terms `Φ` and
the charges `q` form a system `Quantum.CommutingProjector.IsConservingSystem` of range `r` if and
only if they form a Hamiltonian `Published.QuantumLattice.IsChargedProjectorHamiltonian` of range
`R`, where `r < R ≤ r + 1`, and every square contains finitely many sites. Every positive number `R`
lies between two such numbers `r` and `r + 1`. -/
theorem isConservingSystem_iff {V : Type*} [DecidableEq V] [PseudoMetricSpace V] {d : V → ℕ}
    {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
    {Φ : ∀ X : Finset V, VolumeOp d X} {q : ∀ j : V, VolumeOp d {j}} {c₁ c₂ : V → ℤ} {r : ℕ} {R : ℝ}
    (hc : ∀ x y, dist x y = max |((c₁ x - c₁ y : ℤ) : ℝ)| |((c₂ x - c₂ y : ℤ) : ℝ)|)
    (h₁ : r < R) (h₂ : R ≤ r + 1) :
    IsConservingSystem ι Φ q c₁ c₂ r ↔ IsChargedProjectorHamiltonian ι Φ q R ∧
      ∀ n : ℤ, {x | |c₁ x| ≤ n ∧ |c₂ x| ≤ n}.Finite := by
  have hd := diam_lt_iff hc h₁ h₂
  refine ⟨fun h => ⟨⟨h.quasiLocal, h.isStarProjection, fun X hX => (hd X).2 fun x hx y hy =>
      ⟨h.diam₁ X hX x hx y hy, h.diam₂ X hX x hx y hy⟩, h.commute, h.isSelfAdjoint_charge,
      fun j z hz => h.spectrum_charge j z ?_, fun X => (h.conserve X).symm⟩, h.finite_box⟩,
    fun ⟨h, hfin⟩ => ⟨h.isQuasiLocalAlgebra, h.isStarProjection, h.commute,
      fun X hX x hx y hy => ((hd X).1 (h.diam_lt X hX) x hx y hy).1,
      fun X hX x hx y hy => ((hd X).1 (h.diam_lt X hX) x hx y hy).2, hfin, h.isSelfAdjoint_charge,
      fun j z hz => h.spectrum_charge j z (AlgHom.spectrum_apply_subset (ι {j}) (q j) hz),
      fun X => (h.commute_charge X).symm⟩⟩
  exact CommutingProjector.spectrum_subset_of_injective (ι {j}) (h.quasiLocal.injective {j}) (q j)
    hz

/-- On the square lattice a system `Quantum.CommutingProjector.IsConservingSystem` of range `r` in
the two coordinates is the same as a Hamiltonian
`Published.QuantumLattice.IsChargedProjectorHamiltonian` of range `r + 1`. -/
theorem isConservingSystem_plane_iff {d : (Fin 2 → ℤ) → ℕ} {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}
    {Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X} {q : ∀ j : Fin 2 → ℤ, VolumeOp d {j}} {r : ℕ} :
    IsConservingSystem ι Φ q (fun x => x 0) (fun x => x 1) r ↔
      IsChargedProjectorHamiltonian ι Φ q (r + 1) := by
  have hd : ∀ (x y : Fin 2 → ℤ) i, |((x i - y i : ℤ) : ℝ)| = dist (x i) (y i) := fun x y i => by
    rw [Int.dist_eq, Int.cast_sub]
  rw [isConservingSystem_iff (R := r + 1) (fun x y => ?_) (lt_add_one _) le_rfl, and_iff_left]
  · refine fun n => (Set.Finite.pi fun _ : Fin 2 => Set.finite_Icc (-n) n).subset fun x hx i _ => ?_
    fin_cases i
    exacts [Set.mem_Icc.2 (abs_le.1 hx.1), Set.mem_Icc.2 (abs_le.1 hx.2)]
  · rw [hd, hd]
    refine le_antisymm ((dist_pi_le_iff (le_max_of_le_left dist_nonneg)).2 fun i => ?_)
      (max_le (dist_le_pi_dist x y 0) (dist_le_pi_dist x y 1))
    fin_cases i
    exacts [le_max_left _ _, le_max_right _ _]

end Published.Links.ConservingSystem
