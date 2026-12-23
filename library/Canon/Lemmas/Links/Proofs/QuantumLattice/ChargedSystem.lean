/-
Lattice systems with an on-site charge and local terms on a charged net.
-/
import Canon.Lemmas.SharedLemmas.Bridges.RegionCharge
import Canon.Published.QuantumLattice.ChargedSystem

/-!
# Lattice systems with an on-site charge

A `Published.QuantumLattice.ChargedSystem` consists of charges `Q j` of the sites and of terms
`Φ Γ` of finite range that conserve them, operators of finite volumes.  A
`LatticeDynamics.HallSystem` has its charges and its terms in the local algebras of any C*-algebra,
and may have several terms with the same support.  In a quasi-local algebra of the finite volumes
the two are the same notion.

* `Published.Links.ChargedSystem.exists_chargedSystem_iff`: bounded terms and charges are those of
  a charged system exactly if their images are those of a Hall system.
* `Published.Links.ChargedSystem.exists_chargedSystem`: every Hall system with finitely many terms
  in a quasi-local algebra comes from a charged system.
* `Published.Links.ChargedSystem.hamiltonian_eq`: the two have the same Hamiltonian.
* `Published.Links.ChargedSystem.exists_siteGeometry`: finitely many sites have the geometry that
  Hall systems need.
-/

open LatticeDynamics Published.QuantumLattice Quantum.Lattice

namespace Published.Links.ChargedSystem

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {κ : Type*}

/-- In a quasi-local algebra the charge of a finite volume is the sum of the charges of its
sites. -/
theorem apply_volumeCharge (hι : IsQuasiLocalAlgebra d ι) (Q : ∀ j, VolumeOp d {j})
    (Γ : Finset V) : ι Γ (volumeCharge Q Γ) = ∑ j ∈ Γ, ι {j} (Q j) := by
  rw [volumeCharge, map_sum, ← Finset.sum_coe_sort Γ fun j => ι {j} (Q j)]
  exact Finset.sum_congr rfl fun j _ => hι.apply_includeOp _ _

/-- An element whose exponential at the period `2 π i` is one has an integer spectrum. -/
theorem exists_int_of_exp_eq_one {a : A}
    (ha : NormedSpace.exp ((2 * Real.pi * Complex.I) • a) = 1) {z : ℂ} (hz : z ∈ spectrum ℂ a) :
    ∃ n : ℤ, z = n := by
  rcases subsingleton_or_nontrivial A with _ | _
  · simp at hz
  have h : (2 * Real.pi * Complex.I) • z ∈ spectrum ℂ ((2 * Real.pi * Complex.I) • a) :=
    spectrum.smul_mem_smul_iff (r := Units.mk0 _ Complex.two_pi_I_ne_zero).2 hz
  have h' := spectrum.exp_mem_exp _ h
  rw [ha, spectrum.one_eq, Set.mem_singleton_iff, ← Complex.exp_eq_exp_ℂ, smul_eq_mul,
    Complex.exp_eq_one_iff] at h'
  obtain ⟨n, hn⟩ := h'
  exact ⟨n, mul_left_cancel₀ Complex.two_pi_I_ne_zero (hn.trans (mul_comm _ _))⟩

variable [PseudoMetricSpace V]

/-- Bounded terms of finite range and charges of the sites form a charged system if their images
in a quasi-local algebra lie in a charged net. -/
theorem exists_of_isChargedNet (hι : IsQuasiLocalAlgebra d ι) {P : Finset V → StarSubalgebra ℂ A}
    {Φ : ∀ Γ, VolumeOp d Γ} {Q : ∀ j, VolumeOp d {j}} (hP : IsChargedNet P fun j => ι {j} (Q j))
    (hmem : ∀ Γ, ι Γ (Φ Γ) ∈ P Γ) (hsa : ∀ Γ, IsSelfAdjoint (ι Γ (Φ Γ))) (R : ℝ)
    (hR : ∀ Γ, Φ Γ ≠ 0 → Metric.diam (Γ : Set V) < R) (hC : ∃ C : ℝ, ∀ Γ, ‖Φ Γ‖ ≤ C) :
    ∃ D : ChargedSystem d, D.interaction = Φ ∧ D.charge = Q := by
  have hinj : ∀ (X : Finset V) (a : VolumeOp d X), IsSelfAdjoint (ι X a) → IsSelfAdjoint a :=
    fun X a h => hι.injective X ((map_star (ι X) a).trans h)
  refine ⟨⟨Φ, fun Γ => hinj _ _ (hsa Γ), R, fun Γ h => ?_, hC, Q,
    fun j => hinj _ _ (hP.isSelfAdjoint_charge j), fun j z hz => ?_, fun Γ => ?_⟩, rfl, rfl⟩
  · by_contra h0
    exact (hR Γ h0).not_ge h
  · refine exists_int_of_exp_eq_one (hι.injective {j} ?_) hz
    let +nondep : NormedAlgebra ℚ (VolumeOp d {j}) := .restrictScalars ℚ ℂ _
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    rw [NormedSpace.map_exp _ (AddMonoidHomClass.isometry_of_norm (ι {j})
      (hι.norm_apply {j})).continuous, map_smul, map_one]
    exact hP.exp_charge j
  · refine (hι.injective Γ ?_ : _ = _)
    rw [map_mul, map_mul, apply_volumeCharge hι]
    exact (hP.commute_charge Γ _ (hmem Γ)).symm

omit [DecidableEq V] in
variable (V) in
/-- Finitely many sites have a geometry whose distances are theirs, rounded up. -/
theorem exists_siteGeometry [Fintype V] :
    ∃ G : SiteGeometry V, ∀ x y, G.dist x y = ⌈dist x y⌉₊ :=
  ⟨⟨fun x y => ⌈dist x y⌉₊, fun x n => {z | ⌈dist x z⌉₊ ≤ n}, Fintype.card V, 0, fun x => by simp,
    fun x y => by rw [dist_comm], fun x y z =>
      (Nat.ceil_le_ceil (dist_triangle x z y)).trans (Nat.ceil_add_le _ _),
    fun x n z => by simp, by positivity, fun x n => by simpa using Finset.card_le_univ _⟩,
    fun _ _ => rfl⟩

omit [DecidableEq V] in
/-- A set of sites in a ball of radius `r` has a diameter less than `2 r + 1`, if the distances of
the geometry are those of the sites, rounded up. -/
theorem diam_lt_of_subset_ball {G : SiteGeometry V} (hG : ∀ x y, G.dist x y = ⌈dist x y⌉₊)
    {Γ : Finset V} {a : V} {r : ℕ} (h : Γ ⊆ G.ball a r) :
    Metric.diam (Γ : Set V) < 2 * r + 1 := by
  have hd : ∀ x ∈ Γ, dist a x ≤ r := fun x hx =>
    Nat.ceil_le.1 ((hG a x).symm.le.trans ((G.mem_ball a r x).1 (h hx)))
  refine (Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_).trans_lt
    (lt_add_one _)
  linarith [dist_triangle_left x y a, hd x hx, hd y hy]

/-- Terms `Φ` and charges `Q` of finite volumes are those of a `ChargedSystem` exactly if the terms
are bounded and their images in a quasi-local algebra are, with the images of the charges, those of
a `HallSystem`.  The distances of its geometry are those of the sites, rounded up. -/
theorem exists_chargedSystem_iff [Nonempty V] (hι : IsQuasiLocalAlgebra d ι) {G : SiteGeometry V}
    (hG : ∀ x y, G.dist x y = ⌈dist x y⌉₊) {Φ : ∀ Γ, VolumeOp d Γ} {Q : ∀ j, VolumeOp d {j}} :
    (∃ D : ChargedSystem d, D.interaction = Φ ∧ D.charge = Q) ↔
      (∃ C : ℝ, ∀ Γ, ‖Φ Γ‖ ≤ C) ∧ ∃ H : HallSystem V A {Γ // Φ Γ ≠ 0}, H.G = G ∧
        H.S = Subtype.val ∧ (∀ Γ, H.h Γ = ι Γ (Φ Γ)) ∧ ∀ j, H.q j = ι {j} (Q j) := by
  constructor
  · rintro ⟨D, rfl, rfl⟩
    refine ⟨D.bounded, ⟨G, _, _, Subtype.val, fun Γ => Classical.epsilon (· ∈ Γ.1),
      fun Γ => ι Γ (D.interaction Γ), ⌈D.range⌉₊,
      SharedLemmas.isChargedNet_conserving hι D.isSelfAdjoint_charge D.spectrum_charge,
      fun Γ x hx => ?_, fun Γ => ⟨apply_mem_localRange _ _,
        (SharedLemmas.mem_centralizer_regionCharge hι D.isSelfAdjoint_charge _ _).2 ?_⟩,
      fun Γ => (D.isSelfAdjoint_interaction Γ).map (ι Γ)⟩, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
    · have hd : Metric.diam (Γ.1 : Set V) < D.range :=
        lt_of_not_ge fun h => Γ.2 (D.interaction_eq_zero _ h)
      rw [G.mem_ball, hG]
      exact Nat.ceil_le_ceil ((Metric.dist_le_diam_of_mem Γ.1.finite_toSet.isBounded
        (Classical.epsilon_spec (p := (· ∈ Γ.1)) ⟨x, hx⟩) hx).trans hd.le)
    · have h := ((D.commute Γ).map (ι Γ)).symm
      rwa [apply_volumeCharge hι] at h
  · rintro ⟨hC, H, rfl, hS, hh, hq⟩
    have hP := H.charged
    rw [funext hq] at hP
    have hterm : ∀ Γ, ι Γ (Φ Γ) ∈ H.P Γ ∧ IsSelfAdjoint (ι Γ (Φ Γ)) := fun Γ => by
      by_cases h0 : Φ Γ = 0
      · simp [h0]
      · have h1 := H.term_mem ⟨Γ, h0⟩
        have h2 := H.isSelfAdjoint_term ⟨Γ, h0⟩
        rw [hh] at h1 h2
        rw [hS] at h1
        exact ⟨h1, h2⟩
    refine exists_of_isChargedNet hι hP (fun Γ => (hterm Γ).1) (fun Γ => (hterm Γ).2)
      (2 * H.range + 1) (fun Γ h0 => diam_lt_of_subset_ball hG (a := H.anchor ⟨Γ, h0⟩) ?_) hC
    simpa [hS] using H.subset_ball ⟨Γ, h0⟩

/-- A `HallSystem` with finitely many terms whose local algebras are in those of a quasi-local
algebra comes from a `ChargedSystem` with the same charges.  Its terms are the sums of the terms
with the same support. -/
theorem exists_chargedSystem [Fintype κ] (hι : IsQuasiLocalAlgebra d ι) (H : HallSystem V A κ)
    (hG : ∀ x y, H.G.dist x y = ⌈dist x y⌉₊) (hP : ∀ S, H.P S ≤ localRange ι S) :
    ∃ D : ChargedSystem d, (∀ Γ, ι Γ (D.interaction Γ) = ∑ i with H.S i = Γ, H.h i) ∧
      ∀ j, ι {j} (D.charge j) = H.q j := by
  have hmem : ∀ Γ, ∑ i with H.S i = Γ, H.h i ∈ H.P Γ := fun Γ =>
    sum_mem fun i hi => (Finset.mem_filter.1 hi).2 ▸ H.term_mem i
  choose Q hQ using fun j => hP {j} (H.charged.charge_mem j)
  choose Φ hΦ using fun Γ => hP Γ (hmem Γ)
  have hΦ' : ∀ Γ, ι Γ (Φ Γ) = ∑ i with H.S i = Γ, H.h i := hΦ
  have hQ' : ∀ j, ι {j} (Q j) = H.q j := hQ
  have hnet := H.charged
  rw [← funext hQ'] at hnet
  have hR : ∀ Γ, Φ Γ ≠ 0 → Metric.diam (Γ : Set V) < 2 * H.range + 1 := fun Γ h0 => by
    obtain ⟨i, hi⟩ : ∃ i, H.S i = Γ := by
      by_contra! h
      refine h0 (hι.injective Γ ?_)
      rw [hΦ', map_zero, Finset.filter_false_of_mem fun i _ => h i, Finset.sum_empty]
    exact diam_lt_of_subset_ball hG (hi ▸ H.subset_ball i)
  have hC : ∀ Γ, ‖Φ Γ‖ ≤ ∑ i, ‖H.h i‖ := fun Γ => by
    rw [← hι.norm_apply, hΦ']
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _)
  obtain ⟨D, rfl, rfl⟩ := exists_of_isChargedNet hι hnet (fun Γ => hΦ' Γ ▸ hmem Γ)
    (fun Γ => hΦ' Γ ▸ isSelfAdjoint_sum _ fun i _ => H.isSelfAdjoint_term i) _ hR ⟨_, hC⟩
  exact ⟨D, hΦ', hQ'⟩

omit [PseudoMetricSpace V] in
/-- Terms `Φ` of finite volumes whose images are the sums of the terms of a Hall system with the
same support have its Hamiltonian. -/
theorem hamiltonian_eq [Fintype V] [Fintype κ] (hι : IsQuasiLocalAlgebra d ι)
    (H : HallSystem V A κ) {Φ : ∀ Γ, VolumeOp d Γ}
    (hΦ : ∀ Γ, ι Γ (Φ Γ) = ∑ i with H.S i = Γ, H.h i) :
    ι Finset.univ (volumeHamiltonian Φ Finset.univ) = H.hamiltonian := by
  rw [volumeHamiltonian, map_sum, HallSystem.hamiltonian,
    ← Finset.sum_fiberwise Finset.univ H.S H.h, ← Finset.powerset_univ,
    ← Finset.sum_coe_sort (Finset.powerset _)]
  exact Finset.sum_congr rfl fun Γ _ => (hι.apply_includeOp _ _).trans (hΦ Γ)

end Published.Links.ChargedSystem
