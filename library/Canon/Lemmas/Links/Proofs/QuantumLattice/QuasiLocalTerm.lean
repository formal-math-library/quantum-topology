import Canon.Lemmas.LatticeDynamics.QuasiLocal
import Canon.Published.QuantumLattice.QuasiLocalTerm.Witnesses.Criteria

/-!
# Quasi-local observables: the two definitions agree

An observable of a quantum lattice system is quasi-local at a site `j` when its commutators with
observables far from `j` decay faster than any power of the distance.

* `Published.QuantumLattice.IsQuasiLocalAt` bounds the commutators with the observables of single
  sites by one function of the distance.
* `LatticeDynamics.IsQuasiLocal` bounds the commutators with the observables of all finite sets of
  sites. The bound is a sequence `C` of constants, one for each power of the distance.

The sites have a distance with values in the natural numbers, and the number of sites in a ball
grows at most like a power of the radius.

## Main results

* `Published.Links.QuasiLocalTerm.isQuasiLocalAt_iff`: the two notions agree.
* `Published.Links.QuasiLocalTerm.exists_decay`, `Published.Links.QuasiLocalTerm.exists_constants`:
  the constants determine a function that bounds the commutators with single sites, and conversely,
  for all quasi-local algebras over the same sites at once.
-/

noncomputable section

open Asymptotics Filter Quantum.Lattice LatticeDynamics

namespace Published.Links.QuasiLocalTerm

universe w

variable {V : Type*} [DecidableEq V]

/-- The algebras of the finite sets of sites in a quasi-local algebra. -/
def localNet {d : V → ℕ} {A : Type*} [CStarAlgebra A] (ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A)
    (X : Finset V) : StarSubalgebra ℂ A :=
  (ι X).range

/-- A function that decays faster than any power is, at the natural numbers `m`, below a multiple of
each power of `(1 + m)⁻¹`. -/
theorem exists_forall_le {u : ℝ → ℝ} (hu : SuperpolynomialDecay atTop id u) (n : ℕ) :
    ∃ c, 0 ≤ c ∧ ∀ m : ℕ, u m ≤ c * ((1 + m : ℝ) ^ n)⁻¹ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    (Published.QuantumLattice.eventually_le_inv_pow hu n))
  refine ⟨1 + ∑ m ∈ Finset.range N, |u m| * (1 + m : ℝ) ^ n, by positivity, fun m => ?_⟩
  have hpos : (0 : ℝ) < (1 + m) ^ n := by positivity
  obtain hm | hm := le_or_gt N m
  · refine (hN m hm).trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right ?_))
    positivity
  · rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have h := Finset.single_le_sum (f := fun m : ℕ => |u m| * (1 + m : ℝ) ^ n)
      (fun _ _ => by positivity) (Finset.mem_range.2 hm)
    have h1 : u m * (1 + m : ℝ) ^ n ≤ |u m| * (1 + m : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hpos.le
    linarith

/-- A bound for the commutators with the observables of norm at most one gives a bound for the
commutators with all observables. -/
theorem norm_commutator_le_mul {d : V → ℕ} {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {h : A} {Y : Finset V} {K : ℝ}
    (hK : ∀ b : VolumeOp d Y, ‖b‖ ≤ 1 → ‖h * ι Y b - ι Y b * h‖ ≤ K) (b : VolumeOp d Y) :
    ‖h * ι Y b - ι Y b * h‖ ≤ K * ‖b‖ := by
  obtain rfl | hb := eq_or_ne b 0
  · simp
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  have h1 := hK (((‖b‖⁻¹ : ℝ) : ℂ) • b) (by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hb'.ne'])
  rw [map_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub, norm_smul, Complex.norm_real, norm_inv,
    norm_norm, inv_mul_le_iff₀ hb', mul_comm] at h1
  exact h1

variable [PseudoMetricSpace V] (G : SiteGeometry V) (hG : ∀ x y, dist x y = G.dist x y)

include hG in
/-- Constants for all powers of the distance determine a function that decays faster than any power
and bounds the commutators with the observables of single sites. -/
theorem exists_decay (C : ℕ → ℝ) : ∃ u : ℝ → ℝ, SuperpolynomialDecay atTop id u ∧
    ∀ {d : V → ℕ} {A : Type w} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A},
      IsQuasiLocalAlgebra d ι → ∀ (j : V) (h : A), IsQuasiLocal (localNet ι) G j h C →
        ∀ (k : V) (b : VolumeOp d {k}), ‖b‖ ≤ 1 →
          ‖h * ι {k} b - ι {k} b * h‖ ≤ u (dist j k) := by
  by_cases hC : ∀ n, 0 ≤ C n
  swap
  · exact ⟨0, superpolynomialDecay_zero _ _, fun _ _ _ h => absurd h.nonneg hC⟩
  have h0 : ∀ R : ℝ, 1 ≤ R → ∀ n, 0 ≤ C n / R ^ n := fun R hR n =>
    div_nonneg (hC n) (by positivity)
  refine ⟨fun r => if r < 1 then 2 * C 0 else ⨅ n, C n / r ^ n,
    Published.QuantumLattice.superpolynomialDecay_of_eventually_le (fun R => ?_) fun n =>
      ⟨2 ^ n * C n, ?_⟩, fun {d A _ ι} hι j h hh k b hb => ?_⟩
  · split_ifs with hR
    · exact mul_nonneg zero_le_two (hC 0)
    · exact Real.iInf_nonneg (h0 R (not_lt.1 hR))
  · filter_upwards [eventually_ge_atTop 1] with R hR
    rw [if_neg (not_lt.2 hR)]
    refine (ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact h0 R hR n⟩ n).trans ?_
    rw [mul_comm (2 ^ n : ℝ), mul_assoc, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (hC n)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) n
  · rw [hG]
    dsimp only
    split_ifs with hR
    · refine (Published.QuantumLattice.norm_commutator_le hι h b hb).trans ?_
      exact mul_le_mul_of_nonneg_left hh.1 zero_le_two
    · refine le_ciInf fun n => ?_
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ G.dist j k by
        exact_mod_cast not_lt.1 hR)
      refine (hh.commutator_le n m (Y := {k}) (by simp [hm]) ⟨b, rfl⟩).trans ?_
      rw [hm, Nat.cast_add, Nat.cast_one, add_comm (m : ℝ)]
      exact mul_le_of_le_one_right (div_nonneg (hC n) (by positivity))
        ((hι.norm_apply _ b).trans_le hb)

include hG in
/-- A function that decays faster than any power and bounds the commutators with the observables of
single sites determines constants for all powers of the distance. -/
theorem exists_constants {u : ℝ → ℝ} (hu : SuperpolynomialDecay atTop id u) (M : ℝ) :
    ∃ C : ℕ → ℝ, ∀ {d : V → ℕ} {A : Type w} [CStarAlgebra A]
      {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}, IsQuasiLocalAlgebra d ι →
        ∀ (j : V) (h : A), ‖h‖ ≤ M → (∀ (k : V) (b : VolumeOp d {k}), ‖b‖ ≤ 1 →
          ‖h * ι {k} b - ι {k} b * h‖ ≤ u (dist j k)) → IsQuasiLocal (localNet ι) G j h C := by
  obtain ⟨S, hS, hS'⟩ := exists_sum_inv_one_add_pow_le G.growth_nonneg G.card_le
    (le_refl (G.dim + 2))
  choose c hc0 hc using fun n => exists_forall_le hu (G.dim + 2 + n)
  refine ⟨fun n => |M| + 2 * (S * c n), fun {d A _ ι} hι j h hM hb => ⟨?_, fun n => ?_, ?_⟩⟩
  · have := hc0 0
    exact hM.trans ((le_abs_self M).trans (le_add_of_nonneg_right (by positivity)))
  · have := hc0 n
    positivity
  · rintro n R Y hY _ ⟨b, rfl⟩
    change ‖h * ι Y b - ι Y b * h‖ ≤ (|M| + 2 * (S * c n)) / (1 + R : ℝ) ^ n * ‖ι Y b‖
    rw [hι.norm_apply]
    refine norm_commutator_le_mul (fun b h1 => ?_) b
    refine (Published.QuantumLattice.norm_commutator_le_sum hι h hb b h1).trans ?_
    have h2 : ∑ k ∈ Y, u (dist j k) ≤ S * c n * ((1 + R : ℝ) ^ n)⁻¹ := by
      calc ∑ k ∈ Y, u (dist j k)
          ≤ ∑ k ∈ Y, ((1 + G.dist j k : ℝ) ^ (G.dim + 2))⁻¹ * (c n * ((1 + R : ℝ) ^ n)⁻¹) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [hG]
            refine (hc n _).trans ?_
            rw [pow_add, mul_inv, mul_left_comm]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hc0 n)) (by positivity)
            refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _)
            have : (R : ℝ) < G.dist j k := by exact_mod_cast hY k hk
            linarith
        _ = (∑ k ∈ Y, ((1 + G.dist j k : ℝ) ^ (G.dim + 2))⁻¹) * (c n * ((1 + R : ℝ) ^ n)⁻¹) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ S * (c n * ((1 + R : ℝ) ^ n)⁻¹) :=
            mul_le_mul_of_nonneg_right (hS' j Y) (mul_nonneg (hc0 n) (by positivity))
        _ = S * c n * ((1 + R : ℝ) ^ n)⁻¹ := (mul_assoc _ _ _).symm
    rw [div_eq_mul_inv, add_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h2 zero_le_two).trans (le_add_of_nonneg_left (by positivity))

variable {d : V → ℕ} {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

include hG in
/-- **The two notions of a quasi-local observable agree.** Let the sites have the distance of the
geometry `G`. An element of the quasi-local algebra satisfies
`Published.QuantumLattice.IsQuasiLocalAt` at the site `j` exactly when it satisfies
`LatticeDynamics.IsQuasiLocal` there for some constants, with the algebras of the finite sets of
sites as the local algebras. -/
theorem isQuasiLocalAt_iff (hι : IsQuasiLocalAlgebra d ι) (j : V) (h : A) :
    Published.QuantumLattice.IsQuasiLocalAt hι j h ↔
      ∃ C : ℕ → ℝ, IsQuasiLocal (localNet ι) G j h C := by
  constructor
  · rintro ⟨u, hu, hb⟩
    obtain ⟨C, hC⟩ := exists_constants G hG hu ‖h‖
    exact ⟨C, hC hι j h le_rfl hb⟩
  · rintro ⟨C, hC⟩
    obtain ⟨u, hu, hb⟩ := exists_decay G hG C
    exact ⟨u, hu, hb hι j h hC⟩

end Published.Links.QuasiLocalTerm
