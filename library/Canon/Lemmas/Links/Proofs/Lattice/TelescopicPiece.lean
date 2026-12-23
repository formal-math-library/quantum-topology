/-
The telescopic decomposition of a time average along a sequence of sets of sites.
-/
import Canon.Lemmas.LatticeDynamics.Heisenberg
import Canon.Lemmas.LatticeDynamics.LocalPiece
import Canon.Lemmas.Links.Proofs.Lattice.TraceOut
import Canon.Published.Lattice.TelescopicPiece

/-!
# The telescopic decomposition of the time average of an observable

`Published.Lattice.telescopicPiece` decomposes the weighted time average of an observable, which
evolves by the Hamiltonian of a finite volume `Λ`, along the sets `X_n` of the sites at distance at
most `n` from a set `X` of sites.  `LatticeDynamics.IsLocalNet.localPiece` is the decomposition of
any element along any sequence `B` of finite sets, in the proofs that of the time average
`LatticeDynamics.smearedEvolution` along the balls around a site.  They agree if `B n` has the same
sites of `Λ` as `X_n`. Every increasing sequence that begins with a nonempty set and covers `Λ` has
this form for some metric.  An element that does not evolve is its own time average, if the weight
has integral one, so that `localPiece` is always of this kind.

## Main results

* `Published.Links.TelescopicPiece.localPiece_smearedEvolution`: the decompositions agree on a
  quasi-local algebra.
* `Published.Links.TelescopicPiece.localPiece_eq`: the decomposition of an element that does not
  evolve.
* `Published.Links.TelescopicPiece.apply_localPiece_volumeNet`: they agree on the algebra of a
  finite volume.
* `Published.Links.TelescopicPiece.exists_localPiece_eq`: the decomposition along an increasing
  sequence, for a suitable metric.
-/

open Quantum.Lattice LatticeDynamics Published.Lattice

namespace Published.Links.TelescopicPiece

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Λ : Finset V} {B : ℕ → Finset V}

section Metric

variable [MetricSpace V] {X : Finset V}

/-- The sites of `Λ` outside `B n` are those far from `X`, if `B n` consists of the sites near
`X`. -/
theorem sdiff_eq_farSites (hB : ∀ n, ∀ z ∈ Λ, z ∈ B n ↔ ∃ x ∈ X, dist z x ≤ n) (n : ℕ) :
    Λ \ B n = farSites Λ X n := by
  ext z
  simp only [Finset.mem_sdiff, farSites, Finset.mem_filter, ← not_le]
  exact and_congr_right fun hz => by rw [hB n z hz]; push Not; rfl

/-- **The telescopic decompositions agree.** On the net of the local algebras of a quasi-local
algebra, `LatticeDynamics.IsLocalNet.localPiece` of a time average along a sequence `B` of finite
sets is `Published.Lattice.telescopicPiece` around the set `X`, if the sites of `Λ` in `B n` are
those at distance at most `n` from `X`. -/
theorem localPiece_smearedEvolution (hι : IsQuasiLocalAlgebra d ι)
    (hB : ∀ n, ∀ z ∈ Λ, z ∈ B n ↔ ∃ x ∈ X, dist z x ≤ n) (W : ℝ → ℝ) (H : VolumeOp d Λ) (a : A)
    (n : ℕ) :
    hι.isLocalNet_localRange.localPiece Λ B (smearedEvolution W (ι Λ H) a) n =
      telescopicPiece hι W H X a n := by
  have h : smearedEvolution W (ι Λ H) a = Quantum.SpectralFlow.generator W (ι Λ H) a := by
    simp only [Quantum.SpectralFlow.generator, smearedEvolution, heisenberg, Complex.coe_smul]
  rw [h]
  cases n with
  | zero => rw [IsLocalNet.localPiece, TraceOut.expect_eq_traceOut hι, sdiff_eq_farSites hB,
      telescopicPiece]
  | succ n => rw [IsLocalNet.localPiece, TraceOut.expect_eq_traceOut hι,
      TraceOut.expect_eq_traceOut hι, sdiff_eq_farSites hB, sdiff_eq_farSites hB, telescopicPiece]

/-- An element is its own time average if the Hamiltonian is zero and the weight has integral one.
So every value of `LatticeDynamics.IsLocalNet.localPiece` is a term of a telescopic
decomposition. -/
theorem localPiece_eq (hι : IsQuasiLocalAlgebra d ι)
    (hB : ∀ n, ∀ z ∈ Λ, z ∈ B n ↔ ∃ x ∈ X, dist z x ≤ n) {W : ℝ → ℝ} (hW : ∫ t, W t = 1) (a : A)
    (n : ℕ) :
    hι.isLocalNet_localRange.localPiece Λ B a n =
      telescopicPiece hι W (0 : VolumeOp d Λ) X a n := by
  have h : smearedEvolution W (ι Λ 0) a = a := by
    simp [smearedEvolution, heisenberg, integral_smul_const, hW]
  rw [← localPiece_smearedEvolution hι hB, h]

/-- On the net of a finite volume `Λ'`, too, the two decompositions agree, the operators of `Λ'`
being taken in the quasi-local algebra. -/
theorem apply_localPiece_volumeNet (hι : IsQuasiLocalAlgebra d ι) (Λ' : Finset V)
    (hB : ∀ n, ∀ z ∈ Λ, z ∈ B n ↔ ∃ x ∈ X, dist z x ≤ n) {W : ℝ → ℝ} (hW : ∫ t, W t = 1)
    (b : VolumeOp d Λ') (n : ℕ) :
    ι Λ' ((isLocalNet_volumeNet Λ').localPiece Λ B b n) =
      telescopicPiece hι W (0 : VolumeOp d Λ) X (ι Λ' b) n := by
  rw [← localPiece_eq hι hB hW]
  cases n with
  | zero => rw [IsLocalNet.localPiece, IsLocalNet.localPiece, TraceOut.apply_expect_volumeNet hι,
      TraceOut.expect_eq_traceOut hι]
  | succ n => rw [IsLocalNet.localPiece, IsLocalNet.localPiece, map_sub,
      TraceOut.apply_expect_volumeNet hι, TraceOut.apply_expect_volumeNet hι,
      TraceOut.expect_eq_traceOut hι, TraceOut.expect_eq_traceOut hι]

end Metric

/-- Every increasing sequence `B` of finite sets that begins with a nonempty set and covers `Λ`
consists, inside `Λ`, of the sites at distance at most `n` from `B 0`, for some metric on the
sites. So `localPiece_eq` applies to it. -/
theorem exists_metricSpace (hB : Monotone B) (h0 : (B 0).Nonempty) (hΛ : ∀ z ∈ Λ, ∃ n, z ∈ B n) :
    ∃ _ : MetricSpace V, ∀ n, ∀ z ∈ Λ, z ∈ B n ↔ ∃ x ∈ B 0, dist z x ≤ n := by
  classical
  -- the first index of a site of `Λ` outside `B 0`, and `1 / 2` for the other sites
  obtain ⟨w, hw, hw0, hw1⟩ : ∃ w : V → ℝ, (∀ z, 1 / 2 ≤ w z) ∧ (∀ z ∈ B 0, w z = 1 / 2) ∧
      ∀ z ∈ Λ, z ∉ B 0 → ∀ n : ℕ, w z ≤ n ↔ z ∈ B n := by
    refine ⟨fun z => if h : z ∈ Λ ∧ z ∉ B 0 then Nat.find (hΛ z h.1) else 1 / 2, fun z => ?_,
      fun z hz => dif_neg fun h => h.2 hz, fun z hz hz0 n => ?_⟩
    · beta_reduce
      split_ifs with h
      · have h1 : 1 ≤ Nat.find (hΛ z h.1) := (Nat.lt_find_iff _ 0).2 fun m hm => by
          rw [Nat.le_zero.1 hm]
          exact h.2
        exact le_trans (by norm_num) (Nat.one_le_cast.2 h1)
      · exact le_rfl
    · beta_reduce
      rw [dif_pos ⟨hz, hz0⟩, Nat.cast_le, Nat.find_le_iff]
      exact ⟨fun ⟨m, hm, h⟩ => hB hm h, fun h => ⟨n, le_rfl, h⟩⟩
  let m : MetricSpace V :=
    { dist := fun x y => if x = y then 0 else max (w x) (w y)
      dist_self := fun x => if_pos rfl
      dist_comm := fun x y => by simp only [eq_comm, max_comm]
      dist_triangle := fun x y z => by grind
      eq_of_dist_eq_zero := fun {x y} h => by
        by_contra hne
        have h1 : max (w x) (w y) = 0 := (if_neg hne).symm.trans h
        grind }
  refine ⟨m, fun n z hz => ?_⟩
  by_cases hz0 : z ∈ B 0
  · exact iff_of_true (hB n.zero_le hz0) ⟨z, hz0, (dist_self z).trans_le n.cast_nonneg⟩
  have hd {x : V} (hx : x ∈ B 0) : dist z x = w z := by
    have h1 : dist z x = max (w z) (w x) := if_neg (ne_of_mem_of_not_mem hx hz0).symm
    rw [h1, hw0 x hx, max_eq_left (hw z)]
  obtain ⟨x, hx⟩ := h0
  exact ⟨fun h => ⟨x, hx, by rwa [hd hx, hw1 z hz hz0]⟩,
    fun ⟨y, hy, h⟩ => by rwa [hd hy, hw1 z hz hz0] at h⟩

/-- The decomposition `LatticeDynamics.IsLocalNet.localPiece` of a time average along an increasing
sequence `B` of finite sets that begins with a nonempty set and covers `Λ` is the decomposition
`Published.Lattice.telescopicPiece` around `B 0`, for some metric on the sites. -/
theorem exists_localPiece_eq (hι : IsQuasiLocalAlgebra d ι) (hB : Monotone B)
    (h0 : (B 0).Nonempty) (hΛ : ∀ z ∈ Λ, ∃ n, z ∈ B n) :
    ∃ _ : MetricSpace V, ∀ (W : ℝ → ℝ) (H : VolumeOp d Λ) (a : A) (n : ℕ),
      hι.isLocalNet_localRange.localPiece Λ B (smearedEvolution W (ι Λ H) a) n =
        telescopicPiece hι W H (B 0) a n :=
  let ⟨m, h⟩ := exists_metricSpace hB h0 hΛ
  ⟨m, localPiece_smearedEvolution hι h⟩

end Published.Links.TelescopicPiece
