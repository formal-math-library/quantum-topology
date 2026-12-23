/-
Parallel transport of Sobolev connections on the circle.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.InvariantSubgroup
import Canon.Lemmas.Geometry.Manifold.LoopGroup.UnitaryGauge

/-!
# Parallel transport of Sobolev connections

The parallel transport of a connection of class `H^(s-1)`, `s > 1/2`, with skew-adjoint values is
the curve `h` that solves `h' = h a`, `h 0 = 1`, defined through any gauge transformation to a
constant.  It is continuous in the connection and lies in every closed group of unitary elements
whose Lie algebra contains the values of the connection.

## Main definitions

* `LoopGauge.transport`: the parallel transport.

## Main results

* `LoopGauge.transport_eq_of_isConstantGauge`: any gauge fixing computes it.
* `LoopGauge.tendsto_transport`: continuity.
* `LoopGauge.transport_mem`: it stays in the group.
-/

open Filter Function Topology NormedSpace SobolevCircle
open scoped ContDiff Real

noncomputable section

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {T : ℝ} [hT : Fact (0 < T)]
  {s : ℝ}

variable (T) in
open scoped Classical in
/-- **Parallel transport**; it is `1` for connections whose values are not skew-adjoint. -/
def transport (hs : 1 / 2 < s) (a : Vec A (s - 1)) (t : ℝ) : A :=
  if ha : Vec.map (starMap A) a = -a then
    exp (t • (exists_isConstantGauge (T := T) hs a ha).choose_spec.choose) *
      star (Vec.vals hs (exists_isConstantGauge (T := T) hs a ha).choose (t : AddCircle T))
  else 1

variable {hs : 1 / 2 < s} {a : Vec A (s - 1)} {g : Vec A s} {ξ : A}

/-- **Every gauge fixing computes the transport.** -/
theorem transport_eq_of_isConstantGauge (ha : Vec.map (starMap A) a = -a) (hξ : star ξ = -ξ)
    (hu : ∀ x : AddCircle T, Vec.vals hs g x ∈ unitary A) (hg : IsConstantGauge T hs g ξ a)
    (t : ℝ) : transport T hs a t =
      Vec.vals hs g (0 : AddCircle T) * exp (t • ξ) * star (Vec.vals hs g (t : AddCircle T)) := by
  obtain ⟨hξ', -, hu', hg0', hg'⟩ :=
    (exists_isConstantGauge (T := T) hs a ha).choose_spec.choose_spec
  rw [transport, dif_pos ha, ← transport_eq hs ha hξ' hξ hu' hu hg' hg t]
  simp only [hg0', one_mul]

/-- The transport starts at one. -/
theorem transport_zero (hs : 1 / 2 < s) (a : Vec A (s - 1)) : transport T hs a 0 = 1 := by
  rw [transport]
  split_ifs with ha
  · obtain ⟨-, -, -, hg0, -⟩ := (exists_isConstantGauge (T := T) hs a ha).choose_spec.choose_spec
    simp [hg0]
  · rfl

/-- The transport is unitary. -/
theorem transport_mem_unitary (hs : 1 / 2 < s) (a : Vec A (s - 1)) (t : ℝ) :
    transport T hs a t ∈ unitary A := by
  rw [transport]
  split_ifs with ha
  · obtain ⟨hξ, -, hu, -, -⟩ := (exists_isConstantGauge (T := T) hs a ha).choose_spec.choose_spec
    refine mul_mem (UnitaryEquation.mem_unitary_of_mul_star_eq_one ?_) (Unitary.star_mem (hu _))
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
    rw [UnitaryEquation.star_exp_mul_exp hξ, ← exp_add_of_commute
      (((Commute.refl _).smul_left t).smul_right (-t)), ← add_smul, add_neg_cancel, zero_smul,
      exp_zero]
  · exact one_mem _

/-- The transport of a smooth connection solves the equation. -/
theorem transport_truncate_eq (hs : 1 / 2 < s) (ha : Vec.map (starMap A) a = -a) (N : ℕ) {r : ℝ}
    (hsr : s ≤ r) (h1 : 1 / 2 < r - 1) {h : ℝ → A} (hh0 : h 0 = 1)
    (hhu : ∀ t, h t ∈ unitary A) (hhd : ∀ t, HasDerivAt h
      (h t * Vec.vals h1 (Vec.truncate N a : Vec A (r - 1)) (t : AddCircle T)) t) (t : ℝ) :
    transport T hs (Vec.truncate N a : Vec A (s - 1)) t = h t := by
  obtain ⟨g, ξ, hξ, -, hu, hg0, heq, hval⟩ := exists_isConstantGauge_of_solution hs hsr h1 _
    (Vec.contDiff_vals_truncate h1 N a) (star_vals_truncate h1 ha N) hh0 hhu hhd
  rw [Vec.incl_truncate] at heq
  rw [transport_eq_of_isConstantGauge (by rw [Vec.map_truncate, ha, map_neg]) hξ hu heq, hg0,
    one_mul, hval]

/-- **Continuity of the transport.** -/
theorem tendsto_transport (hs : 1 / 2 < s) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {b : ι → Vec A (s - 1)} (hb : ∀ i, Vec.map (starMap A) (b i) = -b i)
    (ha : Vec.map (starMap A) a = -a) (hlim : Tendsto b l (𝓝 a)) (t : ℝ) :
    Tendsto (fun i => transport T hs (b i) t) l (𝓝 (transport T hs a t)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  choose g ξ hξ hξn hu hg0 heq using fun N => exists_isConstantGauge (T := T) hs (b (ns N)) (hb _)
  obtain ⟨φ, g₀, ξ₀, -, -, hξφ, heq₀, hval⟩ :=
    exists_subseq_isConstantGauge hs hξn hu heq (hlim.comp hns)
  refine ⟨φ, ?_⟩
  have hξ₀ : star ξ₀ = -ξ₀ := tendsto_nhds_unique ((continuous_star.tendsto ξ₀).comp hξφ)
    (hξφ.neg.congr fun N => (hξ _).symm)
  have hu₀ : ∀ x : AddCircle T, Vec.vals hs g₀ x ∈ unitary A := fun x =>
    UnitaryEquation.mem_unitary_of_mul_star_eq_one (tendsto_nhds_unique
      ((hval x).mul (hval x).star)
      (tendsto_const_nhds.congr fun N => (Unitary.mem_iff.1 (hu _ x)).2.symm))
  rw [transport_eq_of_isConstantGauge ha hξ₀ hu₀ heq₀]
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  refine (((hval 0).mul ((exp_continuous.tendsto (t • ξ₀)).comp (hξφ.const_smul t))).mul
    (hval (t : AddCircle T)).star).congr fun N => ?_
  exact (transport_eq_of_isConstantGauge (hb _) (hξ _) (hu _) (heq _) t).symm

/-- **The transport stays in the group.** If the one-parameter groups of the kernel of `Q` lie in a
closed group of unitary elements, so does the transport of a connection with values in it. -/
theorem transport_mem (hs : 1 / 2 < s) {K : Submonoid A} (hKc : IsClosed (K : Set A))
    (hKu : ∀ x ∈ K, x ∈ unitary A) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {Q : A →L[ℝ] W} (hQ : ∀ X, Q X = 0 → ∀ δ : ℝ, exp (δ • X) ∈ K)
    (hQa : Vec.map Q a = 0) (ha : Vec.map (starMap A) a = -a) (t : ℝ) :
    transport T hs a t ∈ K := by
  refine hKc.mem_of_tendsto (tendsto_transport hs (b := fun N => Vec.truncate N a)
    (fun N => by rw [Vec.map_truncate, ha, map_neg]) ha (Vec.tendsto_truncate a) t)
    (Eventually.of_forall fun N => ?_)
  have h1 : 1 / 2 < max s 2 - 1 := by linarith [le_max_right s 2]
  have hfd := Vec.contDiff_vals_truncate (T := T) h1 N a
  obtain ⟨h, hh0, hhu, hhd⟩ := UnitaryEquation.exists_solution hfd.continuous
    (fun u => star_vals_truncate h1 ha N (u : AddCircle T))
  rw [transport_truncate_eq hs ha N (le_max_left s 2) h1 hh0 hhu hhd]
  refine UnitaryEquation.mem_of_hasDerivAt hKc hKu (fun u δ => hQ _ ?_ δ)
    (by rw [hh0]; exact K.one_mem) hhd t
  rw [← Vec.vals_map, Vec.map_truncate, hQa, map_zero, map_zero, ContinuousMap.zero_apply]

end LoopGauge
