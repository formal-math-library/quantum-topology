/-
Functions on the half-plane with poles on finitely many orbits.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Moebius
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Uniqueness

/-!
# Functions on the half-plane with poles on finitely many orbits

Tuples of functions, given off the orbits of finitely many points of the half-plane under a
cocompact group, with poles of bounded order at these points.

## Main definitions

* `LaszloVacuum.offOrbits`: the points off the orbits.
* `LaszloVacuum.IsPolarTuple`: tuples of functions with poles of bounded order.
-/

open Complex Set Filter Topology Metric
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge FurtherTheory.Faithful
open scoped MatrixGroups

noncomputable section

namespace LaszloVacuum

variable {Γ J : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {P : Set ℂ} {n : ℂ → ℕ} {f : ℂ → J → ℂ}
  {z : ℂ}

/-- The points of the half-plane off the orbits of the points of a set. -/
def offOrbits (ι : Γ →* SL(2, ℝ)) (P : Set ℂ) : Set ℂ :=
  {z | z ∈ upperHalfPlaneSet ∧ ∀ p ∈ P, ∀ γ, moebius (ι γ) p ≠ z}

/-- Tuples of functions, given off the orbits of `P`, with poles of order at most `n p` at the
points `p` of `P`. -/
structure IsPolarTuple (ι : Γ →* SL(2, ℝ)) (P : Set ℂ) (n : ℂ → ℕ) (f : ℂ → J → ℂ) : Prop where
  differentiableAt : ∀ z ∈ offOrbits ι P, ∀ j, DifferentiableAt ℂ (fun w => f w j) z
  exists_analyticAt : ∀ p ∈ P, ∀ j, ∃ b, AnalyticAt ℂ b p ∧
    ∀ᶠ z in 𝓝[≠] p, (z - p) ^ n p * f z j = b z

/-- The points off the orbits are an invariant set. -/
theorem moebius_mem_offOrbits (hP : P ⊆ upperHalfPlaneSet) (γ : Γ) (hz : z ∈ offOrbits ι P) :
    moebius (ι γ) z ∈ offOrbits ι P :=
  ⟨moebius_mem _ hz.1, fun p hp δ hδ => hz.2 p hp (γ⁻¹ * δ) (by
    rw [map_mul, moebius_mul _ _ (hP hp), hδ, map_inv, moebius_inv_moebius _ hz.1])⟩

/-- The points of the set are not off its orbits. -/
theorem notMem_offOrbits (hP : P ⊆ upperHalfPlaneSet) (hz : z ∈ P) : z ∉ offOrbits ι P := fun h =>
  h.2 z hz 1 (by rw [map_one, moebius_one (hP hz)])

/-- The orbits of finitely many points are discrete. -/
theorem eventually_mem_offOrbits (h : IsProperCocompact ι) (hP : P.Finite)
    (hPU : P ⊆ upperHalfPlaneSet) (hz : z ∈ upperHalfPlaneSet) :
    ∀ᶠ w in 𝓝[≠] z, w ∈ offOrbits ι P := by
  refine Eventually.and (nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz))
    ((eventually_all_finite hP).2 fun p hp => ?_)
  filter_upwards [eventually_moebius_ne h (hPU hp) hz] with w hw γ hγ
  exact hw.2 γ⁻¹ (by rw [← hγ, map_inv, moebius_inv_moebius _ (hPU hp)])

/-- Each point has a disc without other points of the orbits. -/
theorem exists_radius (h : IsProperCocompact ι) (hP : P.Finite) (hPU : P ⊆ upperHalfPlaneSet)
    (hz : z ∈ upperHalfPlaneSet) :
    ∃ r > 0, ∀ w ∈ closedBall z r, w ≠ z → w ∈ offOrbits ι P := by
  obtain ⟨r, hr, h1⟩ := nhds_basis_closedBall.eventually_iff.1
    (eventually_nhdsWithin_iff.1 (eventually_mem_offOrbits h hP hPU hz))
  exact ⟨r, hr, fun w hw hwz => h1 hw hwz⟩

/-- The points off the orbits are an open set. -/
theorem eventually_nhds_mem_offOrbits (h : IsProperCocompact ι) (hP : P.Finite)
    (hPU : P ⊆ upperHalfPlaneSet) (hz : z ∈ offOrbits ι P) : ∀ᶠ w in 𝓝 z, w ∈ offOrbits ι P := by
  filter_upwards [eventually_nhdsWithin_iff.1 (eventually_mem_offOrbits h hP hPU hz.1)] with w hw
  by_cases hwz : w = z
  · exact hwz ▸ hz
  · exact hw hwz

/-- Tuples of functions with poles can be multiplied with scalars. -/
theorem IsPolarTuple.const_smul (hf : IsPolarTuple ι P n f) (c : ℂ) :
    IsPolarTuple ι P n fun z => c • f z where
  differentiableAt z hz j := (hf.differentiableAt z hz j).const_mul c
  exists_analyticAt p hp j := by
    obtain ⟨b, hb, hfb⟩ := hf.exists_analyticAt p hp j
    exact ⟨fun z => c * b z, analyticAt_const.mul hb, hfb.mono fun z hz =>
      (mul_left_comm _ _ _).trans (congrArg _ hz)⟩

/-- The sums of multiples of the functions. -/
theorem IsPolarTuple.sum_mul [Fintype J] (hf : IsPolarTuple ι P n f) (c : J → ℂ) :
    IsPolarTuple ι P n fun z (_ : Unit) => ∑ j, c j * f z j where
  differentiableAt z hz _ :=
    DifferentiableAt.fun_sum fun j _ => (hf.differentiableAt z hz j).const_mul (c j)
  exists_analyticAt p hp _ := by
    choose b hb hfb using hf.exists_analyticAt p hp
    refine ⟨fun z => ∑ j, c j * b j z,
      Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (hb j), ?_⟩
    filter_upwards [eventually_all.2 hfb] with z hz
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← hz j, mul_left_comm]

end LaszloVacuum

end
