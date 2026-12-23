/-
Sums of transports whose weights depend on a parameter.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.TransportLoops

/-!
# Weights with a parameter

The weights of finitely many systems of paths may depend on a parameter.  The sums of transports are
then Lipschitz in the connection, uniformly for bounded parameters.

## Main definitions

* `FurtherProofs.PropertyP.WeightedPaths e G x₀ P`: systems of paths with weights.
* `FurtherProofs.PropertyP.WeightedPaths.sum`: the sum of the transports.
* `FurtherProofs.PropertyP.WeightedPaths.translate`: the translates by an element of the group.
* `FurtherProofs.PropertyP.WeightedPaths.add`: the union of two families.

## Main results

* `FurtherProofs.PropertyP.WeightedPaths.exists_norm_sum_sub_le`: the sums are Lipschitz.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι]

variable {e : ι → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {x₀ : M}

variable (e G x₀) in
/-- Finitely many systems of paths from `x₀`, with smooth weights which depend on a parameter. -/
structure WeightedPaths (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  /-- The indices. -/
  index : Type
  /-- There are finitely many. -/
  fintype : Fintype index
  /-- The systems of paths. -/
  path : index → PathSystem e G x₀
  /-- The weights. -/
  weight : index → P × M → ℝ
  /-- A compact set outside of which the weight vanishes. -/
  part : index → Set M
  isCompact_part (k : index) : IsCompact (part k)
  part_subset (k : index) : part k ⊆ (path k).source
  contMDiff_weight (k : index) : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞ (weight k)
  weight_eq_zero (k : index) {z : P × M} : z.2 ∉ part k → weight k z = 0

namespace WeightedPaths

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (S S' : WeightedPaths e G x₀ P)

attribute [local instance] WeightedPaths.fintype

/-- The sum of the transports. -/
def sum (q : G → ℍ[ℝ]) (A : ι → M → ℍ[ℝ]) (p : P) (x : M) : ℍ[ℝ] :=
  transportSum q S.path (fun k y => S.weight k (p, y)) A x

/-- **Gauge transformations act on the sums.** -/
theorem sum_gaugeTransform [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
    (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ) {A : ι → M → ℍ[ℝ]}
    (hA : IsConnection I q A) {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup I q) (p : P) (x : M) :
    S.sum q (gaugeTransform e u A) p x = (u x)⁻¹ * S.sum q A p x * u x₀ :=
  transportSum_gaugeTransform ht he hA hu fun k hx => S.weight_eq_zero k fun h =>
    hx (S.part_subset k h)

/-- **The sums are Lipschitz** in the connection. -/
theorem exists_norm_sum_sub_le (hq : ∀ g, ‖q g‖ = 1) {K : Set P} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ A B : ι → M → ℍ[ℝ], (∀ i, Continuous (A i)) → (∀ i y, (A i y).re = 0) →
      (∀ i, Continuous (B i)) → (∀ i y, (B i y).re = 0) → ∀ ε, 0 ≤ ε →
      (∀ i y, ‖A i y - B i y‖ ≤ ε) → ∀ p ∈ K, ∀ x, ‖S.sum q A p x - S.sum q B p x‖ ≤ C * ε := by
  choose C hC0 hC using fun k => PathSystem.exists_norm_holonomy_sub_le (γ := S.path k)
    (hq (S.path k).element) (S.isCompact_part k) (S.part_subset k)
  choose W hW using fun k => (hK.prod (S.isCompact_part k)).exists_bound_of_continuousOn
    (S.contMDiff_weight k).continuous.continuousOn
  refine ⟨∑ k, |W k| * C k, Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hC0 k),
    fun A B hA hA' hB hB' ε hε h p hp x => ?_⟩
  rw [sum, sum, transportSum, transportSum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← smul_sub, norm_smul, mul_assoc]
  by_cases hx : x ∈ S.part k
  · exact mul_le_mul ((hW k (p, x) ⟨hp, hx⟩).trans (le_abs_self _))
      (hC k A B hA hA' hB hB' ε hε (fun _ _ _ _ i => h i _) x hx) (norm_nonneg _) (abs_nonneg _)
  · rw [S.weight_eq_zero k (z := (p, x)) hx, norm_zero, zero_mul]
    exact mul_nonneg (abs_nonneg _) (mul_nonneg (hC0 k) hε)

/-- The union of two families. -/
def add : WeightedPaths e G x₀ P where
  index := S.index ⊕ S'.index
  fintype := inferInstance
  path := Sum.elim S.path S'.path
  weight := Sum.elim S.weight S'.weight
  part := Sum.elim S.part S'.part
  isCompact_part := Sum.rec S.isCompact_part S'.isCompact_part
  part_subset := Sum.rec S.part_subset S'.part_subset
  contMDiff_weight := Sum.rec S.contMDiff_weight S'.contMDiff_weight
  weight_eq_zero := Sum.rec (fun k _ => S.weight_eq_zero k) fun k _ => S'.weight_eq_zero k

theorem sum_add (q : G → ℍ[ℝ]) (A : ι → M → ℍ[ℝ]) (p : P) (x : M) :
    (S.add S').sum q A p x = S.sum q A p x + S'.sum q A p x :=
  Fintype.sum_sum_type _

/-- The translates by an element of the group. -/
def translate (ht : IsTwist e q) (g : G) : WeightedPaths e G x₀ P where
  index := S.index
  fintype := S.fintype
  path k := (S.path k).translate ht g
  weight k z := S.weight k (z.1, g⁻¹ • z.2)
  part k := (fun x => g • x) '' S.part k
  isCompact_part k := (S.isCompact_part k).image (ht.contMDiff_smul g).continuous
  part_subset k := by
    rintro _ ⟨x, hx, rfl⟩
    show g⁻¹ • g • x ∈ (S.path k).source
    rw [inv_smul_smul]
    exact S.part_subset k hx
  contMDiff_weight k := (S.contMDiff_weight k).comp
    (contMDiff_fst.prodMk ((ht.contMDiff_smul g⁻¹).comp contMDiff_snd))
  weight_eq_zero k z hz := S.weight_eq_zero k fun h => hz ⟨_, h, smul_inv_smul g z.2⟩

/-- The sums of the translates, for paths which run to the points themselves. -/
theorem norm_sum_translate (ht : IsTwist e q) (g : G) (h : ∀ k, (S.path k).element = 1)
    (A : ι → M → ℍ[ℝ]) (p : P) (x : M) :
    ‖(S.translate ht g).sum q A p x‖ = ‖S.sum q A p (g⁻¹ • x)‖ := by
  have h1 : (S.translate ht g).sum q A p x = ((q g⁻¹)⁻¹ * q 1) * S.sum q A p (g⁻¹ • x) := by
    rw [sum, sum, transportSum, transportSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm]
    refine congrArg (S.weight k (p, g⁻¹ • x) • ·) ?_
    show (q ((S.path k).element * g⁻¹))⁻¹ * _ = _ * ((q (S.path k).element)⁻¹ * _)
    rw [h k, one_mul, mul_assoc, mul_inv_cancel_left₀ (ht.ne_zero 1)]
    rfl
  rw [h1, norm_mul, norm_mul, norm_inv, ht.norm_eq_one, ht.norm_eq_one, inv_one, one_mul, one_mul]

end WeightedPaths

end FurtherProofs.PropertyP
