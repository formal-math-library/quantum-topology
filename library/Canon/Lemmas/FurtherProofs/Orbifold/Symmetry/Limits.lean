/-
Limits and numbers of solutions which correspond under symmetries.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Number
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Bordism
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Limits

/-!
# Numbers of solutions which correspond under symmetries

A group acts on a four-dimensional bundle with ends, and on the bundles of the ends. Connections
with the limits `x` are carried to connections with the limits which correspond to `x`. So equations
which the group keeps have as many solutions with the one limits as with the others.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsSymmetry.carry_mem_withLimits`: the limits of
  connections which correspond.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsSymmetry.parity_perm`: **the numbers of
  solutions** for limits which correspond are equal.
-/

open scoped Manifold Quaternion
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.IsSymmetry

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] [J.Boundaryless] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ Γ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {U : Γ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : Γ → M → FormSpace} {u : ∀ k, (N k).Symmetries Γ} {R : ℝ}
  (hW : W.IsSymmetry U (fun g k => (u k).isTurn g) R) (h : ∀ g, F.IsTurn F (U g) (b g)) (g : Γ)
include hW

/-- Connections which are static at a time correspond. -/
theorem carry_map_eq_iff {k : κ} {t : ℝ} (ht : R < ε k * t) {y : (N k).Slice}
    {A : M → FormSpace} {B : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} :
    (h g).carry A ((W.endAt k).map (t, y)) = liftForm (((u k).isTurn g).carry B y) ↔
      A ((W.endAt k).map (t, y)) = liftForm (B y) :=
  (h g).carry_map_eq_iff ((u k).isTurn g) hW.nonneg (fun _ => hW.apply_map g k) ht

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- **The limits** of connections which correspond. -/
theorem carry_mem_withLimits {A : M → FormSpace} {x : ∀ k, (N k).CriticalClass} :
    (h g).carry A ∈ W.withLimits (fun k => (u k).perm g (x k)) ↔ A ∈ W.withLimits x := by
  constructor
  · rintro ⟨A₁, R₁, h1, h2, h3⟩
    obtain ⟨A₀, rfl⟩ := (h g).carry.surjective A₁
    refine ⟨A₀, max R₁ R, (h g).isConnection_carry.1 h1, (h g).inClass_carry.1 h2, fun k => ?_⟩
    obtain ⟨⟨B', hB⟩, h4, h5⟩ := h3 k
    obtain ⟨B, rfl⟩ := ((u k).isTurn g).carry.surjective B'
    refine ⟨⟨B, ((u k).isFreeSymmetry g).isCritical_carry.1 hB⟩, ((u k).perm g).injective h4,
      fun t y ht => ?_⟩
    exact (hW.carry_map_eq_iff h g ((le_max_right _ _).trans_lt ht)).1
      (h5 t y ((le_max_left _ _).trans_lt ht))
  · rintro ⟨A₀, R₁, h1, h2, h3⟩
    refine ⟨(h g).carry A₀, max R₁ R, (h g).isConnection_carry.2 h1, (h g).inClass_carry.2 h2,
      fun k => ?_⟩
    obtain ⟨B, h4, h5⟩ := h3 k
    refine ⟨⟨((u k).isTurn g).carry B.1, ((u k).isFreeSymmetry g).isCritical_carry.2 B.2⟩,
      congrArg ((u k).perm g) h4, fun t y ht => ?_⟩
    exact (hW.carry_map_eq_iff h g ((le_max_right _ _).trans_lt ht)).2
      (h5 t y ((le_max_left _ _).trans_lt ht))

/-- **The numbers of solutions** for limits which correspond are equal. -/
theorem parity_perm {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
    (hP : ∀ l, (h g).Keeps (P.term l)) (x : ∀ k, (N k).CriticalClass) :
    (((P.problem fun _ _ => ()).count
      {z | z.2 ∈ W.withLimits fun k => (u k).perm g (x k)} (fun _ => 1) : ℤ) : ZMod 2) =
      (((P.problem fun _ _ => ()).count {z | z.2 ∈ W.withLimits x} (fun _ => 1) : ℤ) : ZMod 2) := by
  have h1 : (h g).IsImage (P.problem fun _ _ => ()) (P.problem fun _ _ => ()) :=
    ⟨fun _ _ => rfl, fun l A x hA => hP l A hA x, fun _ _ => rfl⟩
  have h2 : h1.transfer.isomorphism.pairs ⁻¹'
      {z | z.2 ∈ W.withLimits fun k => (u k).perm g (x k)} = {z | z.2 ∈ W.withLimits x} :=
    Set.ext fun z => hW.carry_mem_withLimits h g
  rw [← h2]
  exact (congrArg Int.cast (h1.transfer.isomorphism.count_eq (σ := fun _ => 1)
    fun z hz w hw h3 h4 hr => ⟨Family.isRegular_of_isGaugeEquivalent
      (F.theory.isCondition_of_contDiff contDiff_const) hz.1 hw.1 h3 h4 hr, rfl⟩)).symm

end FurtherProofs.Orbifold.QuaternionBundle.Ends.IsSymmetry
