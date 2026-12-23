/-
Flat `SU(2)`-connections on manifolds with a perfect fundamental group.
-/
import Canon.Lemmas.Gauge.Holonomy.Classification
import Canon.Lemmas.Gauge.Holonomy.Existence
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Flat connections over a perfect fundamental group

Where the fundamental group is perfect every abelian representation is trivial, so a flat
`SU(2)`-connection that is not irreducible is carried from the trivial one
(`Gauge.exists_carries_trivial_of_not_isIrreducible`): the trivial connection is the only
reducible flat connection up to gauge.
-/

namespace Gauge

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Set

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

universe u

/-- A homomorphism with commuting values on a perfect group is trivial. -/
theorem monoidHom_eq_one_of_perfect {G H : Type*} [Group G] [Group H]
    (hG : _root_.commutator G = ⊤) (f : G →* H) (hf : ∀ a b, Commute (f a) (f b)) : f = 1 := by
  have h : _root_.commutator G ≤ f.ker := by
    refine Subgroup.commutator_le.2 fun a _ b _ => ?_
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact hf a b
  refine MonoidHom.ext fun a => ?_
  exact MonoidHom.mem_ker.1 (h (hG ▸ Subgroup.mem_top a))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The trivial connection of `SU(2)` is flat and the constant transport is its transport. -/
theorem isTransport_trivial :
    ∃ τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ),
      (∀ x₀, τ.holonomyHom x₀ = 1) ∧
        IsTransport (Connection.trivial I M (specialUnitaryGroup (Fin 2) ℂ)) τ := by
  refine ⟨⟨fun _ => 1, fun _ _ => (one_mul 1).symm, fun _ => rfl⟩, fun x₀ => ?_, ?_⟩
  · refine MonoidHom.ext fun c => ?_
    induction c using Quotient.inductionOn with
    | _ p => exact inv_one
  · intro U hU h hh a b γ hγ
    have h1 : IsPrimitiveOn (Connection.trivial I M (specialUnitaryGroup (Fin 2) ℂ)) U
        fun _ => 1 := by
      refine ⟨fun x _ => contMDiffAt_const, fun x _ v => ?_⟩
      simp only [OneMemClass.coe_one, mfderiv_const]
      exact ((one_mul (0 : Matrix (Fin 2) (Fin 2) ℂ))).symm
    have h2 := hh.inv_mul_eq_of_path hU h1 γ hγ
    simpa using h2

/-- **Reducible flat connections over a perfect fundamental group.**  On a connected compact
manifold with perfect fundamental group a flat `SU(2)`-connection which is not irreducible is
carried from the trivial connection by a gauge transformation. -/
theorem exists_carries_trivial_of_not_isIrreducible [T2Space M] [CompactSpace M]
    [ConnectedSpace M] {x₀ : M} (hπ : _root_.commutator (FundamentalGroup M x₀) = ⊤)
    {A : Connection I M (specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat)
    (hirr : ¬ A.IsIrreducible) :
    ∃ g : GaugeTransformation I M (specialUnitaryGroup (Fin 2) ℂ),
      g.Carries (Connection.trivial I M (specialUnitaryGroup (Fin 2) ℂ)) A := by
  have : PathConnectedSpace M := pathConnectedSpace_of_boundaryless (I := I)
  obtain ⟨τ, hτ⟩ := exists_isTransport A hA
  obtain ⟨τ₀, h0, hτ₀⟩ := isTransport_trivial (I := I) (M := M)
  have hab : ∀ γ δ, Commute (τ.holonomyHom x₀ γ) (τ.holonomyHom x₀ δ) := fun γ δ => by
    by_contra hne
    exact hirr ((hτ.isIrreducible_iff hA x₀).2 ⟨γ, δ, hne⟩)
  have h1 := monoidHom_eq_one_of_perfect hπ _ hab
  have hA₀ : (Connection.trivial I M (specialUnitaryGroup (Fin 2) ℂ)).IsFlat :=
    isFlat_of_forall_exists_isPrimitiveOn fun x => ⟨univ, fun _ => 1, isOpen_univ, mem_univ x,
      fun x _ => contMDiffAt_const, fun x _ v => by
        simp only [OneMemClass.coe_one, mfderiv_const]
        exact ((one_mul (0 : Matrix (Fin 2) (Fin 2) ℂ))).symm⟩
  obtain ⟨g, hg, -⟩ := hτ₀.exists_carries_of_conj hA₀ hA hτ x₀ 1 fun γ => by
    rw [h1, h0]
    simp
  exact ⟨g, hg⟩

end

end Gauge
