/-
Finitely many flat connections up to gauge over a finite fundamental group.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Poincare.FrameBridge
import Canon.Lemmas.GaugeAnalysis.FiniteGroupNondegenerate
import Canon.Lemmas.Gauge.Holonomy.Classification

/-!
# Flat classes over a finite fundamental group

Two homomorphisms `ρ`, `σ` of a finite group into the unit quaternions with
`u = ∑ g, σ g * star (ρ g)` non-zero are conjugate by `u`.  This holds near `ρ`, so compactness
leaves finitely many homomorphisms up to conjugation, and flat connections over a finite
fundamental group fall into finitely many gauge classes.

## Main results

* `GaugeAnalysis.exists_finset_forall_conj`: homomorphisms up to conjugation.
* `GaugeAnalysis.finite_irreducibleCriticalClass_of_flat`: irreducible critical classes.
-/

open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator
open Matrix (specialUnitaryGroup)
open Quaternion (ofMatrixCLM)
open InstantonFloer.Closed FarTopology.InstantonClosed FarTopology.InstantonClosed.Poincare

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

/-- The functions from a group to the unit quaternions that preserve products. -/
def unitHoms (G : Type*) [Mul G] : Set (G → ℍ[ℝ]) :=
  {f | (∀ g, ‖f g‖ = 1) ∧ ∀ g h, f (g * h) = f g * f h}

/-- They form a compact set. -/
theorem isCompact_unitHoms (G : Type*) [Mul G] [Finite G] : IsCompact (unitHoms G) := by
  have := Fintype.ofFinite G
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h : unitHoms G = (⋂ g, {f : G → ℍ[ℝ] | ‖f g‖ = 1}) ∩
        ⋂ g, ⋂ h, {f : G → ℍ[ℝ] | f (g * h) = f g * f h} := by
      ext f
      simp [unitHoms]
    rw [h]
    exact (isClosed_iInter fun g => isClosed_eq (continuous_apply g).norm continuous_const).inter
      (isClosed_iInter fun g => isClosed_iInter fun h =>
        isClosed_eq (continuous_apply (g * h)) ((continuous_apply g).mul (continuous_apply h)))
  · refine (Metric.isBounded_closedBall (x := (0 : G → ℍ[ℝ])) (r := 1)).subset fun f hf => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun g => (hf.1 g).le

variable {G : Type*} [Group G]

/-- Where the averaged intertwiner does not vanish it intertwines. -/
theorem mul_sum_eq_sum_mul [Fintype G] {f k : G → ℍ[ℝ]} (hf : f ∈ unitHoms G)
    (hk : k ∈ unitHoms G) (h : G) :
    k h * ∑ g, k g * star (f g) = (∑ g, k g * star (f g)) * f h := by
  have hs : ∀ g, star (f g) * f g = 1 := fun g => by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hf.1, mul_one,
      Quaternion.coe_one]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  simp only [Equiv.coe_mulLeft, hk.2, hf.2, star_mul, mul_assoc, hs h, mul_one]

/-- **Homomorphisms of a finite group into `SU(2)` fall into finitely many conjugacy classes.** -/
theorem exists_finset_forall_conj [Finite G] :
    ∃ t : Set (G → specialUnitaryGroup (Fin 2) ℂ), t.Finite ∧
      ∀ σ : G →* specialUnitaryGroup (Fin 2) ℂ, ∃ ρ ∈ t, ∃ c : specialUnitaryGroup (Fin 2) ℂ,
        ∀ g, σ g = c⁻¹ * ρ g * c := by
  have := Fintype.ofFinite G
  set q : specialUnitaryGroup (Fin 2) ℂ → ℍ[ℝ] := fun m => ofMatrixCLM m.1 with hq
  have hqm : ∀ m, Quaternion.toMatrix (q m) = m.1 := fun m =>
    Quaternion.toMatrix_ofMatrixCLM m.2
  have hq1 : ∀ m, ‖q m‖ = 1 := fun m => Quaternion.norm_ofMatrixCLM m.2
  have hqh : ∀ ρ : G →* specialUnitaryGroup (Fin 2) ℂ, (fun g => q (ρ g)) ∈ unitHoms G :=
    fun ρ => ⟨fun g => hq1 _, fun g h => Quaternion.toMatrix_injective <| by
      rw [map_mul Quaternion.toMatrix, hqm, hqm, hqm, map_mul]; rfl⟩
  obtain ⟨s, hs, hfin, hcover⟩ := (isCompact_unitHoms G).elim_finite_subcover_image
    (b := unitHoms G) (c := fun f => {k : G → ℍ[ℝ] | ∑ g, k g * star (f g) ≠ 0})
    (fun f _ => isOpen_ne_fun (continuous_finsetSum _ fun g _ =>
      (continuous_apply g).mul continuous_const) continuous_const)
    fun f hf => Set.mem_biUnion hf (by
      have h1 : ∀ g, f g * star (f g) = 1 := fun g => by
        rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hf.1, mul_one,
          Quaternion.coe_one]
      simp [h1, ← Quaternion.coe_natCast, ← Quaternion.coe_zero, Fintype.card_ne_zero])
  let toGroup : unitHoms G → G → specialUnitaryGroup (Fin 2) ℂ := fun f g =>
    ⟨Quaternion.toMatrix (f.1 g), Quaternion.toMatrix_mem_specialUnitaryGroup (f.2.1 g)⟩
  refine ⟨toGroup '' {f | f.1 ∈ s}, (hfin.preimage Subtype.val_injective.injOn).image _,
    fun σ => ?_⟩
  obtain ⟨f, hf, hne⟩ : ∃ f ∈ s, ∑ g, q (σ g) * star (f g) ≠ 0 := by
    simpa using hcover (hqh σ)
  refine ⟨toGroup ⟨f, hs hf⟩, ⟨_, hf, rfl⟩, ?_⟩
  set u := ∑ g, q (σ g) * star (f g)
  set v := ‖u‖⁻¹ • u with hv
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hne
  have hv1 : ‖v‖ = 1 := by rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  let w : specialUnitaryGroup (Fin 2) ℂ :=
    ⟨Quaternion.toMatrix v, Quaternion.toMatrix_mem_specialUnitaryGroup hv1⟩
  refine ⟨w⁻¹, fun g => ?_⟩
  rw [inv_inv, eq_mul_inv_iff_mul_eq]
  refine Subtype.ext ?_
  change (σ g).1 * Quaternion.toMatrix v = Quaternion.toMatrix v * Quaternion.toMatrix (f g)
  rw [← hqm (σ g), ← map_mul, ← map_mul, hv, mul_smul_comm, smul_mul_assoc,
    mul_sum_eq_sum_mul (hs hf) (hqh σ) g]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

omit [T2Space M] in
/-- **Over a finite fundamental group a perturbation without effect on the critical points has
finitely many irreducible critical classes.** -/
theorem finite_irreducibleCriticalClass_of_flat (x₀ : M) [Finite (FundamentalGroup M x₀)]
    {P : PerturbationFamily e} {π : P.Element}
    (hcrit : ∀ A ∈ criticalSet P π, starCurvature e A = 0) :
    Finite (IrreducibleCriticalClass P π) := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨t, ht, hconj⟩ := exists_finset_forall_conj (G := FundamentalGroup M x₀)
  have := ht.to_subtype
  have hsurj : ∀ c : IrreducibleCriticalClass P π, ∃ B, IrreducibleCriticalClass.mk B = c :=
    fun ⟨_, B, hB⟩ => ⟨B, Subtype.ext hB⟩
  choose rep hrep using hsurj
  have hA : ∀ c, IsConnection (rep c).1 := fun c => (rep c).2.1.1
  have hF : ∀ c, (gaugeConnection e (hA c)).IsFlat := fun c =>
    (isFlat_gaugeConnection_iff (hA c)).2 (hcrit _ (rep c).2.1)
  choose τ hτ using fun c => Gauge.exists_isTransport _ (hF c)
  choose ρ hρ k hk using fun c => hconj ((τ c).holonomyHom x₀)
  refine Finite.of_injective (fun c => (⟨ρ c, hρ c⟩ : t)) fun c c' h => ?_
  have h' : ρ c = ρ c' := congrArg Subtype.val h
  obtain ⟨g, hg, hgA⟩ := (gaugeEquivalent_gaugeConnection_iff (hA c) (hA c')).1
    (((hτ c).gaugeEquivalent_iff (hF c) (hF c') (hτ c') x₀).2
      ⟨(k c)⁻¹ * k c', fun γ => by rw [hk c', hk c, h']; group⟩)
  rw [← hrep c, ← hrep c']
  exact Subtype.ext (Quot.sound ⟨g, hg, hgA⟩)

end GaugeAnalysis

end
