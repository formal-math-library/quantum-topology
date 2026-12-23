/-
The series of configuration space integrals as a sum over isomorphism classes of graphs.
-/
import Canon.Jacobi.ConfigurationSeries
import Canon.Lemmas.Checks.Witnesses.ConfigurationLabels
import Canon.Lemmas.Jacobi.Vacuum.LogConnected

/-!
# The series of configuration space integrals, by isomorphism classes

The series is defined as a sum over the graphs with named vertices and slots.  Here it is the sum
over the isomorphism classes, each graph weighted by its integral and divided by the number of its
automorphisms.

## Main result

* `Jacobi.Space.isConfigurationSeries_iff`
-/

noncomputable section

namespace Jacobi.Space

open Module Diagram
open FurtherNotions.GraphNamings (IsIsomorphic automorphismCount renamings)
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

/-- The sum over the named graphs is the sum over the isomorphism classes. -/
theorem finsum_smul_of_eq_sum_classes {d : ℕ} {S : Finset (Diagram (Fin (2 * d)) Empty)}
    (hS : ∀ D ∈ S, D.HasNoLoop)
    (hS' : ∀ D : Diagram (Fin (2 * d)) Empty, D.HasNoLoop → ∃! D₀, D₀ ∈ S ∧ IsIsomorphic D₀ D)
    {J : Diagram (Fin (2 * d)) Empty → ℝ}
    (hJ : ∀ D : Diagram (Fin (2 * d)) Empty, D.HasNoLoop → D.IsConfigurationIntegral o η (J D)) :
    (Diagram.namingCount d : ℝ)⁻¹ •
        ∑ᶠ D ∈ {D : Diagram (Fin (2 * d)) Empty | D.HasNoLoop}, J D • Space.of ℝ (2 * d) D =
      ∑ D ∈ S, (J D / automorphismCount D) • Space.of ℝ (2 * d) D := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ => ?_)
  let act : MulAction (Equiv.Perm (Fin (2 * d) × Fin 3)) (Diagram (Fin (2 * d)) Empty) :=
    { smul := FurtherNotions.GraphNamings.rename
      one_smul := FurtherNotions.GraphNamings.rename_one
      mul_smul := FurtherNotions.GraphNamings.rename_mul }
  have hiso : ∀ D D', IsIsomorphic D D' ↔ ∃ e : renamings (2 * d), e • D = D' := fun D D' =>
    ⟨fun ⟨e, he, h⟩ => ⟨⟨e, he⟩, FurtherNotions.GraphNamings.rename_eq_iff.2 h⟩,
      fun ⟨e, h⟩ => ⟨e, e.2, FurtherNotions.GraphNamings.rename_eq_iff.1 h⟩⟩
  have key := FurtherNotions.GraphNamings.finsum_div_card (G := renamings (2 * d))
    (T := {D : Diagram (Fin (2 * d)) Empty | D.HasNoLoop}) (S := S)
    (f := fun D => J D * φ (Space.of ℝ (2 * d) D))
    (fun D hD e => ((hiso D _).2 ⟨e, rfl⟩).hasNoLoop (hS D hD))
    (fun D hD => by simpa only [hiso] using hS' D hD)
    fun D hD e => by
      have h1 := (hiso D _).2 ⟨e, rfl⟩
      have h2 := congrArg φ (Checks.ConfigurationLabels.smul_cls_eq h1 (hJ D (hS D hD))
        (hJ _ (h1.hasNoLoop (hS D hD))))
      simpa only [Diagram.cls_fin, map_smul, smul_eq_mul] using h2
  have hfin := Vacuum.finite_diagram (2 * d)
  rw [FurtherNotions.GraphNamings.card_renamings] at key
  have h3 : φ (∑ᶠ D ∈ {D : Diagram (Fin (2 * d)) Empty | D.HasNoLoop}, J D • Space.of ℝ (2 * d) D) =
      ∑ᶠ D ∈ {D : Diagram (Fin (2 * d)) Empty | D.HasNoLoop}, J D * φ (Space.of ℝ (2 * d) D) := by
    rw [← LinearMap.toAddMonoidHom_coe, AddMonoidHom.map_finsum_mem _ _ (Set.toFinite _)]
    simp
  rw [map_sub, map_smul, h3, smul_eq_mul, sub_eq_zero]
  refine key.trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  have h4 : Nat.card (MulAction.stabilizer (renamings (2 * d)) D) = automorphismCount D :=
    Nat.card_congr ((Equiv.subtypeEquivRight fun e => MulAction.mem_stabilizer_iff.trans
      FurtherNotions.GraphNamings.rename_eq_iff).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ renamings (2 * d)) fun e =>
        ∀ h, D.slotPair (e h) = e (D.slotPair h)))
  rw [h4, map_smul, smul_eq_mul]
  ring

/-- **The series `Σ_Γ I(Γ)/|Aut Γ| [Γ]`.**  Let `S d` contain one graph of every isomorphism class
of trivalent graphs without loops on `2d` vertices.  A series is the series of configuration space
integrals exactly if these graphs have integrals `I` and its term of every degree `d` is the sum
over `S d` of the classes of the graphs, with the integrals divided by the numbers of
automorphisms. -/
theorem isConfigurationSeries_iff {Z : Space.Completed ℝ}
    {S : ∀ d, Finset (Diagram (Fin (2 * d)) Empty)} (hS : ∀ d, ∀ D ∈ S d, D.HasNoLoop)
    (hS' : ∀ d, ∀ D : Diagram (Fin (2 * d)) Empty, D.HasNoLoop →
      ∃! D₀, D₀ ∈ S d ∧ IsIsomorphic D₀ D) :
    IsConfigurationSeries o η Z ↔ ∀ d, ∃ I : Diagram (Fin (2 * d)) Empty → ℝ,
      (∀ D ∈ S d, D.IsConfigurationIntegral o η (I D)) ∧
        GradedCompletion.component (Space.degreePart ℝ) d Z =
          ∑ D ∈ S d, (I D / automorphismCount D) • Space.of ℝ (2 * d) D := by
  refine forall_congr' fun d => ⟨fun ⟨J, hJ, hZ⟩ => ⟨J, fun D hD => hJ D (hS d D hD), ?_⟩,
    fun ⟨I, hI, hZ⟩ => ?_⟩
  · rw [hZ, finsum_smul_of_eq_sum_classes (hS d) (hS' d) hJ]
  · have h : ∀ D : Diagram (Fin (2 * d)) Empty, ∃ r : ℝ,
        D.HasNoLoop → D.IsConfigurationIntegral o η r := fun D => by
      by_cases hD : D.HasNoLoop
      · obtain ⟨D₀, ⟨h₀, e, he, hDe⟩, -⟩ := hS' d D hD
        obtain ⟨σ, τ, rfl⟩ := FurtherNotions.GraphNamings.mem_renamings_iff.1 he
        exact ⟨_, fun _ =>
          Checks.ConfigurationLabels.isConfigurationIntegral_renamed hDe (hI D₀ h₀)⟩
      · exact ⟨0, fun h => absurd h hD⟩
    choose J hJ using h
    refine ⟨J, hJ, ?_⟩
    rw [hZ, finsum_smul_of_eq_sum_classes (hS d) (hS' d) hJ]
    exact Finset.sum_congr rfl fun D hD => by
      rw [Vacuum.configurationIntegral_unique o (hI D hD) (hJ D (hS d D hD))]

end Jacobi.Space

end
