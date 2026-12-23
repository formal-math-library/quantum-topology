/-
The low discs of long necks are pairs for short parameters.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Fit
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.PathCounts
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.LowCrossings

/-!
# The paths of long necks are split

Let the discs of low index of long necks lie in the image of `Θ`.  For short parameters the pairs of
a low disc of the surface and a crossing of the torus lie in its domain, so that the low discs of
the necks are pairs.

## Main results

* `FurtherProofs.NeckTriangles.TripleSetup.eventually_hasSplitDiscs`: long necks are split.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold NNReal ENNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)}
  (hk : D.k = 1) {N : ℕ}
  (hN : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) N)
  (hO : IsOpen O) (hξ : ∀ ξ ∈ S.crossings, ξ ∈ O)
include hk hN

/-- Finitely many discs of index one join two selected generators. -/
theorem TripleSetup.finite_disc (S : TripleSetup Δ J K V T) {i j : Fin 3} (hij : i < j)
    {x y : D.Generator i j} (hx : x ∈ V i j) (hy : y ∈ V i j) :
    Finite (Degeneration.Disc (D.curve i) (D.curve j) (J i j) x y) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hr := S.regular_path i j hij
  exact finite_disc_of_hasLowDomainBound (A := Δ.pairData i j hij.ne) (p := 3)
    (fun x _ y _ φ _ _ _ u hu ⟨z, z', hne⟩ => hr.isMinusRegular x y φ u hu <| by
      by_contra! hc
      exact hne ((hc z).trans (hc z').symm)) (by norm_num) ENNReal.ofNat_ne_top hr.path hk
    (hN i j hij) hx hy

include hO hξ

/-- **Low discs fit**: for short parameters they are outer or inner tuples. -/
theorem TripleSetup.eventually_disc_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, i < j → ∀ u,
    IsLowDisc (J i j) (V i j) (V i j) 1 u → ∀ z,
      u z ∈ outerTuples S.coord (t ^ 5) ∨ u z ∈ innerTuples S.coord O := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  by_cases hij : i < j
  · have : Finite (D.Generator i j) := (D.pair i j hij.ne).finite_generator
    have key : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x y : V i j,
        ∀ d : Degeneration.Disc (D.curve i) (D.curve j) (J i j) x.1 y.1, ∀ v ∈ d.2.1, ∀ z,
          v z ∈ outerTuples S.coord (t ^ 5) ∨ v z ∈ innerTuples S.coord O := by
      refine eventually_all.2 fun x => eventually_all.2 fun y =>
        haveI := S.finite_disc hk hN hij x.2 y.2
        eventually_all.2 fun d => ?_
      obtain ⟨u, hu, hd⟩ := d.2.2
      have hlow : IsLowDisc (J i j) (V i j) (V i j) 1 u :=
        ⟨exists_ne_of_index_eq_one hij d.1.2 hu, x, x.2, y, y.2, d.1.1, 1, d.1.2, le_rfl, hu⟩
      filter_upwards [eventually_outer_or_inner S.target hO (isClosed_empty (X := Unit))
        (isCompact_range (u.continuous.prodMk continuous_const)) (forall_mem_range.2 fun z hz =>
          ⟨⟨hξ _ (S.disc_mem_crossings i j hij u hlow z hz),
            (S.points_crossing _ (S.disc_mem_crossings i j hij u hlow z hz)).2⟩,
            notMem_empty ()⟩)] with t ht v hv z
      rw [hd] at hv
      obtain ⟨r, hr, rfl⟩ := IsTranslate.exists_eq_comp_diskTranslation hv
      exact (ht _ ⟨diskTranslation r hr z, rfl⟩).imp id And.left
    filter_upwards [key] with t ht _ u ⟨hne, x, hx, y, hy, φ, μ, hμ, hμ1, hu⟩ z
    obtain rfl : μ = 1 := le_antisymm hμ1 ((S.regular_path i j hij).hasPositiveIndex (by norm_num)
      ENNReal.ofNat_ne_top x y φ u hu hne μ hμ)
    exact ht ⟨x, hx⟩ ⟨y, hy⟩ ⟨⟨φ, hμ⟩, {v | IsTranslate u v}, u, hu, rfl⟩ u (IsTranslate.refl u) z
  · exact Eventually.of_forall fun _ h => absurd h hij

/-- **The paths of long necks are split**: for short parameters the low discs are pairs. -/
theorem TripleSetup.eventually_hasSplitDiscs (hT : T.HasSimpleDiscs) (hconf : S.HasConfinedDiscs) :
    ∀ᶠ s : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, s.1 ≤ 2 * T.radius ∧ ∀ χ c hc hdis β Δ' J' K' Θ,
      IsNeckTriple S B C O s.1 s.2 χ c hc hdis β Δ' J' K' Θ → HasSplitDiscs S hc hdis J' Θ := by
  have hρ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ 2 * T.radius :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith [T.radius_pos]))
  filter_upwards [hconf B C O hO hξ, hρ.prod_inl _,
    (S.eventually_disc_mem hk hN hO hξ).prod_inr _] with s h₁ h₂ h₃
  refine ⟨h₂, fun χ c hc hdis β Δ' J' K' Θ h => ⟨fun i j hij u hu p hpi hpj z => ?_,
    fun i j hij p q => h₁ _ _ _ _ _ _ _ _ _ h i j hij p q⟩⟩
  have hp := (hT.crossing_mem hij hpi hpj).2
  rcases h₃ i j hij u hu z with h' | h'
  · exact h.mem_source _ h' _ hp
  · exact h.mem_source_inner _ h' _ hp fun hm => disjoint_left.1 (T.markDiscs_disjoint i) hm hpi

end FurtherProofs.NeckTriangles

end
