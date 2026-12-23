/-
The elements of arcs and loops are positive in every cluster of an unpunctured surface.
-/
import Canon.Lemmas.MarkedSurface.BandGraph.LoopElementUnique
import Canon.Lemmas.MarkedSurface.SnakeGraph.RealisationChart
import Canon.Lemmas.MarkedSurface.TaggedArc.CuspPuncture
import Canon.Lemmas.MarkedSurface.TaggedArc.EnoughEdges
import Canon.Lemmas.MarkedSurface.TaggedArc.TaggedDictionary
import Canon.Lemmas.FurtherTheorems.LoopPositivity.DeckAxis
import Canon.Lemmas.FurtherTheorems.LoopPositivity.ReachableCluster

/-!
# Positivity in every cluster

On a surface without punctures the cluster variables and the elements of the closed loops that do
not contract are positive Laurent polynomials in the cluster of every reachable seed, over every
coefficient semifield.

## Main results

* `FurtherTheorems.LoopPositivity.mem_positiveLaurent_of_reachable`.
-/

open Set Function FareySet FareySet.IdealTriangulation MarkedSurface ClusterAlgebra Cluster
open scoped Manifold ContDiff

namespace FurtherTheorems.LoopPositivity

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ S₁ : SemifieldSeed P F (Fin n)}

/-- **Positivity in every cluster.**  On a surface without punctures the cluster variables and the
elements of the closed loops that do not contract are positive Laurent polynomials in the cluster
of every reachable seed. -/
theorem mem_positiveLaurent_of_reachable (hS : IsBordered o M)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Injective T)
    (hTri : IsIdealTriangulation (range T)) (R : Realisation o T) (hB₀ : S₀.B = R.matrix)
    (h₁ : S₀.Reachable S₁) :
    S₀.clusterVariables ⊆ (S₁.positiveLaurent : Set F) ∧
      ∀ (ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})) (z : F), ¬ ζ.Nullhomotopic →
        IsLoopElement R S₀ ζ 0 z → z ∈ S₁.positiveLaurent := by
  classical
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, hlift, hπ, hL, hV, hedge⟩ :=
    R.exists_lift_arcsAt
  have := L.isFareyAction
  have := L.isQuotientCoveringMap.toContinuousConstSMul
  have hι := hS.hasEnoughEdges L
  have hB := (hlift.isSignedAdjacencyMatrix_iff hT hTri S₀.B).1 ⟨R, hB₀.symm⟩
  have hY : (L.arcSystem hι).IsTriangulation (range fun i => arcOrbit L (T i)) := by
    have h := (isTriangulation_arcOrbit_iff L hι _).2 hTri
    rwa [← range_comp] at h
  obtain ⟨Mod, Ev, hco, hR, hseed, -, hx, hy⟩ := Farey.exists_start_at hι
    ((arcOrbit_injective L).comp hT) hY hB hV (edge := Sum.elim some fun _ => none)
    (fun i => rfl) hedge
    (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) hπ
  have hpunct : ∀ q : S, ¬ IsPuncture (𝓡∂ 2) M q := fun q hq =>
    (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 hq.2 (hbd q hq.1)
  have hp : ∀ c : C, ¬ IsPunctureCusp G c := fun c hc =>
    hpunct _ ((isPuncture_markedPoint_iff L (CuspOrbit.mk c)).2 ⟨c, rfl, hc⟩)
  have hloop : ∀ (l a : ArcOrbit C G) (q : CuspOrbit C G), ¬ IsLoopAround l a q :=
    fun l a q ⟨b, u, g, hbq, hg, _, _, _⟩ => hp b hg.isPunctureCusp
  refine ⟨fun z hz => ?_, fun ζ z hζ hz => ?_⟩
  · simp only [SemifieldSeed.clusterVariables, mem_iUnion, mem_range] at hz
    obtain ⟨U, hU, i, rfl⟩ := hz
    obtain ⟨V, -, hV'⟩ := exists_triangulation_of_reachable hp hR hco hseed hU
    obtain ⟨a, b, hab, e⟩ := hV' i
    rw [← e]
    exact clusterVar_mem_positiveLaurent hp hR hco hseed h₁ hab.ne
  -- the values of the darts
  let T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin R.faceCount)
      (Fin n ⊕ Fin R.segmentCount) := R.triangulation
  have hs : Surface.SideLeTwo T₀.side := T₀.side_le_two
  have hxv : ∀ e, Ev.toF ((Farey.sideChart hs (Sum.elim some fun _ => none)).x e) =
      Sum.elim S₀.x (fun _ => 1) (R.triangulation.side e.1 e.2) := fun e => by
    have h := hx e
    simp only [hloop, exists_false, Finset.filter_false, Finset.prod_empty, mul_one,
      Farey.Chart.Evaluation.normalized, Ev.toP_x, map_one, div_one] at h
    refine h.trans ?_
    show (Sum.elim some (fun _ => none) (T₀.side e.1 e.2)).elim 1 S₀.x =
      Sum.elim S₀.x (fun _ => 1) (T₀.side e.1 e.2)
    rcases T₀.side e.1 e.2 with i | i <;> rfl
  have hyv : ∀ e, Ev.toP ((Farey.sideChart hs (Sum.elim some fun _ => none)).y e) =
      Sum.elim S₀.y (fun _ => 1) (R.triangulation.side e.1 e.2) := fun e => by
    have h := hy e
    simp only [hloop, exists_false, Finset.filter_false, Finset.prod_empty, div_one] at h
    refine h.trans ?_
    show (Sum.elim some (fun _ => none) (T₀.side e.1 e.2)).elim 1 S₀.y =
      Sum.elim S₀.y (fun _ => 1) (T₀.side e.1 e.2)
    rcases T₀.side e.1 e.2 with i | i <;> rfl
  -- the element is the variable of a closed path
  obtain ⟨-, ⟨hn, -⟩ | ⟨d, c, Pmin, J, s, hc, hP, hJ, hs', he⟩⟩ := hz
  · exact absurd hn hζ
  obtain ⟨η, hη, hf⟩ := hc.1
  have hglue : ∀ j, (Farey.sideChart hs (Sum.elim some fun _ => none)).glue (c.exitDart j) =
      c.entryDart j := fun j =>
    Farey.partner_eq_of_glued hs
      ⟨(c.side_exit j).trans (c.side_entry j).symm, c.exit_ne_entry j⟩
  obtain ⟨t, ht, hsum⟩ :=
    c.exists_sum_eq_mul_loopVar Ev hf.1 hf.1.1 rfl hglue hxv hyv hP J hJ
  obtain rfl : s = t := WithZero.coe_inj.1 (hs'.trans ht.symm)
  have hz : z = c.loopVar Ev hf.1.1 := by
    have hne : SemifieldSeed.coeff (F := F) s * ∏ j, S₀.x (c.label j) ≠ 0 :=
      mul_ne_zero ((Group.isUnit s).map SemifieldSeed.coeff).ne_zero
        (Finset.prod_ne_zero_iff.2 fun j _ => S₀.algebraicIndependent.ne_zero _)
    refine mul_left_cancel₀ hne ?_
    rw [he, pow_zero, one_mul, ← hco, hsum]
  -- its deck transformation
  obtain ⟨g, cl, ⟨K, hK, hKp, hKg⟩, hcl, hlink, hg⟩ := hf.exists_isLoopDeck hη hπ hL
  have hg1 : g ≠ 1 := by
    rintro rfl
    exact hζ (Circle.nullhomotopic_of_lift L.isQuotientCoveringMap.isCoveringMap.continuous
      (fun (a : G) e => L.isQuotientCoveringMap.map_smul a) (g := (1 : G)) (fun e => one_smul G e)
      hK (by simpa using hKg 0) ζ fun t _ => hKp t)
  obtain ⟨γ, hγ⟩ := Mod.exists_deck_word g
  obtain ⟨ε, hε, m, hm, e₁⟩ :=
    CrossingPath.exists_wordTrace_eq_loopTurns Mod hf.1 hf.1.1 hcl hlink hg hγ
  -- the same trace from an edge of the reachable seed
  obtain ⟨V, hV₁, -⟩ := exists_triangulation_of_reachable hp hR hco hseed h₁
  obtain ⟨a, b, hab, k1, k2⟩ := exists_isEdge_shifted V hp hg1
  have hmem : ∀ {a b : C}, a ≠ b → Mod.clusterVar Ev (a, false) (b, false) ∈ S₁.positiveLaurent :=
    fun hab => clusterVar_mem_positiveLaurent hp hR hco hseed h₁ hab
  have hinv : (Mod.clusterVar Ev (a, false) (b, false))⁻¹ ∈ S₁.positiveLaurent := by
    rcases hV₁ a b hab with h | ⟨i, h⟩ <;> rw [h]
    · simp [S₁.positiveLaurent.one_mem]
    · exact Subsemiring.subset_closure (.inr ⟨i, rfl⟩)
  obtain ⟨t', ht', ⟨ε', hε', e₂⟩, hmem'⟩ := exists_normalized_trace_mem Mod Ev
    (R := S₁.positiveLaurent) hγ k1 k2
    (fun a => by rw [hco]; exact Subsemiring.subset_closure (.inl (.inl ⟨a, rfl⟩))) hinv
    (hmem fun e => sbtw_asymm (e ▸ k1) k2) (hmem fun e => sbtw_irrefl_left_right (e ▸ k1))
  let H := Farey.sideChart hs (Sum.elim some fun _ => none : Fin n ⊕ Fin R.segmentCount → _)
  have hcut := c.prod_stripDarts_take H.x hglue hf.1.1
  have hband : H.wordTrace (c.entryDart ⟨0, hf.1.1⟩) (Farey.turns (c.loopTurns hf.1.1)) *
      ∏ j, H.x (c.entryDart j) = (-1) ^ (c.loopTurns hf.1.1).length *
        Farey.bandSum H.rot H.glue H.x H.y (c.entryDart ⟨0, hf.1.1⟩) (c.loopTurns hf.1.1) := by
    rw [← hcut]
    exact H.trace_band _ _
  have hprod : ∏ j, H.x (c.entryDart j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => H.x_ne_zero _
  have hpos : Farey.bandSum H.rot H.glue H.x H.y (c.entryDart ⟨0, hf.1.1⟩) (c.loopTurns hf.1.1) /
      ∏ j, H.x (c.entryDart j) ∈ H.pos := by
    refine H.pos.div_mem (H.bandSum_mem _ _) ?_
    rw [← hcut]
    exact (Ev.toF_prod_x _).1
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧
      ((-1) ^ (c.loopTurns hf.1.1).length : Farey.RationalFunctions (Fin n ⊕ Fin n)) = δ :=
    ⟨(-1) ^ (c.loopTurns hf.1.1).length, neg_one_pow_eq_or ℤ _, by push_cast; rfl⟩
  suffices e : Ev.normalized t' = c.loopVar Ev hf.1.1 by rwa [hz, ← e]
  refine Ev.normalized_eq_of_eq_mul ht' hpos hm (ε := ε' * ε * δ) ?_ ?_
  · rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp
  · have hu : (ε' : Farey.RationalFunctions (Fin n ⊕ Fin n)) * ε' = 1 := by
      rcases hε' with rfl | rfl <;> simp
    rw [hδ'] at hband
    rw [← mul_div_assoc, eq_div_iff hprod]
    push_cast
    linear_combination (ε' * ∏ j, H.x (c.entryDart j)) * e₁ - ε' * e₂ * ∏ j, H.x (c.entryDart j) +
      ε' * ε * m * hband - (t' * ∏ j, H.x (c.entryDart j)) * hu

end FurtherTheorems.LoopPositivity
