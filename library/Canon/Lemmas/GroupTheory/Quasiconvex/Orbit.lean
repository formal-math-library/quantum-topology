/-
Cobounded actions of word-hyperbolic groups on graphs.
-/
import Canon.Lemmas.GroupTheory.WordHyperbolicAction.Quasiconvex

/-!
# Graphs with cobounded actions of word-hyperbolic groups

Let a word-hyperbolic group act properly on a connected graph, every vertex being near the orbit
of one vertex. By the Švarc–Milnor and Morse lemmas the graph has centred triangles. That a
subgroup with a quasiconvex orbit is then quasiconvex is `Subgroup.IsQuasiconvex.of_near_orbit`.
-/

open SimpleGraph SimpleGraph.MetricGraph

variable {G V : Type*} [Group G] [MulAction G V] {Γ : SimpleGraph V}

/-- A connected graph with a proper cobounded action of a word-hyperbolic group has centred
triangles. -/
theorem Group.IsWordHyperbolic.exists_isCentredHyperbolic_of_orbit
    (hG : Group.IsWordHyperbolic G) (hΓ : Γ.Connected)
    (hadj : ∀ (g : G) u v, Γ.Adj u v → Γ.Adj (g • u) (g • v)) (o : V) {D : ℕ}
    (hcob : ∀ v, ∃ g : G, Γ.dist v (g • o) ≤ D)
    (hfin : ∀ n : ℕ, {g : G | Γ.dist o (g • o) ≤ n}.Finite) :
    ∃ k : ℝ, Γ.IsCentredHyperbolic k := by
  have hG' := hG
  obtain ⟨S, hS, hSg, -⟩ := hG'
  obtain ⟨L, C, hLC⟩ := Group.exists_orbit_comparison hΓ hadj o
    (fun a b p _ v _ => hcob v) hfin hS hSg
  have hc := connected_mulCayley hSg
  let _ := PseudoEMetricSpace.toPseudoMetricSpace (SimpleGraph.MetricGraph.edist_ne_top hc)
  obtain ⟨δ, hδ⟩ := hG.exists_isSlimHyperbolic hS hSg
  obtain ⟨η, hη0, hη⟩ := EMetric.IsSlimHyperbolic.exists_fourPoint hδ
  choose e he using hcob
  have hd : ∀ a b : G, Dist.dist (ofVertex a : MetricGraph (mulCayley S)) (ofVertex b)
      = ((mulCayley S).dist a b : ℝ) := fun a b => by
    rw [dist_edist, edist_ofVertex hc, ENNReal.toReal_natCast]
  refine Metric.FourPoint.exists_isCentredHyperbolic_of_comparison
    (G := Γ) (f := fun v => (ofVertex (e v) : MetricGraph (mulCayley S)))
    (L := ((L + 1 : ℕ) : ℝ)) (C := ((L * (2 * D) + C + 2 * D : ℕ) : ℝ)) hη hη0
    (EMetric.IsSlimHyperbolic.exists_segment hδ) hΓ (Nat.cast_nonneg _) (fun a b => ?_)
    fun a b => ?_
  · rw [hd]
    have h1 := (hLC (e a) (e b)).2
    have h2 := hΓ.dist_triangle (u := e a • o) (v := a) (w := e b • o)
    have h3 := hΓ.dist_triangle (u := a) (v := b) (w := e b • o)
    have h4 : Γ.dist (e a • o) a ≤ D := by rw [SimpleGraph.dist_comm]; exact he a
    have h5 := he b
    have h6 : L * Γ.dist (e a • o) (e b • o) ≤ L * (Γ.dist a b + 2 * D) :=
      Nat.mul_le_mul_left L (by omega)
    rw [mul_add] at h6
    have h7 : L * Γ.dist a b ≤ (L + 1) * Γ.dist a b := Nat.mul_le_mul_right _ (Nat.le_succ L)
    exact_mod_cast (show (mulCayley S).dist (e a) (e b) ≤
      (L + 1) * Γ.dist a b + (L * (2 * D) + C + 2 * D) by omega)
  · rw [hd]
    have h1 := (hLC (e a) (e b)).1
    have h2 := hΓ.dist_triangle (u := a) (v := e a • o) (w := b)
    have h3 := hΓ.dist_triangle (u := e a • o) (v := e b • o) (w := b)
    have h4 : Γ.dist (e b • o) b ≤ D := by rw [SimpleGraph.dist_comm]; exact he b
    have h5 := he a
    have h7 : L * (mulCayley S).dist (e a) (e b) ≤ (L + 1) * (mulCayley S).dist (e a) (e b) :=
      Nat.mul_le_mul_right _ (Nat.le_succ L)
    exact_mod_cast (show Γ.dist a b ≤
      (L + 1) * (mulCayley S).dist (e a) (e b) + (L * (2 * D) + C + 2 * D) by omega)
