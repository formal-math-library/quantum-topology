import Canon.Lemmas.HigherFusion.GappedBoundary.HalfSpaceChart

/-!
# Framed bordisms given by global charts

A chart over moving intervals whose image is bounded and cut transversally is a simplex of the
framed bordisms, without any condition at the hyperplane `x₀ = 0`.

## Main definitions

* `HigherFusion.BdryChart.bordism`: the simplex of the framed bordisms.

## Main results

* `HigherFusion.BdryChart.IsBordism.reindex`, `HigherFusion.BdryChart.bordism_spatial`,
  `HigherFusion.BdryChart.bordism_reindex`: bordisms under the structure maps.
* `HigherFusion.BdryChart.bordism_eq_bordism`: bordisms of two charts agree when the charts do
  in the box, up to a change of parameters.
* `HigherFusion.BdryChart.π₀_mk_bordism_eq`: the two ends of a chart are joined by an edge.
-/

open CategoryTheory Bundle Simplicial Opposite
open scoped ContDiff

noncomputable section

namespace HigherFusion

open HigherCat HigherBord CobordismProgram CobordismProgram.Fold

namespace BdryChart

variable {n r l l' : ℕ} {k k' : Fin (n + 1) → ℕ} {χ : BdryChart n r}
  {J J' : ∀ i, IntSimplex (k i) 0}

/-- A chart is a bordism over selected intervals. -/
theorem IsBordism.reindex (h : χ.IsBordism J J') (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    χ.IsBordism (fun i => (J i).reindex (g i)) (fun i => (J' i).reindex (g i)) where
  isBounded := h.isBounded.imp fun _ hR τ hτ p hp => hR τ hτ p (mem_box_of_reindex g hτ hp)
  cut i j τ hτ p hp := h.cut i (g i j) τ hτ p (mem_box_of_reindex g hτ hp)

/-- The framed bordism of a chart over moving intervals. -/
def bordism (h : χ.IsBordism J J') (w : Fin (l + 1) → ℝ) :
    StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) (n + 1) 1 k l :=
  ⟨(moving J J' w, fun _ => χ.graph w J J'),
    ⟨r + 1, fun _ => exists_strSimplex h w⟩, Subsingleton.pairwise⟩

/-- Bordisms pull back to bordisms along maps of vertex sets. -/
theorem bordism_spatial (h : χ.IsBordism J J') (w : Fin (l + 1) → ℝ)
    (f : Fin (l' + 1) → Fin (l + 1)) : (bordism h w).spatial f = bordism h (w ∘ f) := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun _ => ?_))
  · refine (IntSimplex.conv_spatial f w _ _).trans ?_
    exact congrArg₂ (IntSimplex.conv (w ∘ f)) (IntSimplex.spatial_comp f _ (J i)).symm
      (IntSimplex.spatial_comp f _ (J' i)).symm
  · ext z
    simp only [bordism, StableStrTuple.spatial, graph, Set.mem_preimage, Set.mem_ofPred_eq,
      GraphInf.map, TotalInf.map, ExtSimplex.stepTime_map, frameCoord]

/-- A bordism cut down to selected intervals is a bordism. -/
theorem bordism_reindex (h : χ.IsBordism J J') (w : Fin (l + 1) → ℝ)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    (bordism h w).reindex g = bordism (h.reindex g) w := by
  refine Subtype.ext (Prod.ext rfl (funext fun _ => ?_))
  ext z
  have hb : z.1.1.2 ∈ boxFamily (fun i => (moving J J' w i).reindex (g i)) ↔
      z.1.1.2.1 ∈ box (fun i => (J i).reindex (g i)) (fun i => (J' i).reindex (g i))
        (ExtSimplex.stepTime w z.1.1.2.2) :=
    mem_boxFamily_moving (J := fun i => (J i).reindex (g i)) (J' := fun i => (J' i).reindex (g i))
  constructor
  · rintro ⟨⟨_, hp⟩, hbox⟩
    exact ⟨hb.1 hbox, hp⟩
  · rintro ⟨hbox, hp⟩
    exact ⟨⟨mem_box_of_reindex g (stepTime_mem_Icc _) hbox, hp⟩, hb.2 hbox⟩

/-- Bordisms of two charts agree when their intervals do and, up to a change of parameters, at
the points of either in the box the charts and their frames do in `ℝ^∞`. -/
theorem bordism_eq_bordism {r' : ℕ} {χ' : BdryChart n r'} {I I' : ∀ i, IntSimplex (k i) 0}
    (h : χ.IsBordism J J') (h' : χ'.IsBordism I I') (w w' : Fin (l + 1) → ℝ)
    (hI : moving J J' w = moving I I' w')
    (e : (Fin (n + 1) → ℝ) ≃ (Fin (n + 1) → ℝ))
    (hχ : ∀ (s : ExtSimplex l) (p : Fin (n + 1) → ℝ),
      ((χ.pos (ExtSimplex.stepTime w s, p)).2 ∈ box J J' (ExtSimplex.stepTime w s) ∨
        (χ'.pos (ExtSimplex.stepTime w' s, e p)).2 ∈ box I I' (ExtSimplex.stepTime w' s)) →
      extendZeroProd (r + 1) (n + 1) (χ.pos (ExtSimplex.stepTime w s, p)) =
          extendZeroProd (r' + 1) (n + 1) (χ'.pos (ExtSimplex.stepTime w' s, e p)) ∧
        ∀ i, extendZeroProd (r + 1) (n + 1) (χ.frame (ExtSimplex.stepTime w s, p) i) =
          extendZeroProd (r' + 1) (n + 1) (χ'.frame (ExtSimplex.stepTime w' s, e p) i)) :
    bordism h w = bordism h' w' := by
  refine Subtype.ext (Prod.ext hI (funext fun _ => Set.ext fun z => ?_))
  have hb : z.1.1.2.1 ∈ box J J' (ExtSimplex.stepTime w z.1.1.2.2) ↔
      z.1.1.2.1 ∈ box I I' (ExtSimplex.stepTime w' z.1.1.2.2) := by
    rw [← mem_boxFamily_moving (q := z.1.1.2), hI, mem_boxFamily_moving]
  constructor
  · rintro ⟨hbox, p, hp, hv⟩
    obtain ⟨h₁, h₂⟩ := hχ z.1.1.2.2 p (Or.inl ((congrArg Prod.snd hp :) ▸ hbox))
    refine ⟨hb.1 hbox, e p, hp.trans h₁, ?_⟩
    rw [hv, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, h₂]
  · rintro ⟨hbox, p, hp, hv⟩
    obtain ⟨p, rfl⟩ := e.surjective p
    obtain ⟨h₁, h₂⟩ := hχ z.1.1.2.2 p (Or.inr ((congrArg Prod.snd hp :) ▸ hbox))
    refine ⟨hb.2 hbox, p, hp.trans h₁.symm, ?_⟩
    rw [hv, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, h₂]

/-- The bordisms at the two ends of a chart are joined by an edge. -/
theorem π₀_mk_bordism_eq {K : Fin (n + 1) → SimplexCategory}
    {I I' : ∀ i, IntSimplex (K i).len 0} (h : χ.IsBordism I I') :
    SSet.π₀.mk (X := ((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj (op K))
        (bordism h fun _ : Fin 1 => 0) =
      SSet.π₀.mk (bordism h fun _ : Fin 1 => (1 : ℝ)) := by
  refine SSet.π₀.sound (SSet.Edge.mk
    (X := ((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj (op K)) (bordism h ![(0 : ℝ), 1]) ?_ ?_)
  · exact (bordism_spatial h _ _).trans (congrArg (bordism h) (funext fun j => by fin_cases j; rfl))
  · exact (bordism_spatial h _ _).trans (congrArg (bordism h) (funext fun j => by fin_cases j; rfl))

end BdryChart

end HigherFusion
