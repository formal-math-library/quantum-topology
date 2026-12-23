/-
Relative degrees of the generators of a stabilised triple.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Proofs.Relation
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.SumDiscs

/-!
# Relative degrees in the model

The relative degree of two generators of the model of a stabilised triple is that of the generators
of the triple with the index of a disc between the crossings of the torus added.  So torsion does
not depend on the crossing.

## Main results

* `FurtherProofs.NeckTriangles.hasDegreeDifference_overGenerator_iff`: the relative degrees.
* `FurtherProofs.NeckTriangles.isTorsionAt_overGenerator_iff`: torsion.
-/

open Set Metric FloerAnalysis FloerAnalysis.Stab FloerTheory.AbsoluteGrading HeegaardFloer
  SymmetricProductSpace

noncomputable section

namespace FurtherProofs.NeckTriangles

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)) {T : MarkedCircles}
  {b : ℕ → ℕ} (hold : T.HasOldDiscs b) (hk : D.k = 1) {i j : Fin 3} (hij : i < j)
  {x y : D.Generator i j} {p q : AngleTorus} (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
  (hq : q ∈ range (T.circle i) ∩ range (T.circle j)) {d : ℤ}

/-- The crossings of two of the circles are joined by classes of discs, and the indices of these are
the differences of the degrees `τ`. -/
structure MarkedCircles.IsCrossingDegree (T : MarkedCircles) (i j : Fin 3) (τ : AngleTorus → ℤ) :
    Prop where
  /-- The index is the difference of the degrees. -/
  discIndex_eq : ∀ p q, T.discIndex i j p q = τ p - τ q
  /-- There are classes of discs. -/
  nonempty_class : ∀ p ∈ range (T.circle i) ∩ range (T.circle j),
    ∀ q ∈ range (T.circle i) ∩ range (T.circle j),
      Nonempty (WhitneyClass (torus (range ∘ T.diagram.curve i)) (torus (range ∘ T.diagram.curve j))
        (SymmetricProductSpace.mk fun _ => p) (SymmetricProductSpace.mk fun _ => q))

/-- The degree of a class with one basepoint. -/
theorem maslovDifference_of_eq_one {k : ℕ} (hk : k = 1) (μ : ℤ) (n : Fin k → ℤ) (l : Fin k) :
    maslovDifference μ n = μ - 2 * n l := by
  subst hk
  rw [maslovDifference, Fintype.sum_subsingleton _ l]

include hold hk in
/-- Relative degrees of the model come from the triple. -/
theorem hasDegreeDifference_of_overGenerator
    (h : ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne).HasDegreeDifference
      (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq) d) :
    (D.pair i j hij.ne).HasDegreeDifference x y (d - T.discIndex i j p q) := by
  obtain ⟨φ', μ', n', hμ', hn', rfl⟩ := h
  obtain ⟨g, hg⟩ := exists_isDomain φ'
  obtain ⟨φ, f, μ, m, -, hf, hμ, he, hgf, -⟩ := hold hk hc hdis hij rfl rfl φ' hg hμ'
  let l : Fin D.k := ⟨0, by omega⟩
  have hw : D.w l ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j) :=
    (D.pair i j hij.ne).w_notMem l
  have hw' := ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne).w_notMem l
  have hn : n' l = f (D.w l) + m := ((hg _ hw' _).1 (hn' l)).trans (hgf _ (by
    rw [oldMap_source]
    exact notMem_small_disc c ((curve_notMem_coord_source hdis).2 l)) hw)
  have key := hasDegreeDifference_of_class (D := D.pair i j hij.ne) hk l φ hμ ((hf _ hw _).2 rfl)
  convert key using 1
  refine (congrArg (· - T.discIndex i j p q) (maslovDifference_of_eq_one hk μ' n' l)).trans ?_
  rw [he, hn]
  ring

include hold hk in
/-- **Relative degrees of the model** add up. -/
theorem hasDegreeDifference_overGenerator
    (φ₂ : WhitneyClass (torus (range ∘ T.diagram.curve i)) (torus (range ∘ T.diagram.curve j))
      (mk fun _ : Fin 1 => p) (mk fun _ => q))
    (h : (D.pair i j hij.ne).HasDegreeDifference x y d) :
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne).HasDegreeDifference
      (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq)
      (d + T.discIndex i j p q) := by
  obtain ⟨φ, μ, n, hμ, hn, rfl⟩ := h
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨φ', g, κ, hg, hgf⟩ := exists_sumDisc hc hdis hk hij.ne
    (x' := overGenerator hc hdis T.isTorusSystem x hp)
    (y' := overGenerator hc hdis T.isTorusSystem y hq) rfl rfl φ hf φ₂
  obtain ⟨μ', hμ', -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).isCurveFamily_curve i)
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).isCurveFamily_curve j)
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).transverse i j hij.ne) φ'
  obtain ⟨φ₁, f₁, μ₁, m, -, hf₁, hμ₁, he, hgf₁, -⟩ := hold hk hc hdis hij rfl rfl φ' hg hμ'
  let l : Fin D.k := ⟨0, by omega⟩
  have hw : D.w l ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j) :=
    (D.pair i j hij.ne).w_notMem l
  have hws : D.w l ∈ (oldMap c).source := by
    rw [oldMap_source]
    exact notMem_small_disc c ((curve_notMem_coord_source hdis).2 l)
  have hw' := ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne).w_notMem l
  have hdis' : Disjoint (c.coord 0).source (circleUnion D) := hdis.mono_right subset_union_left
  have hneck := (neck_coord c hc).1
  have heq : ∀ r ∈ (oldMap c).source, r ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j) →
      f₁ r = f r + (κ - m) := fun r hr hr' => by
    have := (hgf₁ r hr hr').symm.trans (hgf r hr)
    omega
  have key := (D.pair i j hij.ne).isMaslovIndex_eq_add hμ hμ₁ hf hf₁ (n := κ - m) fun r hr => by
    by_cases hrc : r ∈ (c.coord 0).source
    · rw [domain_eq_of_mem_coord_source hc hdis' hf hrc,
        domain_eq_of_mem_coord_source hc hdis' hf₁ hrc,
        ← domain_eq_of_mem_coord_source hc hdis' hf hneck.2,
        ← domain_eq_of_mem_coord_source hc hdis' hf₁ hneck.2]
      exact heq _ hneck.1 (mem_offCurves_of_notMem_circleUnion (disjoint_left.1 hdis' hneck.2))
    · exact heq r (by rw [oldMap_source]; exact notMem_small_disc c hrc) hr
  have key' := hasDegreeDifference_of_class
    (D := (modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne) hk l φ' hμ'
    ((hg _ hw' _).2 rfl)
  convert key' using 1
  have hn' : n l = f (D.w l) := (hf _ hw _).1 (hn l)
  have hg' : g (((modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne).w l) =
      f (D.w l) + κ := hgf _ hws
  have hk' : ((D.pair i j hij.ne).k : ℤ) = 1 := by exact_mod_cast hk
  refine (congrArg (· + T.discIndex i j p q) (maslovDifference_of_eq_one hk μ n l)).trans ?_
  rw [hg', he, key, hn', hk']
  ring

variable {τ : AngleTorus → ℤ} (hτ : T.IsCrossingDegree i j τ)

include hold hk hτ

/-- **The relative degrees** of the generators of the model. -/
theorem hasDegreeDifference_overGenerator_iff :
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne).HasDegreeDifference
      (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq) d ↔
      (D.pair i j hij.ne).HasDegreeDifference x y (d - (τ p - τ q)) := by
  rw [← hτ.discIndex_eq]
  refine ⟨hasDegreeDifference_of_overGenerator hc hdis hold hk hij hp hq, fun h => ?_⟩
  have := hasDegreeDifference_overGenerator hc hdis hold hk hij hp hq
    (hτ.nonempty_class p hp q hq).some h
  rwa [sub_add_cancel] at this

/-- **Torsion** in the model is torsion in the triple. -/
theorem isTorsionAt_overGenerator_iff :
    IsTorsionAt ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne)
      (overGenerator hc hdis T.isTorusSystem x hp) ↔ IsTorsionAt (D.pair i j hij.ne) x :=
  forall_congr' fun d => by
    rw [hasDegreeDifference_overGenerator_iff hc hdis hold hk hij hp hp hτ, sub_self, sub_zero]

end FurtherProofs.NeckTriangles

end
